English version: [README.md](README.md).

# group-dimension — размерные подгруппы групп в Lean

[![CI](https://github.com/ispacex/group-dimension/actions/workflows/ci.yml/badge.svg)](https://github.com/ispacex/group-dimension/actions/workflows/ci.yml)

Lean-формализация к статье «Задача о $D_5$» (PDF:
[русская версия](https://ispacex.github.io/d5/paper/d5-ru.pdf), [английская](https://ispacex.github.io/d5/paper/d5.pdf);
сайт <https://ispacex.github.io/d5>). Вычисления, заметки и аудит формализации — в
<https://github.com/ispacex/dimension-subrings>, где этот пакет подключён подмодулем `groups/` (разрабатывался он там же; история
сохранена здесь).

**Задача 20.84 решена: $D_5(G) \subseteq \gamma_4(G)$ для всякой группы $G$.** Доказательство нашёл
Макс Марченко, оно полностью формализовано в Lean 4:
**[madoka-wizard/fifth-dimension-subgroup](https://github.com/madoka-wizard/fifth-dimension-subgroup)**
(декабрь 2026 года). Другое доказательство принадлежит А. Турсунбаеву,
[arXiv:2612.21283](https://arxiv.org/abs/2612.21283). В этом пакете решения нет: здесь постановка
вопроса, сведения и частичные результаты, написанные, пока вопрос был открыт.

## Подключение как зависимости

```toml
[[require]]
name = "group-dimension"
git = "https://github.com/ispacex/group-dimension"
rev = "main"
```

затем `import GroupDimension`.

Постановка задачи Коуровской тетради 20.84 — **верно ли $D_5(G) \subseteq \gamma_4(G)$ для всякой
группы $G$?** — в Lean 4 / Mathlib, с базовыми фактами, доказанными полностью, и сравнением с
лиевским случаем, который доказан и формализован в [IMP26] (arXiv:2610.02042, репозиторий
<https://github.com/TimmPeterson/lie-algebras>).

Lean `v4.35.0`, Mathlib `v4.35.0` (rev `56a0058`); все файлы используют систему модулей Lean
(`module`, `public import`, `@[expose] public section`). Единственная зависимость — Mathlib.

**Lean 4.29 → 4.35 и зависимость `lie-rings`.** До коммита `e58aa2b` (тег `lean-v4.29`) пакет был
на Lean/Mathlib `v4.29.0` и подключал пакет авторов `lie-rings` (TimmPeterson/lie-algebras на
`ed3d9fb`, тоже 4.29); он был нужен только файлу `LieComparison.lean` для лиевской теоремы
`lieDimensionQuestion5`. При переносе на 4.35 (нужен для подачи в
[Palomar](#подача-в-реестр-palomar)) эта зависимость **убрана**, а не скопирована к нам: в
репозитории нет файла лицензии, так что копировать его код нельзя; он на 4.29, около 2,3 МБ
Lean, а отправить перенос в исходный репозиторий мы не можем. `LieComparison.lean` сохраняет
групповые формулировки и цитирует лиевскую; `lieDimensionQuestion5` проверяется на `e58aa2b`.
Формулировки теорем в остальном не изменились; единственная систематическая правка — переименование
в Mathlib `lowerCentralSeries G k` в `(⊤ : Subgroup G).lowerCentralSeries k` (та же подгруппа).

## Определения (`GroupDimension/Basic.lean`)

| В статье | В Lean |
|---|---|
| $\mathbb Z[G]$ | `MonoidAlgebra ℤ G` |
| $\varepsilon\colon \mathbb Z[G]\to\mathbb Z$, $g\mapsto 1$ | `augmentation G := (MonoidAlgebra.lift ℤ ℤ G 1).toRingHom` |
| $\Delta(G)=\ker\varepsilon$ | `augIdeal G := RingHom.ker (augmentation G)` — `Ideal`, с экземпляром `IsTwoSided` |
| $D_n(G)=\{g \mid g-1\in\Delta^n\}$ | `D n G : Subgroup G`, `mem_D` — по определению (`Iff.rfl`) |
| $\gamma_n(G)$, $\gamma_1=G$ | Mathlib `(⊤ : Subgroup G).lowerCentralSeries (n-1)` |
| $H^m$, подгруппа, порождённая $m$-ми степенями | `powSubgroup H m` |
| $P_n(G)$, нижний экспоненциально-$p$-центральный ряд: $P_1=G$, $P_{i+1}=[P_i,G]P_i^p$ | `expCentral p G n` (и $P_0=G$) |
| $M_n(G)=\prod_{ip^j\ge n}\gamma_i^{p^j}$ | `jennings p G n` — **формула Дженнингса–Лазара взята за определение**; её совпадение с $G\cap(1+\Delta_{\mathbb F_p}(G)^n)$ (определение статьи) — теорема Дженнингса. Её трудное включение доказано в нужном статье случае $p=2$, $n=5$, ступень $\le3$: $G\cap(1+\Delta_{\mathbb F_2}^5)\le$ `jennings 2 G 5` (`mem_jennings_of_sub_one_mem`, `Jennings/`); в общем виде оно доказано с рядом Лазара вместо произведения, а их совпадение (Лазар) не формализовано |
| кандидат (§5, перед леммой 5.6) | `IsCandidate Q n` (`Candidate.lean`) |

**Нумерация нижнего центрального ряда.** В Mathlib (`Mathlib/GroupTheory/Nilpotent.lean`)
`S.lowerCentralSeries 0 = S`, `S.lowerCentralSeries (k+1) = ⁅S.lowerCentralSeries k, S⁆`, и при
`S = ⊤` **`(⊤ : Subgroup G).lowerCentralSeries k` = $\gamma_{k+1}(G)$**: $\gamma_2$ =
`(⊤ : Subgroup G).lowerCentralSeries 1` (= `commutator G`, `Subgroup.top_lowerCentralSeries_one`),
$\gamma_4$ = `(⊤ : Subgroup G).lowerCentralSeries 3`. (До Mathlib 2026-05 это было
`lowerCentralSeries G k`.) Нумерация
`D n G` — как в литературе, без сдвига ($D_0 = D_1 = G$).

**Коммутатор.** В Mathlib `⁅a, b⁆ = a b a⁻¹ b⁻¹`. Тождество в $\mathbb Z[G]$:
$[a,b]-1 = \bigl((a-1)(b-1)-(b-1)(a-1)\bigr)\,a^{-1}b^{-1}$. Для соглашения статьи
$[a,b]=a^{-1}b^{-1}ab$ — $[a,b]-1 = a^{-1}b^{-1}\bigl((a-1)(b-1)-(b-1)(a-1)\bigr)$, как в
постановке задачи. Оба тождества доказаны (`of_commutator_sub_one`,
`of_inv_mul_inv_mul_mul_sub_one`).

## Доказано в Lean (0 `sorry`)

| Утверждение | Объявление | Файл |
|---|---|---|
| $D_n(G)$ — нормальная подгруппа | `D_normal` (instance) | `Basic.lean` |
| $D_0(G) = D_1(G) = G$ | `D_zero`, `D_one` | `Basic.lean` |
| $D_n$ убывает | `D_antitone` | `Basic.lean` |
| $\Delta^i\Delta^j \subseteq \Delta^{i+j}$ | `mul_mem_augIdeal_pow` | `Basic.lean` |
| оба коммутаторных тождества | `of_commutator_sub_one`, `of_inv_mul_inv_mul_mul_sub_one` | `LowerCentral.lean` |
| $[D_i, D_j] \subseteq D_{i+j}$ | `commutator_mem_D`, `commutator_D_le` | `LowerCentral.lean` |
| $\gamma_n(G) \subseteq D_n(G)$, $n \ge 1$ | `lowerCentralSeries_le_D` (`lcs k ≤ D (k+1)`), `gamma_le_D` (`lcs (n-1) ≤ D n`) | `LowerCentral.lean` |
| функториальность $f(D_n(G)) \subseteq D_n(H)$ | `map_mem_D`, `map_D_le`, `D_le_comap` | `LowerCentral.lean` |
| $D_2(G) = \gamma_2(G)$ (полностью, оба включения) | `D_two`, `D_two_le_commutator` | `DTwo.lean` |
| для сюръекции $\gamma_k(H) \subseteq f(\gamma_k(G))$; $\gamma_k(G/\gamma_k G)=1$ | `lowerCentralSeries_le_map_of_surjective`, `lowerCentralSeries_quotient_eq_bot` | `Reduction.lean` |
| $D_n(G/N)=1 \Rightarrow D_n(G)\subseteq N$ | `D_le_of_D_quotient_eq_bot` | `Reduction.lean` |
| **сведение**: вопрос $D_5\subseteq\gamma_4$ ⇔ $D_5(Q)=1$ для всех $Q$ класса $\le 3$ | `forall_D_le_iff`, `dimensionQuestion5_iff` | `Reduction.lean` |
| конечная порождённость: $x\in D_n(G)$ ⇒ $x\in D_n(H)$, $H$ порождена конечным множеством | `finRep_of_mem`, `exists_closure_finset_mem_D` | `FiniteReduction.lean` |
| **$D_3(G)=\gamma_3(G)$ для всех групп** (Хигман–Рис–Пасси; утверждение `DThreeEqGammaThree`): для конечных $G$ — через рамку $G/\gamma_3$ и включение $D_3\subseteq\gamma_3$ Тахары; в общем случае — конечная порождённость и конечный фактор конечно порождённой группы ступени $\le2$, в котором данный $c\ne1$ из $\gamma_2$ не исчезает (финитная аппроксимируемость конечно порождённых абелевых групп и центральная подгруппа $m$-х степеней) | `dThreeEqGammaThree`, `D_three_eq_of_finite`, `exists_finite_quotient_ne_one` | `DThree.lean` |
| результаты, где $D_3=\gamma_3$, теорема Грюнберга или теорема Пасси были гипотезами, — без них: предложение 2.1, в том числе для ступени ровно $3$, и замечание 2.3 (без гипотез), лемма 5.2, лемма 6.2 (при теореме Гупты–Тахары), $D_5$-форма предложения 5.7 (при предложении 5.3), предложение 5.3 из сертификатов (при предложении 5.1 на $2^9$ и полноте списка) | `dimensionQuestion5_iff_finite_two_groups'`, `dimensionQuestion5_iff_class_three'`, `D_five_le_of_bounded'`, `D_five_le_of_bounded_class_three'`, `minimal_three'`, `isCandidate_of_minimal'`, `isDescendant_of_minimal'`, `D_five_eq_bot_of_rank'`, `prop_1024'`, `D_five_eq_bot_of_rank_of_complete'` | `DThreeCorollaries.lean`, `Cert1024/Prop1024.lean` |
| **предложение 2.1 статьи**: при теоремах Пасси ($D_4^2\subseteq\gamma_4$) и Грюнберга (гипотезы) вопрос $D_5\subseteq\gamma_4$ ⇔ $D_5(Q)=1$ для всех конечных $2$-групп $Q$ класса $\le3$; при $D_3=\gamma_3$ (гипотеза) — класса ровно $3$ | `dimensionQuestion5_iff_finite_two_groups`, `dimensionQuestion5_iff_class_three` | `FiniteReduction.lean` |
| **теорема Грюнберга** [Gru57] для $p=2$ (утверждение `GruenbergResidualTwo`): в конечно порождённой нильпотентной группе элемент, никакая нечётная степень которого не равна $1$, выживает в конечной $2$-фактор-группе. По дороге: $\gamma_{k+1}(G)$ конечно порождена, если $G$ конечно порождена и $\gamma_{k+2}(G)=1$ (её порождают $[s,x]$, где $s$ порождают $\gamma_k$ по модулю $\gamma_{k+1}$, а $x$ порождают $G$); конечно порождённые нильпотентные группы финитно аппроксимируемы (`Group.ResiduallyFinite` из Mathlib), индукцией по ступени. Сама теорема Грюнберга — снова индукцией по ступени: либо подходит образ по модулю последнего нетривиального члена $\gamma_c$, либо нечётная степень $h$ элемента лежит в центральной $\gamma_c$; тогда в некоторой конечной фактор-группе группы $G/\langle h^2\rangle$ у $h$ порядок $2$, и $h$ выживает в её силовской $2$-подгруппе | `gruenbergResidualTwo`, `Gruenberg.residuallyFinite`, `Gruenberg.fg_lowerCentralSeries`, `Gruenberg.exists_hom_two_group` | `Gruenberg.lean` |
| **теорема Пасси** [Pas68] (утверждение `PassiDFourSquare`): $D_4(G)^2\subseteq\gamma_4(G)$ для всех групп. Для конечной группы ступени $\le3$ с рамкой Тахары $W_3^*$-часть $\psi_3(g-1)$ при $g\in D_4$ лежит в $W_3^*$-части $R_5^*$ (отображение Тахары из теоремы 5.1; у части степени $4$ нет $W_3^*$-компоненты); её координаты дают условия Тахары (A$_2$), (A$_3$), (B) и $g=\prod_{i<j}[x_i^{d(i)},x_j]^{u_{ij}d(j)/d(i)}$; тождество $[x^n,y]=[x,y]^n[[x,y],x]^{\binom n2}$ и (A$_2$), (A$_3$) дают $u_{ij}q_{ij}\kappa_{ij}=-u_{ij}\kappa_{ji}$, а (B) — $\sum u_{ij}\kappa_{ji}=\sum u_{ij}q_{ij}\kappa_{ij}$, так что $g^2=1$. У конечных $p$-групп данные Тахары есть (базисы единственности с цепочками делимости); конечные нильпотентные группы сводятся к силовским подгруппам, все группы — к конечным через конечную порождённость и финитную аппроксимируемость (`Gruenberg.residuallyFinite`) | `passiDFourSquare`, `Passi.sq_eq_one_of_finite`, `Passi.genA_sq`, `TaharaProof.exists_gen_of_D_four`, `Passi.exists_valid_data` | `Passi.lean`, `TaharaProof/DFour.lean` |
| **замечание 2.2 статьи**: группа класса $\le3$ метабелева ($G''\subseteq\gamma_4$), поэтому в предложении 2.1 слово «метабелева» можно опустить | `metabelian_of_class_three` | `Descendants.lean` |
| **замечание 2.3** (ограниченный вариант): при теореме Пасси (гипотеза) $D_5(Q)=1$ для $2$-групп класса $\le3$ порядка $\le2^k$ ⇒ $D_5(G)\subseteq\gamma_4(G)$ для конечных $G$ с силовской $2$-подгруппой порядка $\le2^k$; при $D_3=\gamma_3$ (гипотеза) — класса ровно $3$ | `D_five_le_of_bounded`, `D_five_le_of_bounded_class_three`, `exists_sylow_two_proj` | `FiniteReduction.lean` |
| $[\gamma_i,\gamma_j]\subseteq\gamma_{i+j}$; тождество Холла–Витта | `commutator_lcs_le`, `hall_witt` | `ClassFour.lean` |
| **лемма 6.1 статьи** (MATH-378): $p$ нечётно, $Q$ — конечная $p$-группа класса $\le p+1$, при теореме Гупты–Тахары (гипотеза `GuptaTaharaMetabelian`) $\Rightarrow$ $D_{p+2}(Q)\subseteq Q''\cap M_{p+2}(Q)$, $M_n=Q\cap(1+\Delta_{\mathbb F_p}^n)$; при $p=3$, классе $\le4$: $D_5\ne1\Rightarrow Q''\ne1$, $d(Q)\ge3$ | `D_le_derivedSeries_two`, `mem_of_mem_D_add_two`, `rank_ge_three_of_D_five_ne_bot`; при $p=3$ без гипотезы: `D_le_derivedSeries_two_three`, `mem_of_mem_D_add_two_three`, `rank_ge_three_of_D_five_ne_bot_three` | `MetabelianOdd.lean`, `GuptaTaharaThree.lean` |
| **лемма 6.2 статьи** (MATH-379): при теоремах Пасси $D_4^2\subseteq\gamma_4$ и Гупты–Тахары (гипотезы `PassiDFourSquare`, `GuptaTaharaMetabelian`) $3$-группа $Q$ наименьшего порядка с $D_5(Q)\ne\gamma_5(Q)$ имеет класс $4$, $Q''\ne1$, $d(Q)\ge3$, циклический центр, $D_5(Q)=\Omega_1(Z(Q))=\langle z\rangle$ порядка $3$, $z\in Q''\cap M_5(Q)$, $P_c(Q)=\langle z\rangle$ ($c\ge4$) и $P_c(Q/\langle z\rangle)=1\ne P_{c-1}(Q/\langle z\rangle)$; конечная абелева $p$-группа с единственной подгруппой порядка $p$ циклична | `minimal_three`, `minimal_three'` (теорема Пасси доказана, `DThreeCorollaries.lean`), `minimal_three_of_quotients`, `eq_zpowers_of_le_central_prime`, `isCyclic_of_unique_subgroup_prime`, `D_four_le_of_isPGroup_three`; без обеих гипотез: `minimal_three_three`, `minimal_three_of_quotients_three`; с леммой 6.1 для $Q$ как гипотезой: `minimal_three_of`, `minimal_three_of_quotients_of` | `MinimalThree.lean`, `GuptaTaharaThree.lean` |
| **лемма 6.3 статьи**: $p$ нечётно, $\vert\gamma_3/\gamma_4\vert=p$, $\gamma_2/\gamma_3$ порождается не более чем двумя элементами $\Rightarrow$ $[\gamma_2,\gamma_2]\subseteq\gamma_5$ (метабелевость при классе $\le4$); циклический случай без условия на $\gamma_3/\gamma_4$ | `commutator_gamma_two_le_gamma_five`, `metabelian_of_class_four`, `commutator_gamma_two_le_gamma_five_of_cyclic` | `ClassFour.lean`, `ClassFourOrder.lean` |
| **приложение A и замечание 6.4(2) статьи** (MATH-382): аналог леммы 6.3 для алгебр Ли неверен, если $\gamma_2/\gamma_3$ требует трёх образующих. Над любым коммутативным кольцом $R$ скобки $[e,k_i]=u_i$, $[k_1,k_2]=\rho$, $[k_1,u_2]=t$, $[k_2,u_1]=-t$, $[e,\rho]=2t$, $[e,t]=w$, $[u_1,u_2]=w$ на $R^8$ с базисом $e,k_1,k_2,u_1,u_2,\rho,t,w$ задают алгебру Ли, порождённую $e,k_1,k_2$; её нижний центральный ряд вычислен явно, и над любым полем (например, $\mathbb F_p$, $p$ нечётно) $\dim\gamma_1,\dots,\gamma_5=8,5,2,1,0$, т.е. тип $(3,3,1,1)$, и $[\gamma_2,\gamma_2]\ni w\ne0$ | `exists_lie_three_three`, `LieThreeThree.lcs_eq`, `LieThreeThree.finrank_lcs`, `LieThreeThree.lie_lcs_one_ne_bot`, `LieThreeThree.derivedSeries_two_ne_bot` | `LieThreeThree.lean` |
| **предложение 6.5 статьи**: $p$ нечётно, $Q$ — $p$-группа класса $\le4$, $Q''\ne1$ $\Rightarrow$ $d(Q)\ge3$, $\vert Q\vert\ge p^{d(Q)+5}$; отсюда (1) метабелевость при $\vert Q\vert\le p^7$ или $\vert Q\vert=p^8$, $d(Q)\ge4$; (2) при $p^9$: $d(Q)\in\{3,4\}$, тип $(4,3,1,1)$ или $(4,2,2,1)$ при $d=4$ | `card_ge_of_not_metabelian`, `metabelian_of_card_le`, `rank_of_card_nine`, `type_of_card_nine` | `ClassFourOrder.lean` |
| $p$-группа порядка $\le p^n$ порождается $n$ элементами; $H\gamma_2=G\Rightarrow H=G$ в конечной $p$-группе; $G=\langle x,y\rangle\Rightarrow\gamma_2=\langle[x,y]\rangle\gamma_3$ | `exists_generators_card_le`, `eq_top_of_sup_commutator`, `gamma_two_mod_of_pair` | `ClassFourOrder.lean` |
| **теорема 6.1 Тахары** [Tah81] (включение $\subseteq$): для конечной группы класса $\le4$ и любого базиса единственности с его структурными константами $D_5$ лежит в подгруппе, порождённой элементами $g(u,v,w)$ по целым наборам с условиями (A)–(F) | `taharaFiveOne : TaharaFiveOne` | `TaharaTheorem.lean`, `TaharaProof/` |
| её доказательство, по Тахаре: рамки (склеенные базисы единственности слоёв, нормальные формы), базис $\mathbb Z[G]$ из базисных произведений и $\Delta^n$ по модулю младших; $D_3=\gamma_3$ для таких групп (теорема 4.1); отображение $\psi_3$ теоремы 5.1 с базисом Лоузи в $W_3^*\oplus W_4$, $\psi_3(\Delta^5)\subseteq R_5^*$; расшифровка координат в (A)–(F) и $g=g(u,v,w)$ | `TaharaProof.Frame.basis`, `TaharaProof.Frame.D_three_le`, `TaharaProof.Frame.rel3_of_mem_Sp5`, `TaharaProof.Frame.S_mem_R5`, `TaharaProof.admissible_tau`, `TaharaProof.eq_gen` | `TaharaProof/` |
| **теорема 6.6 статьи**: $G/\gamma_2(G)$ конечна и имеет экспоненту $3$ $\Rightarrow$ $D_5(G)=\gamma_5(G)$; для конечной $Q$ класса $\le4$: $D_5(Q)=1$ (доказана из теоремы 6.1 Тахары как гипотезы, гипотеза затем снята) | `D_five_eq_gamma_five_of_exp_three`, `D_five_eq_bot_of_class_four_exp_three`; с гипотезой `TaharaFiveOne`: `ExpThree.D_five_eq_gamma_five`, `ExpThree.D_five_eq_bot_of_class_four` | `TaharaTheorem.lean`, `ExpThree.lean` |
| вычисление в её основе: в базисе единственности, согласованном с кубическим отображением, все образующие теоремы 6.1 Тахары тривиальны; $G/\gamma_2$ конечна $\Rightarrow$ $G/\gamma_k$ конечна | `ExpThree.Setup.gen_eq_one`, `ExpThree.finite_quotient_lcs` | `ExpThree.lean` |
| **теорема 6.8 статьи**: $G/\gamma_2(G)$ — конечная $3$-группа с циклической подгруппой кубов ($\cong C_{3^a}\times C_3^{s-1}$) $\Rightarrow$ $D_5(G)=\gamma_5(G)$; тождества $[x^9,y]=[x,y]^9$, $[x^{27},y]=1$, $[b,x^9]=1$ ($b\in\gamma_2$) в классе $\le4$ | `D_five_eq_gamma_five_of_cubes_cyclic`, `D_five_eq_bot_of_class_four_cubes_cyclic`; с гипотезой `TaharaFiveOne`: `ExpThree.D_five_eq_gamma_five_cyclic`, `ExpThree.D_five_eq_bot_of_class_four_cyclic`, `ExpThree.Setup8.gen_eq_one`; `ExpThree.tc_pow_nine'`, `ExpThree.tc_pow_27`, `ExpThree.tc_L1_pow_nine` | `TaharaTheorem.lean`, `ExpThreePlus.lean` |
| **теорема 6.9 статьи** (MATH-443): $G/\gamma_2(G)$ — конечная $3$-группа и $\gamma_2(G)/\gamma_3(G)$ имеет экспоненту $\le3$ ($a^3\in\gamma_3$ для $a\in\gamma_2$, равносильно $[x^3,y]\in\gamma_3$ для всех $x,y$), инварианты $G/\gamma_2$ любые $\Rightarrow$ $D_5(G)=\gamma_5(G)$; теоремы 6.6 и 6.8 — частные случаи. Вычисление: базис $\Omega_1(G/\gamma_2)$, согласованный с фильтрацией по высоте и с ядром куба, поднятый до базиса единственности; для него все образующие теоремы 6.1 Тахары тривиальны | `D_five_eq_gamma_five_of_exp_L1_three`, `D_five_eq_gamma_five_of_comm_cube`, `D_five_eq_bot_of_class_four_exp_L1_three`; с гипотезой `TaharaFiveOne`: `ExpThree.D_five_eq_gamma_five_exp_L1`, `ExpThree.D_five_eq_bot_of_class_four_exp_L1`, `ExpThree.SetupGen.gen_eq_one`, `ExpThree.exists_flag_ker_basis`, `ExpThree.socle_basis`; частные случаи `ExpThree.D_five_eq_gamma_five_of_exp_three_of_exp_L1`, `ExpThree.D_five_eq_gamma_five_cyclic_of_exp_L1` | `TaharaTheorem.lean`, `ExpThreeGen.lean` |
| **Гупта–Тахара при $p=3$** (MATH-445, D5-50; внутренняя вики 887): $p$ нечётно, $G/\gamma_2(G)$ — конечная $p$-группа, $[\gamma_2,\gamma_2]\subseteq\gamma_5$ (например, $G$ метабелева) $\Rightarrow$ $D_5(G)=\gamma_5(G)$; при $p=3$ это [GT85, теорема 3.2(c)], что снимает гипотезу `GuptaTaharaMetabelian` при $p=3$. Вычисление — через `taharaFiveOne` и любые данные Тахары (`Passi.exists_valid_data`): $\gamma_2$ — модуль над коммутативным кольцом $\mathbb Z[G/\gamma_2]$; $x^n\in\gamma_2$, $n$ нечётно $\Rightarrow$ $[a,x]^n=1$ на $\gamma_2$ и $[x,y,z]^n=1$, если ещё $y^n\in\gamma_2$; затем $g_B=1$, (A₃)/(A₄) дают $g_C=1$, (C₁)/(C₃) спаривают $u$-часть, (B) и (E) дают $g_A^2=1$ | `GuptaTahara.D_five_eq_gamma_five_of_metabelian`, `GuptaTahara.D_five_eq_bot_of_metabelian`, `guptaTaharaMetabelian_three` (формулировка `GuptaTaharaMetabelianThree`), `GuptaTahara.gen_sq`, `GuptaTahara.smul_Tm_eq_zero`, `GuptaTahara.smul_Tm_tc_eq_zero` | `GuptaTaharaThree.lean` |
| **теорема 6.10 статьи** (`thm:exp3h9`, MATH-444): $G/\gamma_2(G)$ — конечная $3$-группа, $\gamma_4(G)^3\subseteq\gamma_5(G)$ и $\gamma_2(G)^9\subseteq\gamma_4(G)$ $\Rightarrow$ $D_5(G)=\gamma_5(G)$; для конечной $Q$ ступени $\le4$ с $c^3=1$ на $\gamma_4$ и $a^9\in\gamma_4$ на $\gamma_2$: $D_5(Q)=1$. Содержит теорему 6.9, которая теперь из неё выводится; сама выводится из теоремы B (прямое доказательство сохранено). Вычисление: базис $\Omega_1(G/\gamma_2)$, согласованный с высотами и с ядром куба в $L_2/3L_2$; условия (B) и (E) строки объединены в одно тождество в $\gamma_3$ | `D_five_eq_gamma_five_of_g4_cube_g2_nine`, `D_five_eq_bot_of_class_four_g4_cube_g2_nine`; с гипотезой `TaharaFiveOne`: `ExpThree.D_five_eq_gamma_five_g4_cube_g2_nine`, `ExpThree.D_five_eq_bot_of_class_four_g4_cube_g2_nine`, `ExpThree.SetupA.gen_eq_one`, `ExpThree.SetupA.row`, `ExpThree.exists_layer_basis` | `TaharaTheorem.lean`, `ExpNine.lean` |
| **теорема 6.11 статьи** (`thm:g4cube`, теорема B из MATH-444): $G/\gamma_2(G)$ — конечная $3$-группа и $\gamma_4(G)^3\subseteq\gamma_5(G)$ $\Rightarrow$ $D_5(G)=\gamma_5(G)$; для конечной $Q$ ступени $\le4$ с $c^3=1$ на $\gamma_4$: $D_5(Q)=1$. Условий на $\gamma_2/\gamma_3$ нет; теорема 6.10 теперь из неё выводится. Вычисление (вики MATH 891): разложение $[x^n,y]=c^n[c,x]^{\binom n2}[c,x,x]^{\binom n3}$, дефект $\Delta=[x^n,y][y^n,x]\in\gamma_4$; тождество строки из (B), (E) для каждой строки, точно в $\gamma_3$; после суммирования строк $2g(\tau)=\sum u_{ih}\Delta_{ih}+(\sum_r[R_r,Y_r]+2V)$, последнее слагаемое исчезает по (F) | `D_five_eq_gamma_five_of_g4_cube`, `D_five_eq_bot_of_class_four_g4_cube`; с гипотезой `TaharaFiveOne`: `ExpThree.D_five_eq_gamma_five_g4_cube`, `ExpThree.D_five_eq_bot_of_class_four_g4_cube`, `ExpThree.SetupB.gen_eq_one`, `ExpThree.SetupB.two_smul_gen`, `ExpThree.SetupB.rowB`, `ExpThree.SetupB.Vpart`, `ExpThree.SetupB.delta_pow_eq_one`, `ExpThree.tc_pow_formula`, `ExpThree.delta_formula` | `TaharaTheorem.lean`, `G4Cube.lean` |
| **теорема 6.15 статьи**: $p$ нечётно, $P$ класса $\le3$ с $\vert\gamma_2/\gamma_3\vert=p^2$, $\vert\gamma_3\vert=p$; тогда $Q''=1$ для любой $Q$ с центральной подгруппой $M$ экспоненты $p$ и $Q/M\cong P$, в частности $P^{*\prime\prime}=1$ для $p$-накрывающей группы $P^*$ (утверждение сформулировано для таких расширений, потому что в Mathlib нет $p$-накрывающей группы), и для любой $Q$ с центральной подгруппой $Z$ порядка $p$ и $Q/Z\cong P$ (все непосредственные потомки шага $1$); конечность не предполагается | `metabelian_of_central_elementary`, `metabelian_of_central_quotient`, `metabelian_of_central_ext_card`, `metabelian_of_central_ext` | `PCover.lean` |
| **теорема 6.17 статьи, «⇒»** (MATH-380): $p$ нечётно, $\gamma_4(P)=1$, $\vert\gamma_2/\gamma_3\vert=p^2$, $\vert\gamma_3\vert=p$, $P/\gamma_2$ экспоненты $p$; если есть $Q$ с центральной подгруппой $\langle z\rangle$ порядка $p$, $Q/\langle z\rangle\cong P$ и $\gamma_4(Q)\ne1$ ($P$ нетерминальна, лемма C.1), то (N1) $\vert Z(P)\cap\gamma_2(P)\vert=p^2$, (N2) $\gamma_2(P)$ — элементарная абелева группа, (N3) $P^p\le Z(P)$ и (N4) при любом выборе $u,v,w,x_1,\dots,x_d$, как в теореме, и показателей в $[x_i,x_j]$, $x_i^p$, $[u,x_i]$ система (E)+(J) имеет решение с $c=1$; попутно: в метабелевой группе $[x,y,t][y,t,x][t,x,y]=1$, а также $(xa)^n=x^na^nb^{\binom n2}c^{\binom n3}$ при $b=[a,x]$, $c=[b,x]$, где $c$ перестановочен с $x$; конечность не предполагается | `nonterminal_necessary`, `SystemEJ`, `Nonterminal.pc_jacobi`, `Nonterminal.pc_pc_symm`, `Nonterminal.mul_pow_formula` | `Nonterminal.lean` |
| **теорема 6.17 статьи, «⇐»** (MATH-381): для такой $P$, порождённой $x_1,\dots,x_d$ с $\vert P/\gamma_2\vert=p^d$ и $\gamma_2(P)$ экспоненты $p$, решение системы (E)+(J) с $c=1$ даёт $Q$ с центральной подгруппой $\langle z\rangle$ порядка $p$, $Q/\langle z\rangle\cong P$ и $\gamma_4(Q)\ne1$; вместе с «⇒», для данной нормальной формы: нетерминальность $\Leftrightarrow$ (N2) и разрешимость (E)+(J). $Q$ построена без pc-копредставлений: итерированное полупрямое произведение $A=\langle u,v,w,z\rangle$ с $d$ копиями $\mathbb Z$ (оно существует, если в $A$ выполнено тождество Якоби; его $z$-компонента — это (J), а $w$-компонента выполнена в $P$) по подгруппе, порождённой элементами $x_i^p(v^{\alpha_i}w^{\beta_i})^{-1}$, центральными в силу (E); $P$ лежит в `Type` | `nonterminal_sufficient`, `nonterminal_iff`, `IterExt.stage`, `NonterminalSuff.Hyp.exists_extension` | `NonterminalSufficient.lean`, `IterExt.lean` |
| **лемма 6.14 статьи** (фильтр родителей): пусть $U\le M$ в $E$, $U$ нормальна, $M\not\le U$ и $N\not\le U$; если $Q=E/U$ ступени $4$ и $M/U\le Q''\cap M_5(Q)$, то ни одна из подгрупп $M\cap E''$, $M\cap M_5(E)$, $N$, $\gamma_4(E)$ не лежит в $\gamma_5(E)$ (для $E=P^*$, $M$ — мультипликатор, $N$ — ядро); $M_5$ — произведение $\prod_{ip^j\ge5}\gamma_i^{p^j}$; $\gamma_n$, $E''$, $P_n$ и $M_n$ перестановочны с сюръекциями | `filter_on_parents`, `map_expCentral`, `map_jennings` | `Descendants.lean` |
| **лемма 5.9 статьи** (центральный корень): $K=H\langle r\rangle$, $r$ централен, $|K:H|=m$, $r^m=g^m$ с $g\in H$ (не обязательно центральным) $\Rightarrow$ $\mathbb Z[H]\cap\Delta(K)^n=\Delta(H)^n$ при всех $n$ и $D_n(K)=D_n(H)$ при $n\ge2$ | `D_n_eq_of_index`; `CentralRoot.iota_mem_augIdeal_pow_iff`, `CentralRoot.D_eq` | `CentralRoot.lean` |
| **предложение 5.8(1) статьи**, $E=D_8$: $Q=H\circ D_8$ ($a,b$ — инволюции, перестановочные с $H$, $Q=H\langle a,b\rangle$, $a,b,ab\notin H$), $t=[a,b]\in\gamma_2(H)$ $\Rightarrow$ $\mathbb Z[H]\cap\Delta(Q)^n=\Delta(H)^n$ и $D_n(Q)=D_n(H)$ при $n\ge2$ | `D_n_eq_of_dihedral`; `DihedralData.iota_mem_augIdeal_pow_iff` | `CentralD8.lean` |
| центральный квадратный корень: $K=H\sqcup Hr$, $r$ централен, $c=g^{-2}r^2$, $c^{2^j}-1\in\Delta(H)^{j+2}$ $\Rightarrow$ $\mathbb Z[H]\cap\Delta(K)^n=\Delta(H)^n$, $D_n(K)=D_n(H)$ | `D_n_eq_of_sqrt` | `CentralSqrt.lean` |
| **предложение 5.8 статьи** целиком: $Q=H\circ E$, $E/Z(E)\cong(\mathbb Z/2)^2$ ($s=\alpha^2$, $\beta^2=s^e$, $t=[\alpha,\beta]\in\gamma_2(H)$, $c=g^{-2}s$, $c^{2^j}-1\in\Delta(H)^{j+2}$) $\Rightarrow$ $\mathbb Z[H]\cap\Delta(Q)^n=\Delta(H)^n$ и $D_n(Q)=D_n(H)$ при $n\ge2$ (для $Q$ в нормальной форме $H\sqcup H\alpha\sqcup H\beta\sqcup H\alpha\beta$); случаи $Q_8$, $M_{2^{k+2}}$ с $s=g^2$, с $s\in\gamma_2$, $s^2\in\gamma_3$, $s^4=1$ и с $c^{2^j}\in\gamma_{j+2}(H)$ | `D_n_eq_of_central_product`; `D_n_eq_of_quaternion`, `D_n_eq_of_modular_sq`, `D_n_eq_of_modular_comm`, `D_n_eq_of_central_product_of_gamma` | `CentralProduct.lean` |
| **лемма 5.6 статьи**: нет кандидата $Q$ порядка $2^{11}$ с $Q/P_3(Q)\cong\mathbb Z/4\times(\mathbb Z/2)^7$; ряд $P_n$ нормален и убывает | `not_isCandidate_of_quotient_z4`; `expCentral_normal`, `expCentral_antitone`, `expCentral_succ` | `Candidate.lean` |
| **предложение 5.7 статьи** (в форме MATH-320): нет кандидата $Q$ порядка $2^{11}$ ранга $d(Q)\ge8$; доказательство элементарное, без классификации групп порядка $2^9$ ранга $8$ и без компьютера. Попутно: $P_2$ лежит в каждой максимальной подгруппе конечной $p$-группы, поэтому $d(G)\le n$ при $\vert G/P_2\vert\le p^n$; $\gamma_k\le P_k$; $P_k$ строго убывает до $1$ | `not_isCandidate_of_rank`; `false_of_card_expCentral_two_le` (у всякого кандидата $\vert P_2\vert\ge16$, т.е. $\vert\Phi(Q)\vert\ge16$); `false_of_gamma_two_le` (ядро леммы 5.6: $\gamma_2\le P_3$ невозможно для кандидата с $\vert P_3\vert=4$, $P_4=\langle n\rangle$); `rank_le_of_index_expCentral_two`, `expCentral_two_le_of_isCoatom`, `pow_mem_of_isCoatom`, `lowerCentralSeries_le_expCentral`, `expCentral_lt` | `Candidate.lean` |
| **теорема Дженнингса**, трудное включение (D5-32): для конечной $p$-группы и всякого ограниченного N-ряда $S$ ($[S_a,S_b]\le S_{a+b}$, $S_a^p\le S_{pa}$) $G\cap(1+\Delta_{\mathbb F_p}(G)^n)\le S_n$, через базис Дженнингса $\prod(x_i-1)^{a_i}$ алгебры $\mathbb F_p[G]$; ряд Лазара (наименьший такой) доходит до $1$; при $p=2$ и ступени $\le3$ $S_5\le G^8\gamma_2^4\gamma_3^2$ | `Jennings.RestrictedSeries.mem_of_sub_one_mem`, `mem_lazard_of_sub_one_mem`, `lazard_le_of_restrictedSeries`, `lazard_eventually_bot`, `ClassThree.lazard_five_le_jennings`, `mem_jennings_of_sub_one_mem`; через $\mathbb Z[G]\to\mathbb F_p[G]$: $D_5(G)\le G^8\gamma_2^4\gamma_3^2$ (`D_five_le_jennings`) | `Jennings/` |
| **лемма 5.2 статьи** (a)–(c), D5-33: при $D_3=\gamma_3$ (гипотеза `DThreeEqGammaThree`, теперь доказана: `isCandidate_of_minimal'` — вариант без неё) конечная $2$-группа ступени $3$ с $D_5(Q/N)=1$ для всякой центральной $N$ порядка $2$ и $D_5(Q)\ne1$ — кандидат, причём $D_5(Q)=\langle n\rangle$; попутно: конечная абелева $2$-группа не более чем с одной инволюцией циклична. **Предложение 5.7 в форме $D_5$**: при явных гипотезах $D_3=\gamma_3$ и предложения 5.3 ($D_5=1$ на порядке $2^{10}$, ступень $\le3$) ($D_3=\gamma_3$ теперь доказано, см. `D_five_eq_bot_of_rank'`; 5.3 — результат вычисления, в статье [computer + paper]), $D_5(Q)=1$ при $\vert Q\vert=2^{11}$, ступени $\le3$, $d(Q)\ge8$ | `isCandidate_of_minimal`, `isCyclic_of_unique_involution`, `D_five_eq_bot_of_rank` | `MinimalCounterexample.lean` |
| **лемма 5.2 (d) статьи**: для кандидата $Q$ с инволюцией $n$ и $2$-классом $c\ge4$ подгруппа $P_c(Q)=\langle n\rangle$ имеет порядок $2$, а $R=Q/\langle n\rangle$ — ступени $2$ или $3$, $2$-ступени $c-1$, с циклической $\gamma_3(R)$, то есть $Q$ — непосредственный потомок $R$ шага $1$; вместе с (a)–(c) для минимального контрпримера при $D_3=\gamma_3$ | `isDescendant_of_isCandidate`, `isDescendant_of_minimal` | `Descendants.lean` |
| **Статья о быстром ядре, §6.9, «плато вынуждено градуировкой»** (MATH-313): в $U=\mathbb Z\langle X\rangle/(R)$ с однородными соотношениями $\varpi^n$ порождается словами длины $\ge n$, а для градуировок $L'_N$ ($\deg x_{1,2,3}=1$, $\deg x_4=-N$) и $L_N$ из [IMP26] ($\deg x_{1,2,3}=(1,0)$, $\deg x_4=(0,-N)$, $\deg x_5=(0,1)$) слова степени $2$ имеют длину $2+(N+1)k$, откуда $\varpi^{N+4}\cap U_2=\varpi^{2N+4}\cap U_2$; для любого $\iota\colon L\to U$ с $\iota(L_2)\subseteq U_2$ отсюда $\{\ell\in L_2:\iota\ell\in\varpi^{N+4}\}=\{\ell\in L_2:\iota\ell\in\varpi^{2N+4}\}$. Не формализованы: $U(L)\cong\mathbb Z\langle X\rangle/(R)$, PBW и однородность конкретных соотношений (гипотеза) | `plateau_LprimeN`, `plateau_LN`, `inf_comp_eq_of_gap`, `ker_graded_of_homogeneous`, `augU_pow_succ`, `length_LprimeN`, `length_LN`, `dimension_inf_eq` | `Kernel/Plateau.lean` |
| **Статья о быстром ядре, §3.1, $\mathbb Z[G]/\Delta^n\cong A_n/J_n$** (MATH-306): для любого $X$, $F=F(X)$ и эпиморфизма $\varphi\colon F\to G$ с ядром — нормальным замыканием $R_0$ (например, $G=\langle X\mid R_0\rangle$): (a) $\mathbb Z[F]/\mathfrak f^n\cong A_n=\mathbb Z\langle a\rangle/(\text{слова длины}\ge n)$ через усечённое отображение Магнуса $x\mapsto1+a_x$; (b) $\ker(\mathbb Z[F]\to\mathbb Z[G])$ — двусторонний идеал, порождённый $r-1$, $r\in R_0$; (c) $\mathbb Z[G]/\Delta^n\cong A_n/J_n$, $J_n=\mathrm{span}_\mathbb Z\{u(\mu(r)-1)v\}$, $\varphi(w)\mapsto\mu(w)$, откуда $\varphi(w)\in D_n(G)\iff\mu(w)-1\in J_n$; (d) для конечной $G$ группа $\Delta/\Delta^n$ конечна и, если экспонента $G$ делит $p^N$, убивается $p^{N(n-1)}$ (для конечной $p$-группы $G$ — конечная $p$-группа); $q^{n-1}A_n^+\subseteq J_n$; если экспонента $G$ делит $p^N$ и $p^EA_n^+\subseteq J_n+p^{E+1}A_n^+$, то $p^EA_n^+\subseteq J_n$ и принадлежность по модулю $p^{E+1}$ точна ($E$ статьи здесь $E+1$), так что $\varphi(w)\in D_n(G)\iff\mu(w)-1\in J_n+p^{E+1}A_n^+$. Не формализованы: аддитивный изоморфизм $A_n^+/J_n\cong\Delta/\Delta^n$ как явная эквивалентность, равенство `index_logp`, (b′), §3.3 (§3.4: `Kernel/Sieve.lean`) | `magnusEquiv`, `ker_pi_eq`, `relIdeal_le`, `quotEquiv`, `quotEquiv_mk_of`, `mem_D_iff`, `mem_D_presented`, `finite_augQuot`, `augQuot_isPGroup`, `pow_smul_pos_mem_J`, `exact_mod_p`, `mem_J_iff_mod_p`, `mem_D_iff_mod_p` | `Kernel/Magnus.lean` |
| **Статья о быстром ядре, §3.4–3.5, все уровни из одного $J_N$; отсев $D_n\cap K$** (MATH-307): (§3.4) при $n\le N$ усечение $A_N\to A_n$ (отбрасывание степеней $\ge n$) переводит $J_N$ на $J_n$ — как $\mathbb Z$-подмодули и как идеалы, поэтому $\varphi(w)\in D_n(G)\iff\mathrm{tr}(\mu_N(w)-1)\in\mathrm{tr}(J_N)$; (§3.5) при любом $n$ отображение $g\mapsto(g-1)\bmod\Delta^n$ — гомоморфизм на $D_{n-1}$ с ядром $D_n$, так что на любой подгруппе $K\le D_{n-1}$ его ядро — $D_n\cap K$ (без условий абелевости и $p$-группы); для $g_i=\varphi(w_i)\in D_{n-1}$: $\prod g_i^{c_i}\in D_n\iff\sum c_i(\mu(w_i)-1)\in J_n$, а при $g_i^p=1$ отображение $c\mapsto\sum c_iv_i\bmod J_n$ аддитивно на $(\mathbb Z/p)^r$ с ядром $\{c:\prod g_i^{c_i}\in D_n\}$. Не формализованы: утверждения о форме Хауэлла/HNF (форма Хауэлла/HNF для $J_N$, усечённая до степеней $<n$, — форма для $J_n$; матрица $[J_n\mid0;V\mid I;0\mid pI]$) и их программы (`magnus_pres.py`, `--kernel`); отождествление $D_n\cap K$, $K=\langle g_i\rangle$ абелева, с образом этого ядра | `Jspan_map_trunc`, `map_trunc_Jideal`, `mem_Jideal_iff_trunc`, `mem_D_iff_trunc`, `mem_D_iff_mem_map`, `sieveHom`, `ker_sieveHom`, `ker_sieveHomK`, `map_ker_sieveHomK`, `prod_mem_D_iff`, `nsmul_sub_one_mem_J`, `sieveLin`, `mem_ker_sieveLin` | `Kernel/Sieve.lean` |
| **Статья о быстром ядре, §6.13, леммы N1 и N2: $J_k$ по уровням, образующие $\pi_k(J_k)$** (MATH-308): (N1) для $z\in A_k$ произведения $za_j$ и $a_jz$ в $A_{k+1}$ через любой подъём $z$ не зависят от подъёма, и $J_{k+1}=\mathrm{span}\{\mu(r)-1\}+\sum_j(J_ka_j+a_jJ_k)$; для множества $B$, $\mathbb Z$-линейно порождающего $J_k$: $J_{k+1}=\mathrm{span}(\{\mu(r)-1\}\cup Ba\cup aB)$. (Проекция) для любого $\mathbb Z$-линейного $\pi$ с $x-\pi x\in J$: $x\in J\iff\pi x\in\pi(J)$, а для идемпотентного $\pi$ — $\mathrm{range}\,\pi/\pi(J)\cong M/J$. (N2) над $\mathbb Z$, по данным ступенчатой формы $J_k$ во всех столбцах, не обязательно приведённой (стандартные мономы $S\ni1$, единичные строки $g_u=u-\mathrm{NF}(u)$ с $\mathrm{NF}(u)$ после $u$, кручёные строки $T$, строки линейно порождают $J_k$, свойство Хауэлла, в котором разрешены все строки $T$) и для любого $\mathbb Z$-линейного $\pi$ с правилом префикса $\pi(g_ua_l)=0$ и правилом суффикса $\pi(a_jg_u)=0$ при $a_ju[{:}{-1}]\in S$: $\pi(J_{k+1})$ натянуто на $\pi$ от соотношений, от $ta_j$ и $a_jt$ ($t\in T$) и от перекрытий $a_jg_u$ ($u[{:}{-1}]\in S$, $a_ju[{:}{-1}]\notin S$); поэтому при $x-\pi x\in J_{k+1}$ верно $x\in J_{k+1}\iff\pi x$ лежит в этой оболочке. Не формализовано: что `stdmono.py`/`sparse_howell.c` вычисляют такие данные (форма Хауэлла с этими свойствами, замкнутость $S_k$ относительно префиксов и суффиксов, $S_k\subseteq C_k$, остановка переписывания, выполнение двух правил для его результата, $x-\pi_kx\in J_k$, идемпотентность и образ $\mathbb Z^{C_k}$; проверка усечения, $\mathrm{NF}_k$ и таблицы $T_k[p]$); арифметика по модулю $2^E$ (программа считает по модулю $2^{32}$, поэтому сами вычисленные строки не являются примером этих данных) | `shR_eq`, `shL_eq`, `lemmaN1`, `lemmaN1_span`, `map_le_of_proj`, `mem_iff_map_proj`, `projQuotEquiv`, `HowellData`, `RewriteRules`, `N2gens`, `lemmaN2`, `mem_J_iff_N2` | `Kernel/Levels.lean` |
| **Статья о быстром ядре, §6.8(a), фактор ступени 3: лемма 1, следствие 2, связь с MATH-41** (MATH-309): (лемма 1) для любой группы и $n\le6$ отображение $\theta\colon\gamma_3\to\mathbb Z[G]/\Delta^n$, $g\mapsto g-1$, — гомоморфизм со значениями в $\Delta^3/\Delta^n$ и ядром $D_n\cap\gamma_3$ ($=D_n$ при $n\ge3$, так как $D_3=\gamma_3$); при $\gamma_4(Q)=1$ и $n\ge4$ верно $D_n(Q)\subseteq\tau(\gamma_3Q)$ — доказательством статьи из $D_3=\gamma_3$ и теоремы Дженнингса $D_n\subseteq\sqrt{\gamma_n}$ (гипотеза `JenningsIsolator`, $Q$ к.п.) и **без гипотез** в более сильной форме $g\in\gamma_3$, $g^2=1$ (теорема Пасси $D_4^2\subseteq\gamma_4$, без конечной порождённости); поэтому $D_n(Q)=1$ тогда и только тогда, когда ни для одного $g\ne1$ из $\gamma_3$ с $g^2=1$ не выполнено $\theta g=1$ ($4\le n\le6$; как в статье — когда $\tau(\gamma_3)$ — $2$-группа, а также без этого условия и без гипотез). (Следствие 2) $D_5(G/\gamma_4)=1$, $r\ge5$, $D_r(G)\cap\gamma_4(G)=1$ $\Rightarrow$ $D_r(G)=1$ (условие статьи $\gamma_5(G)=1$ не нужно). (MATH-41) элемент $D_5(G)\setminus\gamma_4(G)$ (в частности, $D_7\setminus\gamma_4$), $G$ к.п. любой ступени, имеет образ $\bar x$ порядка $2$ в $Q=G/\gamma_4(G)$ (Пасси), и $\bar x$ остаётся нетривиальным элементом $D_5(Q/N)$ в некоторой конечной $2$-фактор-группе $Q/N$ ступени $\le3$ (Грюнберг); значит, есть конечная $2$-группа $P$ с $\gamma_4(P)=1$, $D_5(P)\ne1$. Не формализованы: сама теорема Дженнингса; всё вычислительное в §6.8(a) (80 групп $Q$, `c4_q3.py`, nq, формы Хауэлла, таблица); §6.8(b) — в `Kernel/KFree.lean` | `thetaHom`, `ker_thetaHom`, `map_ker_thetaHom`, `map_ker_thetaHom_eq'`, `sub_one_mem_pow_three`, `mem_gammaThree_isOfFinOrder_of_mem_D`, `mem_gammaThree_isOfFinOrder_of_mem_D'`, `mem_gammaThree_sq_eq_one_of_mem_D'`, `D_eq_bot_iff_theta`, `D_eq_bot_iff_theta'`, `D_eq_bot_of_inf_gammaFour_eq_bot`, `exists_two_quotient_of_mem_D_five'`, `exists_two_group_of_mem_D_five'`, `exists_two_group_of_mem_D_seven'` | `Kernel/ClassThree.lean` |
| **Статья о быстром ядре, §6.6–6.10, все $K\subseteq\gamma_c(M)$ сразу: леммы 3, 5, предложения 4, 6, сведение к коциклическим факторам, снятие $\cap\gamma_5$** (MATH-310): для любой группы $M$, $C\subseteq D_c(M)$ (например, $C=\gamma_c(M)$) и $n\le2c$: (леммы 3(i), 5(i)) $\psi\colon C\to\mathbb Z[M]/\Delta^n$, $k\mapsto k-1$, — гомоморфизм с ядром $D_n\cap C$; (3(ii), 5(ii)) для нормальной $K$ ядро $\mathbb Z[M]\to\mathbb Z[M/K]$ равно $(K-1)A$, $v\in D_n(M/K)\iff v-1\in\Delta^n+(K-1)A$, а для $K=\langle S\rangle$, $c\le n$ и порождающего $M$ множества $X$: $(K-1)A+\Delta^n=\Delta^n+\mathrm{span}\{(s-1)r\}$, $r\in R=\{1\}\cup\{$мономы от $x-1$, $x\in X$, длины $1..n-c-1\}$ (через $\Delta=\mathrm{span}\,R_++\Delta^{n-c}$); (предложения 4, 6) при $U_n=\Delta^n+\mathrm{span}\{(k-1)d:k\in C,d\in\Delta\}$ ($=\Delta^n+\mathrm{span}\{\psi(b_t)m:m\in R_+\}$ для образующих $b_t$ подгруппы $C$): если $\bar\psi\colon C\to\mathbb Z[M]/U_n$ инъективно, то $D_n(M/K)\cap C/K=1$ сразу для всех нормальных $K\subseteq C$; обратные утверждения ($D_n(M)\cap C\subseteq\ker\bar\psi$; $v\in D_n(M/K)\cap C\setminus K$ даёт $1\ne vk^{-1}\in\ker\bar\psi$); $\ker\bar\psi_{n'}\subseteq\ker\bar\psi_n$ ($n\le n'\le2c$); $\ker\bar\psi\subseteq D_{c+1}$ ($c+1\le n$), а при $n=c+1$ $U_n=\Delta^{c+1}$ и $\ker\bar\psi=D_{c+1}\cap C$; с теоремой Дженнингса (`JenningsIsolator`, гипотеза; $M$ к.п. ступени $\le c$, $c+1\le n$) $\ker\bar\psi$ периодично и, если кручение $C$ — $2$-группа, достаточно проверить $z^2=1$. (Сведение, §6.6) для центральной к.п. $C$ и $v\in C\setminus K$ из $D_n(M/K)$: максимальная $K'\supseteq K$ в $C$ без $v$ даёт $v\in D_n(M/K')$, а $C/K'$ — конечная циклическая $p$-группа с единственной минимальной подгруппой $\langle v\rangle$; если $v^{2^j}\in K$, то $K'=\ker(\varphi\colon C\twoheadrightarrow C_{2^m})$ и $v^2\in K'$. (Снятие $\cap\gamma_c$, §6.10) из $D_m(M/C)=1$, $m\le n$, и инъективности $\bar\psi_n$ следует $D_n(M/K)=1$; $D_5=1$ из $D_5(G/\gamma_4)=1$ и инъективности $\bar\psi_5$ ($c=4$). Не формализованы: теорема Дженнингса; $U_n$ в $A_n/J_n$ и точность по модулю $2^{32}$; конечная порождённость $\gamma_c(M)$ (гипотеза сведения); весь счёт §6.6–6.10 | `psiHom`, `ker_psiHom`, `mem_D_quotient_iff`, `ker_eq_KA`, `pow_sup_KA_eq`, `lemma_ii`, `augIdeal_le_span_Rplus`, `U_eq_span_Rplus`, `psiBar`, `D_quotient_inf_map_eq_bot`, `prop4`, `prop6`, `exists_ne_one_mem_ker`, `D_inf_le_ker`, `ker_psiBar_mono`, `U_succ_eq`, `ker_psiBar_of_eq`, `isOfFinOrder_of_mem_ker`, `ker_eq_bot_iff_two`, `reduction_cocyclic`, `reduction_cocyclic_two`, `D_quotient_eq_bot`, `D_quotient_eq_bot_of_le`, `removing_gammaFive`, `D_five_eq_bot` | `Kernel/KFree.lean` |
| **Статья о быстром ядре, §6.11, разложение $w-1$ и леммы 7–10; лемма о спаривании из §6.7** (MATH-311): для любой группы, $d$ образующих $x_i$, кососимметричной целочисленной матрицы $A$ и $h_{ij}=x_j^{A_{ij}}\in D_k$ ($\supseteq\gamma_k$): (биномиальное разложение) $x^a-\sum_{m<N}\binom am(x-1)^m\in\Delta^N$ при любом $a\in\mathbb Z$; (лемма 7) $w-1\equiv S-X\!V-\sum_{i<j}B_{ij}\pmod{\Delta^{2k}}$, $w=\prod_{i<j}[x_i,h_{ij}]$, $B_{ij}$ обрезан на $m<2k$; значит, $w\in D_{2k}\iff S-X\!V-\sum B_{ij}\in\Delta^{2k}$; (лемма о спаривании) $x^E\in D_{s+2}$, $s\le2$ ($3\nmid E$ при $s=2$) $\Rightarrow$ $2^sE(x-1)\in\Delta^{s+2}$; (лемма 8, $3\le k\le4$, $x^E\in D_k$, $3\nmid E$) всякий элемент $y$ подгруппы, порождённой $\zeta^{2^{k-2}E}$, $\zeta\in D_k$, и $s^{2^{k-3}E}$, $s\in D_{k+1}$, удовлетворяет $(x-1)(y-1)\in\Delta^{2k}$ — это (i), (ii) статьи; при них $w\in D_{2k}\iff\sum_{i<j}B_{ij}\in\Delta^{2k}$; (лемма 9) ступень $\le c$, $c\ge3$, $\gamma_2$ абелева, $x_i^{E_i}\in\gamma_{c-1}$, $E_iE_j\mid A$ $\Rightarrow$ $[x_i,x_j^A]=1$, так что $w\ne1$ требует $E_iE_j\nmid A_{ij}$ для некоторой пары; (лемма 10, об учёте по лемме о спаривании) гарантированный уровень $\binom{2^\alpha}2X_j^2X_i$ ($=2^{\alpha-1}\cdot$нечётное$\cdot X_jX_jX_i$) не больше $k+2$ при $a_i\le a_j$, $\alpha<a_i+a_j$, и гарантированные уровни — верные нижние оценки ($k\le4$). Не формализованы: оценка сверху на истинный уровень (её нет в утверждении); подсчёты для $S$, $X\!V$ в (c); аналог в кольце Ли; §6.11(b), (d)–(g) и весь счёт | `binom_trunc`, `lemma7`, `lemma7_gamma`, `mem_D_iff`, `w_three`, `pairing`, `pairSub`, `lemma8`, `lemma8_i`, `lemma8_ii`, `lemma8_i_gamma`, `mem_D_iff_sumB`, `lemma9_core`, `lemma9`, `w_eq_one_of_dvd`, `exists_not_dvd_of_w_ne_one`, `lvl`, `certLevel3`, `lemma10`, `choose_two_two_pow`, `lvl_sound`, `certLevel3_sound`, `binom_two_mem` | `Kernel/Decomposition.lean` |
| **Статья о быстром ядре, §6.12, тождество носителя: лемма 13, теорема 14, лемма 15, предложение 16** (MATH-312): (лемма 13, квадратичное спаривание, для любой группы, $D_k$ вместо $\gamma_k$, без условия на ступень) $s\le1$, $2+s\le k\le4$, $x^{2^e}=\prod_ld_l^{e_l}$, $d_l\in D_k$ и для каждого $l$ либо $2^e\mid8e_l$, либо $d_l^{8e_l}\in D_{k+1}$ и $d_l^{2^{s+3}e_l}\in D_{k+1+s}$ $\Rightarrow$ $2^{s+3}2^eX^2\in\Delta^{k+2+s}$ (при $s=1$ в прежней редакции статьи не было условия $d_l^{8e_l}\in\gamma_{k+1}$, которое использует доказательство); (второй случай) $[d,x]$ централен, $[t,x^E]=1$ $\Rightarrow$ $d^E\in\gamma_{k+1}$, $d^{2E}=1$ для $d=[t,x]\in\gamma_k$, через $[t,x^n]=d^n[d,x]^{\binom n2}$; при ступени $\le4$, $t\in\gamma_2$, $x^E\in\gamma_3$ это выполнено само (лемма о трёх подгруппах); (теорема 14) ступень $\le4$, $t\in\gamma_2$, $d_l=[t,x_l]$, $x_1^8=d_2^{-1}d_3^{-4}$, $x_2^{64}=d_1d_3^{16}d_5^{-16}$, $x_5^{1024}=d_2^{-16}$ $\Rightarrow$ $128X_2^2X_1\in\Delta^6$, и тождество из доказательства по модулю $\Delta^8$; (§6.12(b), бумажная часть) в той же ситуации $128X_2^2X_1+64X_2^2D_3\in\Delta^7$; (лемма 15, ступень $\le k+1$, $k\ge2$, множитель 1) $w=[x_2,x_1^{A_{12}}]=\prod_l[x_2,d_l]^{-a_lA_{12}/E_1}$ и $[x_2,d]^m=1$ при $E_2\mid m$; (предложение 16, любая группа, $3\le k\le4$) при (i) обоих выводах $8E_2X_2^2\in\Delta^{k+2}$, $2^kE_2X_2^2\in\Delta^{2k-1}$ леммы 13 для $x_2$, (ii) $\frac N2X_1^2\in\Delta^{2k-2}$ и $N\ge8E_1$ при $k=4$ (достаточное условие), $E_1\mid N$, (iii) спаривании или носителе ($d_l^{-a_lN/E_1}=y^F$, любой $y$, $2^kE_2\mid F$) для каждой части: $NX_2^2X_1\in\Delta^{2k}$; достаточные формы (ii) из статьи. Не формализованы: компьютерная часть §6.12(b) ($64X_2^2D_3\notin\Delta^7$), (c)–(e) сверх предложения 16 (таблицы, копредставления, гипотеза H) и весь счёт | `lemma13`, `lemma13_zero`, `lemma13_one`, `lemma13_gamma`, `second_case`, `second_case_three`, `pc_pow_eq`, `comm_lcs_one`, `theorem14`, `theorem14_identity`, `theorem14_mod7`, `lemma15`, `lemma15_prod`, `lemma15_w`, `part_trivial`, `prop16`, `prop16_ii_three`, `prop16_ii_four`, `carrier_mem`, `pairing_part_mem`, `tail_mem` | `Kernel/Carrier.lean` |

$D_2 = \gamma_2$ доказано через тривиальное квадратично-нулевое расширение
$T=\mathbb Z\oplus G_{ab}$ (`TrivSqZeroExt`): $g\mapsto(1,\bar g)$ продолжается до кольцевого
$\Phi\colon\mathbb Z[G]\to T$ с первой координатой $\varepsilon$, поэтому $\Phi(\Delta^2)=0$ и
$\Phi(g-1)=(0,\bar g)$. Это та же идея, что у авторов в `DegreeTwo.lean` (квадратично-нулевое
представление).

`#print axioms` для всех 2306 доказанных объявлений (`AxiomAudit.lean`: 2289 из разработки и
17 сравниваемых теорем Palomar из `Solution.lean`) и для 7 определений-формулировок
(`def … : Prop`), которые называет blueprint статьи, например `DimensionQuestion5` и `TaharaFiveOne`
(MATH-529: реестр D5 привязывает Lean-основание только с аудитом аксиом) — только `propext`,
`Classical.choice`, `Quot.sound`. Ни `sorry`, ни `axiom` нет ни в разработке, ни в `Solution.lean`;
`Challenge.lean` формулирует подаваемые результаты с `sorry` намеренно.

## Сертификаты для предложения 5.3 (порядок $2^{10}$; `GroupDimension/Cert1024/`, D5-34)

Вычислительная часть предложения 5.3 — у каждого из $3400$ кандидатов порядка $2^{10}$
$D_5 = 1$ — проверяется в Lean по сертификатам, независимо от решёточного вычисления. Данные
создаёт `compute/cert1024` репозитория
[dimension-subrings](https://github.com/ispacex/dimension-subrings).

* **Группа.** Строка $i$ данных — pc-копредставление ANUPQ группы
  `PqDescendants(SmallGroup(512, parent) : StepSize := 1)[k]` на $g_0,\dots,g_9$ (относительные
  порядки $2$). `cand i` — группа, *заданная этим копредставлением* (`PcGroup`, `PresentedGroup`).
* **Сертификат.** Конечная абелева группа $V=\bigoplus_{i<r}\mathbb Z/2^{a_i}$ ($r\le19$) и
  целочисленные матрицы $C_0,\dots,C_9$.
* **Проверка** (`checkAux`, файл `Cert1024Comp.lean`, только ядро Lean): копредставление имеет
  pc-вид; каждая $C_k$ корректно определена и обратима на $V$; $C_k$ удовлетворяют соотношениям на
  $V$; $\Delta^4V=0$; $2^{10}$ нормальных слов действуют попарно различными операторами.
  $\Delta^4V=0$ проверяется на порождающих множествах (`nilSpan`): $B_0$ — стандартный базис,
  $B_{d+1}$ состоит из векторов $(C_k-1)b$ ($b\in B_d$), приведённых друг по другу, нулевые остатки
  отбрасываются, и проверяется $B_4=\varnothing$. Это в среднем 371 умножение матрицы на вектор на
  кандидата (не больше 790) вместо $10^4$ произведений $(C_{k_1}-1)\cdots(C_{k_4}-1)$; `nilSpan_sound` доказывает,
  что отсюда все такие произведения равны нулю на $V$.
* **Корректность** (без дополнительных аксиом): `exists_nwFrom_zero` (каждый элемент
  pc-копредставленной группы — нормальное слово, `PcBound.lean`), `map_eq_one_of_mem_D`
  (представление, в котором обращаются в ноль произведения $k$ множителей $\rho(s)-1$, убивает
  $D_k$, `Nilpotent.lean`), `D_four_eq_bot_of_checkAux`, `nilSpan_sound`, `D_five_candGroup`. Пройденная проверка
  даёт точное представление, убивающее $D_4$, поэтому $D_4=D_5=1$ и $|Q| = 2^{10}$.
* **Данные** (`Data/C00.lean`–`C33.lean`, по 100 строк): `cXX_ok : cXX.all checkStr = true` через
  **`native_decide`**. Проверяющая программа лежит в библиотеке `Cert1024Comp` с
  `precompileModules = true`, поэтому `native_decide` исполняет её как машинный код. В режиме
  интерпретатора 7 кандидатов заняли больше 14 минут; скомпилированная, она проверяет 34 части за
  19 CPU-минут (3,5 мин на 6 ядрах; с проверкой нильпотентности без отсечения было 2,2 CPU-часа,
  23,5 мин). `Test/Tamper.lean` (отдельный шаг CI) содержит отрицательные контроли: испорченные
  строки, копредставление не pc-вида и $D_{32}$ (где $D_4\ne1$) не проходят ровно ту часть
  проверки, которую должны, как и настоящая строка с $C_0$, заменённой на $3$-цикл
  (не унипотентный); а `nilSpan` совпадает с проверкой без отсечения `nilFull` на глубинах
  $0,\dots,6$ для жордановых клеток, циклических модулей, модуля со смешанными нормированиями,
  40 псевдослучайных сертификатов и (глубины $\le5$) настоящей строки.
* **Предложение 5.3** (`Prop1024.lean`): `D_four_cand`, `D_five_cand : ∀ i, D 5 (cand i) = ⊥`, `card_cand : Nat.card (cand i) = 2 ^ 10` и `prop_1024`:
  $D_5(R)=1$ для любой $R$ порядка $2^{10}$ с $\gamma_4(R)=1$. Три явные гипотезы: `hD3`
  ($D_3=\gamma_3$), `h512` (предложение 5.1 на порядке $2^9$, вычисление) и `hcomplete` (любая
  группа порядка $2^{10}$ с `IsCandidate` изоморфна некоторой `cand i`; это перебор ANUPQ вместе
  с леммой 5.2(d), он не сертифицирован). `D_five_eq_bot_of_rank_of_complete` — предложение 5.7,
  где `h1024` заменена этими гипотезами.
* **Сборка**: данные не импортируются в `GroupDimension.lean`; CI собирает их отдельным шагом,
  `lake build GroupDimension.Cert1024.Prop1024`, затем запускает `lake env lean AxiomAuditCert1024.lean`. Аудит показывает `propext`, `Classical.choice`, `Quot.sound` и 34 аксиомы, которые вводит `native_decide`, по одной на часть (в Lean v4.35 они называются `_private.GroupDimension.Cert1024.Data.CXX.0.….native_decide.ax_1_1`); CI не допускает ничего другого и проверяет, что `prop_1024` зависит от всех 34.

## Только сформулировано (`def … : Prop`, без доказательства)

Это **формулировки, не доказательства**: ни одна не объявлена как `axiom`, глобально ничего не
предполагается. Некоторые входят явными гипотезами в теоремы (`FiniteReduction.lean`:
`PassiDFourSquare`, `GruenbergResidualTwo`, `DThreeEqGammaThree`; `MinimalCounterexample.lean`:
`DThreeEqGammaThree` и, как явная гипотеза `h1024` теоремы `D_five_eq_bot_of_rank`, предложение 5.3; `MetabelianOdd.lean`: `GuptaTaharaMetabelian`; `MinimalThree.lean`: `PassiDFourSquare`, `GuptaTaharaMetabelian`; `Kernel/ClassThree.lean`: `JenningsIsolator`, `DThreeEqGammaThree`, `PassiDFourSquare`, `GruenbergResidualTwo`; `Kernel/KFree.lean`: `JenningsIsolator`). `TaharaFiveOne`
(`Tahara.lean`) стоит здесь как утверждение из литературы, но оно доказано (`TaharaTheorem.lean`); доказаны и `DThreeEqGammaThree` (`dThreeEqGammaThree`, `DThree.lean`), и `GruenbergResidualTwo` (`gruenbergResidualTwo`, `Gruenberg.lean`), и `PassiDFourSquare` (`passiDFourSquare`, `Passi.lean`). Ссылки — в docstring; данные, помеченные †, с оригиналом не сверены.

| `Prop` | Содержание | Литература |
|---|---|---|
| `DimensionQuestion5` | $\forall G,\ D_5(G)\subseteq\gamma_4(G)$ — **решена, ответ «да»**: [М. Марченко](https://github.com/madoka-wizard/fifth-dimension-subgroup); здесь только постановка | Коуровская тетрадь 20.84 [KM26]; [IMP26, §1.3] |
| `DThreeEqGammaThree` | $D_3=\gamma_3$ — **доказано** (`dThreeEqGammaThree`) | Higman, Rees (не опубл.), Passi [Pas68]†; [Pas79], [MP09] |
| `PassiDFourSquare` | $g\in D_4 \Rightarrow g^2\in\gamma_4$ — **доказано** (`passiDFourSquare`) | Passi [Pas68]† |
| `RipsExample` | $\exists G,\ D_4(G)\ne\gamma_4(G)$ | Rips [Rip72] |
| `GruenbergResidualTwo` | к.п. нильпотентная $G$, никакая нечётная степень $g$ не равна $1$ $\Rightarrow$ $g\ne1$ в некоторой конечной $2$-фактор-группе — **доказано** (`gruenbergResidualTwo`) | Gruenberg [Gru57] |
| `JenningsIsolator` | к.п. нильпотентная $G$, $g\in D_n$ $\Rightarrow$ $g^m\in\gamma_n$ при некотором $m\ge1$ ($D_n\subseteq\sqrt{\gamma_n}$); используется в `Kernel/ClassThree.lean`, `Kernel/KFree.lean` | Дженнингс [Jen55]†; [Pas79, гл. IV]† |
| `GuptaTaharaMetabelian` | $p$ нечётно, $G$ — конечная метабелева $p$-группа $\Rightarrow$ $D_{p+2}(G)=\gamma_{p+2}(G)$ | Гупта–Тахара [GT85, теорема 3.2(c)] (там для конечно порождённых $G$); **доказана при $p=3$**: `guptaTaharaMetabelian_three` (`GuptaTaharaThree.lean`) |
| `TaharaDFiveExponentSix` | $g\in D_5 \Rightarrow g^6\in\gamma_5$ | Тахара [Tah81, сл. 6.11]; [MP09] |
| `TaharaFiveOne` (`Tahara.lean`) | описание $D_5$ у Тахары для конечных групп класса $\le4$: $D_5$ лежит в подгруппе, порождённой элементами $g(u,v,w)$ по целым наборам с условиями (A)–(F), для любого базиса единственности с его структурными константами (сверено со сканом, с. 143, 150, 159–161; условие (C₂) повторно сверено с с. 160 после исправления опечатки в MATH-226) — **доказано**: `taharaFiveOne` | Тахара [Tah81, т. 6.1] |
| `GuptaKuzminAbelian` | $[D_n,D_n]\subseteq\gamma_{n+1}$ | [GK92], цит. по [IMP26, §1.2] |
| `GuptaKuzminDFourCentral` | $[D_4,G]=\gamma_5$ | [GK92], цит. по [IMP26, §1.2] |
| `LieComparison.FifthDimensionSquare` | $g\in D_5 \Rightarrow g^2\in G''\gamma_5$ | [MP09, Thm 2.28], цит. по [IMP26, §3.3] |
| `LieComparison.GroupCorollaryD c` | $D_{2c-1}\subseteq\gamma_{c+1}G''$ — групповой аналог Corollary D | статус при $c\ge4$ нам неизвестен |
| `LieComparison.GroupTheoremC c` | метабелева класса $\le c$ ⇒ $D_{2c-1}=1$ | аналог Theorem C, без утверждения об истинности |

## Сравнение с кольцами Ли (`LieComparison.lean`)

Файл ставит рядом лиевскую постановку (цитата из [IMP26]; до `e58aa2b` она импортировалась из
`LieRings.Publication.Results`, и `lieDimensionQuestion5` доказывалась из `corollaryD`) и
групповую `DimensionQuestion5` (решена, см. начало)
и в комментарии разбирает, какие шаги §§5–6 статьи переносятся. Кратко:

* **переносятся**: переход к фактору (Corollary 6.14; для групп доказано здесь —
  `dimensionQuestion5_iff`), сведение к конечно порождённым (Lemma 6.13), конструкция
  центрального расширения $T = G\times_{G_{ab}}P$ (но $T'\to T\to P$ расщепляется как
  полупрямое, а не прямое произведение);
* **прямого аналога нет**: PBW-фильтрации $P_{\le r}U(T)$ с $\mathrm{gr}\cong\mathrm{Sym}$ и
  базисом упорядоченных мономов (Thm 2.3, Cor 2.4); аддитивных ретракций
  $p\colon U(T)\to P_{\le2}U(T)$ и $r\colon P_{\le2}U(T)\to T$ (Thm 5.1, Lemma 5.3), которые
  держатся на том, что $T\subset U(T)$ — аддитивная подгруппа: у групп вложение
  $g\mapsto g-1$ аддитивно лишь по модулю $\Delta^2$; явного $\mathbb Z$-описания
  $\Delta(T)^n$, на котором строится ретракция $p$ (Prop. 6.12).

## Теги статьи и участие в работе

Каждое объявление, которое формулирует или доказывает утверждение статьи (узел blueprint), несёт
постоянный тег утверждения `D5:XXXX`, записанный без префикса: `@[d5 000P]`
(`GroupDimension/D5Tag.lean`) у теоремы `thm:g4cube`. Теги утверждений есть на
[blueprint.html](https://ispacex.github.io/d5/blueprint.html) и в `site/blueprint.toml` в
dimension-subrings. `#d5_tags` (`lake env lean D5Tags.lean`) перечисляет все, в JSON. **Источник
истины — атрибут** (MATH-458): поля `lean` в `blueprint.toml` пишутся по выводу `#d5_tags`
(`site/blueprint.py sync`), и CI там падает, если они расходятся. Как заявить утверждение и внести вклад (blueprint → заявка → pull request → рецензия,
и как помечается код, написанный ИИ): [CONTRIBUTING.md](CONTRIBUTING.md).

## Сборка

```bash
lake exe cache get          # Mathlib из кэша
lake build                  # GroupDimension, Challenge, Solution
lake env lean AxiomAudit.lean
```

С Mathlib из кэша сборка занимает несколько минут (см. также аудит,
[`notes/formalization-audit.ru.md`](https://github.com/ispacex/dimension-subrings/blob/main/notes/formalization-audit.ru.md) в dimension-subrings, написанный для версии 4.29).

## Подача в реестр Palomar

Файлы `Challenge.lean`, `Solution.lean`, `comparator.json` и `formalization.yaml` — подача в
[реестр Palomar](https://palomar-registry.org) машинно проверенных результатов. `Challenge.lean`
формулирует семнадцать результатов только средствами Mathlib (с `sorry`); `Solution.lean` (порождается
из него скриптом `palomar/make_solution.py`) дословно повторяет определения и доказывает каждое
утверждение из разработки; Comparator проверяет, что они совпадают и что используются только
`propext`, `Classical.choice`, `Quot.sound`. Workflow `.github/workflows/palomar-preflight.yml`
запускает собственную проверку Palomar на каждом существенном push. Зарегистрировано как
[PALOMAR-2026-10-23-000007](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-23-000007),
версия 5 (13.11.2026, коммит `8de4db1`, все пятнадцать теорем: добавлено $D_5(Q)=1$ при
$Q/\gamma_2(Q)\cong C_3\times C_9\times C_9$, ступень $\le4$, — этого утверждения нет в статье). После неё для следующей версии (ещё не
зарегистрированной) добавлены ещё два результата, которых нет в статье: теорема 12.6 записок автора
($z^{3^{\mu-1}}=1$ для $z\in D_5(Q)$, если у $Q_{ab}$ не больше двух инвариантов $>3^\mu$,
`D_five_pow_eq_one_of_third_invariant`) и её случай $\mu=1$, теорема 11.2 ($D_5(Q)=1$, если не больше двух
инвариантов $\ge9$, `D_five_eq_bot_of_two_large_invariants`); доказательство — [`docs/thm126.md`](docs/thm126.md). Прежние версии: в версии 4
(07.11.2026, коммит `d4a8ddb`) их было четырнадцать, она добавила теорему 6.11 (достаточно
$\gamma_4^3\subseteq\gamma_5$); в версии 3 того же дня, коммит `add1be7`, их было тринадцать, в версии 2,
коммит `508a336`, — десять, в версии 1 от 23.10.2026 — девять.
Что подано, с единственной оставшейся гипотезой (предложение 5.3, результат вычисления), описано в [`palomar/README.md`](palomar/README.md).

## Литература

* [IMP26] V. Ionin, R. Mikhailov, T. Petrov, *Dimension subrings of Lie rings*, arXiv:2610.02042.
* [KM26] *The Kourovka notebook*, 21st ed., arXiv:1401.0300v46, Problem 20.84.
* [Rip72] E. Rips, Israel J. Math. 12 (1972), 342–346.
* [GK92] N. Gupta, Yu. V. Kuz'min, J. Pure Appl. Algebra 78 (1992), 165–172.
* [Pas79] I. B. S. Passi, *Group rings and their augmentation ideals*, LNM 715, 1979.
* [MP09] R. Mikhailov, I. B. S. Passi, *Lower central and dimension series of groups*, LNM 1952, 2009.
* [Pas68]† I. B. S. Passi, *Dimension subgroups*, J. Algebra 9 (1968), 152–182.
* [Gru57] K. W. Gruenberg, Proc. London Math. Soc. (3) 7 (1957), 29–62.
* [GT85] N. Gupta, K.-I. Tahara, Nagoya Math. J. 100 (1985), 127–133.
* [Tah81] K.-I. Tahara, J. Algebra 71 (1981), 141–173.
* Quillen 1968† — D. Quillen, *On the associated graded ring of a group ring*, J. Algebra 10 (1968).
