import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-!
# Even self-dual neighbours of `E0`: the finite combinatorics

A lattice `Z` with `π E0 ≤ Z ≤ π⁻¹ E0` is determined by the set of residues mod 2 of the
`E0`-coordinates of `π Z`, a subset of `(O/2)⁴`.  A residue vector is coded by a natural number
`c < 256`: bits `2j` and `2j+1` are the real and imaginary parts of coordinate `j`.

This file defines the residue arithmetic (`ti` is multiplication by `i`, `BZ c d` says that the
inner product of the lifts is divisible by 2, `Q c` that the norm of the lift is divisible by 4)
and proves, by a kernel computation, that every set of codes closed under the operations that
an even self-dual `Z` induces contains the generators of one of 46 explicit lattices
(`classify`).
-/

namespace TwoLevel.Bounded.Codes

/-- Bit `k` of `c`, as an integer. -/
def bit (c k : ℕ) : ℤ := if c.testBit k then 1 else 0

/-- Real parts of the Gram matrix of `E0`. -/
def gr : ℕ → ℕ → ℤ
  | 0, 0 => 2 | 1, 1 => 2 | 1, 2 => -1 | 1, 3 => 1
  | 2, 1 => -1 | 2, 2 => 2 | 3, 1 => 1 | 3, 3 => 2
  | _, _ => 0

/-- Imaginary parts of the Gram matrix of `E0`. -/
def gi : ℕ → ℕ → ℤ
  | 0, 3 => 1 | 1, 3 => 1 | 3, 0 => -1 | 3, 1 => -1
  | _, _ => 0

/-- `f 0 + f 1 + f 2 + f 3`. -/
def sum4 (f : ℕ → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3

/-- Real part of `conj(c_j) G_jk d_k`. -/
def termRe (c d j k : ℕ) : ℤ :=
  (bit c (2 * j) * gr j k + bit c (2 * j + 1) * gi j k) * bit d (2 * k) -
    (bit c (2 * j) * gi j k - bit c (2 * j + 1) * gr j k) * bit d (2 * k + 1)

/-- Imaginary part of `conj(c_j) G_jk d_k`. -/
def termIm (c d j k : ℕ) : ℤ :=
  (bit c (2 * j) * gr j k + bit c (2 * j + 1) * gi j k) * bit d (2 * k + 1) +
    (bit c (2 * j) * gi j k - bit c (2 * j + 1) * gr j k) * bit d (2 * k)

/-- Real part of the inner product of the lifts of `c` and `d`. -/
def bfRe (c d : ℕ) : ℤ := sum4 fun j => sum4 fun k => termRe c d j k

/-- Imaginary part of the inner product of the lifts of `c` and `d`. -/
def bfIm (c d : ℕ) : ℤ := sum4 fun j => sum4 fun k => termIm c d j k

/-- Bit `k` of `c`, as a natural number. -/
def bitN (c k : ℕ) : ℕ := (c >>> k) % 2

/-- The monomials of `bfRe` with odd coefficient. -/
def bfReO (c d : ℕ) : ℕ :=
  bitN c 0 * bitN d 7 + bitN c 1 * bitN d 6 + bitN c 2 * bitN d 4 + bitN c 2 * bitN d 6 + bitN c 2 * bitN d 7 + bitN c 3 * bitN d 5 + bitN c 3 * bitN d 6 + bitN c 3 * bitN d 7 + bitN c 4 * bitN d 2 + bitN c 5 * bitN d 3 + bitN c 6 * bitN d 1 + bitN c 6 * bitN d 2 + bitN c 6 * bitN d 3 + bitN c 7 * bitN d 0 + bitN c 7 * bitN d 2 + bitN c 7 * bitN d 3

/-- `(bfRe - bfReO) / 2`. -/
def bfReH (c d : ℕ) : ℤ :=
  ((bitN c 0 * bitN d 0 : ℕ) : ℤ) + (-1) * ((bitN c 0 * bitN d 7 : ℕ) : ℤ) + ((bitN c 1 * bitN d 1 : ℕ) : ℤ) + ((bitN c 2 * bitN d 2 : ℕ) : ℤ) + (-1) * ((bitN c 2 * bitN d 4 : ℕ) : ℤ) + (-1) * ((bitN c 2 * bitN d 7 : ℕ) : ℤ) + ((bitN c 3 * bitN d 3 : ℕ) : ℤ) + (-1) * ((bitN c 3 * bitN d 5 : ℕ) : ℤ) + (-1) * ((bitN c 4 * bitN d 2 : ℕ) : ℤ) + ((bitN c 4 * bitN d 4 : ℕ) : ℤ) + (-1) * ((bitN c 5 * bitN d 3 : ℕ) : ℤ) + ((bitN c 5 * bitN d 5 : ℕ) : ℤ) + ((bitN c 6 * bitN d 6 : ℕ) : ℤ) + (-1) * ((bitN c 7 * bitN d 0 : ℕ) : ℤ) + (-1) * ((bitN c 7 * bitN d 2 : ℕ) : ℤ) + ((bitN c 7 * bitN d 7 : ℕ) : ℤ)

/-- The monomials of `bfIm` with odd coefficient. -/
def bfImO (c d : ℕ) : ℕ :=
  bitN c 0 * bitN d 6 + bitN c 1 * bitN d 7 + bitN c 2 * bitN d 5 + bitN c 2 * bitN d 6 + bitN c 2 * bitN d 7 + bitN c 3 * bitN d 4 + bitN c 3 * bitN d 6 + bitN c 3 * bitN d 7 + bitN c 4 * bitN d 3 + bitN c 5 * bitN d 2 + bitN c 6 * bitN d 0 + bitN c 6 * bitN d 2 + bitN c 6 * bitN d 3 + bitN c 7 * bitN d 1 + bitN c 7 * bitN d 2 + bitN c 7 * bitN d 3

/-- `(bfIm - bfImO) / 2`. -/
def bfImH (c d : ℕ) : ℤ :=
  ((bitN c 0 * bitN d 1 : ℕ) : ℤ) + (-1) * ((bitN c 1 * bitN d 0 : ℕ) : ℤ) + ((bitN c 2 * bitN d 3 : ℕ) : ℤ) + (-1) * ((bitN c 2 * bitN d 5 : ℕ) : ℤ) + (-1) * ((bitN c 3 * bitN d 2 : ℕ) : ℤ) + (-1) * ((bitN c 3 * bitN d 6 : ℕ) : ℤ) + (-1) * ((bitN c 4 * bitN d 3 : ℕ) : ℤ) + ((bitN c 4 * bitN d 5 : ℕ) : ℤ) + (-1) * ((bitN c 5 * bitN d 4 : ℕ) : ℤ) + (-1) * ((bitN c 6 * bitN d 0 : ℕ) : ℤ) + (-1) * ((bitN c 6 * bitN d 2 : ℕ) : ℤ) + ((bitN c 6 * bitN d 7 : ℕ) : ℤ) + (-1) * ((bitN c 7 * bitN d 1 : ℕ) : ℤ) + (-1) * ((bitN c 7 * bitN d 2 : ℕ) : ℤ) + (-1) * ((bitN c 7 * bitN d 3 : ℕ) : ℤ) + (-1) * ((bitN c 7 * bitN d 6 : ℕ) : ℤ)

theorem bit_eq_bitN (c k : ℕ) : bit c k = (bitN c k : ℤ) := by
  unfold bit bitN
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (c / 2 ^ k) with h | h <;> simp [h]

theorem bfRe_eq (c d : ℕ) : bfRe c d = (bfReO c d : ℤ) + 2 * bfReH c d := by
  simp only [bfRe, bfReO, bfReH, sum4, termRe, bit_eq_bitN, gr, gi]
  push_cast; ring

theorem bfIm_eq (c d : ℕ) : bfIm c d = (bfImO c d : ℤ) + 2 * bfImH c d := by
  simp only [bfIm, bfImO, bfImH, sum4, termIm, bit_eq_bitN, gr, gi]
  push_cast; ring

/-- The inner product of the lifts is divisible by 2 (`BZ_spec`).  It is computed from the
monomials with odd coefficient, in natural numbers, so that the kernel evaluates it quickly. -/
def BZ (c d : ℕ) : Bool := bfReO c d % 2 == 0 && bfImO c d % 2 == 0

theorem BZ_spec (c d : ℕ) : BZ c d = (bfRe c d % 2 == 0 && bfIm c d % 2 == 0) := by
  have h1 : bfReO c d % 2 = 0 ↔ bfRe c d % 2 = 0 := by rw [bfRe_eq]; omega
  have h2 : bfImO c d % 2 = 0 ↔ bfIm c d % 2 = 0 := by rw [bfIm_eq]; omega
  rw [Bool.eq_iff_iff]; simp only [BZ, Bool.and_eq_true, beq_iff_eq, h1, h2]

/-- The norm of the lift is divisible by 4. -/
def Q (c : ℕ) : Bool := bfRe c c % 4 == 0

/-- Multiplication by `i`: swap the two bits of every coordinate. -/
def ti (c : ℕ) : ℕ :=
  (c &&& 0x55) <<< 1 ||| (c >>> 1 &&& 0x55)

/-- Multiplication by `π = 1 + i`. -/
def eps (c : ℕ) : ℕ := c ^^^ ti c

/-- Reduction mod `π`: one bit per coordinate. -/
def bar (c : ℕ) : ℕ :=
  ((c ^^^ (c >>> 1)) &&& 1) ||| (((c ^^^ (c >>> 1)) >>> 2 &&& 1) <<< 1) |||
    (((c ^^^ (c >>> 1)) >>> 4 &&& 1) <<< 2) ||| (((c ^^^ (c >>> 1)) >>> 6 &&& 1) <<< 3)

/-- The lift of a residue mod `π` with real coordinates. -/
def liftbar (w : ℕ) : ℕ :=
  (w &&& 1) ||| ((w >>> 1 &&& 1) <<< 2) ||| ((w >>> 2 &&& 1) <<< 4) ||| ((w >>> 3 &&& 1) <<< 6)

/-- The induced alternating form on residues mod `π`. -/
def bb (w v : ℕ) : Bool := BZ (eps (liftbar w)) (liftbar v)

/-- The bitmask of a list of codes. -/
def maskOf (l : List ℕ) : ℕ := l.foldr (fun x m => m ||| 1 <<< x) 0

/-- The candidate span in the case where the residues mod `π` form a line. -/
def T1 (u : ℕ) : List ℕ :=
  [0, u, ti u, u ^^^ ti u].flatMap fun x =>
    ((List.range 16).filter fun w => bb w (bar u)).map fun w => x ^^^ eps (liftbar w)

/-- The candidate span in the case where the residues mod `π` form a plane. -/
def T2 (u v : ℕ) : List ℕ :=
  [0, u, ti u, u ^^^ ti u].flatMap fun x => [0, v, ti v, v ^^^ ti v].map fun y => x ^^^ y

def goodList : List ℕ := [5, 6, 9, 10, 17, 18, 21, 22, 24, 27, 28, 31, 33, 34, 36, 39, 41, 42, 44, 47, 52, 55, 56, 59, 65, 67, 69, 71, 73, 75, 77, 79, 80, 82, 85, 87, 88, 90, 93, 95, 96, 98, 100, 102, 105, 107, 109, 111, 113, 115, 116, 118, 120, 122, 125, 127, 130, 131, 134, 135, 138, 139, 142, 143, 144, 145, 150, 151, 152, 153, 158, 159, 160, 161, 164, 165, 170, 171, 174, 175, 178, 179, 180, 181, 184, 185, 190, 191, 193, 194, 205, 206, 216, 217, 218, 219, 220, 221, 222, 223, 228, 229, 230, 231, 236, 237, 238, 239, 241, 242, 244, 245, 246, 247, 248, 249, 250, 251, 253, 254]

def nbrData : List (ℕ × List ℕ) := [
  (65148951819573596840297217657973439351170215665778458784980668009423615070217, [3, 12, 48, 192]),
  (57910179395176350503734021187775707561038813709973767008432986182551255126017, [71, 192, 120, 12]),
  (3844659212957790018485117665042411389358234246296809433636579356329293910017, [79, 204, 116, 12]),
  (7251140353850694982956622845738830661079462100017565561398961016697151062017, [87, 152, 88, 60]),
  (7237009029047933952019190400474025937522818511398809217181090717907304841217, [127, 152, 100, 60]),
  (57897811465723081790461890580664573795902808111278486848847412555327270322177, [80, 159, 48, 48]),
  (1877276691323706325013115134744382541340442840853640912630185235333513217, [115, 159, 48, 48]),
  (2650284077140919485347448126178155656082595153481607789375294215790002177, [127, 144, 240, 192]),
  (7237006008796721186329851440728486268539333215691507876758997230206075273217, [115, 151, 171, 192]),
  (480582401619746258071783914896937338506029528674317537398372932493896585217, [115, 12, 139, 192]),
  (7238772424397066318727896855238611074186583214940542595947949361843635490817, [131, 204, 48, 192]),
  (43432634546382397893531478438648959567446810443852305856657238281887827398665, [3, 12, 48, 194]),
  (57910179395176530526278296475930504996359258981826819090042325774353383297025, [178, 12, 48, 178]),
  (15904212369990654517386380327320829170311745565878904162828331590904446985, [60, 217, 229, 21]),
  (68032446229291688610604870266106077451937267449195707982472446780772324513385, [12, 12, 245, 5]),
  (4325241614577716294392201194898469443809082515835276151634684753851914948617, [15, 12, 244, 204]),
  (57896265481281207387647579934285658761616195903276808688282492039980111888385, [184, 153, 33, 85]),
  (65133054079170490676961739798198509821966322077910667721573845578996208631817, [39, 3, 195, 60]),
  (7237447292468655831568120362975597263860547876441838651494889145564911632385, [152, 152, 33, 69]),
  (16895490221913356917790785331177019278247377553764588887311571703832772617, [44, 3, 240, 48]),
  (59763601966128849948155087397922101515655851051498169802584934452475566523425, [175, 250, 85, 85]),
  (1767710204526587897015617666151767194044744906584958209869956787967361025, [159, 159, 69, 69]),
  (10604965568955266738893760402344319435680549609948549693888365667157016585, [63, 219, 231, 21]),
  (47757876160959728428636531445081087482816889732547980438027015620939512583785, [15, 12, 247, 5]),
  (2883494409718477529594800796598979629206055010556850767756686186148939206665, [12, 12, 245, 205]),
  (3844659212957970041029392953197193205718037847074387840771013503081594753025, [125, 12, 69, 125]),
  (14136502165464066624968254764398913896308551291989966897104390803458883585, [120, 21, 120, 230]),
  (43422036052780327117974493198799006547977548051940445147719355817384168390665, [60, 217, 229, 253]),
  (8268844263162838662449859268182067409231465495373432922963123192323857482785, [88, 93, 88, 246]),
  (480582401619926275985240802440235115876472792669358321050302971450058870785, [118, 12, 244, 122]),
  (57897811465722901857340599372141125877898447968637535478756498579041934147585, [240, 85, 240, 102]),
  (57896048070373769490633042218863001319241591247612735259315746451070411341825, [85, 77, 195, 255]),
  (7238772424397246336641353742781893232596384807860109705124973955749970448385, [240, 181, 240, 118]),
  (43423027330632635391348993730668781351450804214837939919627015108489181003785, [206, 48, 17, 3]),
  (65133712773749863219142136021549535462081460310912837984988008542659317989385, [252, 51, 18, 3]),
  (14245206144772442140269643129597976498886573975602202710738653883540701185, [82, 77, 125, 243]),
  (7251140353850515049835398918518041686034127882781313379764288135164137078785, [63, 98, 145, 48]),
  (11263660147942237945193856887451346185498251702509725924875278338182086665, [47, 3, 241, 51]),
  (15018213530589650593998878676686374002532002407836071002518817914197377025, [239, 178, 65, 48]),
  (14135639657795301164620573883231811176729121250510540482330249079222697985, [204, 204, 145, 218]),
  (57896045050122556729650375769433700025812222114983828246076255471897499664385, [130, 65, 39, 90]),
  (58915515375035225469955055163016236258912456811835101722510755453242347389505, [102, 9, 15, 102]),
  (9116930854256463140649815104207443038649176270842695215691904730886140101185, [252, 109, 145, 250]),
  (1768572712195353426397428134196739305244254019431714944676876456562786305, [240, 41, 240, 118]),
  (7237226439955551866874774589121222740726543676570215815036386360117912797185, [51, 51, 151, 134]),
  (57896486333794311352271958989207270788232310420468872998914333254848780304385, [204, 204, 238, 90])]

theorem check_bb : ((List.range 16).all fun w => (List.range 256).all fun s =>
    BZ (eps (liftbar w)) s == bb w (bar s)) = true := by decide +kernel

theorem check_bb0 : ((List.range 16).all fun w => bb w 0) = true := by decide +kernel

theorem check_good : ((List.range 256).all fun u =>
    !(bar u != 0 && Q u && BZ u u) || goodList.contains u) = true := by decide +kernel

/-! ### Fast membership

A linear scan of a list is slow in the kernel.  `hmem t p k` looks `k` up in a hash table `t`
(one 256-bit slot per residue mod `p`, `htab`), and `contains_of_hmem` turns a successful
lookup into list membership, given one kernel check of the table (`HTabOK`). -/

/-- Slot `r` of a hash table: bits `[256 r, 256 r + 256)` of `t`. -/
def slot (t r : ℕ) : ℕ := (t >>> (256 * r)) % 2 ^ 256

/-- The hash table of the codes `l`, with buckets `x % p`. -/
def htab (p : ℕ) (l : List ℕ) : ℕ := l.foldr (fun x t => t ||| x <<< (256 * (x % p))) 0

/-- Membership of `k` through the hash table `t`. -/
def hmem (t p k : ℕ) : Bool := k != 0 && slot t (k % p) == k

/-- Every nonzero slot of `t` is in `l`. -/
def HTabOK (t p : ℕ) (l : List ℕ) : Prop :=
  0 < p ∧ (List.range p).all (fun r => slot t r == 0 || l.contains (slot t r)) = true

theorem contains_of_hmem {l : List ℕ} {t p k : ℕ} (ht : HTabOK t p l) (h : hmem t p k = true) :
    l.contains k = true := by
  simp only [hmem, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  have := List.all_eq_true.1 ht.2 (k % p) (List.mem_range.2 (Nat.mod_lt _ ht.1))
  rw [h.2] at this
  simpa [h.1] using this

theorem or_contains_of_hmem {l : List ℕ} {t p k : ℕ} (ht : HTabOK t p l) {b : Bool}
    (h : (b || hmem t p k) = true) : (b || l.contains k) = true := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · simp [h]
  · rw [contains_of_hmem ht h, Bool.or_true]

theorem all_mono {l : List ℕ} {f g : ℕ → Bool} (hfg : ∀ u, f u = true → g u = true)
    (h : l.all f = true) : l.all g = true := by
  simp only [List.all_eq_true] at h ⊢
  exact fun u hu => hfg u (h u hu)

/-- `T2 u v`, written out. -/
def T2' (u v : ℕ) : List ℕ := [0 ^^^ 0, 0 ^^^ v, 0 ^^^ (ti v), 0 ^^^ (v ^^^ ti v), u ^^^ 0, u ^^^ v, u ^^^ (ti v), u ^^^ (v ^^^ ti v), (ti u) ^^^ 0, (ti u) ^^^ v, (ti u) ^^^ (ti v), (ti u) ^^^ (v ^^^ ti v), (u ^^^ ti u) ^^^ 0, (u ^^^ ti u) ^^^ v, (u ^^^ ti u) ^^^ (ti v), (u ^^^ ti u) ^^^ (v ^^^ ti v)]

theorem T2_eq (u v : ℕ) : T2 u v = T2' u v := rfl

/-- The hash table of the even neighbours. -/
def nbrTab : ℕ := htab 517 (nbrData.map Prod.fst)

theorem nbrTab_ok : HTabOK nbrTab 517 (nbrData.map Prod.fst) := ⟨by decide, by decide +kernel⟩

theorem check_c1 : (goodList.all fun u => (nbrData.map Prod.fst).contains (maskOf (T1 u))) = true :=
  all_mono (fun _ => contains_of_hmem nbrTab_ok)
    (by decide +kernel : (goodList.all fun u => hmem nbrTab 517 (maskOf (T1 u))) = true)

theorem check_c2 : (goodList.all fun u => goodList.all fun v =>
    !(bar v != bar u && BZ u v) || (nbrData.map Prod.fst).contains (maskOf (T2 u v))) = true := by
  rw [show T2 = T2' from rfl]
  exact all_mono (fun _ => all_mono fun _ => or_contains_of_hmem nbrTab_ok)
    (by decide +kernel : (goodList.all fun u => goodList.all fun v =>
      !(bar v != bar u && BZ u v) || hmem nbrTab 517 (maskOf (T2' u v))) = true)

theorem check_gens : (nbrData.all fun p => p.2.all fun g => p.1.testBit g) = true := by
  decide +kernel

theorem testBit_maskOf (l : List ℕ) (x : ℕ) : (maskOf l).testBit x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [maskOf]
  | cons a l ih =>
    simp only [maskOf, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
      decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h.symm
    · rintro (h | h)
      · exact Or.inr h.symm
      · exact Or.inl h

theorem mem_nbr_of_mask {T : List ℕ} (h : (nbrData.map Prod.fst).contains (maskOf T) = true) :
    ∃ p ∈ nbrData, ∀ g ∈ p.2, g ∈ T := by
  rw [List.contains_iff_mem, List.mem_map] at h
  obtain ⟨p, hp, hpT⟩ := h
  refine ⟨p, hp, fun g hg => ?_⟩
  have := check_gens
  rw [List.all_eq_true] at this
  have h2 := this p hp
  rw [List.all_eq_true] at h2
  have h3 := h2 g hg
  rw [hpT, testBit_maskOf] at h3
  exact h3

theorem bb_of_bar {w s : ℕ} (hw : w < 16) (hs : s < 256) :
    BZ (eps (liftbar w)) s = bb w (bar s) := by
  have := check_bb
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at this
  exact this w hw s hs

theorem bb_zero {w : ℕ} (hw : w < 16) : bb w 0 = true := by
  have := check_bb0
  simp only [List.all_eq_true, List.mem_range] at this
  exact this w hw

theorem eps_liftbar_lt {w : ℕ} (hw : w < 16) : eps (liftbar w) < 256 := by
  have : ((List.range 16).all fun w => decide (eps (liftbar w) < 256)) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at this
  exact this w hw

theorem mem_good {u : ℕ} (hu : u < 256) (h0 : bar u ≠ 0) (hq : Q u = true) (hb : BZ u u = true) :
    u ∈ goodList := by
  have := check_good
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, bne_eq_false_iff_eq, List.contains_iff_mem] at this
  rcases this u hu with ((h | h) | h) | h
  · exact absurd h h0
  · rw [hq] at h; exact absurd h (by decide)
  · rw [hb] at h; exact absurd h (by decide)
  · exact h

theorem eps_liftbar_one : [eps (liftbar 1), eps (liftbar 2), eps (liftbar 4), eps (liftbar 8)] =
    [3, 12, 48, 192] := by decide +kernel

/-- **Classification of even self-dual neighbours of `E0`, combinatorial form.** -/
theorem classify (S : ℕ → Prop) (hlt : ∀ c, S c → c < 256)
    (hxor : ∀ c d, S c → S d → S (c ^^^ d)) (hti : ∀ c, S c → S (ti c))
    (hiso : ∀ c d, S c → S d → BZ c d = true) (hsing : ∀ c, S c → Q c = true)
    (hmax : ∀ c, c < 256 → (∀ s, S s → BZ c s = true) → S c) :
    ∃ p ∈ nbrData, ∀ g ∈ p.2, S g := by
  have hi : ∀ w < 16, (∀ s, S s → bb w (bar s) = true) → S (eps (liftbar w)) :=
    fun w hw h => hmax _ (eps_liftbar_lt hw) (fun s hs => by rw [bb_of_bar hw (hlt s hs)]; exact h s hs)
  by_cases hA : ∀ s, S s → bar s = 0
  · refine ⟨nbrData.head (by simp [nbrData]), List.head_mem _, ?_⟩
    have hgen : (nbrData.head (by simp [nbrData])).2 = [3, 12, 48, 192] := by decide +kernel
    rw [hgen, ← eps_liftbar_one]
    have hall : ∀ w < 16, S (eps (liftbar w)) :=
      fun w hw => hi w hw (fun s hs => by rw [hA s hs]; exact bb_zero hw)
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hall 1 (by norm_num)
    · exact hall 2 (by norm_num)
    · exact hall 4 (by norm_num)
    · exact hall 8 (by norm_num)
  push Not at hA
  obtain ⟨u, hu, hu0⟩ := hA
  have h0 : S 0 := by simpa using hxor u u hu hu
  have hsp : ∀ x ∈ [0, u, ti u, u ^^^ ti u], S x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h0
    · exact hu
    · exact hti _ hu
    · exact hxor _ _ hu (hti _ hu)
  have hgood := mem_good (hlt u hu) hu0 (hsing u hu) (hiso u u hu hu)
  by_cases hB : ∀ s, S s → bar s = 0 ∨ bar s = bar u
  · have hc := check_c1
    rw [List.all_eq_true] at hc
    obtain ⟨p, hp, hpT⟩ := mem_nbr_of_mask (hc u hgood)
    refine ⟨p, hp, fun g hg => ?_⟩
    have hgT := hpT g hg
    simp only [T1, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at hgT
    obtain ⟨x, hx, w, ⟨hw, hwb⟩, rfl⟩ := hgT
    refine hxor _ _ (hsp x hx) (hi w hw (fun s hs => ?_))
    rcases hB s hs with h | h
    · rw [h]; exact bb_zero hw
    · rw [h]; exact hwb
  · push Not at hB
    obtain ⟨v, hv, hv0, hvu⟩ := hB
    have hgood' := mem_good (hlt v hv) hv0 (hsing v hv) (hiso v v hv hv)
    have hc := check_c2
    rw [List.all_eq_true] at hc
    have hc' := hc u hgood
    rw [List.all_eq_true] at hc'
    have hc'' := hc' v hgood'
    have hne : (bar v != bar u) = true := bne_iff_ne.2 hvu
    rw [hiso u v hu hv, hne] at hc''
    simp only [Bool.and_true, Bool.not_true, Bool.false_or] at hc''
    obtain ⟨p, hp, hpT⟩ := mem_nbr_of_mask hc''
    refine ⟨p, hp, fun g hg => ?_⟩
    have hgT := hpT g hg
    simp only [T2, List.mem_flatMap, List.mem_map] at hgT
    obtain ⟨x, hx, y, hy, rfl⟩ := hgT
    refine hxor _ _ (hsp x hx) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact h0
    · exact hv
    · exact hti _ hv
    · exact hxor _ _ hv (hti _ hv)

end TwoLevel.Bounded.Codes
