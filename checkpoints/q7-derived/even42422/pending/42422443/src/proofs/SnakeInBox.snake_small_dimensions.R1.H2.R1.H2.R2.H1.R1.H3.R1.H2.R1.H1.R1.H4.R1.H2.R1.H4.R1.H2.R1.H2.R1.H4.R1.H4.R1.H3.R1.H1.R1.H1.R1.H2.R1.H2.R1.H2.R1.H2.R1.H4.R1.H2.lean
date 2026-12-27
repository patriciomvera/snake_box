import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012556
namespace Q7.Orbit012556
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit012556
namespace Cert012556
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert012556
namespace Q7.Orbit012556
open Cert012556
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s19714 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 1144031966183538774) (lf 1138823) (lf 1138823)) (node (lf 16174686383) (lf 6936669407425293664276) (lf 16174686383) (lf 16174686383)) (lf 14363033752) (lf 3424553)) (node (node (lf 29139004497941) (lf 12013699092) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416524441) (lf 1062939679261245476) (lf 12416524441) (lf 12416524441)) (lf 61029808136231) (lf 3342701)) (node (node (lf 10537312397) (lf 666607516339306504) (lf 10537312397) (lf 10537312397)) (lf 12953575583) (lf 1974385) (lf 963877533110681628)) (node (node (lf 11879653541) (lf 96766418878476) (lf 11879653541) (lf 11879653541)) (lf 1794243) (lf 2056315) (lf 900827139535339566))) (node (node (node (lf 565261) (lf 1144039659006836836) (lf 565261) (lf 565261)) (node (lf 1482805) (lf 7231916391796985692180) (lf 1482805) (lf 1482805)) (lf 8389402653) (lf 3309885)) (node (node (lf 14429659287) (lf 13154803780) (lf 14429659287) (lf 14429659287)) (node (lf 33539064504365) (lf 13153910852) (lf 33539064504365) (lf 33539064504365)) (lf 16174882985) (lf 3473785)) (node (node (lf 14966579343) (lf 122054918258696) (lf 14966579343) (lf 14966579343)) (lf 12953575613) (lf 16175194289) (lf 878297595452440606)) (node (node (lf 130304812916909) (lf 882782497476739084) (lf 130304812916909) (lf 130304812916909)) (lf 5436465167) (lf 16980549821) (lf 1026927929504596020))) (node (node (node (lf 1171595) (lf 6420241642551826022428) (lf 1171595) (lf 1171595)) (node (lf 516153) (lf 738675005982015514) (lf 516153) (lf 516153)) (lf 1144036915530088606) (lf 3178833)) (node (node (lf 12416393365) (lf 135802839941188) (lf 12416393365) (lf 12416393365)) (node (lf 106115557187757) (lf 8781496952580097933360) (lf 106115557187757) (lf 106115557187757)) (lf 68727060930661) (lf 702645114081869848)) (node (node (lf 55528357437477) (lf 8707745983091911983112) (lf 55528357437477) (lf 55528357437477)) (lf 954875284611965122) (lf 2007267) (lf 878297596123529256)) (node (node (lf 61027123585039) (lf 6936642382528994508814) (lf 61027123585039) (lf 61027123585039)) (lf 1513271052884099144) (lf 17114833089) (lf 1135014320964337722))) (node (node (node (lf 1450127) (lf 1112496869227397128) (lf 1450127) (lf 1450127)) (node (lf 2023591) (lf 103365099356196) (lf 2023591) (lf 2023591)) (lf 13134604257418382180388) (lf 3490145)) (node (node (lf 8043618172539877081226) (lf 7231754255613330292744) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100905971869) (lf 1062957271447289924) (lf 139100905971869) (lf 139100905971869)) (lf 9298240007367613317292) (lf 1135014318682636312)) (node (node (lf 3154452519) (lf 81373255860236) (lf 3154452519) (lf 3154452519)) (lf 13490495625) (lf 16980549813) (lf 878300894926897196)) (node (node (lf 35737416622121) (lf 8191147080333092323342) (lf 35737416622121) (lf 35737416622121)) (lf 14295802005) (lf 3326221) (lf 1026930679290298440)))) (node (node (node (node (lf 1204363) (lf 131954482479200) (lf 1204363) (lf 1204363)) (node (lf 12953460909) (lf 8707556838504631844884) (lf 12953460909) (lf 12953460909)) (lf 778331) (lf 3178801)) (node (node (lf 99516339658901) (lf 1112503467102568468) (lf 99516339658901) (lf 99516339658901)) (node (lf 105016045559963) (lf 103365904662576) (lf 105016045559963) (lf 105016045559963)) (lf 16040911075) (lf 3309935)) (node (node (lf 846763051944411276) (lf 84671522357256) (lf 846763051944411276) (lf 846763051944411276)) (lf 17114325179) (lf 62129722499121) (lf 1026927927893983260)) (node (node (lf 6789194545579406164104) (lf 122055186694156) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1925259) (lf 8523833403) (lf 1026927929101942830))) (node (node (node (lf 9597689991) (lf 1135033563021803622) (lf 9597689991) (lf 9597689991)) (node (lf 93091568007182266614972436) (lf 846758098504220692) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1567320846489042972) (lf 3440961)) (node (node (lf 7895918115861830975622) (lf 15839158380) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860077) (lf 130855037943876) (lf 68723570860077) (lf 68723570860077)) (lf 131956832010408) (lf 3219847)) (node (node (lf 1302685) (lf 7231916385199915925512) (lf 1302685) (lf 1302685)) (lf 12953559225) (lf 16175177937) (lf 900827138461597726)) (node (node (lf 130303739076749) (lf 8781532961585907662860) (lf 130303739076749) (lf 130303739076749)) (lf 7449862223) (lf 14093884496544902529118) (lf 1135014320561684532))) (node (node (node (lf 11611119757) (lf 8412490002516081475612) (lf 11611119757) (lf 11611119757)) (node (lf 93696104730989123072213014) (lf 6936768489915630878746) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 6510338129) (lf 3293521)) (node (node (lf 12416393353) (lf 1112518863486812228) (lf 12416393353) (lf 12416393353)) (node (lf 103916399665309) (lf 8707746005082144538672) (lf 103916399665309) (lf 103916399665309)) (lf 13429734148749317144620) (lf 878300893584719896)) (node (node (lf 95119098552483) (lf 8707800026287440527368) (lf 95119098552483) (lf 95119098552483)) (lf 56630687899719) (lf 9224480056518695862450) (lf 900827139132686376)) (node (node (lf 131403384938639) (lf 7231817309306648477710) (lf 131403384938639) (lf 131403384938639)) (lf 5839167571) (lf 139654890127552) (lf 963877535526600768))) (node (node (node (lf 1450125) (lf 1112511162878771208) (lf 1450125) (lf 1450125)) (node (lf 3825639449) (lf 129753378816036) (lf 3825639449) (lf 3825639449)) (lf 130307497681093) (lf 3391845)) (node (node (lf 33537051025421) (lf 8707493781512778776584) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362592315) (lf 8781587035567761784900) (lf 4362592315) (lf 4362592315)) (lf 69826572574767) (lf 756690508633669660)) (node (node (lf 15503532199) (lf 7674512144379207122956) (lf 15503532199) (lf 15503532199)) (lf 876623) (lf 1135041811574325428) (lf 954870334929666092)) (node (node (lf 62125695672361) (lf 846754799969337358) (lf 62125695672361) (lf 62125695672361)) (lf 52232641470535) (lf 3293455) (lf 1135017070347386952)))) (node (node (node (node (lf 1597603) (lf 1035953267949748324) (lf 1597603) (lf 1597603)) (node (lf 16174817457) (lf 7674584206371291693076) (lf 16174817457) (lf 16174817457)) (lf 14967070931) (lf 3391797)) (node (node (lf 810733705035423890) (lf 16577232932) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9224227824150620029082) (lf 122057602613296) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15504023753) (lf 3482023)) (node (node (lf 10551960982613777399822) (lf 7674584199774221926408) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1581121) (lf 1657386792527724592) (lf 85771236081692)) (node (node (lf 33538393350157) (lf 7231916387398939181068) (lf 33538393350157) (lf 33538393350157)) (lf 14027432077) (lf 9372081034554964132026) (lf 1135014320159031342))) (node (node (node (lf 11208351879) (lf 1135039060579942512) (lf 11208351879) (lf 11208351879)) (node (lf 103915996881045) (lf 8191237155624174780436) (lf 103915996881045) (lf 103915996881045)) (lf 53332690001951) (lf 3195205)) (node (node (lf 1261038683667218440) (lf 1112496871911751728) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 68723839311925) (lf 15972810822) (lf 68723839311925) (lf 68723839311925)) (lf 7315742819) (lf 3441021)) (node (node (lf 1286297) (lf 8707655911099364409352) (lf 1286297) (lf 1286297)) (lf 1581241) (lf 958563) (lf 1026907585788018718)) (node (node (lf 1062946280693858444) (lf 1071933684510670860) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 16040730831) (lf 17114816751) (lf 954870335869190202))) (node (node (node (lf 148439304617999) (lf 8855301942174068244526) (lf 148439304617999) (lf 148439304617999)) (node (lf 1515671) (lf 846761397039104026) (lf 1515671) (lf 1515671)) (lf 15504007331) (lf 3424599)) (node (node (lf 32437673631771) (lf 114361222430790) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100906021021) (lf 8707800048277673082928) (lf 139100906021021) (lf 139100906021021)) (lf 132507057823917) (lf 954870333587488792)) (node (node (lf 125906229469349) (lf 78074720927756) (lf 125906229469349) (lf 125906229469349)) (lf 1646665) (lf 8121131093) (lf 1026927928699289640)) (node (node (lf 1071953480082833550) (lf 738668408912248846) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 14430134419) (lf 16913400000) (lf 1035935129564659776))) (node (node (node (lf 1712305) (lf 846775145632071692) (lf 1712305) (lf 1712305)) (node (lf 8120705081) (lf 7674638258362913259556) (lf 8120705081) (lf 8120705081)) (lf 16443547845) (lf 3424615)) (node (node (lf 1946329101) (lf 7231763262812585050120) (lf 1946329101) (lf 1946329101)) (node (lf 4228341807) (lf 999913472794427462) (lf 4228341807) (lf 4228341807)) (lf 110620845065368920025317422) (lf 878297595318222876)) (node (node (lf 1384489) (lf 7231817308207136849932) (lf 1384489) (lf 1384489)) (lf 1679555) (lf 974935) (lf 1035935128222482476)) (node (node (lf 11216124826914795126824) (lf 8707745986390446866446) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 14430134423) (lf 3522841) (lf 1080980471888609364)))) (node (node (node (node (lf 303113) (lf 125353654681700) (lf 303113) (lf 303113)) (node (lf 1482931) (lf 114359142055956) (lf 1482931) (lf 1482931)) (lf 16846119067) (lf 3391803)) (node (node (lf 1237015) (lf 1112503468176310308) (lf 1237015) (lf 1237015)) (node (lf 35738222026805) (lf 12617039932) (lf 35738222026805) (lf 35738222026805)) (lf 15503794345) (lf 3375481)) (node (node (lf 14966579355) (lf 103363220307976) (lf 14966579355) (lf 14966579355)) (lf 1441187619047702584) (lf 132507192107185) (lf 1144000076588236828)) (node (node (lf 59926403915789) (lf 8707655913298387664908) (lf 59926403915789) (lf 59926403915789)) (lf 1695823) (lf 14020088513050675347516) (lf 900827139937992756))) (node (node (node (lf 11342651529) (lf 1144052856904466556) (lf 11342651529) (lf 11342651529)) (node (lf 6936804533563976614036) (lf 8781587009179482718228) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 105785658228184424664186958) (lf 3162443)) (node (node (lf 10268893321) (lf 882808893070671932) (lf 10268893321) (lf 10268893321)) (node (lf 68723570810925) (lf 129757271130206) (lf 68723570810925) (lf 68723570810925)) (lf 16846266603) (lf 3408255)) (node (node (lf 11208532131) (lf 8781496930589865377800) (lf 11208532131) (lf 11208532131)) (lf 1859779) (lf 811091) (lf 107212987891742)) (node (node (lf 1433647) (lf 8707863078881247084556) (lf 1433647) (lf 1433647)) (lf 1712209) (lf 17114718399) (lf 1026927929907249210))) (node (node (node (lf 9597722761) (lf 9127223304) (lf 9597722761) (lf 9597722761)) (node (lf 1466519) (lf 8191237158922709663770) (lf 1466519) (lf 1466519)) (lf 59930162274341) (lf 3277149)) (node (node (lf 6862900449933387776138) (lf 5239505895649074839560) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557073053) (lf 8781532987974186729532) (lf 106115557073053) (lf 106115557073053)) (lf 9298240007368016167116) (lf 1026927927625547800)) (node (node (lf 1026919682362613922) (lf 7674485122781442850828) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 44535120437257) (lf 7852564533) (lf 1135014319756378152)) (node (node (lf 1450033) (lf 9530032142) (lf 1450033) (lf 1450033)) (lf 12544308434414017740820) (lf 3178765) (lf 1144021520621748288))) (node (node (node (lf 14161191059) (lf 999897532962947084) (lf 14161191059) (lf 14161191059)) (node (lf 12416622761) (lf 7674728330355460833316) (lf 12416622761) (lf 12416622761)) (lf 130307497435301) (lf 3178861)) (node (node (lf 10537361549) (lf 6051198663690790535176) (lf 10537361549) (lf 10537361549)) (node (lf 8523341871) (lf 1071986461069115462) (lf 8523341871) (lf 8523341871)) (lf 140203773452463) (lf 878307490923020316)) (node (node (lf 10920724719606218145800) (lf 90169349013516) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1695939) (lf 206716307161204) (lf 1144021519279570988)) (node (node (lf 106114751783081) (lf 1062927584633339918) (lf 106114751783081) (lf 106114751783081)) (lf 14430150809) (lf 3440927) (lf 1026938372113596502))))) (node (node (node (node (node (lf 1204359) (lf 125353654517856) (lf 1204359) (lf 1204359)) (node (lf 106114751766697) (lf 7231817312605183361044) (lf 106114751766697) (lf 106114751766697)) (lf 14362935448) (lf 3457321)) (node (node (lf 46731190542357) (lf 882803943187972116) (lf 46731190542357) (lf 46731190542357)) (node (lf 864792845361676440) (lf 1071946878650204196) (lf 864792845361676440) (lf 864792845361676440)) (lf 13208400242012121219110) (lf 3162479)) (node (node (lf 12684861589) (lf 7674512142180183867400) (lf 12684861589) (lf 12684861589)) (lf 17114341567) (lf 62129856946257) (lf 85771235885084)) (node (node (lf 12416524453) (lf 107761535320076) (lf 12416524453) (lf 12416524453)) (lf 1925315) (lf 8523849851) (lf 954870335063883822))) (node (node (node (lf 303125) (lf 1144039662764933220) (lf 303125) (lf 303125)) (node (lf 33538661720085) (lf 792714902975676436) (lf 33538661720085) (lf 33538661720085)) (lf 8389304349) (lf 3350935)) (node (node (lf 14429642899) (lf 16577495108) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504349) (lf 114362363281476) (lf 33539064504349) (lf 33539064504349)) (lf 131956832239816) (lf 3506553)) (node (node (lf 14966841503) (lf 129751499767816) (lf 14966841503) (lf 14966841503)) (lf 12953575613) (lf 1974509) (lf 878300893987373086)) (node (node (lf 130304007577741) (lf 7674728317161321299980) (lf 130304007577741) (lf 130304007577741)) (lf 6375989319) (lf 16980484285) (lf 1035935128759353396))) (node (node (node (lf 1269899) (lf 6862963500321660567580) (lf 1269899) (lf 1269899)) (node (lf 466967) (lf 7674584209669826576410) (lf 466967) (lf 466967)) (lf 1144036915530023070) (lf 3211601)) (node (node (lf 1253525) (lf 936856486645727300) (lf 1253525) (lf 1253525)) (node (lf 106115557187741) (lf 882802288686039088) (lf 106115557187741) (lf 106115557187741)) (lf 62129722662957) (lf 878287699444989976)) (node (node (lf 55528894308389) (lf 8781532959386884407304) (lf 55528894308389) (lf 55528894308389)) (lf 1026932878649893058) (lf 2007219) (lf 878300894658461736)) (node (node (lf 11142328850567662002214) (lf 7231790287708884205582) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 1513271053890756686) (lf 17114734785) (lf 1144021520219095098))) (node (node (node (lf 1712271) (lf 98415418064904) (lf 1712271) (lf 1712271)) (node (lf 2023575) (lf 107763145932836) (lf 2023575) (lf 2023575)) (lf 15906676963) (lf 3514795)) (node (node (lf 1286173) (lf 630578719320277000) (lf 1286173) (lf 1286173)) (node (lf 139100905906333) (lf 1071964470836248644) (lf 139100905906333) (lf 139100905906333)) (lf 1957999) (lf 1144021517937393688)) (node (node (lf 6912548903) (lf 6936642381429482881036) (lf 6912548903) (lf 6912548903)) (lf 13490495625) (lf 16443547861) (lf 878304193461829676)) (node (node (lf 62125695688745) (lf 8707655914397899292686) (lf 62125695688745) (lf 62125695688745)) (lf 16443416725) (lf 3162383) (lf 1035937878545055816)))) (node (node (node (node (lf 1335435) (lf 13087211616) (lf 1335435) (lf 1335435)) (node (lf 16174686381) (lf 90169885884436) (lf 16174686381) (lf 16174686381)) (lf 745555) (lf 3211569)) (node (node (lf 117108525703317) (lf 846775146571595802) (lf 117108525703317) (lf 117108525703317)) (node (lf 138001394393243) (lf 107763951239216) (lf 138001394393243) (lf 138001394393243)) (lf 16040911015) (lf 3342703)) (node (node (lf 1302559) (lf 6493947543058389352456) (lf 1302559) (lf 1302559)) (lf 12819226783) (lf 1657386792662171728) (lf 1035913685531148316)) (node (node (lf 1417261) (lf 129751768203276) (lf 1417261) (lf 1417261)) (lf 8634058124478226382986) (lf 17114833147) (lf 1035935128356700206))) (node (node (node (lf 10134560903) (lf 1144040762276560998) (lf 10134560903) (lf 10134560903)) (node (lf 93091568025196665124454420) (lf 8781496937186935144468) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1567320846086340636) (lf 3473729)) (node (node (lf 1261021641035644936) (lf 16577822828) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 68723570860061) (lf 13959299142) (lf 68723570860061) (lf 68723570860061)) (lf 131956697792680) (lf 3375485)) (node (node (lf 12953313437) (lf 792708305905909768) (lf 12953313437) (lf 12953313437)) (lf 12953559217) (lf 16175177905) (lf 954870333990141982)) (node (node (lf 130304812884109) (lf 936825693676290060) (lf 130304812884109) (lf 130304812884109)) (lf 6375989263) (lf 14093884496544902529086) (lf 1144021519816441908))) (node (node (node (lf 918828892453707914) (lf 8855211860285916020764) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1515699) (lf 792718201510559770) (lf 1515699) (lf 1515699)) (lf 193520556818512) (lf 3342673)) (node (node (lf 1253513) (lf 1071964470836232243) (lf 1253513) (lf 1253513)) (node (lf 139100906021045) (lf 8781532981377116962864) (lf 139100906021045) (lf 139100906021045)) (lf 13429788193594314407980) (lf 878304192119652376)) (node (node (lf 125906229436579) (lf 8781713103371979554824) (lf 125906229436579) (lf 125906229436579)) (lf 1468220762757857351) (lf 2007157) (lf 954870334661230632)) (node (node (lf 131404458745999) (lf 90169483231246) (lf 131404458745999) (lf 131404458745999)) (lf 14430150867) (lf 17047716032) (lf 107215269396544))) (node (node (node (lf 1712269) (lf 806229005090111500) (lf 1712269) (lf 1712269)) (node (lf 8120639541) (lf 130852890460196) (lf 8120639541) (lf 8120639541)) (lf 16443613413) (lf 3457381)) (node (node (lf 1946378253) (lf 8781280757807751200776) (lf 1946378253) (lf 1946378253)) (node (lf 4362592303) (lf 8707863109667572662340) (lf 4362592303) (lf 4362592303)) (lf 61030076833839) (lf 878294296783290396)) (node (node (lf 15503515811) (lf 84671790792716) (lf 15503515811) (lf 15503515811)) (lf 876635) (lf 991351) (lf 107213927219244)) (node (node (lf 62126769446957) (lf 882783596988366862) (lf 62126769446957) (lf 62126769446957)) (lf 52232641372183) (lf 3326223) (lf 1144024269602144328)))) (node (node (node (node (lf 873787397950750854) (lf 1035953271707844708) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 8855301943827497320616) (lf 8707601874500905631764) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 16846151899) (lf 3424565)) (node (node (lf 954848893111279762) (lf 882795691481915428) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1126003273486450842) (lf 129754184122416) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 15504023721) (lf 3539313)) (node (node (lf 10671579287) (lf 8191093033839028895752) (lf 10671579287) (lf 10671579287)) (lf 35738356260913) (lf 16175194349) (lf 107212853674012)) (node (node (lf 59927477755949) (lf 792710504929165324) (lf 59927477755949) (lf 59927477755949)) (lf 15906480325) (lf 2072701) (lf 1144021519413788718))) (node (node (node (lf 747680011046158471) (lf 1144046259834699888) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 134702859460773) (lf 8707745989688981749780) (lf 134702859460773) (lf 134702859460773)) (lf 69825498701855) (lf 3162439)) (node (node (lf 1261038683667202056) (lf 1112503468981616688) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 35738221912093) (lf 122059750096976) (lf 35738221912093) (lf 35738221912093)) (lf 8255283307) (lf 3539325)) (node (node (lf 1581213) (lf 8781442887394336833544) (lf 1581213) (lf 1581213)) (lf 1581233) (lf 958547) (lf 1026927928028200990)) (node (node (lf 1062952877965025420) (lf 8191291194421656813580) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 16040845519) (lf 17114816735) (lf 963877535123947578))) (node (node (node (lf 1216014783430770703) (lf 1080959575597514798) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 2023609) (lf 8707709964190497603610) (lf 2023609) (lf 2023609)) (lf 8634112179769926238370) (lf 3490135)) (node (node (lf 1270064574955225115) (lf 135803645329478) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 106115557138605) (lf 8781587024572645507120) (lf 106115557138605) (lf 106115557138605)) (lf 139104396091565) (lf 963877532842246168)) (node (node (lf 125906229502117) (lf 6493893502061884063756) (lf 125906229502117) (lf 125906229502117)) (lf 44535120453701) (lf 8121131061) (lf 1035935127954047016)) (node (node (lf 1071961176731410574) (lf 96766553096206) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 8043744303020015894674) (lf 3514795) (lf 1080971125838446656))) (node (node (node (lf 936845489046913160) (lf 1112496869495832588) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 8120639529) (lf 8707655926492527198244) (lf 8120639529) (lf 8120639529)) (lf 16443547813) (lf 3457383)) (node (node (lf 4093878293) (lf 639585918575034376) (lf 4093878293) (lf 4093878293)) (node (lf 4228341791) (lf 1062963868517138502) (lf 4228341791) (lf 4228341791)) (lf 110621361578709332567638062) (lf 878300893853155356)) (node (node (lf 31339370061861) (lf 693631313126834188) (lf 31339370061861) (lf 31339370061861)) (lf 1794253) (lf 2089207) (lf 1080971124496269356)) (node (node (lf 11216124835161333678124) (lf 8781532962685419290638) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 14967038103) (lf 3162395) (lf 116561319755860)))) (node (node (node (node (lf 565257) (lf 125357412778084) (lf 565257) (lf 565257)) (node (lf 1532083) (lf 129752305074196) (lf 1532083) (lf 1532083)) (lf 8389402715) (lf 3506491)) (node (node (lf 2080579607) (lf 1112511164757819428) (lf 2080579607) (lf 2080579607)) (node (lf 35738222026797) (lf 114361826410556) (lf 35738222026797) (lf 35738222026797)) (lf 16175112393) (lf 3408249)) (node (node (lf 10671546511) (lf 107761266884616) (lf 10671546511) (lf 10671546511)) (lf 1441187619047702576) (lf 1974511) (lf 1144021518205829148)) (node (node (lf 59927477723149) (lf 8781442889593360089100) (lf 59927477723149) (lf 59927477723149)) (lf 5436465223) (lf 16980599021) (lf 954870335466537012))) (node (node (node (lf 13490266249) (lf 6346382606463792283672) (lf 13490266249) (lf 13490266249)) (node (lf 9002857885867424759972) (lf 8707863083279293595668) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 140202699579551) (lf 3195211)) (node (node (lf 1253527) (lf 1112496872717058108) (lf 1253527) (lf 1253527)) (node (lf 68723570810909) (lf 130857722298476) (lf 68723570810909) (lf 68723570810909)) (lf 16040943843) (lf 3441023)) (node (node (lf 15235063971) (lf 882780298453483528) (lf 15235063971) (lf 15235063971)) (lf 55531042054213) (lf 111830139851395718072385586) (lf 1135014319085289502)) (node (node (lf 26941189316623) (lf 8781713105571002810380) (lf 26941189316623) (lf 26941189316623)) (lf 62128917192777) (lf 17114587327) (lf 1035935129162006586))) (node (node (node (lf 1171597) (lf 12013600776) (lf 1171597) (lf 1171597)) (node (lf 1564839) (lf 8707745992987516633114) (lf 1564839) (lf 1564839)) (lf 13134604257418382426180) (lf 3293533)) (node (node (lf 8043492070650799079562) (lf 5682227753418909384712) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472877) (lf 1071960072789737532) (lf 139101174472877) (lf 139101174472877)) (lf 9298240007368016167084) (lf 1035935126880305176)) (node (node (lf 1026919682631049378) (lf 8190993956846249820172) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 14027399365) (lf 7852433461) (lf 1144021519011135528)) (node (node (lf 26941189365801) (lf 114358739402766) (lf 26941189365801) (lf 26941189365801)) (lf 14295916741) (lf 3195149) (lf 954873085252239432))) (node (node (node (lf 10403111059) (lf 1112511163147206668) (lf 10403111059) (lf 10403111059)) (node (lf 12416622745) (lf 8707745998485074772004) (lf 12416622745) (lf 12416622745)) (lf 9003074083391570215076) (lf 3195245)) (node (node (lf 12684861595) (lf 81372987424776) (lf 12684861595) (lf 12684861595)) (node (lf 8523341855) (lf 8707863116264642429008) (lf 8523341855) (lf 8523341855)) (lf 9372026984762366017742) (lf 900805696709787676)) (node (node (lf 11342766245) (lf 738667309400621068) (lf 11342766245) (lf 11342766245)) (lf 1794255) (lf 1693419988264583224) (lf 878300895061114926)) (node (node (lf 11879702697) (lf 1071934784022298638) (lf 11879702697) (lf 11879702697)) (lf 14430052505) (lf 3490079) (lf 1035945575126450262))))) (node (node (node (node (node (lf 1335431) (lf 125357412614240) (lf 1335431) (lf 1335431)) (node (lf 11879686313) (lf 693635711173345300) (lf 11879686313) (lf 11879686313)) (lf 14228717720) (lf 3522857)) (node (node (lf 46732801155093) (lf 1112496870032703508) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751533025091634) (lf 8707800041680603316260) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 13208400238163494748198) (lf 3211631)) (node (node (lf 12684861581) (lf 8191020976244990836744) (lf 12684861581) (lf 12684861581)) (lf 12819325103) (lf 62129856946225) (lf 107212853477404)) (node (node (lf 11342749833) (lf 9395814412) (lf 11342749833) (lf 11342749833)) (lf 1925339) (lf 8389615723) (lf 107214061436974))) (node (node (node (lf 565269) (lf 1080990367493259366) (lf 565269) (lf 565269)) (node (lf 93091568025198314593337380) (lf 7674638249566820237332) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1567320846489043028) (lf 3375425)) (node (node (lf 14429708439) (lf 1466438) (lf 14429708439) (lf 14429708439)) (node (lf 68723570860085) (lf 122058944790596) (lf 68723570860085) (lf 68723570860085)) (lf 131956832239784) (lf 3539321)) (node (node (lf 122606218076303) (lf 130851011411976) (lf 122606218076303) (lf 122606218076303)) (lf 12953575601) (lf 16175177937) (lf 878304192522305566)) (node (node (lf 103915460010125) (lf 8191237151226128269324) (lf 103915460010125) (lf 103915460010125)) (lf 7449731143) (lf 1139548161054703804) (lf 1080971125033140276))) (node (node (node (lf 1155085) (lf 7084324429206577840156) (lf 1155085) (lf 1155085)) (node (lf 516135) (lf 107762474844186) (lf 516135) (lf 516135)) (lf 1144036915261587614) (lf 3244369)) (node (node (lf 101715094446217) (lf 1112503470323793988) (lf 101715094446217) (lf 101715094446217)) (node (lf 139101174472891) (lf 7674728336952530599984) (lf 139101174472891) (lf 139101174472891)) (lf 68727060930605) (lf 878288798956634136)) (node (node (lf 55528894341157) (lf 1062924286098456584) (lf 55528894341157) (lf 55528894341157)) (lf 1026937276696404162) (lf 2056419) (lf 878304193193394216)) (node (node (lf 131404458762415) (lf 8781316789903305113614) (lf 131404458762415) (lf 131404458762415)) (lf 16174948553) (lf 16980517057) (lf 900827140743299136))) (node (node (node (lf 1155209) (lf 936847137911209992) (lf 1155209) (lf 1155209)) (node (lf 9076653869361316282518) (lf 11006427172) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15369789637) (lf 3539297)) (node (node (lf 33537051025429) (lf 7674476113383164837896) (lf 33537051025429) (lf 33537051025429)) (node (lf 9298023808194401697948) (lf 8191291225207982391364) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 69826572574823) (lf 711654512359882780)) (node (node (lf 6912598055) (lf 7231790286609372577804) (lf 6912598055) (lf 6912598055)) (lf 1712329) (lf 16443547829) (lf 878307491996762156)) (node (node (lf 62126769446959) (lf 8781442890692871716878) (lf 62126769446959) (lf 62126769446959)) (lf 1098995421161226388) (lf 3211535) (lf 1080973874818842696)))) (node (node (node (node (lf 1335443) (lf 138551552344160) (lf 1335443) (lf 1335443)) (node (lf 12953460905) (lf 6936714443421567451156) (lf 12953460905) (lf 12953460905)) (lf 745499) (lf 3309873)) (node (node (lf 117110136316053) (lf 1112503467505221658) (lf 117110136316053) (lf 117110136316053)) (node (lf 855787295844221082) (lf 11811733552) (lf 855787295844221082) (lf 855787295844221082)) (lf 1108016365720846502) (lf 3441009)) (node (node (lf 52228882915343) (lf 90169080578056) (lf 52228882915343) (lf 52228882915343)) (lf 17114325167) (lf 1657386792662171696) (lf 1035935127148740636)) (node (node (lf 26941055082509) (lf 130851279847436) (lf 26941055082509) (lf 26941055082509)) (lf 14027432133) (lf 16980598971) (lf 1080971124630487086))) (node (node (node (lf 11208302727) (lf 131950724448368) (lf 11208302727) (lf 11208302727)) (node (lf 103916265447589) (lf 882786895523250196) (lf 103916265447589) (lf 103916265447589)) (lf 1826911) (lf 3522881)) (node (node (lf 1261038683667218452) (lf 15973376110) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 35738221977645) (lf 14898937926) (lf 35738221977645) (lf 35738221977645)) (lf 1925227) (lf 3391869)) (node (node (lf 1302681) (lf 7674638242969750470664) (lf 1302681) (lf 1302681)) (lf 1581245) (lf 1974481) (lf 963877533244899358)) (node (node (lf 846773498580074636) (lf 999876089399001100) (lf 846773498580074636) (lf 846773498580074636)) (lf 7449731087) (lf 14093884496544902398014) (lf 878307492936286266))) (node (node (node (lf 1171471) (lf 774704905868115996) (lf 1171471) (lf 1171471)) (node (lf 1564857) (lf 7674638252865355120666) (lf 1564857) (lf 1564857)) (lf 6913040483) (lf 3391829)) (node (node (lf 1515673) (lf 1071964475467087940) (lf 1515673) (lf 1515673)) (node (lf 103916399599773) (lf 936845484885590064) (lf 103916399599773) (lf 103916399599773)) (lf 13429788193594314358828) (lf 878307490654584856)) (node (node (lf 99517413531813) (lf 5460875833932270125068) (lf 99517413531813) (lf 99517413531813)) (lf 1468229558850879559) (lf 8389599349) (lf 107213658783784)) (node (node (lf 855780697969049742) (lf 6936714440123032567822) (lf 855780697969049742) (lf 855780697969049742)) (lf 14698586323) (lf 139654890127552) (lf 1026926277485690944))) (node (node (node (lf 1450121) (lf 12013633548) (lf 1450121) (lf 1450121)) (node (lf 4362543145) (lf 7231916400593078714404) (lf 4362543145) (lf 4362543145)) (lf 15906676933) (lf 3359079)) (node (node (lf 4093878299) (lf 6051171642093026263048) (lf 4093878299) (lf 4093878299)) (node (lf 4362592287) (lf 8781650085962545086532) (lf 4362592287) (lf 4362592287)) (lf 69826438291503) (lf 878296495806578716)) (node (node (lf 15503581351) (lf 6493947545257412608012) (lf 15503581351) (lf 15503581351)) (lf 181426532859982) (lf 1040503) (lf 1026915282369413164)) (node (node (lf 62126769446953) (lf 7674728318260832927758) (lf 62126769446953) (lf 62126769446953)) (lf 12618104422856248672278) (lf 3424537) (lf 116561319559252)))) (node (node (node (node (lf 106505) (lf 1080989264223535204) (lf 106505) (lf 106505)) (node (lf 434227) (lf 107762072190996) (lf 434227) (lf 434227)) (lf 14967070875) (lf 3359031)) (node (node (lf 954862087519248530) (lf 882803944261713956) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1126004372998078618) (lf 130853695766576) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16175128777) (lf 3391859)) (node (node (lf 10671579279) (lf 8707601867903835865096) (lf 10671579279) (lf 10671579279)) (lf 35738222010417) (lf 16175194349) (lf 1134992877333479452)) (node (node (lf 59926672416781) (lf 7674638245168773726220) (lf 59926672416781) (lf 59926672416781)) (lf 13758931085) (lf 8389615725) (lf 878304193998700596))) (node (node (node (lf 1122313) (lf 138551552344184) (lf 1122313) (lf 1122313)) (node (lf 134702859460757) (lf 8781532965983954173972) (lf 134702859460757) (lf 134702859460757)) (lf 52232909938719) (lf 3211591)) (node (node (lf 10268893333) (lf 1071953475719815216) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311917) (lf 129756331606096) (lf 68723839311917) (lf 68723839311917)) (lf 16040960235) (lf 3359103)) (node (node (lf 1581209) (lf 7231970428395444469768) (lf 1581209) (lf 1581209)) (lf 1614019) (lf 1007715) (lf 1035935127282958366)) (node (node (lf 1062952877763625100) (lf 8707800028486463782924) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 14966972559) (lf 17114816703) (lf 107214866743354))) (node (node (node (lf 11745353871) (lf 1112466082901360648) (lf 11745353871) (lf 11745353871)) (node (lf 1564851) (lf 882790194058133530) (lf 1564851) (lf 1564851)) (lf 1876069) (lf 3178845)) (node (node (lf 1270064576834273307) (lf 1062963873282097232) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 106115557138589) (lf 882808885755805756) (lf 106115557138589) (lf 106115557138589)) (lf 139104127590573) (lf 107212585041944)) (node (node (lf 810742502202319010) (lf 7231763265011608305676) (lf 810742502202319010) (lf 810742502202319010)) (lf 40136939708425) (lf 8389566565) (lf 1080971124227833896)) (node (node (lf 8781505959783715618958) (lf 103363622961166) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1744981) (lf 3547567) (lf 107215269593152))) (node (node (node (lf 10134659219) (lf 936847138179645452) (lf 10134659219) (lf 10134659219)) (node (lf 8120639513) (lf 7231970443788607258660) (lf 8120639513) (lf 8120639513)) (lf 15369543845) (lf 3506535)) (node (node (lf 4093878285) (lf 8707502788712033533960) (lf 4093878285) (lf 4093878285)) (node (lf 8523341883) (lf 1071971067906097222) (lf 8523341883) (lf 8523341883)) (lf 132507192058031) (lf 837755301926486044)) (node (node (lf 26940786647049) (lf 7674539165976971395084) (lf 26940786647049) (lf 26940786647049)) (lf 1925325) (lf 2023655) (lf 107213927415852)) (node (node (lf 11216124835161333661736) (lf 936826793187917838) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1108007568553951382) (lf 3195163) (lf 1135023667417153620)))) (node (node (node (node (lf 172045) (lf 1135032459752079460) (lf 172045) (lf 172045)) (node (lf 1466531) (lf 130851816718356) (lf 1466531) (lf 1466531)) (lf 8389402709) (lf 3522875)) (node (node (lf 5838675991) (lf 12013928496) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026781) (lf 122058407919676) (lf 35738222026781) (lf 35738222026781)) (lf 16175112361) (lf 3424633)) (node (node (lf 14966579351) (lf 9127378952) (lf 14966579351) (lf 14966579351)) (lf 1441187619047669808) (lf 16175194321) (lf 878294296917508126)) (node (node (lf 103915728511141) (lf 7231970430594467725324) (lf 103915728511141) (lf 103915728511141)) (lf 6376005711) (lf 16980598973) (lf 107214464090164))) (node (node (node (lf 900812294652502150) (lf 8855220865286147522584) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 9002857885867424759956) (lf 6493992588950267789338) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1144036915530088654) (lf 3244363)) (node (node (lf 10268893321) (lf 1071960077420576828) (lf 10268893321) (lf 10268893321)) (node (lf 68723570745373) (lf 7231970450385677025328) (lf 68723570745373) (lf 68723570745373)) (lf 16846282987) (lf 3473791)) (node (node (lf 1351717) (lf 7674728314962298044424) (lf 1351717) (lf 1351717)) (lf 1459221260487163973) (lf 2023669) (lf 1144021518340046878)) (node (node (lf 34637904994319) (lf 5682263785514463297550) (lf 34637904994319) (lf 34637904994319)) (lf 12396716473473078771784) (lf 9408965512754617893054) (lf 1080971125435793466))) (node (node (node (lf 11879440525) (lf 16577003528) (lf 11879440525) (lf 11879440525)) (node (lf 1564823) (lf 8781587012478017601562) (lf 1564823) (lf 1564823)) (lf 13134604257418382426148) (lf 3162463)) (node (node (lf 8043618172539944263818) (lf 76974940848136) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103915996946589) (lf 936856480001867844) (lf 103915996946589) (lf 103915996946589)) (lf 8855504637150434525356) (lf 1080971123154092056)) (node (node (lf 1026919682631073957) (lf 8707502790911056789516) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 14027399365) (lf 16980549861) (lf 878297596391964716)) (node (node (lf 35737416622125) (lf 7231916388498450808846) (lf 35737416622125) (lf 35737416622125)) (lf 14295916693) (lf 3260685) (lf 963880284506996808))) (node (node (node (lf 14161207443) (lf 1112518859728715788) (lf 14161207443) (lf 14161207443)) (node (lf 12953526441) (lf 8781532974780047196196) (lf 12953526441) (lf 12953526441)) (lf 1892455) (lf 3260781)) (node (node (lf 86322065875085) (lf 6493920521460625080328) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575611) (lf 8781650092559614853200) (lf 12953575611) (lf 12953575611)) (lf 8855513644349823500462) (lf 900827138327379996)) (node (node (lf 11342766217) (lf 7674584201973245181964) (lf 11342766217) (lf 11342766217)) (lf 1925327) (lf 1693419988264583224) (lf 878304193596047406)) (node (node (lf 12953460911) (lf 8707800029585975410702) (lf 12953460911) (lf 12953460911)) (lf 14295834777) (lf 3309861) (lf 1080981571400237142))))) (node (node (node (node (node (lf 1597575) (lf 126456924258400) (lf 1597575) (lf 1597575)) (node (lf 132503030833321) (lf 7674539170375017906196) (lf 132503030833321) (lf 132503030833321)) (lf 1794139) (lf 3457327)) (node (node (lf 46732801187861) (lf 936847138716516372) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665754) (lf 8781587017975575740452) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13208400242012120989734) (lf 3285391)) (node (node (lf 103914386137229) (lf 8707529810309797806088) (lf 103914386137229) (lf 103914386137229)) (lf 12819325087) (lf 62129856716849) (lf 1026906486276390940)) (node (node (lf 12416524425) (lf 114358605185036) (lf 12416524425) (lf 12416524425)) (lf 1794187) (lf 8389615675) (lf 1026916381881040942))) (node (node (node (lf 565285) (lf 126456924405862) (lf 565285) (lf 565285)) (node (lf 93091568025198314593337364) (lf 7231970434992514236436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1567305452923551772) (lf 3408193)) (node (node (lf 14429642887) (lf 13960110160) (lf 14429642887) (lf 14429642887)) (node (lf 33539064438813) (lf 129755526299716) (lf 33539064438813) (lf 33539064438813)) (lf 126459139653800) (lf 3187075)) (node (node (lf 8191210140077751713934) (lf 6936768480020026228744) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1581247) (lf 16175177905) (lf 878307491057238046)) (node (node (lf 130304812884133) (lf 8707745985290935238668) (lf 130304812884133) (lf 130304812884133)) (lf 5302181903) (lf 2089087) (lf 107214464286772))) (node (node (node (lf 147337511141389) (lf 774704904257503260) (lf 147337511141389) (lf 147337511141389)) (node (lf 516119) (lf 114359544709146) (lf 516119) (lf 516119)) (lf 9371950412022486253726) (lf 3260753)) (node (node (lf 10268876937) (lf 1112511166905303108) (lf 10268876937) (lf 10268876937)) (node (lf 103916399665325) (lf 8191237171017337569328) (lf 103916399665325) (lf 103916399665325)) (lf 68726792429613) (lf 878297595049787416)) (node (node (lf 10773348927599370633253) (lf 1071931485487415304) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 1026937276964839618) (lf 2056403) (lf 878307491728326696)) (node (node (lf 131403519221903) (lf 84671925010446) (lf 131403519221903) (lf 131403519221903)) (lf 1080978823360118984) (lf 17047716080) (lf 954870336271843392))) (node (node (node (lf 11879424137) (lf 1112503466297262088) (lf 11879424137) (lf 11879424137)) (node (lf 4362543157) (lf 114360215797796) (lf 4362543157) (lf 4362543157)) (lf 15369789605) (lf 3375461)) (node (node (lf 1946378261) (lf 8190984947447971807240) (lf 1946378261) (lf 1946378261)) (node (lf 1564735) (lf 8707800059272789360708) (lf 1564735) (lf 1564735)) (lf 62129856897071) (lf 878288799225069596)) (node (node (lf 11745435815) (lf 666609715362562060) (lf 11745435815) (lf 11745435815)) (lf 1646729) (lf 16443416757) (lf 900827139401121836)) (node (node (lf 35737416605737) (lf 7231970431693979353102) (lf 35737416605737) (lf 35737416605737)) (lf 1761367) (lf 3244303) (lf 109964249989192)))) (node (node (node (node (lf 1597587) (lf 139651063988320) (lf 1597587) (lf 1597587)) (node (lf 16174686377) (lf 738671707447132180) (lf 16174686377) (lf 16174686377)) (lf 6376087579) (lf 3326257)) (node (node (lf 117110136348821) (lf 12013830180) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126004373065261234) (lf 114361021104176) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 16175128805) (lf 3457393)) (node (node (lf 10551960982613777399830) (lf 7231862342004387381256) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 17114325151) (lf 1657386792661942320) (lf 1080971123422527516)) (node (node (lf 59926672416805) (lf 6936768482219049484300) (lf 59926672416805) (lf 59926672416805)) (lf 15906513101) (lf 17114816699) (lf 107214061633582))) (node (node (node (lf 10134610055) (lf 131954482544752) (lf 10134610055) (lf 10134610055)) (node (lf 101716973625493) (lf 7674728321559367811092) (lf 101716973625493) (lf 101716973625493)) (lf 69825498701911) (lf 3547567)) (node (node (lf 10330428896601853558792) (lf 882803945067020336) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738221977629) (lf 15838576710) (lf 35738221977629) (lf 35738221977629)) (lf 7449976939) (lf 3416479)) (node (node (lf 1581215) (lf 8191147077034557440008) (lf 1581215) (lf 1581215)) (lf 12953526449) (lf 1974449) (lf 107212987695134)) (node (node (lf 1062952877965025444) (lf 1062926485121712140) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 14966989007) (lf 14093884494345342271550) (lf 900827140340645946))) (node (node (node (lf 148439304486927) (lf 1080958476085887020) (lf 148439304486927) (lf 148439304486927)) (node (lf 1515687) (lf 7231970438291049119770) (lf 1515687) (lf 1515687)) (lf 15504023779) (lf 3359063)) (node (node (lf 1269787) (lf 1112519962998456388) (lf 1269787) (lf 1269787)) (node (lf 139100906021037) (lf 1062946276331012144) (lf 139100906021037) (lf 139100906021037)) (lf 139104396091621) (lf 900827138058944536)) (node (node (lf 125905692598437) (lf 5682236762817187397644) (lf 125905692598437) (lf 125905692598437)) (lf 1468229559387799623) (lf 8121131109) (lf 1026913083346157608)) (node (node (lf 1071961176731410598) (lf 7231862345302922264590) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 14698602707) (lf 17047617728) (lf 1026927930309902400))) (node (node (node (lf 1712265) (lf 16577036300) (lf 1712265) (lf 1712265)) (node (lf 4362543129) (lf 792723699068698660) (lf 4362543129) (lf 4362543129)) (lf 15906676901) (lf 3408231)) (node (node (lf 33537050976269) (lf 78074452492296) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523358271) (lf 8781713136357328388164) (lf 8523358271) (lf 8523358271)) (lf 61029808201775) (lf 783712106397941788)) (node (node (lf 8486285992611741450374) (lf 6936669403027247153164) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1695949) (lf 974951) (lf 1026927928967725100)) (node (node (lf 11215908654132681343016) (lf 8191237152325639897102) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 14967038163) (lf 3490073) (lf 1026937272601968724)))) (node (node (node (node (lf 172041) (lf 1080989267981631588) (lf 172041) (lf 172041)) (node (lf 483379) (lf 9932685332) (lf 483379) (lf 483379)) (lf 14698569883) (lf 3359035)) (node (node (lf 954862087519273109) (lf 1112496871106445348) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1548349) (lf 107764756545596) (lf 1548349) (lf 1548349)) (lf 16175128745) (lf 3252619)) (node (node (lf 12819095707) (lf 96766150443016) (lf 12819095707) (lf 12819095707)) (lf 11806208975238779568176) (lf 132507192107217) (lf 1135014318951071772)) (node (node (lf 59927477723173) (lf 8191147079233580695564) (lf 59927477723173) (lf 59927477723173)) (lf 15906480269) (lf 8389500989) (lf 878307492533633076))) (node (node (node (lf 40134926082057) (lf 139651063988344) (lf 40134926082057) (lf 40134926082057)) (node (lf 134702322458773) (lf 1071938082557181972) (lf 134702322458773) (lf 134702322458773)) (lf 69825364418591) (lf 3227975)) (node (node (lf 84122774184073) (lf 1112519961656279088) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723839311901) (lf 130855843250256) (lf 68723839311901) (lf 68723839311901)) (lf 15906726115) (lf 3383707)) (node (node (lf 105563720745112) (lf 846751501434454024) (lf 105563720745112) (lf 105563720745112)) (lf 1728707) (lf 1007667) (lf 1080971123556745246)) (node (node (lf 8707709976289488437388) (lf 8781587004781436207116) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 16040714383) (lf 17114718431) (lf 1026922978950807610))) (node (node (node (lf 7600842271574514024582) (lf 806234502379896840) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466535) (lf 7674728324857902694426) (lf 1466535) (lf 1466535)) (lf 64328745918533) (lf 3195229)) (node (node (lf 102815008792731) (lf 1112518864292118608) (lf 102815008792731) (lf 102815008792731)) (node (lf 139101174472885) (lf 8707746011679214305340) (lf 139101174472885) (lf 139101174472885)) (lf 139104127393965) (lf 1026904287253135384)) (node (node (lf 1026915284316102818) (lf 639588117598289932) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 44535120453641) (lf 8389566517) (lf 107213658980392)) (node (node (lf 1071961176664227982) (lf 107761669537806) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 5704818709) (lf 3383707) (lf 1135014321366990912))) (node (node (node (lf 10403094675) (lf 1112503466565697548) (lf 10403094675) (lf 10403094675)) (node (lf 12953526453) (lf 882795691616272420) (lf 12953526453) (lf 12953526453)) (lf 134706081079493) (lf 3539303)) (node (node (lf 10537361557) (lf 8781289765007005958152) (lf 10537361557) (lf 10537361557)) (node (lf 4228243487) (lf 1071978764487606342) (lf 4228243487) (lf 4228243487)) (lf 140203907735727) (lf 878304192388087836)) (node (node (lf 10920724719606218145828) (lf 8191048000041778364428) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1679499) (lf 2023639) (lf 1135014320024813612)) (node (node (lf 11879702701) (lf 999877188910628878) (lf 11879702701) (lf 11879702701)) (lf 14430150857) (lf 3359007) (lf 117660831187030)))) (node (node (node (node (lf 303117) (lf 1135032463510175844) (lf 303117) (lf 303117)) (node (lf 1466515) (lf 6936768486617095995412) (lf 1466515) (lf 1466515)) (lf 6510256157) (lf 3277117)) (node (node (lf 5838725143) (lf 16577331248) (lf 5838725143) (lf 5838725143)) (node (lf 68723839311931) (lf 129754989428796) (lf 68723839311931) (lf 68723839311931)) (lf 15369576617) (lf 3449251)) (node (node (lf 12819095695) (lf 114358336749576) (lf 12819095695) (lf 12819095695)) (lf 1441187618913452080) (lf 16175194289) (lf 878296495940796446)) (node (node (lf 130304007577765) (lf 846753700457709580) (lf 130304007577765) (lf 130304007577765)) (lf 7449747535) (lf 16980549869) (lf 1026919680415924276))) (node (node (node (lf 1155211) (lf 810731503863889944) (lf 1155211) (lf 1155211)) (node (lf 9002839869819446395028) (lf 6936714446720102334490) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1004422578034032798) (lf 3342667)) (node (node (lf 10268876937) (lf 107764152582212) (lf 10268876937) (lf 10268876937)) (node (lf 95509714830349899516968988) (lf 846773491667009584) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1941613) (lf 3539327)) (node (node (lf 29140078370853) (lf 8191237149027105013768) (lf 29140078370853) (lf 29140078370853)) (lf 8412670172896167502018) (lf 2056437) (lf 878296496611885096)) (node (node (lf 61026184060943) (lf 6051198666989325418510) (lf 61026184060943) (lf 61026184060943)) (lf 1513262256791076936) (lf 17114833137) (lf 107214866939962))) (node (node (node (lf 1171593) (lf 882803942382665736) (lf 1171593) (lf 1171593)) (node (lf 1368215) (lf 96768029491236) (lf 1368215) (lf 1368215)) (lf 13134604253569890156580) (lf 3318163)) (node (node (lf 8043618171440365453450) (lf 6493884492663606050824) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905971885) (lf 999906875724578884) (lf 139100905971885) (lf 139100905971885)) (lf 9298240007368015970476) (lf 107212585238552)) (node (node (lf 1368103) (lf 5682263784414951669772) (lf 1368103) (lf 1368103)) (lf 1646789) (lf 16980549845) (lf 810742500255236140)) (node (node (lf 62125695688749) (lf 7674638246268285353998) (lf 62125695688749) (lf 62125695688749)) (lf 16443416773) (lf 3293453) (lf 109964249792584))) (node (node (node (lf 1220629) (lf 1112485874513608718) (lf 1220629) (lf 1220629)) (node (lf 12953526425) (lf 936838887815823396) (lf 12953526425) (lf 12953526425)) (lf 61029808365639) (lf 3309933)) (node (node (lf 103914386186389) (lf 7231790284410349322248) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953575599) (lf 8781713142954398154832) (lf 12953575599) (lf 12953575599)) (lf 9372026984762365821102) (lf 954870333855924252)) (node (node (lf 97318121808009) (lf 8191093036038052151308) (lf 97318121808009) (lf 97318121808009)) (lf 1695883) (lf 206716307161144) (lf 878307492130979886)) (node (node (lf 132504104607919) (lf 6493947549655459119124) (lf 132504104607919) (lf 132504104607919)) (lf 14363033800) (lf 3375401) (lf 1135024766928781398))))))
set_option maxRecDepth 524288 in
private def p19714 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe9457e4b1b830e09922fac6a90be92c4e35d8a498d3a15e24fdc40509562cac25149f7895612a4227848c91af0cd41c683408bb71aa42ed48d5832a2a7a1a1c33506851a7e10d8b128d2b04bc2e7468781ea03b44bb41cb8b72072c27f429184360c1c148467d8e7e1d940f0875c8cf7086c14846718322262a1b4c9f707360da454d461f88ea05621b4c9f71762016c1b4460f8b2e132a306c69f0ce10da64fb83a307360da40908ab286d327dc02083a307360da430680f51365183607180f501da03cc4ba8a4912d10e66311860e86d3017c4fb839b06d20e6447286f512910e664fb839b07460e6400a89b2873327dc5da839b0d2a2ecc02081d90732187c46a88d7136a011c2ef865f0c1a18840f981f5037205c40ba8057150a0014018802f16361ba45dc461f93ee2ed41cd8bb3008207641cc83690b2e0054265867b0cfa1aa4343860b0c3e07cc0fa81b902e205d402b89fb12f92ed64fb839b07460da45da89f70d2a0c445cdc5b717352ee62c985b70a3617325d9c19315691a561d2839b06d22ecc57f453b8d2a14ea5dbc00502ad2ed64d986f515f517ee33185fa97671bd44db4bb187360e9c4ed49f793ee2a625d3c67b0d52190a4fbcba713ed2ebe296838d06b60f1a5b5c52d16d5194634f8650975b059c0e7428f84360a3a5d5c5b71753146c2e34ba78b2e2aba5d2c4bd097615225d1c0050366055a5cec33506c20d0a1d4caf715ea0ea45784af7873e0e7457b49f795322e7403589f7155515062a085450b492e764fb8b9d00de261400a891c974316dc27f46e78dce04bc37c4b9f8b6e173a5cec36915e61bd44d54b998b1a0a3a5cac3390a912e4e1ea842a8bc3188c2f049f793ee0e844ec49f793ee0e740908aac8caf1aa432b49fb800a2c6a4fbc3a1073e2e4c1ce839906d22e644fd89f913ee16dc265867b0d52182c221838507322e540f983111737146c2e74b999732017c49b801500b6267a5ccc36900be2e644a286f500b6238a5ccc05b172f00544c24b958372146c27f4b939532064c5574b91866a0e5423a834296370afc11081b302a9292603b841501b5111e2bb8573088d263e2bb857308791c6629084fe8e2b16dc22147118b3a16842a4470b87c2024a37ac5970de91c0e28d85d08deb066c07a84cb1636011a377c6150cb51ba6193833104c91b9610f821d00251b062e884f70b9519fe32f860c818b061c062803c823f046c08f82648c7f058c58046158cbe19fa222c39500951106222837b088117be1b083448af7160c2b684e90b550e1e10c808904f608f2146c63f06d909262f086230c95085e01f832d042e092407680eb131d0926021803f1491085e196828d025e04d40998377007e0dfc02087150d821b9437a809b042e0bcc19383870b861c442b5854d04ea15ec34c86a30d6e198c30a85ef049202c40af8035039a01cc37783c702c2059437484990e150e1e3728703070e0dfc221871908662a425c7c04116dd292652480f512d92d860e6816d09f51ad65b086b4971b17945c5c6a90cf52e2609f8a5e850f085c0688286970f085c1434b858c4a2e0e35b86b49703103c08680d28c631aa43184b7f8a3a0f1a5bec5f30bb12dee31b86970bcd185e31286b70c2e0a12309c69f0c252de6042822696ef1adc30b457f8ad615fa5bac30b03992dce0758a028597010c165829296df0bfc5b74b7188c61522500ca01044d2dbe0b381f903992db61bf837716d70d941e34b49842a154c5a44b69819604da5a4c56b04d62d22004c00916cf030c04841d7861a13dc0b381d696cb0c3427e4b4d807e2d325aec30916b9089e10a82268c9b1abc3264b6384320b5c13b85610479174e2b585ef0ba61a8c2be4b618d6e1a625a9c56b16a52d7e5a881788c071a443014b5d8086086c2c7829496b718a434ec69f0d392d660588b5796821a8a5aac4f703a10a36021821b05192d4e0bc857d16a3180c34886a0969f086413b823c969b134c0d94b4b84e615ac10a8553027e2d262be82251403184434d462d81d628022eac5d50c5917b634f85ec851b0bf414646738d2219ca308c6af0c21175e2eb861504912d1e31486018d3e1802336c6b70cd91a3e348868e966f162c2a4400180022cda5a2c367019600f2431c35310c52d0e2b884e70692121a5a0c5d30bdd2c5610d8b14967f086c2b9858f0a911d7e3af8141027e1e7a3afc76d02861d7a0e9c56f089a074a11dc219047508fe10c823e967b031c01e4b3b807e297c549819913012ce60cd8a88850b085c1424b158b1e2c5259bc3670079193e35b864e966b2394470835311c5074e1a4848483a3074412d81d2966704e40b74239843208e2149c21b0b1a0a4a598c55f0b492cbe197832504c92cb635e86078d22181a595c281162d2ca62ee86598d0e1962593c4b507152c9605f80908bfb197c2fe4b23837e0142319c6a70c652c8628284c8963f17642f1c6a70bc502e605c82648be71a9c2f94b1d8bea1aa42f24b1b8cfe197c2ef42478486091c18c46618cc6198258cc2e9042e0a6c14243c987920fb258bc57502d2099258ac30905292c4e184858f05212c461ca8342961f0bb418e4b0d8ae613e4585c16d09192c261fa80a108092c1e1028b05809206da581c267042a051415682249603113424141498292004a2bcc56b0af120fe133826f107d) (ReplayFast.packedGroup 6 0x18945c185aa9913049c3984113875a044a029c64b00a530a62a68c2896fb10346448b7d008d326e2c485ac847f09e42b28151047d2f9616981b2840f0e9c5f241ad87120ddc01f8279029a06b40da823b040e15942b084d8969f159c0478b4e8a5714ac2d184de993316ec0918442992f31143204c9583e209b40f94ad795ae06444d34c93964606fc304c60903e132460d2804a991f0a040c44c8d84be0622089c11300a1306e60d83bc822717a434484f280f701ec08980da991708c40aa4c8981d6034a594cb29008d321e224839d078508a61358228990b058c64145af85f616ba641c44d090932061cf8503078531161d38c4498ff0e341a14c7d873e0f025e6c46f072e06a45e64be58bc618cc5f280508a771134259853b0ae1311631985e30696013c1f38c44879311bc26d42438b46136a059c09f079102ae0598243015531ee2c185a898f30e541a045f381d217ca63bc0c7080931d634183fe98e705dc5a8857c98e301240d94c378452184434d8c3694f704fc53d46478c8e0efa637c159035d31b632f869a98d70e7c28383c0983330641e04c69874e0d2a633c5510af929860c9818f14c1317e0468c5e98cb0e840284c638a3612aa2f9c5f3170131862ed86430781174e13a80850ba5028e051801298bf159c11f4537970615b417c8c3b0a6e175a5a3c2eb03c205845a34c5d870a0dcc28a84d89807154c6014c5b8d3a1a32355cb770d5531661b3840298af0e141bd8c558aea15cc27d4c5381d2011a60bc1f306d219fc60b4c5180a6313e58e8b80989b2ef401e4b7f87622dfa625c4af073e18e2624c50907851c662db8718988f0b1c06f4c45821610fa621c409073a18ea620c59708552f162068bc4968f09b45a34c3f897e06c2270c54f0af1136e26d837509c102c6058844b0be317c43324b4782f22d1c18e4c3d813602c261dc2f90b5530e61a983be986f154c2be4c358b122e1a33dc2fd0cf530ce2c185aa8ba715442e980ac98630bbc18c4c2f85da0c621c3c2e1070d30b62b083868523035c1484c2b85da30a6138857d16b60c62613c5090cc530961d083c10c960142292c525181f0e3c1e3440f821a103c607804e984730643314c1d983a006c48c4c21819a02ec1324bc987662f2260fc0f70232030260ec35f152d2f0e5e186408c9717ac3254c1b8c72190255fc3a1157d306631b8644982f19241e04c15881a18ea55fc39b157e01844f44bcb82422f2a304c5e30c11304e001803c982312d427f4c0f8bd60a32602c565180930362c6867a97e70d7c5f94c0b872a2fc2604c4130715301e1d3804e86db18dc1b64c0582a608ea5eec36317b92fc61af8bf097db037c5f680da980709ac2be4c0184be073a5ffc6690b3111de23484770a912ff627886890bd12c862578b20963705f458d4bfb84f608f25fcc33b0f9d2fde1a0834308ca03220a5c14b00252fd623a834497330e4c5cc4bf387262fc61f0834097df00140ac43d387de0f4a5f6c3070c452fae1cb81a900952f761c98bdc80a70eac086805297d302442b380928973163414844b7897212dc2a44be78122024c2b3823a97cb0d340dc847d09f911e61c9847897bf0eac5ef4be3801a055a23cc47906852dee1a68b7b16152f86182862297bf04340274b1f963e2c2a5eec46d06852f6e2f285db008d2f662368bd786be2c425eac5d10b9e162c2de4bd38252015a5e8c3090b1e16f25b8c46b16e10df61b7837d09b92f3e1af834296470eb45914bcd896a144c26e4bcb876a110a064c3db07be152205cc0c901712e661f08b989613146c31f85b716112f262db843c978f030c2024bc581ce034a5e1c5e3009d2f062b183e49773158c23d4b9986c20d02584c38509f5122609d848896030d9c202453b8a7619ba57bc16103851c5607b80c08d7f186431346b788fa1abe1f3834e8c3b187435f46a981ee1aa2356c4150c7d035620680d4818301dc06d40b5816a0304132448988ce122422946a980ee024a353c18500791a5e2c78309051d1a460df8b0a8d0715dc584466387362ee20e5c3b7039518fe1d987148c5f15bc31f45718ade2c02242c56f0909121e2b78486890715bc24143ed8ae20fb21e4c571079115f62b5857c8b5b15b42d645af8ada16ba2d4c56d0b5116ae2b685aa845708541154225842a0892114c2150451188e10d8b9887530ea41cd8af68c3b18bc30e46058c5e18122f8c62f0be117ae31185ea8c771aa431d46538cc6194a335c6910cd514ee357853a8cd31abc356465f8d5e19a230cc6af0c3117de35b85f68c43197c31046378d2e18da31cc6a70c71197635386828c7b1a9c32e436d8c7a0db231dc63b06d918e631c836c96170e9c02845ef866a17ba222c03f088915ee17c857a81bb010c06e40d98086036206fc04301bd038602180e080af010402b483f84e220fa14ac21b052916f62b985bc81b7010c06d43d3866e0f4a025c03f00950d0619a8340847b086411e4b038aea2c2a246c575091915662ac8b0288a70ce4229433f866a0cfa1a3c335068d0d1619a834487eb15dc1fa4b11866a2c425dfc265018208bc04846898cbe1a22238c46508e215225dec02b005a09925ddc4af09e52ee61ab83c08853165c2144bb586ca100a5d9c3f30dd12ec60c18264965715742d24afd84ee09fc0484afb8b2e2bea1d4c3a90746)) (q (ReplayFast.packedGroup 6 0x2e9e5d38cd899df21bc43682648c5b03d43164ced82862d224fbcccf13ed294e07a80eb14a530e61cd8c388a4b0d942924ceb80ee03dc0484c8b8462322c0068b2499d311bc5db8ccc99cf166c2a4437d8a4e0df2672cccf005a27da671c30309fd338610c821d02a9333e2ba84a8997f0d946674b33843232fa018c031166531ce1398c7299bf01b4486442586d6109266ec5730b9d336e25785030995336625785030991335e20c854899ab113c2ae84aa99a711cc2b0815c889f12ac254844f08f5334665785ce999f14b425540ff846203fa191c3230b76173a11bc23707c615a2666c0c70d4d332e19680fb026d0b1617e82c50c4533261f98c58998f157423d4cc58afe1ad42d54cc387960fd2656c39f195933060968404831b06345404c9f8042327a65fc27704c932f60618101012132be27b84f9094932b625784f08ddf1bbc2664c9f80b6327a220c5770ae61102654c1930b2e133260ccc190695329e1968b9a993f006c6444c9b845a06ca644c05f11b931fe25783a50c71317e25783a50c7501e61ee807898a72d8425243d385762d2203cc07907a5114e28d84a4827704ec2294c4b8326165c61ac4af099530b61018c2b8ce61a8260fc2dd02b11a9e1b386a696cb103462543bd96ca0ef2600c25d18012fde1588b4897cb086410e81588473053413c82dd04712f865a8857e976311f42534b9586ce2cf25c7c231036502de05b807501510cf61ea833c96fb10ec2e5460f8326183a0bec17d091612a25b2cc4b0c812d860bd8bb08d0b12bc34284f30b4e110a599c48b166503fe03b80ff01212d7610c821d02b52d3e21d8400969b149c1e44b43873e287259dc35307812ce63218c86961300440aa4af78aee02941324a498aea1292410c4ff0b82084a207c23102b90eae1d5840e903b0d7c5fb481981d62df240ac54d185520461d98b08824f155409348038a9e15f20cdc19b18a51fe60ca8b388fdf05945a147cd84d632ba3dbc3a706991e7e17a8c9a8453154c1144525875e14921e9c41107a51ab608c86ac81ab039c06a44bb85aa2d3a16bc2d719590d1e1ca834684f709ec62f43878ac20e1a244c4bb09111e1e237876d86ce12aa3afc0bf0d511d3e5b284fa85130e6c1ab834c822f03ec144811701b11cc608c841501f6036a383c39d08920efa36bc33717291ae61af8b908c8f0e7c28183c08c3b0d7423a8c7e874710241d186388c2f105460f4427884e0e7432c86468c0f11b419f457b859e2f821c4c2f50b120a1430e85aa86ff0e5c025437787e610fa021c55500850c1621880b28597159c0468bfa842f059427385708407153c0d6c2730af9049e15c81450449010e263858705521662005c043024e2074005829705261edc0d6876d05360a8415387cd0f3e1c1c1018b4f185a206435d87ef0dae1a7413a8c66835b002c14b82170f9a206410186bb0d3a0b043a781ad19790b06139857e8407010c093881d00160a5c14987b70666080a10bc127103a002c14b821704162d3210bc127103a002c14b804305261edc14c879f053a1c1c61686d704de06b43a7821710420bd440a81ed063a18945c18ca6842f010c093881d00160a5c14987b70b8216fc3e68819102a0a6c1748299058209c43b6879f0d4a06b42ea874f03da0c72005c2170f9a002c4108b5d060907fe314869d0afd002e0058127103a085c2d381ff0f6e327c165875f041e173a0ffc589042e1f34177861703fd002e10b87cd00160c163db82e905822064352827119610b0640c822b84e215fa10bc333024e20742e08821042e1edc17a82030d72186461a812f026632a4398421780860b141494203824e20742e088210b8a205417a8589064e16ac10184e90f0d07fe17481ff0631002e093881d0086002c64f82cb0526163414a876d02b6168c1828b3b03ba1e1a093c8190a9a049c1608a490d61049e1c4859306ee049c10b87cd0b8613645ae87b7007e0a5c154822b0ed90b0609382170f9a20642a683890b260ddc2e184d9102a200c5ae87b70b0e00fc2cc8421098a1c1c3b682d904570ccc0d94217824e2d743db82e9053e30a440c41ff84e22062093c1270b26172a093c1ff024e1e1a0ffc8210b06010c0208b8f05fe1d3c10b81ff103207440e6854d04e6138c12f857d0d322e0c2d585a905f610b4644421785fe07f4101c38906fe01045b081d0824f20842c1859307120ddc01f837f03720be4093881509fe1364274857b0d721af430886190c0e1fe4101821703be1db41608be503660b640d887b70f3e0a5c383813d0aae2e1c073822a8407080c3b684c515751fe63a781e315ed049e17c85830086010440188190a9a20443a782730afa1a645c185ad085a10cc21787310ff20c040528126902320644088b13187520462768497102132f6601879e997702740564cb9806e05e2160cb5d1042327c40e803f036606c414b82c1058e04f43e6879f05de099c65bc557044a184431383188ebf07643e68b5d10420bbc3cf8267062e18a4309874f0ebe20625f2c03f04122f9265ac54d0af932ce2ab8226994f16241748041194e16ac3c384e303ee0742658c5d506311d7e139879f0ebe32be2a98224995b09dc655c56104751a4e2ea8692995303443834ca789d2162461d4ca58b0616b2651c3050529328618284fe993f010c1678292993b) (q (ReplayFast.packedGroup 6 0xcdc1bc84730922350c2a44cef8b36167c36b4b878ac208f230dc16103c633da2fdc0a107e90bce1798b87021e17ec30d4cbd82c207840bb46238c461a5c2e54c0d85d630a219fc38d067d068e0d1837e96cb11242048c1a884f11242048426964306544408b2096af063c0ba886a96ab09b469742878b0e0a1a592c27d02ce062248cc05516a922f623a8cfe81a7034c2f248ad86b611e2454c367094d222e2838d4a90d7141464940ad810202b45ab8c02844b09c461740a78aae0ac411240a3814e028a168c2d118190d1e1ea8346851b12bc1d6828c90af008443680691139092644e806d0491187e1ea85ee84932274694861f002a007c42b421d843a14bc44e421d90d6087412488a9031e223a435c4bf1a290876124818b043a0864435849d02b521ae124818b19c1095666d86151a490926297852d04920954435488190e219e212ac25704aa092c12c8065003a33ba438c5e3164521ae124801710b50926453889d0a3614044408d1510d632f469580e3020603dc45e88711116246402382490785087e10c821f16490b9610d8219065a0b92435c8ad1a2a12bc30786790dea34ac68a810101ee2d9443541ff83fe0c626a6c13d035d352e1d381bf0c110bde17b809b0bad35265458195130534f619b833507c934de19a837109be11ea5afccb504e62d7a1c4c4ed071133d62a8857899cf25c40738964994b12ac58b84a28c5b10cc316428785e60a1a088c42d022131fe21982fb1949004e37b86ff0e361c4c2a886b480171c2400580128df71bec37e801298e713a461d4c27953624d41ab8ad48d6b15e435a879e97ff12fc0d74bc98072129a503c5230b8d258e54d80f301da281a343c36f06e6110a316c687153904e609c815688a3114424640ef81de03c431640ef81de258a56bc16115ad2ece2ba84a696a310dc059495f8ae6171a416c2c116a233da0a5c82d105e052a077c0ef01e603b44af40ef81de18b25c9c42308421fb2560ccf70a9a2b0256bc55118e52b065a8857885fb0bf4147467b8b1a19ea55fcabf1596140c5624abf8a1214145744abd95ae064c0ca899c9457059c02a81d48d7f0bac35f4a1f807e302227bcb6519e9073e27b81ce926f0f9c2014927874e31a45bd83e7070a2f2248cc0eb1232011c00a8a1f032a2b041b38926923324641b3835f126e008449a49378bb6190c48c83510c8e0d7c2248a9d126e008456c893986662e6a49bc5db0c8624641af8a99184e006c55e4919802a12fc2248a9d12322afc03685d9081a0ccc5cd893918fe24da48cc9190a12176c32185dd0cb2176425f83b901d610341b48a2b08560f546904abf8bb6190c2ee86590bb203ac206892701962afc2028a2b1725287e07580470042005400e819515822af44938c0f143d2b060368d3c9457112454e8a9f15822d941e0801500420d442c98bab12722b64607801d14552b0654f85030a12164c5d98d3715812ece2248bfe82fb146c5cd840302fa2eca63bcc0718d210c41df4b19829a280235fc1dd16321afc18b4c0f87c231da28bc517181d118e2918462964f01041db8b2697ff2eac54e44db8aa6300c25bcbff0d35118e23184b70b3e11ac26d446389ba137c235846319cd151629f854508f5316e62d857c8a1f13a42d5850f0d1e1af20d5c4e70a1e1a34306869d090614c42be4107820e06aa126c25b049a062261ccc070c9630e2604cd39072a0ecc6044ba7974e32026a3c3af078d302619a8c09103934e61ba8d389a8b106420b847098b7316c28746ab8b0e16643558b8695ef050c5fb45478a8a151c1fa825f0919280613c8caa8637059c57b4241863e090418d417b8aa62804601403182f600c211bc473046d02de01580b6969b067c5a64cb584e632d260bc3b9182d14ee25f8c1688af115c29d4c5181ce31420aec475030a0d140ae82cb0079350e2d884fa9a83030c1f086a896f716dc1d984ff09f606e423e8b7a9a7f0dcc21f4cad8a0632b238cc3b30e3134f600a89189a770d7c2544d39897a207269bc593066614bc2e84b8d96422e343484b1f837e2c7a69ac35d16fd06360ca818c983f307c0ab41d58616075257bc30b15ed1826304805091af0d6c46b4b1d821a2f1458e8c0691af0f8446b434788aa0d1a699cc9f00e525be25785050c1d0f0e283839f0785258e4b180e712dd34c65f7803c9a5f079c18b4d2d896a2aa2611cc230511187e01088a10302187a68cc35f0809034e2fa80d29a2b345468c88a09a57086410f8b669a27105410d821f1a252e861d98ba09a5301a44364d27833e0604237815c9a33346400d885a9a4b192463e4cbd8432087c65e4d2398d6192c5914d218196101268fc0cb080534761fa84029a370f54580c0cb16013466032825704aa092c12c802119dd036610d821f01f2036268bc35f08f134564548bcf872611b45e74d1382320382632c6410bc63192688c69b0af9343e2de85c69a1b1e9414c87bc9a17135423d436b86d610aa431c3e118f1187e10e82190c3d217e431885f06ae22fa431c35910c506ae0d5837e93f716ec4fd4d098aca1522683ccdb0c2a19243314d0596ca19022f0c5e1008d340e23a8d0187c233fe1af834499fb1a6c2bc4cfb86a60d5c48d4cf988ea0d7c255460787260d7c3034cf784e605da67ac67919b133ce5318199130533c63b081430edd) (ReplayFast.packedGroup 6 0x1f9c09a86cf025e09d42bf87290d3210cc5c185ae82c30a1c3f587e506f215b40e1838306720cd43c084ff09d222dc45a8cef02c235f4251855d003611ec0c2893282c31f9c3f283350e9233540b08273027a04d430d812f0d9e17fc17b872883870a1c0ec821103fa08343f287810e92058416287af05e217043f584e90b1230ec59681c2850f1fa46fd87e70a9a0cb409a86cf0b521a645bb83810022001c007812f02661ca437d80db050e1a7c3d74e01883a1f6a6ffc6970f5d37f609a84029bf71fa43f587df0fce15342bc8699170631fc097872889a313446e84df98fe61f9c19d881a9bef053c23d4df5829e342a6f9c2190ac215226f8c509153537be15687629bdb15846c385ce9bd715ec3de4de98f4e0ab43ba47c38f860a6c3bc4de785de0ba43e14de586720cd4267847a9bc7023c69e4de1993e268a6efc6a50afd2bf60078afc96cf0cd419b800f16ce0f926eec08b1bb7157c69e4dd98abe361a6ebc1710022055419c833519e2157423d84cf0f4a04fc3b94dd58f4e050c40d4d259baa34944194dd589d213b44124b5384e6058c5a94dd3885a10cc217873b16261ffa20dc41b0c7524b61aa892c9ba3054c6ce4dcf80161c5a6e6c38306e2136460284de9b9712fc26d4c5b8a22316c25f84e30a8a16f26e4c16319ed266e281899a925b0d4c4964dc78aa630da6e2c8310f4a0ac43e9450f8a1e1d626b8cd791ae1370e40f87a105621f3a6e0cdc10982206c5a487a09b831e945a4882e9b7f1d845a4877480170044003800f001613043874d9d86720cd46ce4d0986720cdc10c8d089b7b1a5c6bc4dbb8eca0ac43b04d79975e35e26dcca8f037e276a6dbc3bb0a1535f619c8d7c986f09ac61b4b13866e02941fa46d386720cdc2bb854907ee15a2362c38106f2046422141d58db61b8c36a81d50dbd16a613a857c8aaf09d413787d48637155c2a687a683ab1534589858318fe1b146da86c703aa0c6c27186d3085e16a26dac4ed187527a619a89e706a627a26d9c58705d20a7c1424db1906a200c40f41d582ce07526d7cac508b22b426d6c271063a18a434e857d0a9a153c40f4b7d866e02945be83f49b5716ec2e54da9866a29c4537835314d936666ca87771b321dca6cacd95098a130c40f4da786720cd42a585550a9a11ec40d480188622002692c4e7105532f6272878a997704f425f847a981f1a942ea8294975f0ac414f8794852b09b4174829f05292dee174829f062d143e3a182b10e8d0be617c850e839f0c340e7455b8ab63492295c26d197906860d0852a9233080448c4b7984d22de2515c361181d22be13a8cba88a30ebc5d7428785560a1a0b5c16b08a1145e1d88516839307ec5154031839200c2399c857115d1a1628186848a770ee429d471f874e2dea22bc4af08ad05761b1815c8e3b1ccc3c741db8022055438e871f0e42076c3914cf199e21d443a181450e7d289e51387ec8da30cd419b808f0da13696404870f083e1fc21bbc38106f204741bb42bd857a1bb41558762857b0af415486f6971304cc38247338eea1e9c008875702aa076e0ed8b888e571ccc19d872a944f0cec4024a03902e0cec3f84965866a0cdc368c56707c9020e041879b01021b42074c0e901e22674072897081d3289c50180e912c9368e19a8b729b430cd40738a4486930d244124d9f83022a2a6cec56508f5174e39b86dd105e1fc43d2809b0ba535ee008855d1af533ce6798aa699c70bfc6714d9b86ca351a6ccc4c10edd365e0038135007936461b88d909b2b205c26388309a930cd45534ce79a922a9a5b9cb7319cd364e19a8a7714f20d5c4874d918266012a6c7c55f07c9362619a800706f236243bf4d8d866a2a8a27ac33909ea2c0a678ccf1027e05043d04d8b8d2e1efa5a2c0071689362602b8d5393ae354c5454d878ae6162c36b40a784ce029a6c2c7d50b8620da6c1c41d0e09360641a82b50fa935fe3aa81430f49293e0758a4e824b0494070c38101c135f60b4848c9af715840ac4b1983d6079c3f2849f0ea90a8e3d686f91ade0a8c58c87969af31e5c15287ac97f32fe43e34d779aee0a6c14f87769aef1d9415487d6854335dc3b282a10f2d35de14d82990ec135d66ba87610f520aa43ca4d759aea1d8c15c87c09aeb0a841528776985b30b43174b3b8a0e2cea6b9cc21050535c63eb87a905321f026b7c6f90f5a0aac3eb4d6d83262a3a2f8c5f10155038600780db059a03826b5c5b10b212fb609a840096e703c45b9441781c603bc20b8bec8ddf31e458883d508aa1bbc2154d698a0a06546494cb3810a32ca6b3cb5b1abd2c962c685a483f307e4592429583da0c5a06bc0d705292cae26a8b2a9acb159c2024d63809206c21dec39f07790c1e06b830705a1358616f8b189abf0bac18b4d5d84e20c745ad88029ab7058c0bc4533813e10c411282710c521a74328853298c33184023453387da14cc2be4d5984ea2d62179c0d105e532ce1348cb28107021c04186c89aaf15bc0b282f696b32d642be4d5589f605b427f434187260d025fecb23037e0eb45fe4d53837e2aa26a8c4af1561353e2bb840280a7014c6434d4b865a174268cc0c307c2346231cc4af0c71350e19685a30ba134be1248d298a123452381c32d0e053496043822685030a042014cff86e20de45b5417b84d605ea239c3830672)))) (q (q (ReplayFast.packedGroup 6 0x189c0eb86df01160f920e4c1d301120c6c09382710afa0b240e98089043a049c2b98339066a0cdc34d86a50c2217540e48563167e1524046813d014e0f943ca808b05d2075c36441c98d4a175434d86690d4219ac093827103a6022418d85bf008613d43d0823f0b3214d42c3845d0f2a14ac678876103ba1dec36081c9185e1c8a11fc459098e36fc295823f0f2914ae0708c0d0ef513d634d861104e20094113422b84561e9a164c1310809023629185448113074c04d8127011202343688a27083a1fcc138854d0afa1a643528b770baa36cc183858f05920a44617872a89df0b7463843078f620cec3dc41d78aae0c62046c1d303fe049c2df808903a609c42a6857d0d4a17540468d6506720cdc59f8306811b09c404d808d185e075a268c6ff06761c22044c1d3024e15cc684858f01120c1c0ff408d811a2592183c307047e1ed2183c4210dee08fe1748c2883ff05844054089824e15cc68485b10b6615940e9804303b207fc183808917f608fc16e875703ce1dd2183c80b03b20cdc20e87f3011e08fc201875707ea0784600878e83ff15cc68485810aca0ce419a800704e215340ff857d0d3619a42cc84bf08f60544296803d1a661014080896483ff15cc68485b3066e02242fd896507fd074e09385bf008620d4138857f0d361a9430885d503fe0c1c0e982010f81074e13885bf0ae60ce419b858f167e34242a585630f521fd42ad8b7903a61c5a183c5bf052e0c1c3e083090c450c1e14c8d7709a21ea20ffc09b043a16fc41a82710afe1a942ea869b0c221a642b98339066e207c19d87f503fe1ea42b38b3f0a921f042d98201052e0a741658717011e08f4159c2511a390806174831883ff09c42df85590eee07fc18c82eb05d21e4407087c083ff08541388297055e0a6438b87c10b1e038414887910e7607843ac84971052355c0e9c1310dc1049e10e809b024e1f5c6ec827b17f1049e3e5809b0faa010c10087cf09c21a6434d86110cd2049c15981fe824f19b43e7833b0f8e15342808339066e163c59f83090ace1e5c13581270eca03843bf81d30f9a050c22c874703ea166424b860b0b0a1f4420d816509de15c2100c7cb0a9a164c19c83370401074e14b828e8087087419c833703a61f2c3ea804304f61f5c2a682018af21a6c3088201167e158c20e87c684031f5c10082b3883a1f1c2108965011e1be2100c7ad0b0e1e5c6bc8dcb0f2e0ce419a8d79083a1f343e3813d1771010e0e987cb01361f5410e8339066e1f3c19d87c71bb21f5c28d84e10d361a8c3348b410566159c59f87ad00861d941058201052e35bc1658129011e08e436687270e8e00dc2ab8c3c85671f2c10e833b0f8e376427086a30cc21a6c30887d70ae61e5c0ff826b024e0c245e8876504160c1a100ca8908420b7437c41ff8f2e1eb46bc85870f9a116426d40e18b1e1a5c651891901c1075e159872a83a7087404d81d7101609c40e981ff0fda15442be86a50baa080213dc55d1b0d0806120831d052e0ba434b87b483ff202c1388339066e37642b1880d167e15343da857d16b62dea0e9c80b04e20874402833b0a9e1fb46ec8dad0afa091417682eb0d321cbc3c2866d16fa13d43fb81d3100d075e2df81d704da09c42ab82670eae20d436f87a703fe1efc14f82410c4e19a420e87f304f605340a887750086206a0ffc57306720cdc2c78b3f1a12159c6fc41d78b7e075c1208b0f063a0a5c17582e903fe1e44390877d056e163c14886f083ff026c2df81d704820c7417481ff0afe1a8c33082e7161e08742b986c104020c1c5e8872516fa123e0968402860f10b4225835306b224ac162c377041f2c6c5a241ff852e362a0ebc09b0c52183434e86010afe07fc04d881b06720cd40eb8827092e2c343ab852f0a4614b43c7852b168e0d646d741d7841e0d5464281d6841f356c0ebc757041e0cd4291852d193e075c3c7816519060d4c4968daf030a36a20ffc5bf0c521a742bf88350c02123c413849d0eae058c65c86df0262058621087128137026c0b081ff0f8a1f9c13885bf0fd20a1c162857f0d4a17541838729185e0a5c15882cb0f310c1e04d816103fe04b414342c58fd238043ef42b396fa0ffa143c4050f8a16fc3f48339066e0a1c158829f0f321ebc2b38b3e850f1f9c3e285bf0fd22054606872912321e020ffc7c50fd60bbc3f385cb04e207fc3f587e704e208741c0833706f20a1c16287db18ce1a6432782b3070e1e6414c87af060e110c394868316a21f72159c2970022001c00786fb055e0acc14e87990ece1ebc2b084d316490b1614b8011000e003c6ee82cb0df60abc3cc42878672004419b8007001e10142af8d4f0a9216343d78299053a1e646f186fa83bf1ca458987dc82c3026c2e78161013617420b0c16101361f143f38cdd06720cdc6c387110ac21e646ff81c38532009c5a4416181361f143f287e706720cd410c821b0a86215c3cc87af03ca07ac14c87810ece2c345a4813d1a16128a04dc2870b820a1c2e28011000e003c3f3816104321e6409a826b0d9e04bc09987290df6026c0564161850e1fac3f287e707060de40b081c30f0213fc27481e303be1d243b38d7d1ac21f8c3cc816518061a643368b83090614d463941c38fca0b140e187de82c31fac3ef87e502c2070c162c33909c6139458187e28387) (ReplayFast.packedGroup 6 0x17440408227100a10840998708844f02040458043028a15cc0d08339066e07742518d7d0b6215242b385d108b213046e087a504430aec099870e8103022c02181450ae6068419c833703ba128c6be85b10a92159c2a585d1026a20d440f86e10f52116461b808103ff04cc38b41dd8116010c25541d383a60d541a9894883a725141ac8af282a72c6c2554145828a022c021857301360dc419c833706f20f1c0a981a11bb21c445018a2707762a6c14c8697060d06861bc804306e20f1c045809b06720cd419b825904ae12ac251848d0b6e0fd40d08d1f10bd068604d88d106aa219401c840282a705142b9858b02f2022c021809b06721e843d2833b0f36376442b81e509462c343bd41458ae6162c0bc8153028a17043cb417986720cdc6f941538b821f520a2c08b013605146ec85c117f1051604d804301160ce412b85430b82300c3e587d317f21f3c350869b077634f43478611094601fc246822909c61164285408b8086022c0a981450b821f4a0a2c08b04f6086c02181530f7a15cc2c58d090f4a05142ae829906720cd468a8cbb1691054e0218145011609ec42b85730b1634242ae837106720cd41bc815303da07ac1e38d2902f21d846fa874282f3086c0bc829705322cac3b141798aba0ce419a8b49153604f42d1847a82a7054c04d8043028a022c13d821b0ae6162c684855d06e20de43cb87ad0aa609ac601869b078e1f2c30883bb11a20d544328179110e34f41eb87c682f3157419c8335000e01fc666822708f6135415041538b82022a0a2c08b04f6215c021809b04f6086c3df85730b1634243d3882f0aba0dc419c833506f217041e3880b0faa0eec0f681eb05322a6c3ab87750b4637da02ac05516e9049e01c8c8e81af20bc262877481a3088415c8dba814f298433e408b8116010c2e88221001e023e09a813301220724202408b8116029c047879d084204cc379408f8086029c2b98d090b6616c41968277180a023c2a38dfc814f022c02185730136034406b87971a12163c2d887ad028a023c6bb80a681af034404581270f4e022c06880d7024f010c2b98d090b62049c0a2c1111809049e2b98d090b1e010c04d808f014e0ad414f87628223093c13c89f681af022c0688043022236f406b814f040a1a5c3ca858717fe033a088c7a507060dc426f8761098a0ad454f40d1811603443cb80430f4a026c3d3831b04e215f435285d50d421a3c34c866d052e0ce419b80d709261e8c08885350b0e1e5459f85630f36165421186f3059a1d840f583170a2209141a9848482230a5c19c8335019e12fc2628761029e081423d85630f36108c6b186f281af1e9c3d283390e8612a40f68b0d011a1dea068c297008615cc04d838306e234242c0858f0b6a16c4053808f05ba374425f81a109522eb4068877f019e1e3a068c0d70faa1f4c3d687d10df2153417885990d561ac4068860d0e4e1fbc5be87c881af033c417882703ca139c54a40cf8a9a09c425b857c814f15cc68485b106722c346be80a70fa620bc3c6875503c20232053c5731a1216c46be8339161a163c053877f0f1e1df43a08c0f1969029e2b98d090b6235f405381e503c61d1a053c3390ae634242d8848d02be35f42d985b50b1e160419a80a70faa1d1c2a68cb504e62d7c56086a106b204f43478c5a814f02343df875704da0a5435f86290c561dd4300868f1ba205e425f83590a2102362a682711ace15f2045c0430ae60ce441888350f52342404587d70b6a16c4138808d052e029c5868d7d0f221d640f28d5f16b60b02053c297106a09c4418838306e220a40478dd1097e06842548bad0f2207942738d5f0d261432046c08d011e301413c84a8811f15941c183391a6e0544254408d8ae634242d887d70b1e1f044188339161a12346be8791049e079460282131aee2a22045c5731a12163c3e08565008620c441a833904ee022c14b823b180a04f40a887770eb212a415381e9161a1c5c3c884bb15ae1fd2045c0431062026c1b88379101a0f1c1dd8089865a2a6a021c5c30136074c093808905620a7c15b808b056a010c18982970b7e14040468baf0ec208ac2c783090d3e0a440708699019e1c8c3bd866d0bee078428784970f4605940478571093a370a047c4e3192604442de408d843a15cc19c8337011a029c2b3808f0596152411e85b3056502362b983351a12163c04681530ec5029e04d8a27060e107434f876901c21e0c0f0874b01ee08e2045c57306720cdc37986f70b1e2cfc684856709a102260e9812701120c6c04581ff04e2035c382879d1726051468886110cd2029c113859908b201fc40281c98ac634f20a2cb9304e208742b98339066e16042c385490f6a158c402857d17ee0514352876b0baa0c6407082eb0f09035e0e980890116035c21086f281af049c0e98089011607fc138857f0d36184418d80a7044e01fc210841d0dfe34f42b187090ab2116437684db0b0e1bdc0708c0d0de1022e0e980890636049c2b98339066e0b240e487a7042a099c04587bf0b1e2cfc2b1881b01ae0c6431486250c26029c2ac81430eea1d5c16680e1092e0a443c7882702621ce46ab86de81af0c242c7812705da035c39c408b84ce0ba42c3808b103607742cc8459196d07761338cb10d65022e174821d06720cd419b85630a92023409e80a70c22)) (q (ReplayFast.packedGroup 6 0x1bda0e1c00f0702074c1fd812d01b61a7c0ea81c31016107c38941c399ea1a64352864f0baa07740e186f30f2e1c8c14e82248387070c3e5841f0df1077639287b5060a1eca0eac79b0fe61ec40e187c683a70cdc2008137014a2d3c1fa416d8222162c2d24155822215cc2c58179006e0ce419b87110b420b8c42b8c9f03b2095c125829706e20ce419a836700e6324423d818902aa34a44534155905e1e940688b48822312fc2b981ea81a335fc40b40af86ce00da04dc6e7171210cc38d408f825e110a029c38106f216cc21e404380861f5c06887968087010c3d482ad0eed010e15a8dba806f026c02980370a5e023c26780431ba2157429683711a66012c1c38de30809010e01b80530a5e023c2ae852d093a37940088155013634cc0248042813700dc029849d1689010e01b80530a5e023c2ae8043066e2d9c0ee408f86e20de45b5804300a6026c04740ab8fae1f543a387970eca04fc0688b48811f003c04785ca8137014c0558d9d1ba2010c00385cb026a1a9c04d40ab8a4600de02185c703aa0e0c0e980530aba085458484a9006e02ac021800706f205b427f8111047a2e54057416d993e05b40e682ff0b9d08560e98ccf066a335425f81eb9a2a33ba0ebc13316cd074e0e980530156010c2e3855d0b9e28040eb41d3806e07540218185015f02bc2e7414b82962d2414c8dee82971e940f58760815f0dc41bc83c701373644699403783b2215c1b881d5070600dc26f8cef199e010c10685ce806f076442b81d500a6010c19c8337045202bc10a85651b3a333c254813d0a92160401b85c90426163458184e3013609cc6ef85d50c0a33dc0a582450fb21de43e18b54829709cc67b82451989026e41b87d50eea1efc6f3829b0b562e145aa403780a602bc10a856503b2215c19c8337008608a466785490b02367409e84a901360e0c0038379001e07f427f848d02be04d401e882d029620dc3c786df09d20be401b8353128d02be02180530452076442b81d501360e0c19c833706f202bc39f87570eb61d542b28ccf0952152411585c90eb207f426284ff0e8213a40e9422b8b021d540ec858d0e8a08ac0fe874d0e820eec17c422b85ea1cfc0ec833904261d1c58182710536138c64e831684530ce419a820d0b9215740c0847a815f0cd4008873f02aa1d5c3a18cd50eb20ae4057421583aa010c19a801102e2055466a85c683ab010c0ea85ce83c7078c0f6877e83ab014c0ea855d09aa37440ebc13502662d9c20241d58086171a0e9c37106f22dac11c40d781ae20d2057c7590eb61cfc3a187550b06131426d40ab80860cb42e7405586720cdc12c82630e21014e029852d06f2014c1b883c680a70854021809b06e20cd419b800f00a6164c2af80550156173c28085230a3614bc0e98c9f1a660f9406181010122012c6b0818b094e11f40578d51099607541ac89f515ea2ff456641d59256251c44088f2815f0d541a9891e8157014c021838306f217142558081052213fa02ac29500aa00d40eb821500a6157c0218339066a0cdc003800f0a9216042c681d50b9e33bc388851b0a5e327c1f2807f018a2cf40638ccd17ce125c201823b160e07441158de7107e08a427086990d462e0c5a080af162610b42d680ab0dc502be1c0833706f2110c057809907e908a66f4824e815f138434c86a317062d0411480af0b561b1c27686da84571f543d68797054205ea0eac21500a6157c19b833503aa0f9202ac04307060de410e84ab010200e427f885703b2095c12c804307020cdc1bc80550455075e10a80530abe0cd419b81d707c90a562ba8bc91a9d0a4664f8b6e83af014c1b8800f0522075c2e284ab041a04d409980911ac2012c69941d781360a4403f804310361f3c138857f0d461a945a085d501861b6440d87cf04e2208c17785cf0156075c291851b06b20d5401b831d193e074c57a89f5032621aa148c07f103600d40ea87cf04e215fc3518b410156031c36c41d580a6003c2e284ab0072061416b81330121014e0ea80430136171c2e585010422146c64f805284f320dc41187ab19da1d6a134c267101e200439e426784ce1cbc217872c84cf10cc21b87f680a70e041bc800f025e0cb4099844301b62a745448a9b06a627a456d8a51037e014a114c6e304521cf2127c827106e1e3c1c487be847f1d5c0bd874284732bfc1a98af88457110c68e41d58086026c1c0833706f2171c2e5812f026a110c20183f50132075440686e1106a207c41c8dd304ea153c5ac835906aa2bc20eac38106f2010c09784430266003c06d8311052e08ac03281d51b0a202c39c862d0e2508ae04d85230b2e074a0eac3310422087401a805f1b2e125c2a6833707020de4021812f088604d420183f5013235640ea421580860cdc0eecc7503430e041bc8cc1088505162bb83fe810312ac6be84a28087020402181450117174409a84048103022c1c1804306e2051426c857301360ce419b8379078e17440d08303193e077413e8135094632945868d7d09c616c42a4854b0ace02040e98403006a0294115880b10121e743c2872f0daa15ac2bc821504d61a6435082f70d1e142c2868353037627e2115c22b105e1e9c39c86df1b6e09a461e85ed0d1908ae2bc86a10d461a3c5a08db70dba1cdc114c2751879089e40d8d590db102060a280430116) (q (ReplayFast.packedGroup 6 0x2c6c6422580160cd448d41db83b6353a0ffc3490ff9076e19a83370a7a0f94088800b11820dc41bc80c7078e21841ab88c4835305640688a768297052c37041118fca002c1c1833506f215d42b98c550fc61fac053c4e5119d027600583351a5e230a01bc4491871002e00581fe802707843c6400b8026002c28d8037078a044404e852f0a46327c25082250022172c5e883670472076c0e98049020a07440ab81a9014d076e0098131015d0446009800b006e04442e5800b0a5e0f142918c9f0a361284112801106ce08e402480f9020a055c34f81a903a2029e54480a7153d044604e8013006e002c2e581db025a04420edc38106f210fc1fd8136813b002c00980370b9615cc1e2852306ce08e424a83f70a5e0ff464f851b09420d4410e850107020dc419c8011066e001c00781d102de027409b810b03b60f8c59f86d701be16cc1d4824b192208f41278263803623ba11ecc9f03a22a6c55b8db9047a1bc2125cc9f004e0ea41258263003623b2131c24f150a290c54384af0755093e5e183c08497006c48941db8016004c2e58137061e15cc69e89650a7e0a0c2de837704c90276112838100220de4094804901f20414080843f02ae1a7c4b2809d03b633c44e68a3f021a2a7211ec00b00261e4415b877e844b07fc24d803683ff004c00585d083ab1d546e488248353002c0098d770f5a1f0415a8762813b002c0098d70801706a40ea800b006e0f141fe84a106a2170c108821d0a020c441c083710022001c1bc800f092a148c64f8133013a012c0c583f7087a04bc1938331065a09a40548a9d03fe09940b781b904962bea0ffc00b006e06a41fb85c3025e09a41c08379087a0d9c00d8868813b002c01b83c50479002e09981a9006e0ff400981d50b8e0ce419b800f0016158c0e48b3f01222bf404e8c05057a0d9c60e409d87060ce416982311a6d002e0098371035200dc1fe83f703aa171c1c184d900160cb454f809d0e021c4c361854d0b521a8c5a082250d3e1bdc15281ff0de508961c0800f0d2e037a04eca9f07020ce419b800f0576027406f8b3f0ace10843ce409d953e0aac34f84210f69002e0d4803707fa0fdc00981d50b8e0e04007814b001604bc19680db0d3e089426088090ffa1ef439b809d0b0e0aac21882f2844b002c2108804842b082416c8c7083ab004c41a80370352004c1fe86e104ea15fc00981a9006e0ff437083f70ffe1a8c5a081d50f5207fe4b2807f115d0756009803703520fdc3ff83fd0dc202740ff80ad84ea02b20a1c1431b8d06a60098133015d055637f80830d860214379414b8dba130436c411188022d3c58940af815e1fd438b841f101902be5c98d830dfd004e0098365006d013e3e8829d0f75004e088804f0b9e004c01b833900220cdc10e84a1093602bc17182e1183e1c446788890815f00dc24d84a1009e004c0888381066e0de4057823900920404098812901f2376c200844307ea0a4c1288b8703aa0f5c0aa404f8266004e088838106e20cdc1bc814b0096013c2bb801309a6173c097844319de024e12c83f48027003c01b814b00ca013c1fd83f7012601a41b8804b02220e041bc81a9044a085422180db026e0b6c5b1867b0b8a369400982630a12020c51d4215844a04441b8814b009601a4027803707f60fdc0d4800f012615dc0c5805b06a2164c19c8337025e2c4c2e786c50a020874250849b092a114c38884b9002600941c08379042a2d0c1e086430c822e2c61a8a37188a2712112c11106e2052c0258069009e00dc1fd83f70352003c049857707020ce419b8379044a1b14221812f0b9e087438884b912c6004a112c11106e2052c0258069009e00dc1fd83f7156606a60078093070210b458980db026e0c4404d82db16c6020c11285c51b4a08542848962809f00dc0a5806506e2012c0c5805b02220d442c9824f03520a44134839d02161a5428083c10c8619045c585e30a36006c02788f719b623d2148c38102220de421e814b00ca006c4904263803624ba0d4c38102220de421e814b00ca0dc402584d303521a541348263003212fc68a889b19dd098e25f8d1510d233ba127c14b00ca093600d891e8497305c61289e08297052c01b823d86ce08e62978d32829704440a5822b8666173a114c7d503ce1d5a112c9ff01da2a2210aca0901da2a7a0aac01102b208a46788a0c8297085401b41118b7e055408885730b1605e401b83710022052c01d849f02b6089411581d91a66093402580f9026204a46c882d11662174c1148df1153d08ae11281550ae6162c0bc8011006e052c24f815b00760dc41158a891a66093402580f91b220b44114422b8076083434b8c1d04530a843d68def0f29089601b814b007605542b98339066e08940ec88570e2108961b88d3303870414025414b8386052a10ac3671a65070e0aa85730b1605e40888b09036a33c419c8337111e1c420a5c1550ae6162c0bc8111161206d467885bf06721294586869703862a7c2e0821305421c74539814b0f59070e0aa83390b7e04442b9858b02f22c240da84a5161a33c42e08213014e297a0dac339066a331a0aac5bf02a905b61718c7082ab04442b9858b02aa05b402480af1a66076410288570dae35ec0da416d82aa17042b9858b02f200dc0b6855f038507760ee86f3053a1e520eec2af0532) (ReplayFast.packedGroup 6 0x1d5423e800b07060cd41bc827b19de13ec053875a8177002c19a88a08143002c2d18335117222ec677409b893600e2049c52d0471022e0f087d480a712bc44084c8807300e410e808b00a60e041bc898f19320b12029c0a101360e0404583790016263c01c821d066a014c049852f00e62f2c2d985bf0dae02ec06280e5802a24ea062c33500160d5c00f801d1b2608dc47f40bb80160cd44d080ad86ae2cd2049c00b066a00e4029808b01360e04007852f00e62f2c09085c3050e04c406186fd01b62dca029c00b00720cd4049805b0116026c05080390a02014c28d800b07020cd41bc8ae3128627cc1ab8c970cc5014e034803909c6016c28080ad0176169c2e185bf08760314257839f00d2002c1c0833506f21a142798b8b0d1219241e080531896309c082813707f202ba062c00b066a354a05dc0ad001612bc27184bf00b601a41c08379007214041b88335001e110c0d0812d025e04a45be804b0b26376c0c58091099635846e88679094e197423e8d531959028604d838101160de4005898f193200e410e8501066a2b7429785230a362b145538ae9074a12bc1bb820f0142016c4f68691037e1794089863b0b4e10343628a56815b0e041bc848f087d026e2968038811700e400583350116026c2968ae4813700e400583350a5a14bc291851b158a2a9c57480ad1346028402f8b45013627b2056c00b066a2b7402d89ed0d2217ac204828c8143002c19a893d002a268a045c08b07ce00e40058335066e001c1bc80a10a5e146c20183ff026a04c409680c304d225941f285bf17a214fc2de82e7061a015c6a98d890f221e3c0ee8c2881430cd400580390a362bb42918aa70a5e2b1c56f83e70702003c0508403127e04d4098812d01860d5c3e280db0dfa28c439487e70fbe29640728532811700e4280800b066a022c56f839b0a5e148c28d8ac7154e2bb4050893f06ae3062050c00b066a019402f8b45134a27bc04dc1711ad1022e01c800b066a11240458523154e12bc6408c430c85022e01c800b066a022c049c523154d022e01c852f010a112419b87f707ea02ec36a8b130e5e0e7462486430c82102431d863d096610e417d85ab0d761a74056880a810b002c19a851b1595014e005833512522b141ab8ac28027078c00987d2807300e41b8814506f20f1c02980850115014e02980391a42052a042c039066e021436b855d07fe101434180a113f60e041bc85cf088609fc1808ca4810b162c042408f9a4a1e346928cbd0f25021601c82250809014e01c8371066e0de43ed87e50222014c3f38551078e027436b83ff011e1a0c6c3858d085a1fac35a87ae80ab139457740538fce152c2bc869b0c9a1a8433587e50a96044401c87db0016015403f83d90a72014c03f87e70a7e152c2a1800b06720cdc007855d19de1c440bc87e1012a1e6422d845f0286130c09e8749160e1d9a02ac0550fca150c08880390fb6002c19a808f0aba33bc04287e1146628bc261850909561d9c1028a2080a7014c3f440858a7e05e43cc8087010a1bf409886ce80a710743ef403980160e0c1b8833500721f94029854b0abe158c2b383e30fd21f9c26c87e10f3209ac2be84c10d421a6c519866b0cd2118422d82230a6a1662029c1db00721f9402a809d0dae002c19a87df012637642c687eb0f5e026c0298ae5085e10cc0ef4053885a014c3cf83f90d761f9c367869d0159026e01c81db0fca015404e86d7012616343d78dd90fd633bc3ef84490f3e1aec34e809b00a60fe43f386cf015b09d42bf409b80160cd4575850904562b1a049c039011f1f7c3f484210dfa020609985d080ab0dc41bc83c68073002c19a803906e20de45b58add070601542af85630ba2136404084ab15c22eac1068adf15861124284880880ab015409a80c31bb6174202ac00b066a00e445f81db0dae0dc41bc8b6b07020ce419b800f0806015404987111bb2163461385cf062204cc09780df0886295456f80ed013501560058403066a00e445f8007168a1a9c0c38055018a072201cc37106f2023c1e38039015a2d140a540ad8956158c1fc81db0dae014c11389f704b604d45ea403986e20de404783c703b600e40a580ad19de053a056c37106f2023c1e38039015a052c1fc81db00160ce419a81d70dae08f4127847b0926060455f81fe847b0dc41bc808f078e00e40a581db03ae1b5c04082278b62089609a85ce83af157c0a7c1350ba102b6005833512820d5c573408f86e20de41e3800b066a2a8c04783570449024e0ed837106f20f1c0a586d706720cdc2e885c701262cfc2d980810a8e02b4254414b80160cd442f88c2815b083413e800b066a0cdc1fa825f0312053c0a88d75065a309a047c339066a001c01e8c590d4e061c056805508f612fc68a80c51a7901561bc81db07020cdc040809300aa0fd45cd85b7011d0156007825900aa37646ed8be70266173a049c337047a2eac04986d6815b001c01e83710496061c005803507060cd42a1854b0abe158c2b383e30ba2171c26c84a306062c5c04c8227015a28cc00e8065134d02b62e88371070613640a58d99042a02b41dd84c1101902b641787a5015a1c3a062c1db07c61b5c0038339066a3334062847b0b3617440eb8283865a3732127c38306f216c424984fa84970dc41bc83c7047108f62d88ba88473))))) (q (q (q (ReplayFast.packedGroup 6 0x2c19a84a519fe029c55f820503f61dd43b7875d09c230ac10b40a78072140423e8059014e129401d80e1097e0e0c008833706f213ec2d884fd0e9e16dc6ec85c102f2059c0fd8c210802074c1fa8251031231c40ad40a786e20de4092408d83ba0a8a02cc37106720cdc1bc8059011a029c06f80e10e2204965b5809c81c3002c1c1833506f2315446740df811a0ce419b850501be0cac66e82490e21037e0058339066a0cdc45887330e21029e005829700860e04007882f0ee60b7c17182cf0f4a1c3c06f8da102f50236005803906a20e0419c8335066e0de4280821d078a1c44462898f0a36231c467844908120ef202cc039014e352c2508059011a14bc042808b024a04a42978039094204f425f804304e204fc34c866d16ee2e0c07087510eb21d042b8815f048a073c619875a81c314040b1862f0906121c40f87890ede12c42648679074631ec6d9882301c21ee2092c0a71a960234297808500b200e425082970086206c3ab87d50eea18bc0b98dd50cee0b1c2ea82010f7d022e092808b0ead049609281298f9e30b43a3412582ca07841388751100630ac2b8408d80b200e40538d4b09420a5c0218129037204943ba87650eee19f4046412589c600e4250813d00160cd4105812d1aa6012401c85cb015e0ff40a08b15024a2f42096c20b187d04a601c8d4b078a050c2578501025a169c09484f28287002c19a839f074a2b72094c03906a2002c19a86890251050609e8297097e358c0a181410eb21bac210874c82871f5c37c84210f95050625f81411016058441a414184da04f409f86a50baa0c64120824705d205d43e086cb1b4e2d6209fcdb11b4e15f2096c0590b95044601c83c500160cd42978ac480b300e40538d4b09420f14280804300160cd410885c30a360444545831100160cd40968ae901ae192433f801f03e607d40ba8058825b0c4401c835100160cd427681f30cfe04a632486471545044614b877905a609e202cc00b066a26a44a180591aa5035e01c835100160cd432383c107362b8a067c2d30ba1029e005833514c6029c6cc829708fa12940a68dc1106a2d243d440a78a5e002c19a8a630022001c01c84a108fa029c0b7804300160e0419a8379001e055c0ac8c1f046208b40d282d304660b1c06f851b01ae033c2768d5300ae04442b988b10eb607843ec4111843a047a053c0390942010c1c08011001e06e4053815702b2307c11881a504660b1c06f80cf0a36035e0058335146a00744d440cf807214041a880d7073e033c63e40d780720f140058335145e00744d140cf866a0874280800b07060e0432186490bb61a245dd85a70b22368c36b804710e5029e01c83c50a0215bc1a8800b066a29dc4498a7914da146c1cd8a7d078211fc24086430c9219045c5867f0d1218cc66c8cdb03e632545dd85550b060bbc22f86671706175c2d683eb0695010e01c80110316010c02a80a7018a365425080bb82ae002c19a80d7152e062c1b8800b066a070c67940a78086062c02a847d00160cd405384a501762a9a062c00b1a9102ee05d80cf049200e401d800b06720cd419b80d7018a307206bc00b066a065c53140cf8176002c19a8d9e8177062c00583350326063c05d8b5d019e2a5a05dc00b06720cd419b889514ea225c38840a78086062c02a803900160cd4008821d09422a9c2df85c50a5e055c05380d70452079c05d87ce81af002c19c8335066e22c45368711032e2a2205dc00b0a9e0504055c203089a31b422f40a78086002c3a887570eb61d1c2a7844d04e20bbc2be86a10d4a19ac2ea845f032e063c18b405587060dc429184dc8087010c02a80a708de002c2d1859b0072126c0c58383066a0cdc1bc80bb16e209ec1298c55119e225c655813f1bae13943d540a7831600e41c183710097126c26f404380aa05c40c5800b06e20cd404d808700862c2405580a7019e174416a832b0095033e0058339066a0cdc062c8a30e2102ae055818b00aa05c4043809b08fa002c1c18339066a0cdc1bc882f03d2031413d84fb106e1394467871115b10316005833501ae2a7c564832b0ba102ae021818b00aa05c4043809b0072002c19a8297014e20bc0f480ab1b02035c4648ac908e607f457784e70f1d02ae0c5809b052e029c417805502e2021c23e800b07060cd41bc827b09f6031441b40a780aa010c09e816304e62f840c5809b00720d44005833502ee2c640f48abd1b221f4a021c18b0136015419c8335036a151423d8d9d0a96029c14b804305fa35d2053c0cf0156029a067c18b00160cd406b8a7b0f4d02ae0f481710316002c19a8b4b04e606b43d486a5098a175454f8ac906560c7c05540a7905e2d2c3d2408786720cd42a18ce108f501560c5803907060ce40538111013601542a18d37093e338202ac039093e029c0888339066a1d543ac8757098a015454f80cf08f636742b18743047e1d2c26d80870b0e1bac3a282c30ba1033e3aa81110eb2131402a8a9f00160cd4464818b00720dc458484731a122bbc2c084e7019e1d043a381fd05aa012e0258ce680ab002c19a875502221d6426288c900720ce419b82b905521d0c3a285651b3a2cfc23980550eb504460c5847d0072002c1c1833506f2126c0da849f19c21d5413d84fb0eb603162728aa8814f00e404d849f07060dc40c584df0176) (ReplayFast.packedGroup 6 0x1dc440984c30189004e00780070072002c1c18371066a0de40098491010e20943b880c5098a20a413d84fb0076010c0fe812c8087003c0098007007212443b88825018a1314042882880770e0c1bc84fb00160cd40478aa88027003c0098d990189004e007801102ae004c16b80428027003c008815700160cd46788a62801f33fc00583350026023401d8941002a269c024800f002e28ca01dc3350072023411c80130316001c00580110096016401d8509104a1264248801500a9016601c83510a06050c09f801f105e1e941e98c608077001c005833500b200ec00a89431252002c1c1833503ee112438c893e80b3002c19a80e480970cd411c8013000e002c02589a100b214240348ac280b300e400583350022209424c84910351012e19a8039011a08e4009800706a2002c008804b0c8218cc14487b711c223c402e89290a12209424c849100ab0564068890e809708e41cd83350072004c1a8800b07060ce4008833706f2191c1df83c101c2142404e804b00d22b2c02a85c709f61264388849118dd015600583350b6e1124563404b80160e0c19a89a9132207dc38c84491349004e11c804b002500ee01c835107360efc32086330699004e0098043065a06ca009c0c500160cd45508007011a004c01d804b8412010e10c8ded0ba100ee19a803906a2002c1c189290512308c31b8abf0c8a016c4ee871f0e0e2b1a009c39b000e00e41a8800b066a142461183c10c8218cc3db805b11e1001e01d801300720e0c1b880430a46004c003804b1b9a09dc2e8404b800e033c009c007043211f401d85a319de094c655852308de01546b084a4800f00ec0258013000e148c68a8cef02663372025c03b0a46020400940438096015201dc0070189004e009800f8072003c04a83fd0121004e003800b07060dc419a83370026220c4428a3319de148c26c846b07ca002c19a8883110a33bc0574013866a001c0058aa7066a0cdc291801300760f941c183710abe158c26c403b81060552009c523066a0cdc009859f07ca00e468a8d8707f62fb42e740138a46053a003c0390076126c01d84bf00860ce419a8007105e1dcc6e887a504d6300c34d8611002606d423d88310ac61fc402c8cb30ab61b74098870e80b320c43d282971b8a0aec1048b050e1d004e23e84bf0076001c41780430ee6374402c875502c61e9460186a10c061a645c1866d08aa04f45a481d50116164c26686810732024c3e98013053237aa049c47d062217040f988331a4a36d429a848281171e9441882211b89016624f8038800f00ec01c849f007611f4005838306e20cd41bc8059000e022c1b88379024a09ea045c4fb0259001e01d84bf00b2001c0fe81f7010b021c13d85ce800f076401d84bf00b206d409e855d08fa002c1c1833506f213f40038dd10412067404580850e82139c554408b870611f41bc84fd00160cd43ea87a70f1e139c0708ad9119a1b5c14c858d0f7d02160b18cf70bfe181433686a5180606b43bd853109ce120a003c011000e11f40b7803b097e01640da813d00861dd439f80870eba084c139816304f6139c30d8325065e1de407085ff04ca026429b4059808601640ec8085077217440fe82090eea1cfc3ae827302c606aa042c059008615bc23e800b07060cd4008800706f202742e385d10ae60cac0fe820909fa05bc3ba87770e7e1d745978cb504e6058c273869701321a64465876305e2175a02cc03b097e0ce419a805908f6158c67f803900160cd41b3808514da0064494408580160cd4284893d14f205d43ac874d083a1d2a02cc03b0072002c1c1833506f233fc04e8abf18aa11ca01dc47d00b200ec0428501094a14046cc84bf040a06bc2808d99040a00e40058383066a001c1bc800f029a022c04e8abf18aa13ec3a785b118a61b5c36985690ba20ff409780a88117366425f800b07020cd400785d1042a04d4048806b025e036c0748dce810b002c042882f102e153c226808b08be197c67e408b810a00ec6cc8059097e04f404581d9036e0124387883108422022045c03b010a20c402c808b0b2e2a22042c03b00b2010c01c800b066a0f14250808b0a36023404980a7106a207c3ac80ab0a9e2d4c56181111a0e0212055c00b066a1d640ba8943027e24f2049c039078a023428d808b094200ec02c8093014f165c005833515122a6c56c893501ae0054320899d00b621c44f34093801620d440f87590a9e02aa046c367007100ee053803b0117010c23e852f02521dca01dc0a700b211f40058383066a0de4049803b15b2146c27d85b7153a33fc4048449153500ee67f8093014e164c02c84bf008611f401c835101be00ec25085bf0b8a021404583690a760f0418a83130c8619245c5867f099613340f884b30c5e19b433986990d7a200c2d588368077010c01c800b105e205c3b9844d0a9e15e434c86a10cda19ac317857108be1d540b2813d007635843c68b0703f215ec04640df80160e0c19a8379118a2ba428d84fb0b62170434b81791a1a1f4a049c0a70b26010c06f8093027f00e41a8825481bf029c02c84bf008611f441788170ee61134252854f001635843d28c030d4219ac6a6845e814f002c1b8833506f2140405384e309ce037c096cb6b157d037e23e80df0253081425240df808611f43ae81fb0949029e23e85010086)) (q (ReplayFast.packedGroup 6 0xe6c0288375097a260c436886f103901464bc818f016606e402886090bd205c433f81f3062203045cd89a48183146c69d84f90b9d02ce28d8ba1131102ae284803712f2063c28d8449097e00dc05540a386e610442388b9c80bb18fc1c28ba080b30ee401b804d00e5012e00e88f88093237401bc065009200dc01280b2806f00dc50a801b11f501260248b9106a20162024c06900ca012c032804906ae017402d88ee80bb01241a88b1106ae0174236892280bb01241a88b1108aa0d5c02e8917006e00fc486890911f6216c42e818f09ee2c744928c091241017625f804906a20e54588835701f211140c581af122e11541ab8b8d10b6249442e805c80b31ae4024c0d100d2012400c8037002e282a024c04900ca245a024cd23021a0304051804901f211140328395073614241e086410bc6301c08580d9097e06bc42e881d08320162060c0370182298c0128a0a8183009c07440a38182028c5ec81108183028c01a804a8147028c0328bd91245028e032804a809301a405180c10092019435c80b3802e246a051c0c1009202cc05180651516035451e80191215035606a80e7113a00fc1af8c7907aa109c02d887f13c2278c604808313c9035658e889d007e2a4c548889f0106302454a40a38166012405140b38166034603280d100b6272a068c05b003223ba059c0c10166019400b8908816703040688bd9163a348c06a80e7163a1034691839b0165035601f8d1515762ae44558c0881a3030402480d1163a348c6968aa90a26036a068c0e7163a1034691839b154e02ce28483c1184a190c32081bb037a195c2fa8c150c662f1406a84b309621edc63484830cde19d430c8653050a02cc62040c1818200dc02486b914290306032803711f60064505404980ca00dc024404b806e0344024c01b004a23ea01bc065006e035c1a9835702520d5c1a9839717e2246a01bc0e100920404092812b096a144c00d80370c821c1c0258920806f178c1038c0706f60ecc08580c1124200dc484412b824a035c00d8922824b01240928bcd02560346068891a82572fcc092412998162502092c0d718162a9a088c01914d1038602d826300b6035c0248c0b11e227c400c8bcd139d035e032806901ad036e38f8aa481af302c67d80d70202302c695804901c2036c48b410f8c7e04bc5cd40e18a1230940dd80e112360e6c1e086410c661edc2b7847d18d2178c603810b0c8618c442c8811124200dc5b283e91212115c061833d0d510386284801b00320e6c1e086410c661edc23e85e3180e042c0808a63114612244088aa517be291406180770d5203045f483dd19ad035e60580d711de327c48d40d78036302c02d89d6815f165c212860e811f0ecc047404980ca012405780d701c2252a024c06900ca302c05780d701c225044988c9f009223d2057c0af01ae04360328924815f01a406b8c0b015e0d4c074c065123502be021805b181602bc4eb8027139502be4e986470c862e2c0418503189623bc0c280ae81bf05c444540d780d2035c60580df00b60d5c061804301d2006c4ee40e986ae020c3238643171612bc28180190c1e006c4e789c901fe279a06bc0d7181603a402d810d00d2006c564410d86ae31ac32085e30d22006c4f840e981ae2aea070c10100b60e5c0d180d717e2249448b88ef0092246a06bcbd901ad037e00d8aa881af04045f580d681b7006c54540d78036034600c8a62819f2f740d9815c818b069c20740bb86a6260a05bc513030a1e1a057c9d5015e271a047c413097a023a057c0fd034a322a053c9bb014e23aa055c1b1109d029e5ee89a881472f6454540a188aa187a04fc509133502761f980b681370ecc62b898e808712bc281839b0c8e020c6128b650c8619040e08c5f0bc618cc2058c0700860d2a04cc47518c5001e00380a2812b001c5934093800e1b92047c00707150236003814881170d8423c4087830a1db2014c029199902166278bde81073414323404987420122040c47d115101766a280599a722074145859d1ad501560c78052809f146c38f404b896a144c38f4037821a00da024c6910c962cea009c013169900ee0c0803a8087027c08785f90ca20fb201dc15702d6129201cc0f50851004e1db8513096a071c0cf81811041004612e83f4801f02e4201400b871a34d2003c0070022003c29185d0800f004400780070142004c3e8800b0432086c3d182990f75002e0038013100e003c005859f07020cd41bc8cef1b0e15dc4c7882b0ff610bc4634013801e12fc01c4011801e12fc0088013007315d40f5401380221704003882b001e12fc0f5800b07020cd41bc8577131e231c0978266802300441b88383001e170c26c8013001e12fc003803906720cdc2358491167e209c41487a30f76161c15284da802709dc1414011940e003e01c800f092a001c41380131052003c008880700761084386403b8b8620ac40388290a9a00e4250875304e615f434c8b8318fe04ac39a4011800e209c0098829001e00443b8820b007212843a987d1100e126c4098af70f461084277870c8027003c00380110ee2082c413803909421d4c139849b0b7e1714409882b04061a942ea801302da1c32009c7d105de30c418e804f03c215ec3c54011807212840058335154e00440c5809b0175003e0038039001e004c24f8499104a) (q (ReplayFast.packedGroup 6 0xa4024891a80570054007402980da012c0158d030052003c0108a8a805300ac01484bf009600dc0c280bf010200f405f83671a9e00a400780e90042012c45080831551020601b8029097e012c0c2802b017e020401ec363007a11d45db8b8f1a61020602f800f0042275a02ec23102060242021c36107c21c2c05685ef02a2304a015c00f008603c4025818500560d8c23a8bb300ba2274021800f01d603d44ff8a89030a032c0538c13022d0176021800f01e200ac02e804b001e00a40748475030a0d8c6318a1c80bb012c0158043001e11d45ce8373030a0d8c071805f01961a9c6098d3101d603d45db89bd188e2702021c02b009611d41b18185001e0e6c06586a7176e062c02385d90c66061404c403b832a011c2ee86590bbe185401d808080570124015800f01e22852015c00f00420284014800f013e03a40108aa9013e00a40078195008e17642f18c0702162c2c0dc804306a2012c06586a70056100c202805d1985010e00780210736010c050c01d1441027e007809f06a6017c00e89c2813f00a4007839b0086008402f89dc808714240ca8c608053012c02184751a0200a204cc8a908fa032c3578402805300a4007801d1435010e0148049154d00a60258029033e05fc674809e805302ac04f8099001e012c0c2846f018a02841a9804306a62a2c1a9800f00962a5c0c88029008e2c7c4eb40a18096003c050804900850286025846f030a0314007839b00922a2c28380a118c1010e07580f5148a010c54b409f8096022c007801d0092285204cc09f0156026455d40bb88ea06145d180ce8167061467c4099813e012c0c28363013102b61f080c7012d02ae045804a814f06141b380cb0d4e31340168329045a35ca04fc049154e012404f8aa88143064454b409f816e012a024c021001d010e05f80fe802f069c069400f802e012400780371272262200bc0370086003c0248521013e0d5c08880370e0e310c32084ad0bc6081c6038bdf06f6042c4b58715002d01261dc80370092013404f803500e5027e007804b006e21b446e886f010706140658367007a00ac029c36701962c040598cc30805012601b804392a200dc64f89830086012c23a8d01006e005e00b8960808700dc068403b814232a2007c037131a00ec0078061014e140c01b806d00a60124055809f015a00dc021808312aa253c01280de813f00dc08680ba80a701b40258181006e027c025847506be140c02980aa815b00dc021895a815700dc02188d8813f0d5c46e40539762308a007c03b001d01261dc80ac801f02ac025803707360ee406e835106ae0d4c007809f095e012459a89551322061434880cb00a603642f28c13157a269460a873112e1012606e835706a201240258475030a2ecc5f2834506860dcc1b7803701960f6c3538d3100562edc20183f51932326c5de400f806e012c1cd8d1510fa26644ae89a711d2141c3488475030a2e7406585e70bc60dbc1b986a70c6e19040168c87137222a464c86b7001d037601b80ab01ba03ec021895281f7191c32085e3006e1a444a840dd806e2664691895c815700dc0558357191102ae01b8c9f1306017c0258475014e191c3208633095e00dc04f839b06960f9c06e808312da04541af834301b20dbc055899681bb029c32386410c660e6c025834b07ce11d406e83b5024202aa06ec037014e027c25780dd01b221e206ec037014e027c02588dd184611f423a835f117a0d0c1b983750276191c3218b8b095e027c0418c4b01b221ec4bb8a9d0192045406bc0fb05160372055c35f1a7e0d0a053c037131500ee06b80a70a4e012c0cf846f0075029e05580a706ae00dc094812b006e02ee00d8954814f04a40808037017600dc053812b9a462602094cd170095037e30b894c815702ac00d804b1a2e037a092c393173904461cd85e50c6a190c63b40d38a2a090a060c0d3180d012e01b804b018225e2025c019009504361ab839b1846198c32085e30c662c2c603834b09d610c421a8c1a8097012c0608101806e01b446e40c1803e012c00a8cde80b3007447d404b8096016406040db80362372025c0270095029e01b895080b30084025c04b014e016206ccc431671029e025801f14bd01462cf846b0ba2171c18181528097029c00f8a63014e0144535804b002a036c5ee801d1a32284a025c0d900be005468c804a81b30364074c19507361a440df85e518ca176c5c58c49008e108466d40818b2e0dac37a4053895e141c01b839b12aa1a4402981bf111617a422a81710d12020427840a7814e037e01b8982814f029c0608019015700dc64440a78182014407480c100a200dc0558037014e006446c40a786be345401b80a71a460d5c47488550c0e0e4c23683db08c6148c0c580df0955029e01b8019014d03a601b89510736063c28480d7095e2c8c2f285e317161904265841b0785035e01b898c81ab2e2c32b85970c1e03cc1b5405180a2035406b80e100be007c4e740e1802a246a06bc05101ae035206dc01d122a2fcc47c40d781ae007c02f80d99a3200744df40d7803e005448640d580a200dc060801901a3012402f8950818300dc4bc405d8a360172028c0510182007c00e8d191415030600f8a6280a3014402c40b3819605f202cc0371301014602c8051006e260c055cbdd131501460558509006e) (ReplayFast.packedGroup 6 0xcb41b38b01015a31642e785d106460fbc2d080bd1636054c0538465089d01fe54d80f501bd00d6004805f00a6032c216803500fe0a5c19681d1156e36e40588505156902c64298851107a112c137866501621754123407f80a600244c38a9b01ea007403f40df95a62b4406f801d1449037e3fc805f13be185c526840d0bc20a3203fc19100be01fc0c88aff1472165c30b804714ba177420686591a3610aa06ec02114ad01fe02385d90bc6177c30a896f13fa1a4457940538012329c00486ad00a601fc084800900be0ecc2db809b81360e1431f812f173d026e06f80f901ba2da2029ca190012026c04c80ef113a014a077c00900f2026c1d980cb00be16dc077832d02062da410f809702462e9406f40ef8012185c065842d006a012c54d81b301e603bc6b6867081e704cc5cf40ef908e20ec2f8844a812f08d404b400980322f74004408181ea293a004c019002600240658367080a00bc29f855f0086343a008cac50d2227b2004c0cb002600240998367080610145ea83cb00210026065801306ce023420280b7010e02041f1833104760022076cad1001e2b3a00cc019002d03a60078a8c806300c454740e5801e264a06cc9eb15aa29542f985d9033502be6a7813519b9024e1b3818508ce12aa019c25904ae00cc049408d830a032c3538367000200140034019811a0064057408d80322ad201cc4030796363c0218bc102a500660468039003200da01cc08d00720356007801b1239023600c808d1545001e2028007080501f603e8b22811b00e4126408181862f1c20183dd011a0202021c5d10606171a01cc0650071001e1e5800680730064021803901aa036400780e48073010c00c808301aa00e406cc00f134100e62848195001e11242048c87003a007c01c8643145a29dc56a85db017e08c4675804701d6295206ac04301a3008404440438086261a066c07d0d21010e0108aa30033010c00c80af801e2aba043c5cf17aa0c3c09b40438106006402184490a120e7462486431716195c043800f15320e7462486431716003c2848105088a062c5eb8455174e133455885930e05021e6548347015d010e0418019010e010c044409d801e285a021c00f032a0e7402f8449003e31243218641003a176c2f1804701c6010c4e88a0f17be0f843af8a408087003c0218a168113003c4c24087803234640078985001e005400e89008033006455a403981ea2ca401c4019819a1ae4041809d019a021c00c8a66810f0d7c63c83db07aa2c44232845510c6219c48888651206021c0c7840901122a6c11180f308561bbc32d85fd0c42051c0f682be819b346404e80cd002a261a044c5930b2e02242e840cd91ca007448140c784a2033468e40ab82d2062412880aa8167128c255847d02d20d3c0938936813b019404e40a981aa179204ec0b3013a261a050c3db000e100a04ecb0107c200f204ac5b50b9d023600680fa8077142407a803a810f0cb438885d081072acc0078aac80fb17ac1464075817e017202bc09d08ee0492020c00f123900de0078aa08063003c561402f880a020c68f402981da26ca00bc0371519004e25f8d150026166c28984b5010e0edc62a80a10912167c2a4808d19c600c4198807d0dd1004e25a8513014211bc62e83c9097e00a468a808700262f3400b80ff076e0234671831118aa00c419886e9023e00bc099805700f606e45d48caf02e2010403a80ef020207bc30585db008e2612046c4bf00523454063859f0a2612d404383b718aa0284244859b0a9211bc00b80d10396004c0188bcd01b2023426b8095184203a2046c0ff006202340c18b6100fb047c017807d184202a2046c031076e2f8c5db8caf00ae2f4c08d8bbf082e213442288411086212c42482e903ca3572020c04116c200bc04640d98a26173a063c5130ba1028e20980a2817b15cc06c4043818e010a05bc5231a8502b605e8cc8810f02842378513010e02b40508bcd00e502b605b80a108de067c1be80ad0142349c2378513030229240cf8b4d16c604e45998cd3091212fc68a859b0a9202d41ee83f1080102de05080b7021902e60c280b9189904360508bcd022a01ca078c10d01d603c450241158142067c2898181042611bc6684111864e0cc40658c4c81530fc4054410d92ce039c4b94101813e264a07fca99151a06444c240fb87a2001e00383f481f3338c06f40ed92ea25a4628895881a7034c54d40e9879e0f34200409787c6025a06fcd55039a13fa025c04b15350376187830b09fd03662af8b3681a703d40798968809703d402540ad8a3207142dc8c10814302b400c80a081a31a5c650828e819f03e422240c581fa0dfa050c02901422472056c02914c9028603280a081570fd414040a180522f744c28021003e29da04fc01d144502761b083db0681026608e809c812303b45c0408387960f9201ec01f003a2842014c029179a00f2025c0ed12e900a60148bf3001e012c533405980ca265201ec059007902061598be680ef2224443854880b300a45f9800f00422a8a025c0271545012603b80f717cd00de0078a8e805300a400e8036805301240148bcd004e003c5334049801e25a40128bcf134500f600789868053003c0144037801e2862014cbd91545003e0078015005100ae0c084aa8053012c0158d0300520164007402b8056)))) (q (q (ReplayFast.packedGroup 6 0xb422080e7081a042c060400580260014026804500e50016003835f0026001c6a08005000e147c23a802a8027001c00183b31a26046420a8447143e003a003c51b000d00360378000800f004c032807900ca0d9401d80670112001c0618b7f06e6101420183dd07ea096403a800d0076019c02687f90042020402385d900f60062006ca5300422bac0428a5a800f01941b280670186040c04b806f0112001c2028403089e0f74027400786ca2db4061805d001a001a044c07100c901ee31985e307622dac1ba8c55074e2c2c0dc84fd09fe11f424585b9069e02d41f38bb480e70004039406580ca00ea03cc07906e6043a027c3f5018e323201dc03b00d6013c4c1407581ee01ea027c03b00d601bc06d403b800601dc01a80670c2e0004020804b007610341d383550a36013c49384ad06d9000e03b80028027004c1b2807480cf019c50a801d00ce00d4035898280cf006c033407780d2003a033c0671236008403b40798a3a366a03bc07700d6019c46e40778082019e033806f0069019e010806f0002019c00740038026000a03ac517002501960108034807b0d74236833e800b001401e405f800a01da02cc0051119015e0028a9a80ab001455a4053800a2862028c0051205012e0028a46808700145214041800a247a01dc005155500e600289da806f001455b4031800a29fa017c005159900b600288d2805300145384027800a299a011c0051131003e4c3800587720014004c06d00010016020802d004e0024011805b0009002600481d9077200bc0398027005e00c4002c6b9000a0d7c5888455001d004600880ce801f002400780290a12276402a8a6480630054044802f01aa003c550803f001207641af86b90066287c12982610312146c667402f80b600b60078b968047002401481d9097e008a014c00f155e00a406a8bd9006d00a60138d17001e2614007801f14c9009e06a803680470ee4001401981b22b7a008c4150232035c0d7400981d2010400a800f00d22612002c00f1561000e28d80188003000c000800300ca00240028d19001e25ec007802312cd00260028065130d00160018005000311d45ce836f001208740008363030a2ecc0518011005900160188005004e003c04f4027800200b40018bdd01620cb40028031017e040c07681370216003c5378a4b03322062002c00100060d8c0168009043a00140c2847517662e74051836f002332640534005800a003c0018bdd005a0194000805f031a00bc0588d1901e2011c00f8026800b00040018363005a002410e80cb1a9e00c40c286a708ea029c00283210246307c5b4400180060d8c0658011030a1a9c5fa8001000a0282008c00300be2f7403280090a0200a40178d19001e00e44d68957135e00444d840298006017c065802d00ca00bc68c8b0118b20f6c1fa80a5199600c44ca8959136e06fc0144039801e007c00e8a0e805b017c032802d151200bc01c80031a32012a01ccad300b2000c5ee8ad1095e002428086f4805b0024001806517ba1404016802f1a322c041ea8039001e267c4d789b112ae22044b74039953626dc4d58959136a25a40548690805b000c004821d0086003c0178d19005a0074514402d86c2032c6a78c59001e2f7401c8051030a1a9c23a808d022200b4454848d0a82172c21d813701c6011c2ec85e300762be459189f880a3003c01d801f1501010e0018bdd008a02ec018c0031a3200f2001c00300620194021404b801e0402021c04300060084072404380062a3a01cc19111a900d601b8aa2804f274401a8a828007019400140118742321c20486390c81000e008803700050046068800380ca000c291800880070024280802f00062b9c574805f095e268c4f681bf075a2c846b4845502e222a423e84f10d1617ac5914003805e2c040658c59079600844da8011136e009c4be89ab011a0334001840d1782185c4ba400380120d9c0658c590aee08740c281110d4e00b458083cb11522fbc246856707ca000c11785411b5602e2017c51b001100466f089588007032c353800300e900260328009002212fc68a802f06c20e4c1a184690682032c6a780c90b66166c2e3403590e21762017c009005e032c0048011097e345404c807906ce353c021859b16e2054c2dd83270b9d00460088089002200d400e809c805f032c1b38d4f005e150c0658367160202b401c4035945600d400480bf02060cb409b8123023a337410f8097014e2c6c1b3844e806b346401a8009017e012c02f83b30b6e03cc04d404b86ce014a01ac011001e002404c88a506ce2c0405783e30086113c5988b1b064e0252008c065151e00d40048011016e012a008c009002200d45ee8013136e017c4ac83ad10ee21d44d580510c2e026403c8975081a0d9c58083d507c6010c2c9859b08562dc42a48655012618cc059404386ce17440218b1b02210146065887710ea0d9c0568051005d004600880350012012c07185a3065a257c17285cd0b66015c025832d01c6022c08c8b68811703ac06e4011802202dc01a4011806a002400880bd011600f205ec0cb06ce02b46a7802f0a860142008ca9b032200d45cc80350026017c0108bdb002102c608c80cb199501fe2d381128097012c30b80d280232ba40088adc80a71a9c0c28ce4806b014c00480cb114e00d44ca88b300fe) (ReplayFast.packedGroup 4 0x12a00ec01100aa014c5ec80250069004600b800700161024041400b80fa004a004c0050012003c003c007001201a400b400780120764006800700360102004c06b000e006c0388005000601bc46f852511d2001447588e3019a00144758505095e06fc1d78407081a236c08c807f0885001e00584510016001c00c80690d720074009800900622d5c0174009801200740098395007e12fc0268033003e008c01480cd103a10340088042803f2d5c00b401d80322f6402a4019800a003a005c0350016000c002838f0722269c4d484af00e226440df85050032044c20685a712e20464343400b806a0d940028003001626a401a8525134e12bc1d78d4700e214044c881bf0032044c203840d0b4e110c08c89708033001406689a0801701ac01a400580420014005801908a200140704019802a001a005c0150082007400c80210016250446b89068017008400f88d7127e002c46b84af075a102431d85e5164601c4494401f801612bc1d6801d120a102431d85e5164601c447e40198042006448d400b802a002a00cc8ad003e2432009c003006d002e0018924800f0104002c06d0019000e003800b000e34640018009003a0054028400380ee000c007803f000e0e540478001000a01341af8bf118f22c4401983db07be119450f805f00b2)) (q (ReplayFast.packedGroup 3 0x4400189a913222684066840900122692009c01b000a2372006c00d000a262a008c00d000a262c008800500062632008c009000a261400580110812317c2f2800516462602008c007000a239c0088071132d00460028b570c3a25fa006c011001a00144c4400d8016004c002800d01b5004e21680051306002c00388ad06b614a4006846d197e00f425183db015500462928006801701c4003c01900d20044003801d002e0004004801300aa03140c580fd17d6041c00180c319d6012413b8041004e05d404385011925001e00580070105002e00f80170812002c02a401f8026005c591801d020e015c2f285f50122) (q (ReplayFast.packedGroup 1 0x4020800500b60054007400980c20012003c06f002a001a001c00312a1001e00188ee800b00e4001c00300d6001a001c00700de002c0098005001a) (ReplayFast.packedGroup 0 0x4031800500d6001c00140018012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19714 : (runProg 6 (evenMask 217) (s19714,get4 s19714 0) p19714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h21 h38 h46 h52 h72 h80 h85 h99 h108 h116 h128
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u128 (R u108 (R u80 Z2480 80) 108) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s19714 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4648,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u72 Z1237 72),Z7177,(R u72 Z1237 72),(R u72 Z1237 72)⟩,(R (R (R u108 Z2272 108) u112 112) u124 124),Z3510⟩,⟨⟨Z471,(R (R Z6182 u21 21) u85 85),Z471,Z471⟩,⟨(R u91 Z1428 91),(R Z7536 u99 99),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2613,Z3817⟩,⟨⟨(R u80 Z708 80),(R Z6755 u99 99),(R u80 Z708 80),(R u80 Z708 80)⟩,(R u91 Z1585 91),Z2859,Z4160⟩,⟨⟨(R u116 Z1028 116),(R (R Z6959 u21 21) u85 85),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u101 Z1898 101),Z3105,Z4384⟩⟩,⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4690,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1307,Z7228,Z1307,Z1307⟩,(R u46 Z2345 46),Z3603⟩,⟨⟨(R u91 Z548 91),(R (R Z6410 u21 21) u85 85),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1505,(R (R (R Z7588 u21 21) u85 85) u99 99),Z1505,Z1505⟩,(R u116 Z2692 116),Z3862⟩,⟨⟨(R u80 Z759 80),(R (R Z6813 u21 21) u85 85),(R u80 Z759 80),(R u80 Z759 80)⟩,(R u80 Z1635 80),(R u128 Z2894 128),Z4200⟩,⟨⟨Z1136,(R Z6992 u99 99),Z1136,Z1136⟩,(R u37 Z1962 37),(R u128 Z3197 128),Z4448⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z5088,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1363 27),(R Z7311 u99 99),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R Z2431 u112 112),Z3689⟩,⟨⟨(R u80 Z603 80),(R Z6536 u99 99),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1528,Z7641,Z1528,Z1528⟩,Z2764,Z4050⟩,⟨⟨Z896,Z6845,Z896,Z896⟩,(R Z1760 u66 66),(R u121 Z2932 121),Z4260⟩,⟨⟨Z1168,Z7042,Z1168,Z1168⟩,(R (R Z2034 u8 8) u38 38),(R u128 Z3294 128),Z4508⟩⟩,⟨⟨⟨(R u80 (R u72 Z387 72) 80),Z5992,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u91 Z1391 91),(R (R Z7490 u21 21) u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R Z2567 u52 52),Z3762⟩,⟨⟨Z670,Z6721,Z670,Z670⟩,⟨Z1545,(R Z7738 u99 99),Z1545,Z1545⟩,Z2805,Z4116⟩,⟨⟨(R u27 Z941 27),(R (R Z6904 u21 21) u85 85),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u108 Z1859 108),(R u121 Z2979 121),Z4320⟩,⟨⟨Z1206,Z7113,Z1206,Z1206⟩,(R u108 Z2158 108),Z3380,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4660 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u72 Z1241 72),Z7185,(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R u46 (R u37 Z2278 37) 46),Z3545⟩,⟨⟨Z497,Z6204,Z497,Z497⟩,⟨Z1476,(R (R Z7567 u21 21) u85 85),Z1476,Z1476⟩,(R u116 Z2621 116),Z3824⟩,⟨⟨(R Z722 u110 110),(R (R Z6766 u21 21) u85 85),(R Z722 u110 110),(R Z722 u110 110)⟩,(R u91 Z1592 91),Z2875,Z4168⟩,⟨⟨Z1036,(R (R Z6966 u21 21) u85 85),Z1036,Z1036⟩,(R u101 Z1903 101),(R u57 Z3118 57),Z4400⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4704,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1331,(R Z7239 u99 99),Z1331,Z1331⟩,(R u46 (R Z2353 u38 38) 46),Z3616⟩,⟨⟨Z560,(R (R Z6438 u21 21) u85 85),Z560,Z560⟩,⟨Z1509,(R (R Z7595 u21 21) u85 85),Z1509,Z1509⟩,(R (R u116 Z2698 116) u124 124),Z3868⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z6819,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,(R u80 Z1644 80),(R u128 Z2899 128),Z4216⟩,⟨⟨Z1140,Z6999,Z1140,Z1140⟩,(R u37 Z1972 37),(R Z3232 u64 64),Z4464⟩⟩,⟨⟨⟨(R u72 Z287 72),Z5096,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u27 Z1377 27),Z7332,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u46 Z2437 46),Z3694⟩,⟨⟨(R u80 Z608 80),Z6560,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1532,Z7649,Z1532,Z1532⟩,(R Z2776 u38 38),Z4072⟩,⟨⟨Z910,Z6860,Z910,Z910⟩,Z1773,(R u121 Z2945 121),Z4276⟩,⟨⟨Z1193,Z7058,Z1193,Z1193⟩,(R u57 Z2067 57),(R u128 (R Z3312 u124 124) 128),Z4524⟩⟩,⟨⟨⟨(R u80 (R u72 Z393 72) 80),Z6012,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u27 Z1397 27),(R (R Z7498 u21 21) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2573,Z3776⟩,⟨⟨Z679,Z6728,Z679,Z679⟩,⟨(R u27 Z1554 27),Z7746,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2815,Z4126⟩,⟨⟨(R u91 Z971 91),Z6909,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z1880 37),(R Z2998 u124 124),Z4336⟩,⟨⟨Z1214,(R Z7119 u99 99),Z1214,Z1214⟩,Z2181,Z3388,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4674,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u72 Z1247 72),Z7207,(R u72 Z1247 72),(R u72 Z1247 72)⟩,(R u101 Z2313 101),Z3564⟩,⟨⟨(R Z506 u66 66),(R (R Z6352 u21 21) u85 85),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1496,(R (R Z7573 u21 21) u85 85),Z1496,Z1496⟩,(R u116 Z2676 116),Z3830⟩,⟨⟨(R Z748 u16 16),Z6798,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1606,(R (R Z2885 u52 52) u64 64),(R Z4178 u124 124)⟩,⟨⟨Z1109,Z6972,Z1109,Z1109⟩,(R u101 Z1935 101),Z3155,Z4416⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4716,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1350,Z7252,Z1350,Z1350⟩,Z2389,Z3633⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z6456,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1513,(R (R (R Z7603 u21 21) u85 85) u99 99),Z1513,Z1513⟩,(R u37 Z2706 37),Z3876⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z6826,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,(R u128 (R u80 Z1651 80) 128),(R u57 Z2916 57),Z4230⟩,⟨⟨(R Z1144 u85 85),(R Z7007 u99 99),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u101 Z1987 101),(R u128 Z3239 128),Z4480⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),Z5538,(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨(R u91 Z1381 91),(R Z7344 u99 99),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u121 Z2529 121),Z3719⟩,⟨⟨Z621,(R Z6570 u99 99),Z621,Z621⟩,⟨Z1536,Z7664,Z1536,Z1536⟩,Z2792,Z4088⟩,⟨⟨Z924,(R (R Z6888 u21 21) u85 85),Z924,Z924⟩,Z1818,(R u57 Z2949 57),Z4292⟩,⟨⟨(R Z1197 u85 85),(R Z7086 u99 99),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u121 Z2106 121),(R u128 (R (R Z3316 u112 112) u124 124) 128),Z4536⟩⟩,⟨⟨⟨(R u80 (R u72 Z399 72) 80),Z6058,(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R u27 Z1401 27),Z7504,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u116 Z2581 116),Z3787⟩,⟨⟨(R u46 Z689 46),Z6738,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u27 Z1564 27),(R Z7771 u99 99),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2829,Z4136⟩,⟨⟨Z989,Z6922,Z989,Z989⟩,(R u101 Z1890 101),(R u57 (R u27 Z3015 27) 57),Z4352⟩,⟨⟨(R Z1224 u8 8),Z7134,(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u108 Z2200 108),Z3439,Z4608⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),(R Z4682 u124 124),(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7219 u21 21) u85 85),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u101 Z2322 101),Z3591⟩,⟨⟨Z512,Z6372,Z512,Z512⟩,⟨Z1501,(R (R (R Z7579 u21 21) u85 85) u99 99),Z1501,Z1501⟩,(R u116 Z2683 116),Z3858⟩,⟨⟨(R u80 Z754 80),(R (R Z6807 u21 21) u85 85),(R u80 Z754 80),(R u80 Z754 80)⟩,(R (R Z1629 u16 16) u64 64),Z2889,Z4186⟩,⟨⟨Z1114,Z6979,Z1114,Z1114⟩,Z1958,(R Z3180 u64 64),Z4432⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4732,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1354,Z7270,Z1354,Z1354⟩,Z2403,Z3661⟩,⟨⟨(R u80 Z596 80),Z6494,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1518,(R (R Z7624 u21 21) u85 85),Z1518,Z1518⟩,(R u101 Z2734 101),Z3882⟩,⟨⟨(R u65 Z859 65),Z6837,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2926 57),(R Z4244 u124 124)⟩,⟨⟨Z1148,Z7028,Z1148,Z1148⟩,Z2011,(R u128 Z3246 128),Z4492⟩⟩,⟨⟨⟨(R u72 Z380 72),(R (R Z5977 u21 21) u85 85),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1385 91),Z7357,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2560,Z3746⟩,⟨⟨Z665,Z6713,Z665,Z665⟩,⟨Z1540,Z7695,Z1540,Z1540⟩,Z2800,Z4100⟩,⟨⟨(R Z933 u66 66),Z6893,(R Z933 u66 66),(R Z933 u66 66)⟩,Z1831,(R u57 Z2955 57),Z4308⟩,⟨⟨Z1201,(R (R (R Z7098 u21 21) u85 85) u99 99),Z1201,Z1201⟩,(R Z2141 u44 44),Z3372,Z4552⟩⟩,⟨⟨⟨(R u65 Z441 65),Z6082,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1422 91),Z7523,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2586,Z3810⟩,⟨⟨(R u80 Z699 80),Z6750,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u27 Z1571 27),(R Z7794 u99 99),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2850,Z4148⟩,⟨⟨(R Z1014 u52 52),(R (R Z6946 u21 21) u85 85),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u101 Z1894 101),(R (R (R Z3073 u44 44) u52 52) u64 64),Z4368⟩,⟨⟨Z1232,(R Z7142 u99 99),Z1232,Z1232⟩,(R u108 Z2253 108),Z3463,Z4626⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4650 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1238,Z7178,Z1238,Z1238⟩,(R (R (R u108 Z2274 108) u112 112) u124 124),Z3512⟩,⟨⟨Z472,Z6194,Z472,Z472⟩,⟨(R Z1446 u124 124),(R Z7537 u99 99),(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R Z2616 u52 52),Z3818⟩,⟨⟨(R u80 Z709 80),Z6756,(R u80 Z709 80),(R u80 Z709 80)⟩,(R u91 Z1586 91),Z2862,(R Z4162 u112 112)⟩,⟨⟨(R u116 Z1030 116),(R (R Z6961 u21 21) u85 85),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u101 Z1899 101),(R u57 Z3106 57),Z4388⟩⟩,⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4692,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1324,(R Z7229 u99 99),Z1324,Z1324⟩,(R u46 Z2348 46),Z3613⟩,⟨⟨(R u91 Z554 91),(R (R Z6412 u21 21) u85 85),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1506,(R (R Z7589 u21 21) u85 85),Z1506,Z1506⟩,(R (R u116 Z2694 116) u124 124),Z3863⟩,⟨⟨(R u80 Z760 80),(R (R Z6815 u21 21) u85 85),(R u80 Z760 80),(R u80 Z760 80)⟩,(R u128 Z1636 128),(R u128 (R u116 Z2896 116) 128),Z4204⟩,⟨⟨Z1137,Z6993,Z1137,Z1137⟩,(R u37 Z1969 37),(R u128 Z3199 128),Z4452⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5090,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1365 27),Z7312,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R Z2432 u112 112),Z3690⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z6538,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1529,(R Z7643 u99 99),Z1529,Z1529⟩,Z2766,Z4052⟩,⟨⟨Z898,Z6846,Z898,Z898⟩,(R Z1761 u66 66),(R u121 Z2934 121),Z4264⟩,⟨⟨(R Z1170 u21 21),Z7043,(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R (R Z2035 u8 8) u38 38),(R u128 Z3299 128),Z4512⟩⟩,⟨⟨⟨(R u80 (R u72 Z388 72) 80),(R Z5994 u99 99),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1392 91),(R (R Z7491 u21 21) u85 85),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u116 Z2568 116),Z3763⟩,⟨⟨Z671,(R Z6722 u99 99),Z671,Z671⟩,⟨Z1546,(R Z7739 u99 99),Z1546,Z1546⟩,Z2806,Z4120⟩,⟨⟨(R u27 Z945 27),Z6906,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u116 Z1860 116),(R u121 Z2980 121),Z4324⟩,⟨⟨Z1208,Z7115,Z1208,Z1208⟩,(R u108 Z2159 108),Z3382,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4664 u112 112) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u72 Z1243 72),(R (R Z7202 u21 21) u85 85),(R u72 Z1243 72),(R u72 Z1243 72)⟩,(R u46 (R u37 Z2281 37) 46),Z3546⟩,⟨⟨Z498,Z6250,Z498,Z498⟩,⟨Z1483,(R (R Z7568 u21 21) u85 85),Z1483,Z1483⟩,(R u116 Z2627 116),Z3825⟩,⟨⟨Z724,Z6767,Z724,Z724⟩,(R u91 Z1596 91),(R (R Z2880 u52 52) u64 64),Z4170⟩,⟨⟨Z1095,(R (R Z6968 u21 21) u85 85),Z1095,Z1095⟩,(R u101 Z1904 101),(R u121 Z3132 121),Z4404⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4708,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1332,Z7246,Z1332,Z1332⟩,(R u46 (R Z2354 u38 38) 46),Z3617⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z6440 u21 21) u85 85),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1510,(R (R (R Z7597 u21 21) u85 85) u99 99),Z1510,Z1510⟩,(R (R u116 Z2699 116) u124 124),Z3873⟩,⟨⟨(R u80 Z806 80),(R Z6820 u99 99),(R u80 Z806 80),(R u80 Z806 80)⟩,(R u128 Z1647 128),(R u128 Z2900 128),Z4220⟩,⟨⟨Z1141,(R Z7001 u99 99),Z1141,Z1141⟩,(R u37 Z1973 37),(R Z3233 u64 64),Z4468⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5098,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u91 Z1378 91),(R Z7334 u99 99),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3696⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z6561,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1533,Z7650,Z1533,Z1533⟩,(R Z2777 u38 38),Z4076⟩,⟨⟨Z918,Z6881,Z918,Z918⟩,(R (R Z1787 u3 3) u33 33),Z2946,Z4280⟩,⟨⟨Z1194,(R (R Z7082 u21 21) u85 85),Z1194,Z1194⟩,(R u121 Z2093 121),(R u128 (R (R Z3313 u112 112) u124 124) 128),(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R u80 (R u72 Z394 72) 80),Z6038,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u27 Z1398 27),(R (R Z7499 u21 21) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u116 Z2578 116),Z3780⟩,⟨⟨(R u46 Z680 46),Z6729,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u27 Z1558 27),Z7760,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2819,Z4128⟩,⟨⟨(R u91 Z977 91),(R (R Z6919 u21 21) u85 85),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u37 Z1885 37),(R u57 (R u27 Z3003 27) 57),(R Z4344 u112 112)⟩,⟨⟨Z1216,(R Z7128 u99 99),Z1216,Z1216⟩,Z2188,Z3390,Z4588⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4676,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1249,Z7212,Z1249,Z1249⟩,(R u101 Z2316 101),Z3566⟩,⟨⟨(R Z507 u66 66),Z6361,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R Z1498 u85 85),(R (R Z7575 u21 21) u85 85),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u116 Z2677 116),Z3832⟩,⟨⟨(R u80 Z751 80),Z6801,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1608,(R u116 Z2886 116),(R Z4180 u124 124)⟩,⟨⟨Z1110,(R Z6973 u99 99),Z1110,Z1110⟩,(R u101 Z1937 101),Z3158,Z4420⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4720,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1351,Z7254,Z1351,Z1351⟩,Z2392,Z3642⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z6464,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1514,(R (R Z7607 u21 21) u85 85),Z1514,Z1514⟩,(R u37 Z2708 37),Z3879⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z6827,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,(R u128 (R u80 Z1652 80) 128),(R u57 Z2917 57),Z4232⟩,⟨⟨(R Z1145 u85 85),Z7011,(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u101 Z1998 101),(R u128 Z3240 128),Z4484⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z5568 u112 112),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1382 91),Z7350,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2537,Z3722⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z6572 u99 99),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1537,Z7665,Z1537,Z1537⟩,Z2794,Z4092⟩,⟨⟨Z927,Z6889,Z927,Z927⟩,Z1819,(R u57 Z2950 57),Z4296⟩,⟨⟨(R Z1198 u85 85),(R (R Z7095 u21 21) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2112,Z3337,Z4540⟩⟩,⟨⟨⟨(R u72 Z402 72),Z6064,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u27 Z1403 27),Z7509,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u116 Z2582 116),Z3789⟩,⟨⟨(R u46 Z690 46),(R Z6739 u99 99),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u27 Z1565 27),(R Z7773 u99 99),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2830,Z4140⟩,⟨⟨Z1000,(R Z6923 u99 99),Z1000,Z1000⟩,(R u101 Z1891 101),(R u121 (R u91 Z3038 91) 121),Z4356⟩,⟨⟨(R Z1225 u8 8),Z7135,(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u108 Z2203 108),Z3441,(R Z4612 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R Z4684 u124 124),(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7224 u21 21) u85 85),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u46 Z2332 46),Z3595⟩,⟨⟨(R u27 Z518 27),Z6384,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1502,(R (R Z7580 u21 21) u85 85),Z1502,Z1502⟩,(R u116 Z2685 116),Z3859⟩,⟨⟨(R u80 Z755 80),(R (R Z6808 u21 21) u85 85),(R u80 Z755 80),(R u80 Z755 80)⟩,(R (R Z1630 u16 16) u64 64),(R u128 (R u116 Z2890 116) 128),Z4188⟩,⟨⟨Z1115,Z6980,Z1115,Z1115⟩,(R u37 Z1959 37),(R u128 Z3186 128),Z4436⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4906,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1355,Z7284,Z1355,Z1355⟩,Z2427,Z3663⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z6496,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1519,(R (R Z7630 u21 21) u85 85),Z1519,Z1519⟩,(R u101 Z2738 101),Z3883⟩,⟨⟨(R u65 Z866 65),(R Z6839 u99 99),(R u65 Z866 65),(R u65 Z866 65)⟩,Z1726,(R u57 Z2929 57),Z4248⟩,⟨⟨Z1154,Z7034,Z1154,Z1154⟩,Z2028,(R u128 Z3247 128),Z4496⟩⟩,⟨⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5978 u21 21) u85 85),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1387 91),Z7359,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2562 u52 52),Z3747⟩,⟨⟨Z666,Z6715,Z666,Z666⟩,⟨Z1541,(R Z7703 u99 99),Z1541,Z1541⟩,Z2801,Z4104⟩,⟨⟨(R Z934 u66 66),Z6896,(R Z934 u66 66),(R Z934 u66 66)⟩,(R u108 Z1855 108),(R u57 Z2956 57),Z4312⟩,⟨⟨Z1202,(R (R Z7099 u21 21) u85 85),Z1202,Z1202⟩,(R u108 Z2145 108),Z3373,Z4556⟩⟩,⟨⟨⟨(R u65 Z443 65),Z6084,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1423 91),Z7528,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2592,Z3811⟩,⟨⟨(R u80 Z700 80),(R (R Z6751 u21 21) u85 85),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u27 Z1572 27),Z7809,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2853,Z4150⟩,⟨⟨(R u116 Z1019 116),(R Z6950 u99 99),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u101 Z1895 101),(R (R Z3075 u44 44) u64 64),Z4372⟩,⟨⟨(R u72 Z1233 72),(R Z7143 u99 99),(R u72 Z1233 72),(R u72 Z1233 72)⟩,(R u108 Z2258 108),Z3465,Z4632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4652 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u72 Z1239 72),(R Z7179 u99 99),(R u72 Z1239 72),(R u72 Z1239 72)⟩,(R (R (R u108 Z2275 108) u112 112) u124 124),Z3515⟩,⟨⟨Z475,Z6196,Z475,Z475⟩,⟨(R Z1469 u21 21),Z7543,(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R Z2618 u52 52),Z3820⟩,⟨⟨(R u80 Z711 80),Z6759,(R u80 Z711 80),(R u80 Z711 80)⟩,(R u91 Z1590 91),Z2863,(R Z4164 u112 112)⟩,⟨⟨(R u116 Z1031 116),(R (R (R Z6962 u21 21) u85 85) u99 99),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u101 Z1901 101),(R u57 Z3110 57),(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4696,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1329,Z7230,Z1329,Z1329⟩,(R u46 (R Z2350 u38 38) 46),Z3614⟩,⟨⟨(R u91 Z557 91),(R (R (R Z6414 u21 21) u85 85) u99 99),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1507,(R (R Z7592 u21 21) u85 85),Z1507,Z1507⟩,(R (R u116 Z2695 116) u124 124),Z3864⟩,⟨⟨Z765,(R (R Z6816 u21 21) u85 85),Z765,Z765⟩,(R u128 Z1641 128),(R u116 Z2897 116),Z4208⟩,⟨⟨Z1138,Z6996,Z1138,Z1138⟩,(R u37 Z1970 37),(R Z3209 u110 110),Z4456⟩⟩,⟨⟨⟨Z247,Z5091,Z247,Z247⟩,⟨(R u27 Z1371 27),(R (R Z7322 u21 21) u85 85),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R Z2433 u112 112),Z3691⟩,⟨⟨Z605,Z6540,Z605,Z605⟩,⟨Z1530,Z7644,Z1530,Z1530⟩,Z2768,Z4056⟩,⟨⟨Z901,(R Z6853 u99 99),Z901,Z901⟩,(R Z1762 u66 66),(R u121 Z2939 121),Z4268⟩,⟨⟨Z1183,Z7051,Z1183,Z1183⟩,(R u72 Z2056 72),(R u128 Z3305 128),Z4516⟩⟩,⟨⟨⟨(R u80 (R u72 Z390 72) 80),Z5998,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1393 91),(R (R (R Z7492 u21 21) u85 85) u99 99),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u116 Z2570 116),Z3764⟩,⟨⟨Z677,Z6723,Z677,Z677⟩,⟨Z1549,Z7743,Z1549,Z1549⟩,Z2811,Z4122⟩,⟨⟨(R u27 Z954 27),Z6907,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u116 (R u108 Z1861 108) 116),(R u121 Z2981 121),Z4328⟩,⟨⟨Z1210,Z7116,Z1210,Z1210⟩,(R Z2168 u110 110),Z3384,Z4576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4668 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u72 Z1244 72),Z7204,(R u72 Z1244 72),(R u72 Z1244 72)⟩,(R u46 (R u37 Z2285 37) 46),Z3550⟩,⟨⟨Z501,Z6264,Z501,Z501⟩,⟨(R Z1494 u85 85),(R (R (R Z7569 u21 21) u85 85) u99 99),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R Z2646 u99 99),Z3828⟩,⟨⟨Z739,(R (R Z6793 u21 21) u85 85),Z739,Z739⟩,(R u91 Z1597 91),(R (R Z2881 u52 52) u64 64),Z4172⟩,⟨⟨Z1107,(R (R Z6969 u21 21) u85 85),Z1107,Z1107⟩,(R u101 Z1932 101),(R u121 Z3138 121),Z4408⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4710 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1344,(R Z7248 u99 99),Z1344,Z1344⟩,Z2382,Z3619⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z6442 u21 21) u85 85),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1511,(R (R (R Z7600 u21 21) u85 85) u99 99),Z1511,Z1511⟩,Z2700,Z3874⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z6821,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,(R u128 (R u80 Z1648 80) 128),(R u128 (R u116 Z2902 116) 128),Z4224⟩,⟨⟨(R Z1142 u85 85),(R Z7004 u99 99),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u37 Z1974 37),(R Z3234 u64 64),Z4472⟩⟩,⟨⟨⟨Z300,(R Z5099 u124 124),Z300,Z300⟩,⟨(R u91 Z1379 91),Z7335,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u57 Z2490 57),Z3708⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z6562,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1534,(R Z7652 u99 99),Z1534,Z1534⟩,(R Z2779 u38 38),Z4080⟩,⟨⟨Z920,Z6884,Z920,Z920⟩,(R (R Z1788 u3 3) u33 33),(R u57 Z2947 57),(R Z4288 u112 112)⟩,⟨⟨(R Z1195 u85 85),Z7084,(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u121 Z2096 121),(R u128 (R Z3314 u112 112) 128),Z4530⟩⟩,⟨⟨⟨(R u80 (R u72 Z396 72) 80),(R (R Z6050 u21 21) u85 85),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u27 Z1399 27),Z7502,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u116 Z2579 116),Z3784⟩,⟨⟨(R u46 Z681 46),Z6734,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u27 Z1559 27),Z7761,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2824,Z4132⟩,⟨⟨(R u91 Z980 91),Z6920,(R u91 Z980 91),(R u91 Z980 91)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R u57 (R u27 Z3012 27) 57),Z4346⟩,⟨⟨Z1219,Z7129,Z1219,Z1219⟩,(R Z2193 u44 44),Z3434,(R Z4596 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4678,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7217 u21 21) u85 85),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u101 Z2317 101),Z3572⟩,⟨⟨(R Z510 u66 66),Z6362,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R Z1499 u85 85),(R (R Z7576 u21 21) u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u116 Z2679 116),Z3835⟩,⟨⟨(R u80 Z752 80),Z6803,(R u80 Z752 80),(R u80 Z752 80)⟩,Z1617,(R u128 Z2887 128),Z4182⟩,⟨⟨Z1111,Z6974,Z1111,Z1111⟩,(R u101 Z1938 101),(R u46 Z3166 46),Z4424⟩⟩,⟨⟨⟨Z141,(R Z4724 u124 124),Z141,Z141⟩,⟨Z1352,Z7255,Z1352,Z1352⟩,Z2395,Z3644⟩,⟨⟨(R u80 Z592 80),Z6485,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1515,(R (R Z7609 u21 21) u85 85),Z1515,Z1515⟩,(R u101 Z2729 101),Z3880⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z6829,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2923 57),Z4236⟩,⟨⟨(R Z1146 u85 85),Z7013,(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u101 Z1999 101),(R u128 Z3241 128),(R Z4488 u112 112)⟩⟩,⟨⟨⟨(R u72 Z334 72),Z5956,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1383 91),(R Z7353 u99 99),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2541,Z3742⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6618,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1538,(R Z7688 u99 99),Z1538,Z1538⟩,Z2797,(R Z4096 u112 112)⟩,⟨⟨(R Z930 u66 66),Z6891,(R Z930 u66 66),(R Z930 u66 66)⟩,Z1822,(R u57 Z2951 57),Z4300⟩,⟨⟨Z1199,(R (R Z7096 u21 21) u85 85),Z1199,Z1199⟩,Z2117,Z3339,(R Z4544 u124 124)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z6070,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1404 27),Z7512,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u116 Z2583 116),Z3791⟩,⟨⟨(R u46 Z691 46),Z6745,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u27 Z1566 27),(R Z7774 u99 99),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2839,Z4142⟩,⟨⟨Z1001,Z6924,Z1001,Z1001⟩,(R u101 Z1892 101),(R u121 (R u91 Z3040 91) 121),(R Z4360 u124 124)⟩,⟨⟨(R Z1227 u8 8),(R Z7137 u99 99),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R Z2222 u99 99),Z3443,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4686,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7225 u21 21) u85 85),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u46 Z2341 46),Z3596⟩,⟨⟨(R u27 Z522 27),(R (R Z6402 u21 21) u85 85),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1503,(R (R Z7583 u21 21) u85 85),Z1503,Z1503⟩,(R u116 Z2686 116),Z3860⟩,⟨⟨(R u80 Z757 80),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u80 Z757 80),(R u80 Z757 80)⟩,(R (R Z1631 u16 16) u64 64),(R u116 Z2891 116),Z4192⟩,⟨⟨Z1132,Z6982,Z1132,Z1132⟩,(R u37 Z1960 37),(R u128 Z3188 128),(R Z4444 u112 112)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4975,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1356,Z7308,Z1356,Z1356⟩,(R Z2429 u112 112),Z3665⟩,⟨⟨(R u108 Z600 108),Z6526,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1520,Z7633,Z1520,Z1520⟩,(R u101 Z2740 101),Z3884⟩,⟨⟨Z883,Z6840,Z883,Z883⟩,(R (R Z1733 u33 33) u38 38),(R u121 Z2930 121),Z4252⟩,⟨⟨Z1156,Z7037,Z1156,Z1156⟩,(R Z2032 u38 38),Z3263,Z4500⟩⟩,⟨⟨⟨(R u72 Z382 72),(R (R Z5980 u21 21) u85 85),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u91 Z1388 91),Z7375,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2563 u52 52),Z3750⟩,⟨⟨Z668,(R (R Z6718 u21 21) u85 85),Z668,Z668⟩,⟨Z1543,(R Z7733 u99 99),Z1543,Z1543⟩,Z2802,Z4108⟩,⟨⟨(R Z935 u66 66),Z6898,(R Z935 u66 66),(R Z935 u66 66)⟩,(R u116 Z1856 116),(R u121 Z2977 121),Z4316⟩,⟨⟨Z1203,Z7108,Z1203,Z1203⟩,(R u108 Z2147 108),Z3376,Z4560⟩⟩,⟨⟨⟨(R u65 Z447 65),Z6092,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1425 91),Z7529,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2594,Z3814⟩,⟨⟨Z702,Z6752,Z702,Z702⟩,⟨(R u91 Z1580 91),Z7810,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2855,Z4152⟩,⟨⟨(R u116 Z1025 116),Z6951,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u101 Z1896 101),(R (R Z3076 u44 44) u52 52),Z4376⟩,⟨⟨(R u72 Z1235 72),Z7149,(R u72 Z1235 72),(R u72 Z1235 72)⟩,(R u108 Z2264 108),Z3495,Z4636⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z4656 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1240,Z7180,Z1240,Z1240⟩,Z2276,Z3540⟩,⟨⟨Z478,Z6202,Z478,Z478⟩,⟨Z1470,Z7544,Z1470,Z1470⟩,(R Z2619 u52 52),Z3823⟩,⟨⟨Z714,Z6761,Z714,Z714⟩,(R u91 Z1591 91),Z2869,Z4166⟩,⟨⟨(R u116 Z1035 116),(R (R Z6963 u21 21) u85 85),(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u101 Z1902 101),(R u57 Z3112 57),Z4398⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R Z4700 u124 124),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1330,Z7238,Z1330,Z1330⟩,(R u46 (R Z2351 u38 38) 46),Z3615⟩,⟨⟨(R u91 Z558 91),(R (R Z6418 u21 21) u85 85),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1508,(R (R Z7594 u21 21) u85 85),Z1508,Z1508⟩,(R (R u116 Z2697 116) u124 124),Z3866⟩,⟨⟨Z776,Z6818,Z776,Z776⟩,(R u128 (R u80 Z1642 80) 128),(R u116 Z2898 116),Z4212⟩,⟨⟨Z1139,Z6998,Z1139,Z1139⟩,(R u37 Z1971 37),Z3211,(R Z4460 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z5095 u112 112),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1372 27),(R (R Z7324 u21 21) u85 85),(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2434,Z3692⟩,⟨⟨(R u108 Z606 108),Z6552,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1531,Z7647,Z1531,Z1531⟩,Z2771,Z4068⟩,⟨⟨(R Z905 u17 17),(R Z6854 u99 99),(R Z905 u17 17),(R Z905 u17 17)⟩,(R Z1763 u66 66),(R u121 Z2940 121),Z4272⟩,⟨⟨Z1184,(R (R Z7055 u21 21) u85 85),Z1184,Z1184⟩,(R Z2058 u112 112),(R u128 (R (R Z3311 u112 112) u124 124) 128),Z4520⟩⟩,⟨⟨⟨(R u72 Z391 72),Z6000,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u27 Z1395 27),(R (R Z7493 u21 21) u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u116 Z2571 116),Z3775⟩,⟨⟨(R u46 Z678 46),Z6726,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1553,Z7745,Z1553,Z1553⟩,Z2813,Z4124⟩,⟨⟨(R u91 Z967 91),(R Z6908 u99 99),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u116 (R u108 Z1864 108) 116),(R u121 Z2982 121),Z4332⟩,⟨⟨Z1212,Z7118,Z1212,Z1212⟩,Z2170,Z3385,(R Z4580 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4672 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u72 Z1246 72),(R Z7206 u99 99),(R u72 Z1246 72),(R u72 Z1246 72)⟩,(R u37 Z2291 37),Z3551⟩,⟨⟨Z504,(R (R Z6350 u21 21) u85 85),Z504,Z504⟩,⟨(R Z1495 u85 85),(R (R Z7570 u21 21) u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u116 Z2674 116),Z3829⟩,⟨⟨(R Z747 u16 16),Z6796,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u91 Z1598 91),(R (R Z2884 u52 52) u64 64),Z4176⟩,⟨⟨Z1108,Z6971,Z1108,Z1108⟩,(R u101 Z1934 101),(R u121 Z3144 121),(R Z4412 u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4712 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1347,Z7249,Z1347,Z1347⟩,Z2388,Z3620⟩,⟨⟨(R Z589 u44 44),Z6454,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1512,(R (R (R Z7602 u21 21) u85 85) u99 99),Z1512,Z1512⟩,(R u37 Z2703 37),Z3875⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z6824,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,(R u128 Z1650 128),(R u128 (R u116 Z2903 116) 128),(R Z4228 u112 112)⟩,⟨⟨(R Z1143 u85 85),(R Z7006 u99 99),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u101 Z1986 101),(R Z3236 u64 64),Z4476⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),(R Z5490 u112 112),(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨(R u91 Z1380 91),Z7343,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u121 Z2516 121),Z3716⟩,⟨⟨Z618,Z6564,Z618,Z618⟩,⟨Z1535,(R Z7657 u99 99),Z1535,Z1535⟩,Z2790,Z4084⟩,⟨⟨Z922,Z6885,Z922,Z922⟩,(R (R Z1791 u3 3) u33 33),(R u57 Z2948 57),Z4290⟩,⟨⟨(R Z1196 u85 85),Z7085,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u121 Z2102 121),(R u128 (R (R Z3315 u112 112) u124 124) 128),Z4532⟩⟩,⟨⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z6052 u21 21) u85 85),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u27 Z1400 27),(R Z7503 u99 99),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u116 Z2580 116),Z3786⟩,⟨⟨Z688,(R (R Z6735 u21 21) u85 85),Z688,Z688⟩,⟨(R u27 Z1560 27),Z7766,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2825,Z4134⟩,⟨⟨Z985,Z6921,Z985,Z985⟩,(R u101 Z1889 101),(R u57 (R u27 Z3014 27) 57),Z4348⟩,⟨⟨(R Z1222 u8 8),Z7132,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u108 Z2197 108),Z3437,Z4598⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4680,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z7218 u21 21) u85 85) u99 99),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u101 Z2320 101),Z3589⟩,⟨⟨(R Z511 u66 66),Z6364,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1500,(R (R Z7578 u21 21) u85 85),Z1500,Z1500⟩,(R u116 Z2680 116),Z3854⟩,⟨⟨(R u80 Z753 80),(R (R Z6806 u21 21) u85 85),(R u80 Z753 80),(R u80 Z753 80)⟩,(R Z1628 u64 64),Z2888,Z4184⟩,⟨⟨Z1113,Z6977,Z1113,Z1113⟩,(R u101 Z1941 101),(R u46 Z3178 46),Z4428⟩⟩,⟨⟨⟨Z161,(R Z4728 u124 124),Z161,Z161⟩,⟨Z1353,(R Z7263 u99 99),Z1353,Z1353⟩,Z2401,Z3645⟩,⟨⟨Z593,Z6488,Z593,Z593⟩,⟨Z1516,(R (R Z7610 u21 21) u85 85),Z1516,Z1516⟩,(R u101 Z2732 101),Z3881⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R Z6830 u99 99),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2925 57),Z4240⟩,⟨⟨Z1147,Z7014,Z1147,Z1147⟩,(R u101 Z2000 101),(R u128 Z3245 128),Z4490⟩⟩,⟨⟨⟨Z352,Z5974,Z352,Z352⟩,⟨(R u91 Z1384 91),Z7354,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2558,Z3743⟩,⟨⟨Z647,Z6620,Z647,Z647⟩,⟨Z1539,Z7694,Z1539,Z1539⟩,Z2799,Z4098⟩,⟨⟨(R Z932 u66 66),(R Z6892 u99 99),(R Z932 u66 66),(R Z932 u66 66)⟩,Z1825,(R u57 Z2953 57),(R Z4304 u124 124)⟩,⟨⟨(R Z1200 u85 85),(R (R Z7097 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u46 Z2135 46),Z3341,Z4548⟩⟩,⟨⟨⟨(R u65 Z437 65),Z6072,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1421 91),(R Z7522 u99 99),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2584,Z3792⟩,⟨⟨(R u80 Z698 80),Z6746,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u27 Z1570 27),(R Z7789 u99 99),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2841,Z4144⟩,⟨⟨(R Z1011 u52 52),Z6927,(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u101 Z1893 101),(R u121 (R u91 Z3041 91) 121),Z4364⟩,⟨⟨(R u72 Z1230 72),(R Z7140 u99 99),(R u72 Z1230 72),(R u72 Z1230 72)⟩,(R u108 Z2251 108),Z3460,(R Z4624 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4688,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7227,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u46 Z2342 46),Z3602⟩,⟨⟨(R u27 Z531 27),(R (R Z6404 u21 21) u85 85),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1504,(R (R Z7585 u21 21) u85 85),Z1504,Z1504⟩,(R u116 Z2689 116),Z3861⟩,⟨⟨(R u80 Z758 80),(R (R Z6810 u21 21) u85 85),(R u80 Z758 80),(R u80 Z758 80)⟩,(R (R Z1632 u16 16) u64 64),(R u116 Z2892 116),Z4196⟩,⟨⟨Z1134,(R Z6983 u99 99),Z1134,Z1134⟩,(R u37 Z1961 37),(R u128 Z3195 128),Z4446⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4988 u124 124),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1357,Z7309,Z1357,Z1357⟩,(R Z2430 u112 112),Z3670⟩,⟨⟨(R u80 Z602 80),(R Z6534 u99 99),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1526,(R Z7634 u99 99),Z1526,Z1526⟩,Z2753,Z3886⟩,⟨⟨Z894,Z6843,Z894,Z894⟩,Z1759,(R u121 Z2931 121),Z4256⟩,⟨⟨Z1158,Z7039,Z1158,Z1158⟩,(R (R Z2033 u8 8) u38 38),(R u128 Z3292 128),(R Z4504 u124 124)⟩⟩,⟨⟨⟨(R u80 (R u72 Z384 72) 80),Z5990,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1390 91),(R (R Z7489 u21 21) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2565 u52 52),Z3756⟩,⟨⟨Z669,Z6719,Z669,Z669⟩,⟨Z1544,(R Z7736 u99 99),Z1544,Z1544⟩,Z2803,(R Z4112 u124 124)⟩,⟨⟨Z936,Z6901,Z936,Z936⟩,(R u116 (R u108 Z1858 108) 116),(R u121 Z2978 121),Z4318⟩,⟨⟨Z1205,Z7110,Z1205,Z1205⟩,(R u108 Z2157 108),Z3378,(R Z4564 u112 112)⟩⟩,⟨⟨⟨Z459,Z6124,Z459,Z459⟩,⟨(R u91 Z1426 91),(R Z7531 u99 99),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2606,Z3816⟩,⟨⟨Z703,Z6754,Z703,Z703⟩,⟨(R u91 Z1584 91),Z7815,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2856,Z4156⟩,⟨⟨Z1027,Z6954,Z1027,Z1027⟩,(R u101 Z1897 101),(R (R (R Z3077 u44 44) u52 52) u64 64),Z4380⟩,⟨⟨Z1236,Z7176,Z1236,Z1236⟩,(R (R (R u108 Z2270 108) u112 112) u124 124),Z3508,Z4644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19714 ok19714)
