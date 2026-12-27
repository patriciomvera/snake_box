import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s29960 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 57349) (lf 57349)) (node (lf 11476983971) (lf 954848888547278876) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 8486511182484352008250) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805189808295) (lf 7231871351402665394188) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 106507) (lf 963864887317676076) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 109956263641128) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 981894675969966152) (lf 6375989319) (lf 6375989319)) (node (lf 16040943791) (lf 1044931880908357658) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812111379) (lf 109960223096904) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 900814488574951468) (lf 1466531) (lf 1466531)) (node (lf 65426780905495) (lf 8412679184486756958292) (lf 65426780905495) (lf 65426780905495)) (node (lf 3547567) (lf 15570698288) (lf 3547567) (lf 3547567))) (node (node (lf 8043618172539944263818) (lf 1117018060974129252) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1581121) (lf 8634031089679745056822) (lf 1581121) (lf 1581121)) (node (lf 14967070879) (lf 6124949611188743929864) (lf 14967070879) (lf 14967070879)) (lf 3522875))) (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 8634085118581622439964) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027399367) (lf 8633977051981774651456) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803273) (lf 8781587004781436207116) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 702640716170477700) (lf 100060658843659) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449468967) (lf 1008922871206674472) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 8634040106774604464200) (lf 53331750395977) (lf 53331750395977)) (node (lf 1666396739890462770) (lf 8191102054232423186464) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46731190509573) (lf 116557292929100) (lf 46731190509573) (lf 46731190509573)) (node (lf 11437512784544503578662) (lf 8634031084182186917932) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843415) (lf 9150621005030519259220) (lf 1843415) (lf 1843415)) (node (lf 3260687) (lf 15570878534) (lf 3260687) (lf 3260687))) (node (node (lf 10537312397) (lf 864776894657396764) (lf 10537312397) (lf 10537312397)) (node (lf 13356277955) (lf 8634103147273783115830) (lf 13356277955) (lf 13356277955)) (node (lf 1843361) (lf 6272586614173472079880) (lf 1843361) (lf 1843361)) (lf 3457353))) (node (node (node (lf 1409392645) (lf 981870490002604060) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 94563100622888) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560226109437932765320) (lf 8634031095177303195712) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 129207784521898) (lf 7674728321559367811092) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695883) (lf 102263641702458) (lf 1695883) (lf 1695883)) (node (lf 62125695688745) (lf 1080987063388209192) (lf 62125695688745) (lf 62125695688745)) (node (lf 1008921229322158224) (lf 963886874261880908) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130791) (lf 91270471270436) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832446984211) (lf 1008922874092453972) (lf 47832446984211) (lf 47832446984211)) (node (lf 1414164371814629402) (lf 9150638997438796218412) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558295504352788506) (lf 9150666042126304673878) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293467) (lf 8191291228506517274698) (lf 3293467) (lf 3293467))) (node (node (lf 14966595743) (lf 819740899189112860) (lf 14966595743) (lf 14966595743)) (node (lf 55531042054213) (lf 7822320309438543102010) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 8781397851398063046664) (lf 15504007331) (lf 15504007331)) (lf 3473749))) (node (node (node (lf 188423) (lf 125353654517800) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 102259682132008) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436448843) (lf 8486511185782886891584) (lf 5436448843) (lf 5436448843)) (node (lf 61030076833839) (lf 1044931880639922198) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288604689) (lf 105558217064455) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 7896044227642150830124) (lf 132503030833297) (lf 132503030833297)) (node (lf 8043744303020015894674) (lf 1080983764853276748) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577847487) (lf 122056931524646) (lf 16577847487) (lf 16577847487))) (node (node (lf 10805747849) (lf 1026940568519524359) (lf 10805747849) (lf 10805747849)) (node (lf 34638576148527) (lf 7896107283534492270646) (lf 34638576148527) (lf 34638576148527)) (node (lf 123159933780124) (lf 9150621011627589025888) (lf 123159933780124) (lf 123159933780124)) (lf 3244331)) (node (node (lf 12953329823) (lf 7379562406379015110684) (lf 12953329823) (lf 12953329823)) (node (lf 1026937276495052932) (lf 1080966172667117626) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029808365639) (lf 1044957168468213768) (lf 61029808365639) (lf 61029808365639)) (lf 3408225)))) (node (node (node (node (lf 548869) (lf 3539315) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 1035913683047907356) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489704943750) (lf 8486529196882861523002) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076843046387410583718) (lf 96766418878476) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1155211) (lf 1035922479140667403) (lf 1155211) (lf 1155211)) (node (lf 96768634470540) (lf 1053952271081603112) (lf 96768634470540) (lf 96768634470540)) (node (lf 14027448519) (lf 1053952271081635912) (lf 14027448519) (lf 14027448519)) (node (lf 62129856716849) (lf 114359544709146) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5570224147) (lf 963880280480464968) (lf 5570224147) (lf 5570224147)) (node (lf 12282388627) (lf 8855337969871575646252) (lf 12282388627) (lf 12282388627)) (node (lf 14430134471) (lf 8634058127770183745620) (lf 14430134471) (lf 14430134471)) (node (lf 3260681) (lf 111063425695806) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236565) (lf 1080990361923141643) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441187619047604256) (lf 8634040096878999814198) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843297) (lf 7674476113383164837896) (lf 1843297) (lf 1843297)) (lf 3506497))) (node (node (node (lf 1597575) (lf 117656804573195) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 8855464061865049227292) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512009) (lf 963875879145537600) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664621465800) (lf 7674539170375017906196) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 253969) (lf 1008906381149601846) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 1117009263874179112) (lf 12819243183) (lf 12819243183)) (node (lf 53331750363153) (lf 8412724213885960978504) (lf 53331750363153) (lf 53331750363153)) (node (lf 1859795) (lf 104464342564896) (lf 1859795) (lf 1859795))) (node (node (lf 1243039678521843716) (lf 125353386082380) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 105015642841239) (lf 8855401020266358947884) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843413) (lf 8412697199984778100822) (lf 1843413) (lf 1843413)) (node (lf 3195157) (lf 130855440597066) (lf 3195157) (lf 3195157))) (node (node (lf 2214846487) (lf 981870486713860124) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 8855473083357955145782) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 7231844327605877866504) (lf 6913040483) (lf 6913040483)) (lf 3260747))) (node (node (node (lf 9463472261) (lf 1116978478555529244) (lf 9463472261) (lf 9463472261)) (node (lf 1333091880732508196) (lf 1116987273641295912) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 99740291179273090748661770) (lf 8265105220901695832128) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 876621) (lf 6125012669280108625942) (lf 876621) (lf 876621))) (node (node (lf 1433759) (lf 981886982408585274) (lf 1433759) (lf 1433759)) (node (lf 62126769446957) (lf 1117018059967332392) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 1053958868151468108) (lf 1728595) (lf 1728595)) (node (lf 2023639) (lf 114360215797796) (lf 2023639) (lf 2023639))) (node (node (lf 10256777044239291965446) (lf 1035944469373550603) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015911276715) (lf 837769591349788726) (lf 105015911276715) (lf 105015911276715)) (node (lf 14698569931) (lf 8486529214475047567450) (lf 14698569931) (lf 14698569931)) (lf 3178785)) (node (node (lf 12819095703) (lf 8855256896282189807644) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 8412616119798322495546) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778806341) (lf 107761266884616) (lf 6778806341) (lf 6778806341)) (lf 3490135))) (node (node (node (lf 1237127) (lf 128652189450280) (lf 1237127) (lf 1237127)) (node (lf 8633859947400709554314) (lf 1026922976333217832) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167996941) (lf 8486529200181396406336) (lf 5167996941) (lf 5167996941)) (node (lf 13503521126143398363182) (lf 111060741341206) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10805715085) (lf 981890281211904064) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026328720) (lf 8633913990591875072044) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531270608053633044) (lf 1080987063388209228) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16510730430) (lf 7453376409769309945894) (lf 16510730430) (lf 16510730430))) (node (node (lf 87970997764232) (lf 1026943869403299936) (lf 87970997764232) (lf 87970997764232)) (node (lf 12953575611) (lf 9150485880549023481910) (lf 12953575611) (lf 12953575611)) (node (lf 53332690001999) (lf 8855473108646722584676) (lf 53332690001999) (lf 53332690001999)) (lf 3244337)) (node (node (lf 12953329809) (lf 8265006121918684200988) (lf 12953329809) (lf 12953329809)) (node (lf 56630687883331) (lf 8634031091878768312378) (lf 56630687883331) (lf 56630687883331)) (node (lf 13208400238163494748198) (lf 82472767504396) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3309923)))) (node (node (node (node (lf 548875) (lf 3424633) (lf 548875) (lf 548875)) (node (lf 10773096719422698307588) (lf 8634031075386093895708) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535120453641) (lf 9150620990736868098106) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835916005) (lf 111060070252556) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155085) (lf 1116987274916986924) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 117653516156968) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 8412670170690432434248) (lf 14966972619) (lf 14966972619)) (node (lf 132506789224625) (lf 7674737332057157451802) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403111059) (lf 1026930675263766600) (lf 10403111059) (lf 10403111059)) (node (lf 1458340) (lf 1008900880974053420) (lf 1458340) (lf 1458340)) (node (lf 16577650887) (lf 8634085149367948017748) (lf 16577650887) (lf 16577650887)) (node (lf 3195149) (lf 111063828348996) (lf 3195149) (lf 3195149))) (node (node (lf 1279039888305635348) (lf 1080992562758418538) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953567408) (lf 8634058111277509328950) (lf 12953567408) (lf 12953567408)) (node (lf 193520556703776) (lf 5682272789415183171592) (lf 193520556703776) (lf 193520556703776)) (lf 3195205))) (node (node (node (lf 1335443) (lf 85770966990876) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 9150620974244193681436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455598217) (lf 1053947873035124800) (lf 114912455598217) (lf 114912455598217)) (node (lf 7181459531) (lf 7674566191972782178324) (lf 7181459531) (lf 7181459531))) (node (node (lf 81605370723245044590002182) (lf 1080963975187660854) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 1080981565829988392) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461298487312) (lf 8634103157169387765832) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023543) (lf 114359947362336) (lf 2023543) (lf 2023543))) (node (node (lf 14295408787) (lf 128649974611975) (lf 14295408787) (lf 14295408787)) (node (lf 1107989974220161190) (lf 8855446056262632734764) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843401) (lf 8486529212276024311894) (lf 1843401) (lf 1843401)) (node (lf 3211543) (lf 15571075166) (lf 3211543) (lf 3211543))) (node (node (lf 4228112411) (lf 1080949679992406044) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 9150666024534118629430) (lf 15235375299) (lf 15235375299)) (node (lf 6913024035) (lf 90169080578056) (lf 6913024035) (lf 6913024035)) (lf 3211601))) (node (node (node (lf 10000375941) (lf 102263641554984) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 963870381587218472) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314800843) (lf 8855401031261475225664) (lf 129207314800843) (lf 129207314800843)) (node (lf 925741) (lf 8191075027137100775446) (lf 925741) (lf 925741))) (node (node (lf 1187857) (lf 1035930175722176523) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 1117021358502264872) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839151123) (lf 1026938369496236108) (lf 5839151123) (lf 5839151123)) (node (lf 16577650871) (lf 93469628776486) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429905047) (lf 981902375571374166) (lf 14429905047) (lf 14429905047)) (node (lf 104466155454634) (lf 864791189114060854) (lf 104466155454634) (lf 104466155454634)) (node (lf 120410684874907) (lf 9150621008329054142554) (lf 120410684874907) (lf 120410684874907)) (lf 3326241)) (node (node (lf 53330676293663) (lf 7896044218846057807900) (lf 53330676293663) (lf 53330676293663)) (node (lf 125908377182403) (lf 9150485882748046737466) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909316706469) (lf 15570370568) (lf 125909316706469) (lf 125909316706469)) (lf 3490139))) (node (node (node (lf 40134925950981) (lf 819749699241558060) (lf 40134925950981) (lf 40134925950981)) (node (lf 1417261) (lf 105558217064488) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 8634112159970596012096) (lf 1695823) (lf 1695823)) (node (lf 132507192090799) (lf 87971265249306) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879456905) (lf 1026926274868150283) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 864785691555921964) (lf 1466419) (lf 1466419)) (node (lf 1745093) (lf 1080989262411497548) (lf 1745093) (lf 1745093)) (node (lf 3195139) (lf 108863060230186) (lf 3195139) (lf 3195139))) (node (node (lf 85231410240267290920763402) (lf 1053965467167572064) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575583) (lf 1008906378532192310) (lf 12953575583) (lf 12953575583)) (node (lf 12913153249393756454942) (lf 9150666049822886068324) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3408183)) (node (node (lf 2617548835) (lf 8855301932278463594524) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 8634040099078023069754) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726957799) (lf 7305604284502109274124) (lf 135805726957799) (lf 135805726957799)) (lf 3424615)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 9150548916650155622428) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614661) (lf 900825483691229248) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915977) (lf 1044942875085275148) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000834017446539126980612) (lf 864791193341919286) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 126450682921000) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 9150539933640156676168) (lf 16040845519) (lf 16040845519)) (node (lf 1085498367650955440) (lf 7231871362397781671968) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14161240211) (lf 1053952273296474184) (lf 14161240211) (lf 14161240211)) (node (lf 1343636) (lf 1080958476085723180) (lf 1343636) (lf 1343636)) (node (lf 122609976533143) (lf 8855464092651374805076) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326221) (lf 130855037943876) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397517) (lf 1117024658312331376) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 8634085132875273601078) (lf 4765294659) (lf 4765294659)) (node (lf 15101321425) (lf 7305586267904576503816) (lf 15101321425) (lf 15101321425)) (lf 3227975))) (node (node (node (lf 872488965) (lf 900805696441352220) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 819749693805658152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638077641) (lf 8043735284817523802176) (lf 15638077641) (lf 15638077641)) (node (lf 131407411765419) (lf 107762072190996) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433745) (lf 864793392365174842) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 1117012562409111592) (lf 1450033) (lf 1450033)) (node (lf 132506252353737) (lf 8855473093253559795784) (lf 132506252353737) (lf 132506252353737)) (node (lf 7986798679) (lf 7305793446681575456800) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537312389) (lf 136348502523980) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 8634112148975479734316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 8855473100950141190230) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 1044946177378304068) (lf 3162395) (lf 3162395))) (node (node (lf 6375858207) (lf 8633850931400998748188) (lf 6375858207) (lf 6375858207)) (node (lf 46734412128323) (lf 8412580091001303466042) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789635) (lf 7305658325498614562824) (lf 15369789635) (lf 15369789635)) (lf 3342673))) (node (node (node (lf 13221666949) (lf 116557292929064) (lf 13221666949) (lf 13221666949)) (node (lf 102816082665643) (lf 1035927976698888232) (lf 102816082665643) (lf 102816082665643)) (node (lf 1053962173398212746) (lf 8634058116775067467840) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1957999) (lf 7453232285785140805654) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 1116994971229945914) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 8633895976193365557292) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134467) (lf 1117010363385823308) (lf 14430134467) (lf 14430134467)) (node (lf 3080313) (lf 107763280150566) (lf 3080313) (lf 3080313))) (node (node (lf 1237141) (lf 1035945568885194763) (lf 1237141) (lf 1237141)) (node (lf 1564735) (lf 8486367065097252634678) (lf 1564735) (lf 1564735)) (node (lf 1794205) (lf 8634103170363527299168) (lf 1794205) (lf 1794205)) (lf 3408169)) (node (node (lf 10625756950164884652048) (lf 8486340029205837201436) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1026937276696404162) (lf 1008908577555447866) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1044961022799544484) (lf 1044942874816839688) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3277151))) (node (node (node (lf 9740205152083120300038) (lf 900814492802809900) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 24741897609229) (lf 1008911876090232872) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 9150639008433912496192) (lf 7449747535) (lf 7449747535)) (node (lf 16175194287) (lf 91269800181786) (lf 16175194287) (lf 16175194287))) (node (node (lf 14027202705) (lf 1053947874981527616) (lf 14027202705) (lf 14027202705)) (node (lf 3959840803) (lf 8486367059599694495788) (lf 3959840803) (lf 3959840803)) (node (lf 1761367) (lf 1117019159478976588) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 107763951239216) (lf 3318163) (lf 3318163))) (node (node (lf 120409073901723) (lf 1035953265466703883) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 1080963973643862070) (lf 12819325087) (lf 12819325087)) (node (lf 15101321423) (lf 9150666053121420951658) (lf 15101321423) (lf 15101321423)) (lf 3359035)) (node (node (lf 11208532131) (lf 8412616103305648078876) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 8634058113476532584506) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608413863) (lf 7231844329804901122060) (lf 128108608413863) (lf 128108608413863)) (lf 3285391))))) (node (node (node (node (node (lf 90117) (lf 3424627) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 963856087936237596) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 8634085135074296856634) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394310) (lf 7674593209172499939340) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 221195) (lf 1008900883591462956) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 954873077803057192) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 1008916274136842312) (lf 7449731143) (lf 7449731143)) (node (lf 16040911055) (lf 104463939911706) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 109960491532360) (lf 3422724115) (lf 3422724115)) (node (lf 1466515) (lf 8412616112101741101100) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672326) (lf 8634040113371674230868) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178761) (lf 1044946176036126768) (lf 3178761) (lf 3178761))) (node (node (lf 8043618171440365453450) (lf 1053968763756265483) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356162593) (lf 9150539923744552026166) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967038159) (lf 76974940848136) (lf 14967038159) (lf 14967038159)) (lf 3350935))) (node (node (node (lf 1597573) (lf 9060024331) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 9150593952646429409308) (lf 15369281669) (lf 15369281669)) (node (lf 128107132035271) (lf 8855337980866691924032) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117024664621465828) (lf 84672327663636) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 774698310208405636) (lf 954863185621057590) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449600047) (lf 1026937269984591912) (lf 7449600047) (lf 7449600047)) (node (lf 62127843418185) (lf 8855401035659521736776) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023651) (lf 8781397864592202580000) (lf 2023651) (lf 2023651))) (node (node (lf 1243008891726479364) (lf 117656804573260) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11437512784544503578646) (lf 8855392013067104190508) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1761481) (lf 8855491114249139077204) (lf 1761481) (lf 1761481)) (node (lf 3293455) (lf 130855172161606) (lf 3293455) (lf 3293455))) (node (node (lf 720662262378037388) (lf 85767007567900) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624713411) (lf 8855464076158700388406) (lf 13624713411) (lf 13624713411)) (node (lf 15101206689) (lf 84671522357256) (lf 15101206689) (lf 15101206689)) (lf 3162443))) (node (node (node (lf 2483134469) (lf 1008892087498440732) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 1008900880973791272) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 8855392024062220468288) (lf 1663051) (lf 1663051)) (node (lf 1071985919098699946) (lf 8191291198819703324692) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302663) (lf 102259682131979) (lf 1302663) (lf 1302663)) (node (lf 62126769446959) (lf 1117015860944044072) (lf 62126769446959) (lf 62126769446959)) (node (lf 1080978823360086160) (lf 1008922871206674508) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16712130775) (lf 96768029491236) (lf 16712130775) (lf 16712130775))) (node (node (lf 47832447049751) (lf 1026937272333533268) (lf 47832447049751) (lf 47832447049751)) (node (lf 1414164371814563866) (lf 9150666019036560490540) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14967070931) (lf 8412724223781565628506) (lf 14967070931) (lf 14967070931)) (lf 3391773)) (node (node (lf 10671579287) (lf 8043600157037493141532) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 7896107285733515526202) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442819) (lf 8781415865796572561416) (lf 15772442819) (lf 15772442819)) (lf 3490133))) (node (node (node (lf 319495) (lf 126452897726504) (lf 319495) (lf 319495)) (node (lf 129205167055019) (lf 963872580610506792) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388921869) (lf 8634085138372831739968) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503521126143666995278) (lf 104463671476246) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 5436088337) (lf 105562176585792) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607889) (lf 8043618180232095678508) (lf 132504104607889) (lf 132504104607889)) (node (lf 1744981) (lf 1117012562409111628) (lf 1744981) (lf 1744981)) (node (lf 16577716415) (lf 15570616358) (lf 16577716415) (lf 16577716415))) (node (node (lf 1319061) (lf 1026940568519524363) (lf 1319061) (lf 1319061)) (node (lf 106115691405495) (lf 8412616117599299239990) (lf 106115691405495) (lf 106115691405495)) (node (lf 1826911) (lf 8855491120846208843872) (lf 1826911) (lf 1826911)) (lf 3260715)) (node (node (lf 10805813393) (lf 864776895462899740) (lf 10805813393) (lf 10805813393)) (node (lf 1026937276696404100) (lf 1116994970222952506) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 61029808136231) (lf 81373255860236) (lf 61029808136231) (lf 61029808136231)) (lf 3440993)))) (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (node (lf 8338730055520019054755) (lf 1053928081825824796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 8634103149472806371386) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 104463000387596) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1269899) (lf 1053936880133685292) (lf 1269899) (lf 1269899)) (node (lf 95119165653132) (lf 1080973869248479272) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966989007) (lf 1080973869248512072) (lf 14966989007) (lf 14966989007)) (node (lf 132507192074449) (lf 122056126218266) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403094675) (lf 981894678989979720) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 9150485875051465343020) (lf 12550824099) (lf 12550824099)) (node (lf 14967038151) (lf 9150566961834990714964) (lf 14967038151) (lf 14967038151)) (node (lf 3293449) (lf 114361960628286) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 1080990363735162982) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926222913568) (lf 8855401025763917086774) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332689952801) (lf 81372987424776) (lf 53332689952801) (lf 53332689952801)) (lf 3522881))) (node (node (node (lf 1204363) (lf 123154362793995) (lf 1204363) (lf 1204363)) (node (lf 56628003282983) (lf 9150611967044938924060) (lf 56628003282983) (lf 56628003282983)) (node (lf 128106595147913) (lf 981890277923455040) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621449416) (lf 87970862596116) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 385041) (lf 1026920779927552054) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 1008923970718318632) (lf 16040468655) (lf 16040468655)) (node (lf 62127843385361) (lf 8855446071655795523656) (lf 62127843385361) (lf 62127843385361)) (node (lf 1859763) (lf 107762877497376) (lf 1859763) (lf 1859763))) (node (node (lf 10537312403) (lf 125351037075467) (lf 10537312403) (lf 10537312403)) (node (lf 105015642742935) (lf 8855419034664868462636) (lf 105015642742935) (lf 105015642742935)) (node (lf 1745097) (lf 9150566962934502342742) (lf 1745097) (lf 1745097)) (node (lf 3227925) (lf 122059750096976) (lf 3227925) (lf 3227925))) (node (node (lf 4228128799) (lf 1008892084880736284) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 9150620988537844842550) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 7305631303900850290696) (lf 7181475939) (lf 7181475939)) (lf 3293515))) (node (node (node (lf 10000343173) (lf 1116978478823964700) (lf 10000343173) (lf 10000343173)) (node (lf 1333088032240467976) (lf 864791188308672552) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 99740291233317385855918090) (lf 8412679173491640680512) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 876589) (lf 84672461881366) (lf 876589) (lf 876589))) (node (node (lf 1695903) (lf 1008908580172857402) (lf 1695903) (lf 1695903)) (node (lf 35737416572945) (lf 1053968763756265512) (lf 35737416572945) (lf 35737416572945)) (node (lf 5839167571) (lf 1080980466318344268) (lf 5839167571) (lf 5839167571)) (node (lf 2023607) (lf 122056797306916) (lf 2023607) (lf 2023607))) (node (node (lf 12282159251) (lf 1053958870097805396) (lf 12282159251) (lf 12282159251)) (node (lf 105015911276699) (lf 8264979114614571089974) (lf 105015911276699) (lf 105015911276699)) (node (lf 14698504347) (lf 8634103167064992415834) (lf 14698504347) (lf 14698504347)) (lf 3211553)) (node (node (lf 14966579351) (lf 9150404801462079504412) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115941660810297348) (lf 8486403096093294919738) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1603336999258325028) (lf 108860778528776) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359067))) (node (node (node (lf 1368199) (lf 131950455947304) (lf 1368199) (lf 1368199)) (node (lf 8633913991695816810634) (lf 1080966172666970152) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436448837) (lf 8634103152771341254720) (lf 5436448837) (lf 5436448837)) (node (lf 132507192090855) (lf 114359276273686) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879456909) (lf 1008911878707740736) (lf 11879456909) (lf 11879456909)) (node (lf 8855301943827497320592) (lf 8855274919476792344620) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 186922681532436) (lf 1117015860944044108) (lf 186922681532436) (lf 186922681532436)) (node (lf 16510599358) (lf 7674755353052736733222) (lf 16510599358) (lf 16510599358))) (node (node (lf 1269787) (lf 1026943869671735392) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 954863182198439990) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690001951) (lf 9150621013826612281444) (lf 53332690001951) (lf 53332690001951)) (lf 3260721)) (node (node (lf 15101075617) (lf 8412580074508629049372) (lf 15101075617) (lf 15101075617)) (node (lf 56630687948871) (lf 9150539925943575281722) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777123) (lf 6272586616372495335436) (lf 131407277777123) (lf 131407277777123)) (lf 3391845)))) (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 9150539909450900865052) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 8855491099955487916090) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608659657) (lf 114358605185036) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 42334217805837) (lf 837769595309211702) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 119852807847976) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 8486457146985404858440) (lf 16040714443) (lf 16040714443)) (node (lf 132507124957392) (lf 90170691190816) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12013723795) (lf 1026930675532202056) (lf 12013723795) (lf 12013723795)) (node (lf 1458324) (lf 1026915279751970860) (lf 1458324) (lf 1458324)) (node (lf 14430036119) (lf 8855446078252865290324) (lf 14430036119) (lf 14430036119)) (node (lf 3244301) (lf 114362363281476) (lf 3244301) (lf 3244301))) (node (node (lf 1279039888305635340) (lf 1117021359509012586) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953567392) (lf 8855419040162426601526) (lf 12953567392) (lf 12953567392)) (node (lf 1843423) (lf 5903633718300100444168) (lf 1843423) (lf 1843423)) (lf 3227973))) (node (node (node (lf 1597587) (lf 774704907143184412) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 8855491083462813499420) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012101) (lf 1080969471202000960) (lf 15638012101) (lf 15638012101)) (node (lf 7181459499) (lf 7674584206371291693076) (lf 7181459499) (lf 7181459499))) (node (node (lf 1187979) (lf 1080963975456096310) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 1117010363385823272) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298454544) (lf 8855464086054305038408) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147495) (lf 122056528871456) (lf 8121147495) (lf 8121147495))) (node (node (lf 1286293) (lf 128649974611979) (lf 1286293) (lf 1286293)) (node (lf 1107989974220161174) (lf 8634103141776224976940) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2040033) (lf 8634103164865969160278) (lf 2040033) (lf 2040033)) (node (lf 3227927) (lf 15973810286) (lf 3227927) (lf 3227927))) (node (node (lf 6375596059) (lf 1116978477548240924) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 864793388137316410) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 106993846205060452603936802) (lf 7305649318299359805448) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3244369))) (node (node (node (lf 11074117765) (lf 105562176487464) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 981884780365135912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314768067) (lf 9150548936441364922432) (lf 129207314768067) (lf 129207314768067)) (node (lf 827469) (lf 6272640665065582018582) (lf 827469) (lf 827469))) (node (node (lf 1140957193) (lf 1053944576715079738) (lf 1140957193) (lf 1140957193)) (node (lf 91882494649641645491191824) (lf 1117024657037197352) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14295916739) (lf 1035945568885194828) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 96768163708966) (lf 2039929) (lf 2039929))) (node (node (lf 7896026205551422750854) (lf 1008923973335646294) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 104466155454618) (lf 7896071254737473241142) (lf 104466155454618) (lf 104466155454618)) (node (lf 999919527894007962) (lf 9150639022727563657306) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195173)) (node (node (lf 53330676293661) (lf 8043618171436002656284) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377215173) (lf 954865381221695546) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474179749) (lf 130851011411976) (lf 128108474179749) (lf 128108474179749)) (lf 3162463))) (node (node (node (lf 9740061023700435124228) (lf 819749699509993516) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055131685) (lf 954868679756480552) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 8855473088855513284672) (lf 5436465227) (lf 5436465227)) (node (lf 16175194343) (lf 7231844337501482516506) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940553) (lf 1026926277485690944) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 7822284272944942678060) (lf 3959873587) (lf 3959873587)) (node (lf 1745045) (lf 1117018059967332428) (lf 1745045) (lf 1745045)) (node (lf 3227907) (lf 114360618450986) (lf 3227907) (lf 3227907))) (node (node (lf 85232590831888008332066826) (lf 1080987064931844192) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911309487) (lf 1026920777310109750) (lf 105015911309487) (lf 105015911309487)) (node (lf 12913153249393488019486) (lf 8855491124144743727206) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3424567)) (node (node (lf 2885984291) (lf 9150449837458353291292) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 8855401027962940342330) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777095) (lf 7674539165976971395084) (lf 131407277777095) (lf 131407277777095)) (lf 3457383)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 15369281699) (lf 8486484144393913319452) (lf 15369281699) (lf 15369281699)) (node (lf 13490512069) (lf 7822320312737077985344) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803301) (lf 7674737324360576057356) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 81000834017453136398098442) (lf 900819990092513334) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228243499) (lf 128649974612008) (lf 4228243499) (lf 4228243499)) (node (lf 8781650092566125297862) (lf 8265105225299742343240) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132506722107568) (lf 7305658338692754096160) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 7748434236364146507923) (lf 1080973870792310856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1116987273641558060) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 9150611997831264501844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162383) (lf 111063962566726) (lf 3162383) (lf 3162383))) (node (node (lf 10537361557) (lf 774704900767809564) (lf 10537361557) (lf 10537361557)) (node (lf 5033730115) (lf 8855446061760190873654) (lf 5033730115) (lf 5033730115)) (node (lf 15101321377) (lf 1044917586049024008) (lf 15101321377) (lf 15101321377)) (lf 3260743))) (node (node (node (lf 1409359877) (lf 900805696709787676) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 837764092583575592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399305) (lf 8265096213702441074752) (lf 14027399305) (lf 14027399305)) (node (lf 130857656139978) (lf 108861583835156) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695889) (lf 900822189115768890) (lf 1695889) (lf 1695889)) (node (lf 26941189365801) (lf 1026943867054456872) (lf 26941189365801) (lf 26941189365801)) (node (lf 132505178546321) (lf 9150620998433449492552) (lf 132505178546321) (lf 132505178546321)) (node (lf 7986798647) (lf 7674728328156437577760) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295474325) (lf 136348770959436) (lf 14295474325) (lf 14295474325)) (node (lf 1531963) (lf 8855473077860397006892) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 9150621006130030886998) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 1044949475913236548) (lf 3195163) (lf 3195163))) (node (node (lf 10805829787) (lf 8855211860285916020764) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021443) (lf 8855301948771138011194) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789603) (lf 7453232278088559411208) (lf 15369789603) (lf 15369789603)) (lf 3375445))) (node (node (node (lf 13221798021) (lf 117656804573224) (lf 13221798021) (lf 13221798021)) (node (lf 129204361732267) (lf 1080963973643681832) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053962173196812426) (lf 8855419045659984740416) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856929895) (lf 7674593214670058078230) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214731785) (lf 1116994971498381370) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607919) (lf 8855256905078282829868) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134419) (lf 1026940568519524428) (lf 14430134419) (lf 14430134419)) (node (lf 16712130793) (lf 108862791794726) (lf 16712130793) (lf 16712130793))) (node (node (lf 10805764233) (lf 1080981567373705302) (lf 10805764233) (lf 10805764233)) (node (lf 35738356244535) (lf 8633941017687197483062) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843413) (lf 8855464099248444571744) (lf 1843413) (lf 1843413)) (lf 3457321)) (node (node (lf 87046201075363972919820304) (lf 8633913981795782049820) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 954873085387358340) (lf 1026922976333365306) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 125909249589412) (lf 1044943974328483848) (lf 125909249589412) (lf 125909249589412)) (lf 3318163))) (node (node (node (lf 13490069641) (lf 94563100622855) (lf 13490069641) (lf 13490069641)) (node (lf 3020251173) (lf 1026926274868150312) (lf 3020251173) (lf 3020251173)) (node (lf 5302214727) (lf 9150666030031676768320) (lf 5302214727) (lf 5302214727)) (node (lf 16040943847) (lf 7231871359099246788634) (lf 16040943847) (lf 16040943847))) (node (node (lf 7674638256168252833928) (lf 1080969472745799744) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959840787) (lf 8633941012189639344172) (lf 3959840787) (lf 3959840787)) (node (lf 52232641470487) (lf 1080992560946430028) (lf 52232641470487) (lf 52232641470487)) (node (lf 3350935) (lf 108863462883376) (lf 3350935) (lf 3350935))) (node (node (lf 120409073868947) (lf 1035953267949748324) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819292335) (lf 1116992771199696950) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 5534653800828964536328) (lf 15101321375) (lf 15101321375)) (lf 3391803)) (node (node (lf 11476967587) (lf 8486403079600620503068) (lf 11476967587) (lf 11476967587)) (node (lf 118211393151171) (lf 8855419042361449857082) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143526599) (lf 7305631306099873546252) (lf 131407143526599) (lf 131407143526599)) (lf 3309935))))) (node (node (node (node (node (lf 155653) (lf 3473779) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 1008892084881031196) (lf 15235080355) (lf 15235080355)) (node (lf 8486466154191170060422) (lf 8855446063959214129210) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 1044926382410612748) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 352267) (lf 1026915282369413164) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 963880277192015912) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 1026930672914759752) (lf 7449862223) (lf 7449862223)) (node (lf 8855513644349823500462) (lf 107762474844186) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570207763) (lf 954873081225707592) (lf 5570207763) (lf 5570207763)) (node (lf 12550856883) (lf 8486403088396713525292) (lf 12550856883) (lf 12550856883)) (node (lf 12618104422856248672278) (lf 9150548947436481200212) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211529) (lf 1044957171152568368) (lf 3211529) (lf 3211529))) (node (node (lf 8043618172539877081226) (lf 1053968765970890854) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028272) (lf 8412679167994082541622) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967038111) (lf 7231754255613330292744) (lf 14967038111) (lf 14967038111)) (lf 3375425))) (node (node (node (lf 1204359) (lf 100064618266635) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 8486529180390187106332) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614601) (lf 9150485886046581620800) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110461640) (lf 7231817312605183361044) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 774704907479523466) (lf 963870384875814966) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879702699) (lf 1053958868151468072) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192781) (lf 8412697192288196706376) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023635) (lf 93469226123296) (lf 2023635) (lf 2023635))) (node (node (lf 10182981046450943836164) (lf 123154362794060) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512780695877238806) (lf 8412679162496524402732) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2040023) (lf 9150666041026793046100) (lf 2040023) (lf 2040023)) (node (lf 3326223) (lf 114362765934666) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 954848888546983964) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 9150611981338590085174) (lf 14161584323) (lf 14161584323)) (node (lf 15101206689) (lf 6125039683181291503624) (lf 15101206689) (lf 15101206689)) (lf 3195211))) (node (node (node (lf 4630618117) (lf 1026906486276390940) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 1026915279751708712) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979623499) (lf 9150539929242110165056) (lf 58829979623499) (lf 58829979623499)) (node (lf 925803) (lf 1044949472692011028) (lf 925803) (lf 925803))) (node (node (lf 1433735) (lf 954865384644313146) (lf 1433735) (lf 1433735)) (node (lf 35737416605737) (lf 1053967664244621352) (lf 35737416605737) (lf 35737416605737)) (node (lf 8855446076609906933904) (lf 1026937269984591948) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16712130743) (lf 104464611000356) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256632915856606773254) (lf 1026937272601968724) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1414162721943142426) (lf 7084387493895012302902) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967070923) (lf 8486511200076538052698) (lf 14967070923) (lf 14967070923)) (lf 3440925)) (node (node (lf 12819095707) (lf 8412535038512355262492) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021381) (lf 8043681238323460374586) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772442787) (lf 96766150443016) (lf 15772442787) (lf 15772442787)) (lf 3359063))) (node (node (node (lf 581639) (lf 126453166161960) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 981886979388424232) (lf 129205167022243) (lf 129205167022243)) (node (lf 5167996997) (lf 8855446067257749012544) (lf 5167996997) (lf 5167996997)) (node (lf 110620845065368920025317422) (lf 107762206408726) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436219409) (lf 105562445021248) (lf 5436219409) (lf 5436219409)) (node (lf 864788446912544912) (lf 8264979109117012951084) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 186922681647172) (lf 1026943867054456908) (lf 186922681647172) (lf 186922681647172)) (node (lf 16040845503) (lf 130853024677926) (lf 16040845503) (lf 16040845503))) (node (node (lf 1220745) (lf 1035947767908483083) (lf 1220745) (lf 1220745)) (node (lf 106115691405487) (lf 8633977046484216512566) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034775) (lf 9150666047623862812768) (lf 53332690034775) (lf 53332690034775)) (lf 3309867)) (node (node (lf 12953329821) (lf 7822284264148849655836) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 8265096210403906191418) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219142) (lf 7010429357724455305228) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490145)))) (node (node (node (node (lf 548871) (lf 3375481) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 1080949679992700956) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 8855464078357723643962) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 107761535320076) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1400971) (lf 1080958477897957420) (lf 1400971) (lf 1400971)) (node (lf 96768634421388) (lf 1117002666804314152) (lf 96768634421388) (lf 96768634421388)) (node (lf 16040730831) (lf 1117002666804346952) (lf 16040730831) (lf 16040730831)) (node (lf 132507192074417) (lf 15570518042) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013707411) (lf 981894679258415176) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 954857684640301100) (lf 12550824083) (lf 12550824083)) (node (lf 16577716439) (lf 8412724220483030745172) (lf 16577716439) (lf 16577716439)) (node (lf 3326217) (lf 15570812990) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 1117019159478976523) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691323553) (lf 9150548930943806783542) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556818512) (lf 7231790284410349322248) (lf 193520556818512) (lf 193520556818512)) (lf 3547567))) (node (node (node (lf 1335435) (lf 126452897726475) (lf 1335435) (lf 1335435)) (node (lf 56628540153895) (lf 8634112140179386712092) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399365) (lf 1026926274868248640) (lf 14027399365) (lf 14027399365)) (node (lf 1925227) (lf 7231844334202947633172) (lf 1925227) (lf 1925227))) (node (node (lf 385055) (lf 1035927976698888203) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 1026938369496236072) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 9150593976835685220424) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 108862389141536) (lf 1728691) (lf 1728691))) (node (node (lf 1220755) (lf 125353654517836) (lf 1220755) (lf 1220755)) (node (lf 135802505322647) (lf 9150566939844758159404) (lf 135802505322647) (lf 135802505322647)) (node (lf 2040021) (lf 8634085150467459645526) (lf 2040021) (lf 2040021)) (node (lf 3277077) (lf 15570960464) (lf 3277077) (lf 3277077))) (node (node (lf 6375612447) (lf 1026906483658653724) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 8855491097756464660534) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 7674566185375712411656) (lf 7181492323) (lf 7181492323)) (lf 3342667))) (node (node (node (lf 11074084997) (lf 94567060045864) (lf 11074084997) (lf 11074084997)) (node (lf 1333091880732491784) (lf 100060658843688) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 99740291233317385788735498) (lf 8486466149786613104704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 925797) (lf 6125039690877872898070) (lf 925797) (lf 925797))) (node (node (lf 1695919) (lf 1008908580441292858) (lf 1695919) (lf 1695919)) (node (lf 62126769446953) (lf 1117019159478976552) (lf 62126769446953) (lf 62126769446953)) (node (lf 6107603027) (lf 1117009263874179148) (lf 6107603027) (lf 6107603027)) (node (lf 16577781975) (lf 15570599972) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 1080980467862077524) (lf 14429642899) (lf 14429642899)) (node (lf 105015911211163) (lf 8412553067204515938358) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066955) (lf 8855464095949909688410) (lf 122610245066955) (lf 122610245066955)) (lf 3244321)) (node (node (lf 14966841503) (lf 7084387479601361141788) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853827) (lf 8633977048683239768122) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108474425541) (lf 114358336749576) (lf 128108474425541) (lf 128108474425541)) (lf 3391835))) (node (node (node (lf 1630343) (lf 131950724382760) (lf 1630343) (lf 1630343)) (node (lf 8633913990596238000266) (lf 1116994970222805032) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388872717) (lf 8855464081656258527296) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194347) (lf 15570485270) (lf 16175194347) (lf 16175194347))) (node (node (lf 14026940557) (lf 1008911876090232843) (lf 14026940557) (lf 14026940557)) (node (lf 1080969475564880016) (lf 9150422824656682041388) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14295916741) (lf 1035953265466703948) (lf 14295916741) (lf 14295916741)) (node (lf 15973728446) (lf 1044946175365038118) (lf 15973728446) (lf 15973728446))) (node (node (lf 50031738724379) (lf 1035951068658057312) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575607) (lf 963870381587398710) (lf 12953575607) (lf 12953575607)) (node (lf 105784551419033653416149022) (lf 8855491123045232099428) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3309873)) (node (node (lf 8265006124671624773776) (lf 8486367050803601473564) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98530627489893313900199942) (lf 8265105217603160948794) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608643271) (lf 84671790792716) (lf 128108608643271) (lf 128108608643271)) (lf 3457381)))) (node (node (node (node (lf 548883) (lf 3473785) (lf 548883) (lf 548883)) (node (lf 10773348921001831055364) (lf 8634040082585348653084) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1477224663142154308) (lf 9150639005135377612858) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 136905372803303) (lf 122055186694156) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 80999653353768227677749252) (lf 837769595577647158) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 123151745384488) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 8634031099575349706824) (lf 14966972615) (lf 14966972615)) (node (lf 132507124957360) (lf 6272640670563140157472) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 14161207443) (lf 1035937874518523976) (lf 14161207443) (lf 14161207443)) (node (lf 11946721428) (lf 1035922479140929580) (lf 11946721428) (lf 11946721428)) (node (lf 122609976631447) (lf 8486529211176512684116) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260685) (lf 122058944790596) (lf 3260685) (lf 3260685))) (node (node (lf 1279039888305586188) (lf 1117021359777448042) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953452704) (lf 9150566945342316298294) (lf 12953452704) (lf 12953452704)) (node (lf 15101321425) (lf 6124994647185017716744) (lf 15101321425) (lf 15101321425)) (lf 3162439))) (node (node (node (lf 1597603) (lf 837755301926486044) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 9150638988642703196188) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490495625) (lf 1116998268757835840) (lf 13490495625) (lf 13490495625)) (node (lf 61030076604459) (lf 91269397528596) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 1116992772206690358) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 1008926169741606952) (lf 16040452263) (lf 16040452263)) (node (lf 132505178595529) (lf 9150611991234194735176) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121147479) (lf 15570567200) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220741) (lf 128652189450316) (lf 1220741) (lf 1220741)) (node (lf 1107986125593821334) (lf 8855464070661142249516) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2040009) (lf 8855464093750886432854) (lf 2040009) (lf 2040009)) (node (lf 3277079) (lf 7674737355146901635140) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 7379472334386467536924) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 8043645209526441345082) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 6272640657369000624136) (lf 15504023779) (lf 15504023779)) (lf 3260753))) (node (node (node (lf 13221601413) (lf 109960223064104) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 1008906378532012072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981897982089117834) (lf 8265123235300205346880) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 827437) (lf 6494001593950499291158) (lf 827437) (lf 827437))) (node (node (lf 2214731789) (lf 1080966174210916410) (lf 2214731789) (lf 2214731789)) (node (lf 91882494649641645491159056) (lf 7379517379178834346028) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14295916691) (lf 1053959967663112268) (lf 14295916691) (lf 14295916691)) (node (lf 25233924214) (lf 7305703377987562766374) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805764245) (lf 1026938371845161046) (lf 10805764245) (lf 10805764245)) (node (lf 104466155389082) (lf 8043645207327418089526) (lf 104466155389082) (lf 104466155389082)) (node (lf 1843419) (lf 9150666044325327929434) (lf 1843419) (lf 1843419)) (lf 3309861)) (node (node (lf 53330676293649) (lf 8264979100320919928860) (lf 53330676293649) (lf 53330676293649)) (node (lf 125907571875973) (lf 963872580610654266) (lf 125907571875973) (lf 125907571875973)) (node (lf 127558718603460) (lf 7453367386077380771848) (lf 127558718603460) (lf 127558718603460)) (lf 3211615))) (node (node (node (lf 9740205138888510980100) (lf 864785695515344940) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 963875879145439272) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 9150620994035402981440) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058063) (lf 7305631313796454940698) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879587985) (lf 1035933476472012864) (lf 11879587985) (lf 11879587985)) (node (lf 3691405347) (lf 7896071249239915102252) (lf 3691405347) (lf 3691405347)) (node (lf 14295802005) (lf 1053968763756265548) (lf 14295802005) (lf 14295802005)) (node (lf 3260675) (lf 15570649130) (lf 3260675) (lf 3260675))) (node (node (lf 102815008792731) (lf 1117015861950873696) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325111) (lf 1035927976699068470) (lf 12819325111) (lf 12819325111)) (node (lf 12913148743045081579550) (lf 9150639029324633423974) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3506487)) (node (node (lf 6644080675) (lf 900805692481929244) (lf 6644080675) (lf 6644080675)) (node (lf 127007083520195) (lf 9150548933142830039098) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777063) (lf 6125039685380314759180) (lf 131407277777063) (lf 131407277777063)) (lf 3162479)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 9150566931048665137180) (lf 11611185285) (lf 11611185285)) (node (lf 128106595147973) (lf 7896107289032050409536) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388489) (lf 7674755338759085572108) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95118293082253) (lf 100060658843655) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 131948912148520) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 8412679177889687191624) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 7453232291282698944544) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 1080973871060746312) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 8265096202707324796972) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761493) (lf 8634112170965712289876) (lf 1761493) (lf 1761493)) (node (lf 3211535) (lf 114362497499206) (lf 3211535) (lf 3211535))) (node (node (lf 10537361549) (lf 819740897712603164) (lf 10537361549) (lf 10537361549)) (node (lf 6644342851) (lf 9150593966940080570422) (lf 6644342851) (lf 6644342851)) (node (lf 123710025113761) (lf 5903651732698609958920) (lf 123710025113761) (lf 123710025113761)) (lf 3342663))) (node (node (node (lf 2483101701) (lf 954848891969896476) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981531652230) (lf 864785690750451752) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035209) (lf 8412670166292385923136) (lf 128107132035209) (lf 128107132035209)) (node (lf 130857656139946) (lf 114359142055956) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1302667) (lf 900822189384204346) (lf 1302667) (lf 1302667)) (node (lf 35737416622125) (lf 1035951066443415592) (lf 35737416622125) (lf 35737416622125)) (node (lf 132506252353681) (lf 8855491107652069310536) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986667575) (lf 1044942876427452448) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408773) (lf 963886877550231636) (lf 14295408773) (lf 14295408773)) (node (lf 34638576050203) (lf 9150620983040286703660) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275530) (lf 8855491115348650704982) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244315) (lf 7674755370644922777670) (lf 3244315) (lf 3244315))) (node (node (lf 10805829783) (lf 9150359765465805717532) (lf 10805829783) (lf 10805829783)) (node (lf 46734412161093) (lf 9150449853951027707962) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772475619) (lf 7674593206973476683784) (lf 15772475619) (lf 15772475619)) (lf 3391829))) (node (node (node (lf 1105927) (lf 123154362794024) (lf 1105927) (lf 1105927)) (node (lf 102815948431523) (lf 1116992771199516712) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058124478159274122) (lf 9150566950839874437184) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929839) (lf 8781397859094644441110) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288473609) (lf 900825487650652224) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 9150404810258172526636) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 1035947767908483148) (lf 14698569923) (lf 14698569923)) (node (lf 16712122600) (lf 111061815083046) (lf 16712122600) (lf 16712122600))) (node (node (lf 1319063) (lf 1117010364392734806) (lf 1319063) (lf 1319063)) (node (lf 35738356211759) (lf 8855301946572114755638) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843357) (lf 9150612004428334268512) (lf 1843357) (lf 1843357)) (lf 3162411)) (node (node (lf 10625756967207516225552) (lf 8855274910680699322396) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1026930679425286276) (lf 1035930175722324026) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 127558718357668) (lf 7674755336560062316552) (lf 127558718357668) (lf 127558718357668)) (lf 3342687))) (node (node (node (lf 900799099506311300) (lf 94567328743468) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055082509) (lf 1080969471201902632) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 954873077803089992) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 7453232287984164061210) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1204243) (lf 1080969473014235200) (lf 1204243) (lf 1204243)) (node (lf 1499315) (lf 8855301941074556616748) (lf 1499315) (lf 1499315)) (node (lf 47834326425623) (lf 1117021358502264908) (lf 47834326425623) (lf 47834326425623)) (node (lf 3449251) (lf 114361021104176) (lf 3449251) (lf 3449251))) (node (node (lf 6862900449933387776138) (lf 1053967666459263076) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819292319) (lf 8265096208204882935862) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 5682227753418909384712) (lf 14967070935) (lf 14967070935)) (lf 3440955)) (node (node (lf 12013838499) (lf 8855337961075482624028) (lf 12013838499) (lf 12013838499)) (node (lf 127007486173379) (lf 9150566947541339553850) (lf 127007486173379) (lf 127007486173379)) (node (lf 127008828350631) (lf 7674566187574735667212) (lf 127008828350631) (lf 127008828350631)) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3506547) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 1026906483658948636) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489772093574) (lf 9150593969139103825978) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8781695141208057757862) (lf 7453250294686092181516) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 614411) (lf 1035922481355735084) (lf 614411) (lf 614411)) (node (lf 96768634470564) (lf 1026930672914726952) (lf 96768634470564) (lf 96768634470564)) (node (lf 14027448523) (lf 1035937872303718472) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 108861986488346) (lf 1974385) (lf 1974385))) (node (node (lf 1812127763) (lf 963880277192015879) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 8633977040986658373676) (lf 12282388643) (lf 12282388643)) (node (lf 12618104419007622332438) (lf 8412697198885266473044) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227913) (lf 108864402407486) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 1080990363466727526) (lf 1286173) (lf 1286173)) (node (lf 175926223028256) (lf 8486466144289054965814) (lf 175926223028256) (lf 175926223028256)) (node (lf 8265145767599913156766) (lf 7453115184498247565320) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3440961))) (node (node (node (lf 1335431) (lf 109960223064075) (lf 1335431) (lf 1335431)) (node (lf 30239321546787) (lf 8634103132980131954716) (lf 30239321546787) (lf 30239321546787)) (node (lf 15638012103) (lf 954868679756578880) (lf 15638012103) (lf 15638012103)) (node (lf 1117020816129425608) (lf 7305604288900155785236) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 774704907278172292) (lf 981884783653765174) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879702695) (lf 1080980466318344232) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192777) (lf 8486484168583169130568) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023603) (lf 96767761055776) (lf 2023603) (lf 2023603))) (node (node (lf 1243039678052057092) (lf 125351037075463) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015642841255) (lf 8634040091381441675308) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950549) (lf 8265123247394833252438) (lf 16711950549) (lf 16711950549)) (node (lf 3178773) (lf 15570911306) (lf 3178773) (lf 3178773))) (node (node (lf 2214846491) (lf 963856087935942684) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 8634112154473037873206) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 87970057289736) (lf 1859683) (lf 1859683)) (lf 3244363))) (node (node (node (lf 4630683653) (lf 1035913683047514123) (lf 4630683653) (lf 4630683653)) (node (lf 26940786647049) (lf 1080958476085461032) (lf 26940786647049) (lf 26940786647049)) (node (lf 99739700883462732043010058) (lf 8043744292016778559552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 876645) (lf 1044957169273520148) (lf 876645) (lf 876645))) (node (node (lf 1695879) (lf 963872583899070522) (lf 1695879) (lf 1695879)) (node (lf 62125695672361) (lf 1080989262411497512) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080987069898621072) (lf 1035944469373550668) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2023655) (lf 108862657576996) (lf 2023655) (lf 2023655))) (node (node (lf 10256777031044682629126) (lf 1035944471588290644) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11584834533905444192282) (lf 7379535399074901999670) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14967070875) (lf 9150593986731289870426) (lf 14967070875) (lf 14967070875)) (lf 3490077)) (node (node (lf 14966579355) (lf 8633895967397272535068) (lf 14966579355) (lf 14966579355)) (node (lf 97926090784102505085681668) (lf 8265042167208377647162) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 104462731952136) (lf 1876069) (lf 1876069)) (lf 3408215))) (node (node (node (lf 1122439) (lf 128651921014824) (lf 1122439) (lf 1122439)) (node (lf 6862972516324592599178) (lf 1008908577555300392) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 9150593972437638709312) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503521126143666798638) (lf 108861718052886) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 9731940489) (lf 954868683447631936) (lf 9731940489) (lf 9731940489)) (node (lf 1080969475564880044) (lf 8412553061706957799468) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 186922681647124) (lf 1053965465221333068) (lf 186922681647124) (lf 186922681647124)) (node (lf 16510730462) (lf 7453367402570055188518) (lf 16510730462) (lf 16510730462))) (node (node (lf 1319049) (lf 1117012563684425818) (lf 1319049) (lf 1319049)) (node (lf 106115691405471) (lf 8855337975369133785142) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690034767) (lf 8634112179761805312100) (lf 53332690034767) (lf 53332690034767)) (lf 3211569)) (node (node (lf 106113677893777) (lf 7896071240443822080028) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687899719) (lf 8412670162993851039802) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219110) (lf 7305577262904345001996) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3514795)))) (node (node (node (node (lf 155659) (lf 3408249) (lf 155659) (lf 155659)) (node (lf 55528357437477) (lf 1116978477548535836) (lf 55528357437477) (lf 55528357437477)) (node (lf 40136939708425) (lf 9150611983537613340730) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404901) (lf 108861046964236) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1663115) (lf 1116987274648551468) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 116553870311464) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 8265096218100487585864) (lf 13893198023) (lf 13893198023)) (node (lf 132507191877809) (lf 1044942876024799258) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161191059) (lf 1008916276754251848) (lf 14161191059) (lf 14161191059)) (node (lf 12013838485) (lf 963864884029259820) (lf 12013838485) (lf 12013838485)) (node (lf 14967038103) (lf 8486511196778003169364) (lf 14967038103) (lf 14967038103)) (node (lf 3178765) (lf 108864805060676) (lf 3178765) (lf 3178765))) (node (node (lf 18143888187405) (lf 1117019160754192486) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624206496) (lf 8412697182392592056374) (lf 106115624206496) (lf 106115624206496)) (node (lf 193520556818464) (lf 7305577260705321746440) (lf 193520556818464) (lf 193520556818464)) (lf 3178821))) (node (node (node (lf 1597579) (lf 136348502523915) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 8855473069064303984668) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107132035269) (lf 1035933474257207360) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960523) (lf 7305631310497920057364) (lf 7449960523) (lf 7449960523))) (node (node (lf 647199) (lf 1053942377691824182) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 1053959967663112232) (lf 12819226795) (lf 12819226795)) (node (lf 101553901283135817486237712) (lf 8486529204579442917448) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 135255098540210) (lf 111061412429856) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10537312403) (lf 126450682920971) (lf 10537312403) (lf 10537312403)) (node (lf 855784546461073558) (lf 8634085127377715462188) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711950537) (lf 8855446079352376918102) (lf 16711950537) (lf 16711950537)) (node (lf 3162391) (lf 130855843250256) (lf 3162391) (lf 3162391))) (node (node (lf 2080595991) (lf 1053928081825529884) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 9150639002936354357302) (lf 14161633475) (lf 14161633475)) (node (lf 6913024067) (lf 8781370829800298774536) (lf 6913024067) (lf 6913024067)) (lf 3178833))) (node (node (node (lf 13221568645) (lf 100064618266664) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 954863182198259752) (lf 1400875) (lf 1400875)) (node (lf 129206509461699) (lf 8634040102376557953088) (lf 129206509461699) (lf 129206509461699)) (node (lf 925773) (lf 87970996813846) (lf 925773) (lf 925773))) (node (node (lf 7600842271574581133446) (lf 1026922978950807610) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91880723694654925561987088) (lf 1080992560946429992) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107619411) (lf 981902372551442508) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 7305793448880598712356) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282224791) (lf 1117009264881107028) (lf 12282224791) (lf 12282224791)) (node (lf 102816351084699) (lf 9150422830154240180278) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 9150612001129799385178) (lf 122610245001371) (lf 122610245001371)) (lf 3277089)) (node (node (lf 1318945) (lf 837755297698627612) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 8855337977568157040698) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108474425509) (lf 122054918258696) (lf 128108474425509) (lf 128108474425509)) (lf 3440987))) (node (node (node (lf 1122313) (lf 136348502523944) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 900825483422728232) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436448781) (lf 9150611986836148224064) (lf 5436448781) (lf 5436448781)) (node (lf 132507192090831) (lf 6125039693076896153626) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10805715081) (lf 1026926277217255488) (lf 10805715081) (lf 10805715081)) (node (lf 1080969475564863632) (lf 7379562415175108132908) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 117112149942421) (lf 1053967664244621388) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162371) (lf 107763548586026) (lf 3162371) (lf 3162371))) (node (node (lf 50031738740763) (lf 1035951066443415563) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575599) (lf 981884780365316150) (lf 12953575599) (lf 12953575599)) (node (lf 12913153249393756520478) (lf 9150639028225121796196) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3359031)) (node (node (lf 1335331) (lf 8633941003393546321948) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 8412679170193105797178) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643239) (lf 7231817308207136849932) (lf 128108608643239) (lf 128108608643239)) (lf 3359079)))) (node (node (node (node (lf 548899) (lf 3506553) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 8855401011470265925660) (lf 11611185315) (lf 11611185315)) (node (lf 1477220814650114056) (lf 9150666026733141884986) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 132506789404873) (lf 15570403340) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81000833945388945089052676) (lf 864791193073483830) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 125351037075496) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 8855392028460266979400) (lf 16040714439) (lf 16040714439)) (node (lf 132507124760752) (lf 91270202834976) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12013756563) (lf 1053952273028038728) (lf 12013756563) (lf 12013756563)) (node (lf 11946721428) (lf 1053936877918847020) (lf 11946721428) (lf 11946721428)) (node (lf 118211661586583) (lf 8634103163766457532500) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293453) (lf 15570862148) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397525) (lf 1117024658043895920) (lf 88521223397525) (lf 88521223397525)) (node (lf 1597507) (lf 8412724203990356328502) (lf 1597507) (lf 1597507)) (node (lf 15101321377) (lf 82472499068936) (lf 15101321377) (lf 15101321377)) (lf 3211591))) (node (node (node (lf 7158066364012550996100) (lf 864776899690758172) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 9150666010240467468316) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128106595131529) (lf 7896161332227578953792) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407411962059) (lf 7674593213570546450452) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302673) (lf 1116992772475125814) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 1026940568519524392) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353743) (lf 8634112164368642523208) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147447) (lf 130852622024736) (lf 8121147447) (lf 8121147447))) (node (node (lf 1745045) (lf 131950455947340) (lf 1745045) (lf 1745045)) (node (lf 1107989974220062870) (lf 9150611975841031946284) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1117015867253227720) (lf 9150611998930776129622) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3326231) (lf 1044943978355015748) (lf 3326231) (lf 3326231))) (node (node (lf 6375596055) (lf 774704902915325980) (lf 6375596055) (lf 6375596055)) (node (lf 42336097181763) (lf 8265006138411358617658) (lf 42336097181763) (lf 42336097181763)) (node (lf 15772459235) (lf 91268592222216) (lf 15772459235) (lf 15772459235)) (lf 3293521))) (node (node (node (lf 11074183301) (lf 9060319272) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 1026920777309929512) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1053955576127045770) (lf 8412697187890150195264) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 630829) (lf 91269531746326) (lf 630829) (lf 630829))) (node (node (lf 3288473613) (lf 1080966174479351866) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 819749695282135084) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698602707) (lf 1080981565829988428) (lf 14698602707) (lf 14698602707)) (node (lf 25233924214) (lf 104464745218086) (lf 25233924214) (lf 25233924214))) (node (node (lf 10134659209) (lf 1035945571099918422) (lf 10134659209) (lf 10134659209)) (node (lf 102816283967642) (lf 8412580088802280210486) (lf 102816283967642) (lf 102816283967642)) (node (lf 1794261) (lf 8486529217773582450784) (lf 1794261) (lf 1794261)) (lf 3162407)) (node (node (lf 10625612834976808796176) (lf 8412553052910864777244) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125908377182341) (lf 981886979388571706) (lf 125908377182341) (lf 125908377182341)) (node (lf 127558718603428) (lf 7674728314962298044424) (lf 127558718603428) (lf 127558718603428)) (lf 3244383))) (node (node (node (lf 79791760605864921497911300) (lf 900814492534374444) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288703019) (lf 981890277923356712) (lf 3288703019) (lf 3288703019)) (node (lf 6376005711) (lf 8855491103254022799424) (lf 6376005711) (lf 6376005711)) (node (lf 16175194319) (lf 7674566195271317061658) (lf 16175194319) (lf 16175194319))) (node (node (lf 14027071633) (lf 1035933474257109003) (lf 14027071633) (lf 14027071633)) (node (lf 3691405331) (lf 8412580083304722071596) (lf 3691405331) (lf 3691405331)) (node (lf 14295802005) (lf 1080990361923141708) (lf 14295802005) (lf 14295802005)) (node (lf 3293443) (lf 104465416306736) (lf 3293443) (lf 3293443))) (node (node (lf 102814874558611) (lf 1035953267681312868) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325103) (lf 1053942375476985910) (lf 12819325103) (lf 12819325103)) (node (lf 15101321431) (lf 9150666050922397696102) (lf 15101321431) (lf 15101321431)) (lf 3522871)) (node (node (lf 2886000675) (lf 7896107269240841109532) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 8412697184591615311930) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805324288199) (lf 87970325725196) (lf 135805324288199) (lf 135805324288199)) (lf 3211631)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 8486511165991677591580) (lf 15369347237) (lf 15369347237)) (node (lf 110514274869385) (lf 8412616123096857378880) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899593) (lf 8781559983183671934988) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 6346382602072256233604) (lf 100064618446902) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 136347495530536) (lf 4228243495) (lf 4228243495)) (node (lf 53331750412365) (lf 8486466154184659615816) (lf 53331750412365) (lf 53331750412365)) (node (lf 974899) (lf 7674593220167616217120) (lf 974899) (lf 974899))) (node (node (lf 46731190509587) (lf 1117002667811340360) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638307581975) (lf 8412670155297269645356) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950551) (lf 8855473099850629562452) (lf 16711950551) (lf 16711950551)) (node (lf 3244303) (lf 122059079008326) (lf 3244303) (lf 3244303))) (node (node (lf 10805813389) (lf 837755296490520604) (lf 10805813389) (lf 10805813389)) (node (lf 5033746499) (lf 8486529194683838267446) (lf 5033746499) (lf 5033746499)) (node (lf 1843409) (lf 6125012661583527231496) (lf 1843409) (lf 1843409)) (lf 3408201))) (node (node (node (lf 4630585349) (lf 963856091224653852) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 900814488306286632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012041) (lf 8486457142587358347328) (lf 15638012041) (lf 15638012041)) (node (lf 130857655943338) (lf 7305793440084505690132) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1433739) (lf 102259682131975) (lf 1433739) (lf 1433739)) (node (lf 35737416622121) (lf 1053965465221333032) (lf 35737416622121) (lf 35737416622121)) (node (lf 1080987069898670280) (lf 9150666034429723279432) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2040055) (lf 7674737335355692335136) (lf 2040055) (lf 2040055))) (node (node (lf 1237015) (lf 1008922873824018516) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629418) (lf 8855491092258906521644) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275482) (lf 9150639020528540401750) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277083) (lf 1044949476047454278) (lf 3277083) (lf 3277083))) (node (node (lf 12819112095) (lf 6863008536317934354460) (lf 12819112095) (lf 12819112095)) (node (lf 55530505183301) (lf 900822185156345914) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 8191102041038283653128) (lf 15504007363) (lf 15504007363)) (lf 3424597))) (node (node (node (lf 73735) (lf 125353386082344) (lf 73735) (lf 73735)) (node (lf 129204227498147) (lf 864793387331960872) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921925) (lf 8412724209487914467392) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856897071) (lf 96767089967126) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5435957257) (lf 900825483422728203) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607917) (lf 837764093791649836) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569875) (lf 1053962166686400588) (lf 14698569875) (lf 14698569875)) (node (lf 16577847519) (lf 114360350015526) (lf 16577847519) (lf 16577847519))) (node (node (lf 1237129) (lf 1008926172358901850) (lf 1237129) (lf 1237129)) (node (lf 35738356211743) (lf 900819986133090358) (lf 35738356211743) (lf 35738356211743)) (node (lf 1745053) (lf 8855473106447699329120) (lf 1745053) (lf 1745053)) (lf 3195179)) (node (node (lf 10805829789) (lf 9150422815860589019164) (lf 10805829789) (lf 10805829789)) (node (lf 8412670170696942895236) (lf 1053944574500241466) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1044949471886704648) (lf 1892455) (lf 1892455)) (lf 3375457))) (node (node (node (lf 1138699) (lf 954857688062918700) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 1116998268757737512) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 963880277192048712) (lf 7449731147) (lf 7449731147)) (node (lf 16040943823) (lf 7674593216869081333786) (lf 16040943823) (lf 16040943823))) (node (node (lf 1543675923) (lf 1116998269764829248) (lf 1543675923) (lf 1543675923)) (node (lf 1532083) (lf 9150449846254446313516) (lf 1532083) (lf 1532083)) (node (lf 52232641372183) (lf 1117024657037197388) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 122057602613296) (lf 3514795) (lf 3514795))) (node (node (lf 8043492070650799079562) (lf 1080989264223535204) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7084410014100092207262) (lf 8412670160794827784246) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967070927) (lf 5903588682303826657288) (lf 14967070927) (lf 14967070927)) (lf 3506491)) (node (node (lf 15235063971) (lf 9150485866255372320796) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044291) (lf 8412724206189379584058) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941383) (lf 91268860657676) (lf 135805726941383) (lf 135805726941383)) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p29960 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20743c84753903a1d4a350c8090d411ffe40386a08fd3201435046f78ffe1a822d9c7e90b65006637b80188deb1bd400c46f38de60062378c6f100311bbe3778018a047036c02f90229fd3041c0308fe8a0d7069c835500d80d640327cbc08d1f2d41b602d8f629edb03dc7b64455811e1152053c089014d028e04480a2846f01ac11b4457811e115a22dc08f08b508ee035823a847301ac11c423d80d608f2137c08d04dd099e046826684d30234134426b811a09aa7a8c08d1ea109b6046826c880701b4201415380d2054a050c0890141027e044809e814b0224052407d80ce01f208cc08b023105fe045817e82fb022c0be41838116060a202c06d0809101e0368406880301b42004f7b87523dea7b2c04d1ec910f6079843c847f01ac11f4fe5856e3f92811d02300e541ae0418101031205c2834c5c3006d400e06e9002a03b06c4031831f20393dd62ce8f74a0cf1694262440980da1022108c27d0421419633686ec9cd33b7418f8e688f5b1e0c3d6473990361ce2831c08101ae09f40218094a0c300cc1f0505f837a033a82ec1f904493d4e0468f52a0b7019c026807c8e43125430640b18e4202c282cc18b1415415e07c848b019d333e27f8ccea0ab3fec04c472d8ff21cb2829c41120a31a24257504f8706075a820c7950e053fde02f80871fee4102809d01303b91e9640e87a49fd7023415280ce88b3023c22c479985c2033a38fc0b11fd6051a38dc0b10e361c7c40d880b0e061e6403a800907d9413620984aca0970e0c4f0504981760bb2823c5c70449411601c8098a08311cc02f839f2081410e02f904188220fba81ed03d016140fe3d784aea07b1c7c38380768e4b1c94058503b80be051a81cc35b03ad3d7e2c58f5ea06f1c1c3d950358e3602c2400c81f10021a82819c69105d940c602f8243007a01ca3b4c7070ed140be2c584b2a05b0e04176502b8d220ba27f0c0b11fc20772814c7330e791d963ed87648f27202c3c9479d8f061e727fdcffb01611c7638e80b09fcf0cf40588fe702e13d7e05884b31ebe1c6a813c03b00be036c0c480750e531ca40915025a01e0e2a811d00703ad408602f80d3012a01d480fc7070e254076083814484a70cf4129501b899e159429f4fd180d63f4280ccd49088a33b280bc08504a54056162838a8ef7207c3bd50138e661d32808c7b90f061c6238bc7650fb61c5a800c08901d60a14800500f90221e1a37dc6fb0f71403615382368eb71ff43ad46ff8dfe1f0a7e8c2a71fa1402e263858e8f9b207c3e647858e661d823bcc77910421e12408c81310211c8e39180b08f7b207c3de500982660c4a394c729103a1c127f2c48d019d1d7e12a80b11fca1d7a3aec81b0eb9401e3a6870790161c1a801c063048a400a802c8210ef11d9e3af876705a1400e01d80728e232074388500180a6027a7ffc81d0ebd08c603182309ffb069c0c580b1012e3fee38d881b0e1d3fe606b827d05a13fde3ce86fb81621bec3924ff58e3e02c27f9c80b0f3108c60fb82309fe3041c3b6443d809a10f2169c2d301611d9e40e87669fdf023c24380ce9fdb3fac058476d8eda02c2399c80b0e653fae399880b0e3d1db6390873502890b4e39182d30df31be43b6472f90361cba7eac07301623f54381473f8ff21cfa7f4c1af02891d5e40d87568e77207439d479590361e527f3c73b1fcb207438e4fe38e9207627f0cfd50e91060604581809fbf02dc1724fdd83ae048c7edc74b1fb320743944fd7811a0abc1354185811604440c24fd590361c6a7e9c06b05663f460fc82369f9f01ac15981f9047110c602784309f9b022c0c247778ce61ba2380c7010eed081610182050d5d1b5e3e186d70dff1bfc40b47858f0a0e1a7e5c15106693f2635986d49f473e8c3bc46fd90221bf43c383849f8f073c1ca4fc58d720f9c2814fc385fa0c4a7e0cf7d006d3efe2c784cb0fc61efc2734fbd859a2cd27ddc1331f693ee61c383231f6f1e143b7c8210edd3ed617f83129f671ef440f87e09f630bfc7d7c13706253eb611683209007200c35047458e8a1efe40987be9f571afc3744fa98fa21f9c3bf4fa78f761f2e41087ca9f4b1f2c7d1c82110193e8637e877306453e7e29f8f9d8d421f3c40988029f371eec3e2c8210f893e6617182db019d3e5e15782669f2b1b547c9c58d098f204440987e2897f12fc05d84c69f23132c2724f8f803e00cc1ed4f8d86a60d5c7c5c08d03f60abc1344f8986d20d4a7adc3a91eb51176047848f0752117228cc495039614642c34f8780da100c36684009f0b1e6c39ac7f90e693e0e20185ed8bda17dc3574f8185fe0c427bfc0c1018e00da7bec1fd03fe1aba7bdc06d091e10027bcc499019d3dde08784e09eeb122c7b9c1c10b0d3dc623984b08fa7206c3e94f6f816a030c0f6443d80ce10f403e4f6d8b3a3dae24584c49ed30bb47b3c0c903d93d9603380f100f93d8e033843700f93d8625687951ebf206c3d74f5d825a085c01b4f5b811e123c22a4f57811e0e8c7ab4f59891201b420c83a1080510c603380f3086201f27abc48708a93d56111821b006d3d4e158826a9ea3080413347eb903e1faa7a7c4450a813d3635a86d6823304640bf4f4b8d6e1b5a26ac4d309aa00da7a4c2f306b60cfa11fc201055a08fa7a3c565099e14f27a2c22d04913d0e25184a719d5) (ReplayFast.packedGroup 6 0x23415780cea28318f422e513f856608da89ec117069615f47e6513b822e3f3289cc6f10e091c7e030871ea26f16fc139c6cf0d5d07ce14881f304e6095216ac68905a944d62899133838604440a951318a1644be24a840687c7123c1f14fed83523fb40a442ef869a3e5a173c2ef01720b9a896c363060a0d42895c4cb09cd449e362861b0db94496085817ca01f1d0c3f0498d86b20e4a1f1c3a908050f661ec802307c526261d183da93071aac2ed496f843e0c5a4b2c61d0ba9252617f8316925f0544368851a91ef0bf418a488984c20d5a416c5b70c751e663f0858c898f131c36a457b902e1b521a1c7e10fc61ef440884e70d3a1b5211fc5bb0b7200da03fc965225601fc497419385b21e6203fc8f7032625bc2bc857b047e1f3c408882d00fe165434b83430dd20aa406782e10cae222247bc23f0f9e24bc47b86e70d621afc88e898c91ef19b43248982915b19e406748478d6a1b543a3d00f070d08fe0c9823f12dd0d0e35886bf0daa263211fc083010e15542ad89488327259411f877f0fa20d0c42380810e8e020c0c981cf115a23dc892888912f30b7c1ca43438106021c2af8559129108fe8938979047e020c042892f0c9e192432b8989130622242db866d0dd218f41ac8261068525964c4864f125d25264b29119129144ae33689830c9224ba894c1cf0725449e329892ea24b195c49748d184c218f21a1c34311a1448e17f8350a2430b7c34b511f856225660fd8268915b020c0408346847f1b244ac86bf131a1b2c4568083010e020411f88f71e96203c3a187cd1e8e25942ac8847068f074c0c9423f8d92256435f898d0d961ac43538083068e08fc4b28f89a03639a688e87ce847f22b4043911f11a23e241a8854b02f205ec11f81531cd1447e1798083010a447c1a243478d7e263436588ad0d62020c042835906d223441798347223f1df488ec8110da9446e24584bd019d44662668540a22f021c23f87e6a22b022407480cea2270e8420d84008fd3179c3f687e8a223015405050b381ee42ca887c72f0e1d44360c78094a21716f431d510981ae119c0228098a20f00fc20783ef220b410403a5103838604440be51018a8e16542c390ff8d921ba287ec11705fe05f287dc0f11ec7013c7b15023870606ac81150f9836a0c7c0a250f78ba610cc1ee50f58a1e054a879c22506020c4a878c0d9008a11b404c50ef809a10fc03e50698b8a41a2876c033021a043c20490eb8bf617fc35750e9875a0eac3574fe7810a0a6c7f350e7833e0282784c051210939a67348f08a1cb0e9c1ed50e38912100a870c7f10f9e14f286fc6770dcd43762b281d8a14f03ac85350db85fa0c42819c0f920653ca62cb81ec9e3711e423a8f291e3617cc86cc41d0805435e0c581d69c3f11e470f50d588ee1f9a869c0690392033a868c5d309e20f7a867c6c90aee1baa866c039082611b403a90cba03e025a864cfb70709431e02980a2a18b19fc3734fe38e5e3f8a861c5b70ba94306336863ea17f0aac34682e8a17b0144050505f80d2417a85dc7610e66407285cc049014142de14e8ff4a16b033426045a38b461302859c59d03d9429e02990a6a16307341bf50af867a06c40b850ad86ce033a855c6410d560c4a854c2a9039a415a853c28501453de60e68f78a14b16f432050a387320fb2850c66f019d3f960e480691fc9427e0ec80970e221d2a84ec3a707bd426e01c818b20453de615b8f78a13316dc32050978e561c4a84ac5cf0d5d41fe83f8122a12711b404b50918f961f7c2c6508f807201ca846c4890801422e0a390898e6a1bd2843c4890981421607681a10141420e1d083daa1033df4112507f8e5e1c9a83ec7e71fc540fe3f3903ea0f71e043505029828e40a40b950798ff2199a83bc27101454136826837ea0eb1cb437a507385fe0d5a838c39506fd0cee19d8170a0df1c1c03b5055892e0e84201505386fe1b24826c2b70dcd41161cc83eea0871b24373476785221d9c12a503b874210741ef50358ba60f7a817c7c90ffd409e08381a70e261c3c38a87330e721d3c0a2817103ae0c6c19d838106fd408604a8ffd8e261cac0914ff78e021a821d3c3a7074a1aba7c1c1b30fcd3da636485770dcd3d7607b84c0865f0cbc35383369043020482a481f81aa3ff240ec06d1f05206e0729052902711ec7fb480b826a3d72129c08504a5202606f904c900f11dc81748058202409a401c08120411ff607a8f688ff706a481d47f588ea410a3f9c081208901de02f807680e7017c039407580be01d203cc05f00f105c604181708133020404c4255810a09520b9c08302e50fbe03283ee812b020404a4449810e11221f6c06507d90fce03283f287e301941f8414780c2051a0a4c061029105160308144888f021c223444b810e112a04bc081012d026e040809a84af021412b444d810e11323f8c81310051fbe40987f08ee7204c3b94743903e1d0a379c80b0de51cae405872a8fcf206c81a46ef90361bba3d1c81b0fe91e3640d87a28f171e343c547818f1a1e023f2c7e70fc91f463f387d08f931f9c3e447c38fce1f0a3a3c7e70e8d1fb63fe87f28f431ff43d047dd8ffa1fb237bc8210ded1f6e41087ee8f071e0c3ee47b98f061ee22d9c7db0b651fe63ed87fa8eab1f6c3aa47d98ff21f623a7c7f90e9d1bc640e86f08f23)) (q (ReplayFast.packedGroup 6 0x1afc05a806d0052006c36e9191066e131478e9193232e0f7c8c7885b07ce21528cbc0671b9a01b478e8f13081e21528c9c0671b9a01b478e80691cd6031405a805d0052006c12282431dfa3b24174827f050a09c47798e13053200e406985450a8e0f6c7928e891e2611ec23381af10410cde06380c30b0e464435f86dd016a01b403380290036185430d83df232e15642a284c101423c9478e8dcd1e26384c23d839f066e034c88343378052006c1ef822d066e464a8ccc06d00ce372c1218ec6866f178c036806b00d2019c43683e70dca0cdc45251978052006c1ef806d10b6215442c886310be0f9c1e08f0ea32b01b40338dcb048a3bea8c9c06b00d22424482890f122a244435c84cb045a16a444d833505e220043cc5191818e02d403584c11dbd1f7e2658fc50b1a1f143ef518f8c22218a8c6c6e71e56266606380b51331462e035806906da0cba004c7090f3610441f6800900e93ee60d781b11f7141be256906f0f6546263c987a6a30f3dfc2015185892e100a8c1c3a308a93ca607a838d1e511d9636586e88e830a5c06b8ff484af081411b4007867a09d40038171000a004c12b40078e821cfc3b2871504a6001c04a42578522095a8c0c3b10d5d45f62a78f5aa05306bc0838189205145be073807ca14b1d1c36c47bf8f7e1e1a34fc4930c6e0ec422b469d8b7a1a7c34e910b0c7a110c127853d1f520cfa84dc77f0fa214fa830c64919ad3e862ae817e9f3f0bcc0b68f9e9e4719cc754c6c70dcd262e0df91429313175c2ea805b131126161818131062d25ee1e783d5006d22ce00f90609157023c04690a490db3c646e9840f1e45218641a88b910c121a66db8ed9081e3b6a430c83510c221a435f886090d3226436e85350c49218641a889910c222e431148659da23b7431a8ee490c302fc0168237106a226443088b310da235c4c54861906a2264047808d1156219484c864d10c1219643280c1017e21a4342865b1e6522ae41a8899018202fc047808d11563bd4793897b0d0a261431a8f3292f7023c04690990c9a25ea455c0bf005a08dc41a88990182023c04688d71d521a1484c864d11553aa605f802d046e235c799808f011a196432d863f115d235e1168ee2919f20d444c88d71172233a741c6c10c321b72467c64d119d38ae14e871e9c4707ac1c947778d8e1dda705c5d70d560c426f2c1a72135266634584c4931f07ac1ca48e98786222e3ff87c309c921f61e184e4906b21f441a86510c9619544bf888d12f920d6047808d2132192c41a48859c56388c0c58de290fb21f4047808d0ca619244429099111522e6044808d11d122de23f88418cd21fe439148358cae24d2419c4cd09cd16ce05e8835117220cc6f2802b02a621043648525109622dc4b382f302da0d043bf87d10b661a7435d853f131e158c373867b0ce6265432289988b6720d46f288b9106602f401581530a4a212c45b82f3108216cc4b345eb8bd61aba6f2c359005602f46f28152906702f4015815310660d646f2c6c90a1e1baa4c6c289017e26324c8c0890512263605982ec91d3087c14548998112023416f8288906705644194841811e022c8b74833906a20cc09f88410d6e0bcc8be488d811e0234860487390e62644328888a90e71914325888c9083023c044808d131a21cc14482df116642ac32288ae82ab05541c9483390662264044808d131a21cc14482b9106f0e14408c78710221b62419c8b9106a04fc044808d05e61adc420883706461dc43b9877b0f0e3d241c282b904ee0a244194841817a02fc1bf88b9106a02cc04488e9108215540f68e0b01163a0a420cea9108123a635b82f30b6704fc7d040198b660062453c3590dd5225635b917c908320d445c8841114e1adc179813f017e02f4044837f11d20d6c44a83231bca0d048bfc77b0ee145f619186d522f71c0440c51799eca0e527d0c16d06823e843be517783ee1bba8bac7c3102e3d2a4c6c08f011a192c32a898d115d3aa60aa802b017a22e40a988a710823aa44745173807201d480f87f2931b426445548958d6e0bcc1ad8fb8906b225441a88b98112022c0ac815d0345225644a802b017a054c09f88b90a4a236c35b815902ba1b54406876f22e62634191517385e20c4a6f9c18f031237ca8b8c0bf01660ba28b6c66d0d2d37960c4818b1bc922e645c8895005602f40a980bf06fe45b4754516f89ae15f42a9516d830e02f40158153017e0dfc05990cf03d93aa6044916d1c160d6c8b74e0b9c16062c754516fa2da022486788cd03a637dc0c681591c5545b60458e711d06074c1ad90cf119945ae1568201047145a61539162a2cf01540514a8395462a3c1df8a82a2cb081c10486aea2c707e411c50d9874243628b0c1070e3d457e043847d0fcd39ee73e84671cf5457607582810145456e0e29159869a05f28abc62d04d1455607a9153837e033a8a8c0f5229f0704067514d892e101a8a5c2a504fe45260fd8266a20b06fc0b7501780b64272710d143019e022c1ab49299c4224041e089289c430f0c1de89109c3b44141f6444b8896388423f8e1c9c3f00e423180968e2f14ec223425784ea095a225c4731c3d095e04a8717202d05be154837e802f11fc31a829d01b2118c04b870f0eba1e34224844b001a005c88b816f04ad451e80f8094a28b037c239871ea287) (ReplayFast.packedGroup 6 0x13d4205806d00d63b6c79084a923322172420c84100da38ea420c40b018e02d442084111b1e391472385990981363e42081430816363c71f8e329c6f091442e4e338816103c2088e411c6e38cc721c4f1095138de0358e37048621726c7c40b1082103c208806b0052006c72185991c6e39042cd8e3101b614a425483df1c66171c6c74e438b3e390a73ac52907b537c60c58df09083019c6c5482f8daa1bde37b880c8287019c2c48e750286362a007c79b1fe61cd47fa800f028d050e2c48e7500da019c6e582151f26050410a8e751f66019c06380b5081637342628dd10d223714070806b1b6e26646e985e30906050c34380691b2e06a402e86d9105e21027dfc7f90cd13ece03381631b4d3e6e2da85d691ff01ac0338db6903f21240e988fe8c17020c40f46078c161a8c3034ef7835239ba73ac2150816031c05a8e75098238f273ac1631cea102c0a0853709ea3bda794cf17081e3c8277bc06d0816085471f8ef19e3a3b3e2078f129ceb0854205806b0052006c28e82ef081e39d476f8eb11e263cb406d83df0952171c7648d8f807a363a73ac40b1c7f031c05a84c09bf7091477c44a98052006c81a42ef818e02d403684c11e390856205806d00d6019c014801b095225546e58edb235e3c841778e3b09ea0f7c2e385d323323b1c01e903103e20852177c06d12aa019c6e591af1e3e01a4733806b1db6128425484a708160504061811d007603fc6fd87030e0a1c2c39787111fb21be487c8f0705de383c71f81691e5206640c38e87024a06bc27181471cbf13e429b4e3f80da01ac76d80b500363bec8ca829320ee0b42177c06700da372c01d80c3004e025c3f98187031e06341388ead1d0e0bbc7948ef104ea3bea6fdc06700da372c790806b1db600a400d903121a23b1a6f8c0810072025c389870f0e0e1ccc3f380730452051219bc18f066d36ce6d98e75031a37ea6d9c18f031237c26c7c1f1048640c410ac7050ea608526c6c8230fcd261e30786cd232125de18f829f1fd9256e36391a292ab10342088067125237224a3c39f088d24a6205887f8052006c27883da8fff06bc8b04337812e425c092414385420a4c6e9868d1b89050619b8143235a05043ff852d0816031405a806d00d6019c014801b10fe372c76d91af07be186c8d582ed232921fe20580c5016a01ac0338029003610442068db71b920f7c30d91ab0ba60bb48d047ff881601b40338029003614b4292895310fe185430d87fe90ff217447580c5016a01b4033897305da0b346e284111df51ffe4b683df07ce0fa68d78dca8283469c44091ad0a6a149448486bd0a5a2414265890f1252209c19b806d00d601a4033805d0052006c42a89470c2a186c43f891107be08b42d48edb1b6e395c76c83e901be05043ff803f129b0bd489c8074928f050c8d691a7110214d442a852512121af429689050996243c46e89290db60cdc06280b500da01ac03482ed12360b347698e5f1dfe466c18e831f0ffe189477b85a70dca18324a1c0671ba124de7d984ea925301a403387c30fca44ac2c7811d110f073c0b441438a5a050c8d648818a6a226a43fc5351229083e01f807507921e4438241438a6a050c10783370c36246c48784a51201050e107861b0c22050c08e83370a4a21fc440893f094e2532440c33712b6129c4c3487f866e104c6c7420f8286047419b85351252363410786151236128449b420f8a4a050c08e8535041e24444bb89551f7e250a107c14302c614d4494820f123625e432a8876841f050c0b18525023a0cdc29a89290052006c1ef806d00ce009c4408947127a25341f3897910b2089443f820f1d9e104c6d9488192b60f0427587bb0f8a25e444386551102132c7e248878caa221a6c6c90f127e25a44b98525078218544c3c95312da132c7e28f9b09d124a619b89290c9a25a2494c535094e38fa0a1c53502860cdc014801b125236341ef86110c3614944c384a712b625324c3c06d12a625b41f38e3a92b7261c4ad8fbf89963f147cd912a9253050c0348067121e241429281691212073c7df4143925214d419b806d0052006c0a186150c220f7c8d7891b1c7f193448841438db624a40a18535066e01b4014801b2316466c1ef91af2339050e03485250a6a00ec19b80df00da01ac02e8e571db63b8423a8411104e241403a890923161c1c26585011136050c1898fb51fea0bc435588bb06c23b5c19086e50ee2183477288010bc22452494c535066e030c03480670052006c71f890502d2079441c91a7062643f48d8919b07be24a46e451b1816a01ac033801b1b3e06340508d809c7f0cdc03580670052006c6c78db71b920f7c8c5919a9b1f0cdc0368067081a372a6c6c06d1b1a10442098e3e9b1b01b40338d8f081a36328d4d1a910b146be20884131e1d466e8cd91ab10b946b635f86dca357187c30d8855094e21aa8d3c6c52319466e308861b2336469c25388b1045a261a883c399220d466e308861f23351da63b482d0a353251c11688a2a34f22a4116896ca34b22a44b6822d10b9255e4ab88a5045a216a8d1c06d00d619cc30551a19b6209046e2519f848a090c761519d90aa466e44d822d1229465e10f919393060c428c6c06b00d20bf419a43378d7e14d429685250dba0cdc8c6519180da01ac8c7c5b50c110cde06380c30b0e))) (q (q (ReplayFast.packedGroup 6 0xa5400350f780b643da87ac1cb21e93f9e0d88fe68f47036c3d145a381c2168a1c4c0d50711002606f80088e8302043a042d581ca0b52876c1c722013aee24b90ec903711e440d481381be204a283c6b50a0d391e24e8eba8087010c7234eb980c63ae2849c0d9212544361549154a05703e481550e780824432866c0d92199094e14d8252900f038c40348038072200a43fc47310fd43460e382ee8eaf03ac3ab4e4580823912859c1c121651fce06987f2a17304cc7e1509f809245ba7a8c2ad1ea1425e15880cea10b12542859112a0ef1a9c1a846ff8dfe3d3281ac6110db90cc61828330a0630db43b242a7854e08f238dc71b0006004470e4fed83f208ea7e2c5b70bad3e4e35683349e530bfc1a940a581da0292793c493056218e43424f1f9e4e3ccc31a8ef49de33bbc778864f0c9a33ba778ceef1ada194c67d4eef8c8a19243238cf08a0f132c2834ebb88223f1273ac0f105d9399e1ab827f1f19390e1e183c115011f2601c87c89c6f039c85c4dab83f608926c6c6af074e25562e0803692530e84846487f8736117c22348258be64612408c59f097d1f26069914700e51e8e0d78fe31fd11e2601d80dd00e51db613082868eaf0a0402a809e8ccb16a441745a3831e3fb22d0c4cd09c90e260208daa85df153c0bf429f8a3614da149c1a901c21c7a10ac4e10d5d050e3f28788804f009c0338215052625546e64027842a102c06380b50822009c06d81431e5a168c75a4143804e036c06e80d30286382481a8ea68287102c06380b505de0854208840b00da21fc7784027842a1044205806d00d6009c0a18ef11dbe3cb48188e431d91050e0a18027042a103c20580c7016a01b4035829f1e523b648018ef905df1a44261429f8816031c05a8029003639d42604027842a104420580c7016a009c79685a31f25009e494802685273e4c2059076846306dc27f8146804f1c0c39782150822103c0a180691e26399407f80270b4a0bbc75584ff0ff5009e10a840f00d63b642088f130e161be438187a30eae102c06380c5016a01b40338027098a2664343869110da3be424185e3052e091416882310cca09c48ab8eee842b102c06380b500da3aec7c98215235e168c78e421580da3c847c985a11d7601b420581431f2601a473390771e3a037c0358edb00ba085478f81b708ee0a7c77d87c90526400c6c68702853f3aec0a1806900da399c07f840b1f2641dc78e80df042a3c7c0db8477053e01ac76d80c3016a0e340f681870712051c0a284f9063613c4014801b07be466c29b43899d7601b4205814300763e4c0348e6720ee3c7406f80ff00d63b6c39887351fb21c24092903109c612a4763429f80d201b4733806b1db601741978f07053e0c7c412876c842b01b42058f9300d2399c83b8f1d00d63b6c2b18141042a25d471b838906b20c7c19788a8871301b477d81cf1e0e0e344758811071138de75d806d08163e4c83b8f1d0ac608540358e371db541de06380b50b4540d605a801b21cd3fb613e80949f8b3cdc2098f3e9f67167c260495389c60f6a3e4c06d00d6465476d457b89961ad44a986d48a07140c3e4857a9f27050c08e8f1580d2019c0b44ebb80da019c6e54e45831e391275cc08503ee1bc2722c0d5012d37c6395873c9b57063c84f43378082035419b4d8b8cf618320a1c0c71c8a02d42058dab098a37c4494814300da01ac034806700ba006c6c58dcb1b6e365c6e484811ba206dc27f839913321a444368dc50bc60fcc3ce8eb9210a360a6d5cdf1125201b40338dcb1b9210346e64da99b5236b42068daa9d73020414980d70e4939166f8892900da019c6e58dc9081a167c6e64df19be2167c0638df1016a102c2604df19c8a104c6f8806d1e39391e13e80989c8b37c4494806d1e1d39062da85d49c7f15b4719c7830e6d37c67198df10822103c49481430816031c05a806d00d601a47788e651db2130c41486911df138ce20889290816031c05a806d0a4213047784df1925201b47944ddd80d2019c0d681b71b251bee37d84b0930f261c3924d8f8dfe1b624a1c0db1285261e3c1857292ef1ab4353851a92a71bfc2724943820e37c2414c48100ba06dc27f882901ba091414987e70e3e1c0c00280728957093c7a441438956019c6e78593028524fe6ee84671b1112ae0a18593095523fe75884111d59210675c84111d7513ce0b18eb2895701b478f84110b3e3caa177cf130b323c520a1c143028225d417784ab12da0f9c35989530daa203c3de8841081e1474279484180ce37440a1814112ea12ac4b686b30daa203c3de82ef1082102c03580671b6e178c6e989991b9a10346e484f509e713ac49f44ab85de050c0a0882b1082102c06380b500da01ac034806700ba00a400d8987128613cc27a88ff1b9e365c29b816307be13e43668da70c1e173426289730c1a3734255847512ee1b946e344f3828621041778943130e102c06380b500ce37242068dcd098a183c4b483c109e624fa4a1c943130f050420580c7016a01b4014801b0822363c7948f2d09ea131429b898707bd363e208840b018e02d403580290036363c27a83df0952183c262885d1dbe37ee1218ec89b1f103c208840b018e02d40368d8f098a3bc26c7c06d00d621747788ed90d2237ea177cd8f081601b40338dcb235e0bba6c7c1431082) (ReplayFast.packedGroup 6 0xa3414582d704dd04ae15282e882370c3401b812b02ee136c08d52e581ce028a971c5b907a21752003c0d7000d4b860d1913302d14b7e39d8704a5bb121c26052db8b7608642eb52d9837e068a6e3ced70486371a96bc51121d100862dd8020829b13641d9411b829a046a96ac28b051a0b6413752d38ba60eca89bc2fd226d4b4633882a50d2d4b3e32b864b17bd4b36335863ca58307ec960519d8d9a46728f0c5db00b24782963c08f258d4b0e0e68352a3c34b0c8f05093819a424a152c2a5055618f2965c98910594b261528266a4bf02dc92f4fdf81923f7a849c0bb05c934fe02290929a5707147e64cd99a56336469f52c7874600da962c45b0b724b0e1d185da8043008401a91e0a583033413352bf954208b468752bd81fe051a95dc2df0519496e1d784548da31b4492d51f99b622a3211cc2b304711ffe27f87fe91ff23fc6d34d059a0a47e468552b98bc6441a8e9d1d308b14abe34d92af0d294ade95486aea56b00ec03a52a187424aa28cfd0f502d136c69508db1233e3b02368c6d123394ace2eb86ab0b7216ec18b92b1825e00da954c301060600da184c30706114a8695492a0a55f12342604309861200da76ac48b0981395676a84ff1ca9366e6cd84ff1bb54ab60138854a55712842c84985930a0c5c18080369a4f13942d084cb1a4d4aa612382411b6d3c066e88f01254f091477152a5843e0a327e5c6d11f954a8e0998318a5433b4c8cf8dc48e37019438d529f821a043c357529d8c221b0430451bf83c646fa94dc5590b6e098431e8641092611541d190ad843e176a1b2c36521594a6615282e8a52f1b3430247c984fa1f2294ac6890df54a4e1d0840499b3111466c52918d9e1812947c3590e8d311e26684cb188d4a261e19288a51b15dc791528ba02212c20bac37902ea0d4a944c3c119194a1e1bb86790dd1341626684cf1a094a167cc8394a5071b3435789558b7e2552940d209006d49fe01a8224a4fb110c29e51ff89b216fc8ff527b966e192c6b75279a02212b293bc6731e461a548548692a4eb1e343874b418caa191c5a0526185fe4982811c245204547be36091eea4e702c43ec856ca4e316a4400526f8d8a47ba599cb330c8a192c3238b34a4db0474895526b8b5a1aec32d9269845a179a933cfab09324552932c4910b0d479e1bb8fab0562448a8f2d1e523cd487601a921ca4c70ad412b526182660c5a7c4c6b51f11497e06584c0a4bb0b147a2525b89b23d5292cc4990b0d495e36386e8a4ab0b34577525389b24732928c0271235493e0b58f28a383110c8e0524d8272088c18b524b894a128464b524992f61752923c3d50bb1491616482c714f1490e2488456a4830ef47c8523fa0ea048a91ec2b5046d1e3e377878f079148ee2b186eaa4731adc36b85a0a46f48dc32b8649164148de664864b161946662229198a46b13347a75233804200d41ed42738b6a09ca918d2310c92192c588523199ce195c5974b598d6e1acc5ac46f78dee3f22917c2c50709487601884e12439424680d8565212148b6248849323d948ae15280eb05d10d56045808d06a948a605d8586a44f15946a0430d86160c3401b5145810e4512912c0cd01760ba2911c3690725488615282689fb704947ed81d8a43f0da4375521d861616ec357521b8aca42447a34b3f967e1924325864516313fc60308ff0a43312942508cbc9adb35b432586451685485e90b86490c962c6a90bcb410cae33f290ac44519f12bee57d865718610d8e1b18330a42718243029211892e1002907c30506ea0d4a906c30506ea0d426b6cd790ca22d0259fcd6d19f6195c59f4d6d8c9e194458b4b339ada19443268b329adb35b432a8b3ea417074c1628ea6a4131b3c903c5c10d5d480e35486a5240548161ab8353055e09a2901c2330c1948062da860f0ba947fe36686ae86e70c141b983509b1b1b3c6c651fd9a1a195458e51fb8c92191c66246fd8dfa1b528fcc4cb1a5547de11b860ca3eb0f0c1e08c88a3c7478c22c51f3878213928f8c48708b11b0e36186ae8fb71f6c40645518aa21aba0cac091032947be30a86dca3db1afc37351eb80a6029a8c0c3af2301479632391e4a3c7033405d91e2a3d303e417251e7a3ce19543298b16a3cf2ccc32b8ceea3cb192c3248b12a3c70b948e951e18bb6175c30e83daa3bf014c05051dd85720a1a8edc6490c8e33928ecc6490c8e33ca8ebc6490c8e281a8eac5b50c1e175a8e9c48709261a5a8e8c3750d961baa8e7c3a9091e115a83bd0770dd51d163a2912aa39b1b2435751cb8d8218328e4c6cd0c193bfe1668efea38f131c2c74fa59f4a15027d4c35b0e8d247e013891e91bb009c46e4917804e245a1a2cfa906894716152826ea387136401b5025a04a1b528e0c16b223146fe0ef80cea37b064c34b482f8b5a1acc41751bb8d8e16d430651b98d8e18328dbc16d223146d619991b3838604440bf51b1876a176a8d1c0f7098939063088e40a34303e41764eff9dfa3a9c2c58efea33b136c357519b8d7e437a8ccc4cd22323e9c272519187823e4230cc60d0c0a186420047bf8f7e44aa8b7c1d30e8f1d1c7a551618c8a35c241cc0271071241601389048323074c0c851578d6a4472807c1d30b22403c0c851558d7e1baa8a3c1d318f544e632286471a3144066bc864d1add41be06f906e800f)) (q (ReplayFast.packedGroup 6 0x37c03b45f1829e0cca2f5c5f10bd54e9e20e88249bdb033c45690df09161a5a3edcfc90fb64e9a442cded11094e9e2d485e8a74b15e486f53a380b60f828b9c0d322e54c5622f9314a1bb06bc39a873f0e9e051c86e8172a7434044257417982f23ca29cfc6c1261719ac985539d8e3e003c9cdc01507d93b367668ee3048637429ccc2a704024b329cbcedf1d2e3b8472b8edb1b6e11dc2f3539586ae07141a85393822e05f29c8c2a50ce21a5281cc653160105c608387130e1e1c5439987390e9e3fa481c8170a71f10442068dd8a71b03c49c5c04f00f94e269c493858b6a19cc36393850c054e262da86730d8e4e24301497d8ca619244be4fa3894a16426f5cf4b1f463d22469c251011e0224046808b0126381c6f5844502da234a9c4c0b324021a4c9c3c419210d4e16060802f0ce63da434984b908014e0e35386ab0c05379e044808d051136ce6d98de6a70336d431a8dc0a6ff062c0ec5073811a022c83952078d8e481a9bec08d011e42623b6c2610eda4dee145937981d602829bbc57d20854dd680f87f2a6e7226441a537183d614da9b7c0ff036e051a9b6c54f1ee541068208e04a6d703b424384c2a6d31c447224e1d81be387294bc64d0c9e33422c1c58321bd4726076869a87f34a5c8e483f90c554d9e2de863ca6cb09841328224a4d31aec93452ef86d2499c8aa8fab25de488a9b1c5bd0cf618f28eec35b1e920e1412791dca3973dec8e5420385663f4c11b820306210c9e1598256840b1abc306820505660c9c11b536180a2029a9afc50b1ef54d761808310a6b7087c7cd52f78ce6183c97b8692a5db126497653598cf647b22c2c6c90b0a1baa9abc4990922442a961c1c725853636363867b0c090c261848d8c919708b44654e51835e069c0d98e509b33017c03080651b314d560d781a71b25076e2c581daa6a7017c06e829101614d3e35a85651f294d2e0c7804101aa025432b8e449fb703fc0d48fda9f4315547d05189873611248c483c8a5cb012497245518aa20d5a966c5bd259937b69a7934b1bd94d46335910aa69f063c6f6534d81a601da739c68509321baa717c2b104dd389e35d822d067137e624484069bdf37bc0c681891bf137be6f7818f1ce5379e7138de69c5b4234011807c9c4b38940c58e2c9c4f38bc0c58e269bdb37dc0c48deca6970634738532f807a4cba9a4c03d00e91dae3a7876aa68f00e404a5345820e051a9a1c10702e54d068b28266a67f12442a79182a67b14e42b8533b8e5604a299cc49123054cde0d488a8a66b45947cb53338da618aa998c2951fc14cbe123807292531064494532d873e11ec1f7532b807201d208ac11502a54c9600f932486830bcc1a05329838e05f2993c085010637aa992c03307b9404e0d4901302890ab62da86110bad080610082ad046d4c8e24783a908114c8682e931f85fa015c189531d8746490a98dc6a30d9218f4699531180c2018c1925089864a4c440309088a6330ad411e476981ba1da403b53178aca163a98ac473095d4c4e9548037025a0c4a1b6c6cb05fa3f0c1b6815506654c461908325036a051a987c6c90dce15f4986c49108a94c2e2de8604a60f016c963523b8a7639e28d2c5e31e4135be3228649153933f66b7865319f943b60dd817ca0a30394828503d80be40f2803c03b0202062406d817325be01d2702c47b073e0fb2135c101034e05ca104c26b04ce082431d4de1822243426eec43b01e6366e2cc8ed4930f03b424380a1004611524bac5b70c7925ce336869492e319b431e479f8f7a1e7a4b6c359247525a62de88d089a303fc268850492bf009c48449258c72115a487c16d203523ae08480ff09cd22c645884a5113d232e17983209153036c0eb900700e9220e2078f3a87a70f4c4b2485d8d9201b403484d70afa146a421cedb105713fc770422b90ba25cc1158975004e243c31086dd04561afc4ba45e789fe001219cc2f306b60c82115c027121e25cc115861d12d2194c492422b92e608ac19c93090cda249432489708bcb15640504339845625cc98380c7016a01ac014801b110619544b489250146462c8d28e050126210c2ac895f08aa3bb422289710cda20b2115d30712da1acc36a88190f1620543f688eb12e620ac036806b00d2019c02e88a90cb219b44b885ad0bce17948d2822b0d960bf419c83590dca0e141c382cb048a073c6f08ddd1b3612044c348a992e64c1c4b686b30daa20643c588eb0d2a1a4c15c930b11520e141ac835b0dd2232c353835321da1bb2985c76506b20e12984c2df0d294c1e4b98027121e4c1630b895aa53b16d4036806b253925ce4b9864f12494c0e35185450c754c061cc820e8b4701042d1400988ea002216ac29705a943b624590ec8087035c02150e781aa439a408c42f1021250e0308942916f021c45b4fb9834e3ee278dc4731e3542ae13f90aa801f018400752ff8d8240d297ec1a925793876209803f00e9001600484110e6a1fec00a80051c394bee0268fc085af0b7416b80ce8dff1bfc27352f98d7e1b9c15b9154a5ef3c8c33987770c1e42a434a52f5a4ee1dda979c05907b54bc6298855b16ca14cc2908b8116ee2ebc5c483bd0af51b5e36b8f90915b19dc45652ef87224bb61559150a5d70dc41b780cea5d3074c2c74d79a5d235e43278cfca5d319143248cfea5cf) (ReplayFast.packedGroup 6 0x3c7420783d91e2504a60ae8eb0824f00ec01392a9072e0c0c2898dd7226a0ea40a9815d1e263a2479281cb1d620ef40808f2b03121c5c091872d0f5101c671e8271081650ec6e6803b00e204a4093818701fe040473591031d1101c6138840b2876373401d872b0e5a1c4c384943d1d6201c470980d3012a061c0c690ed1d1101c6138840b2876373414182851de63bf40388788a87b1cb4384872b0e2609c4205943b1b9a00ec06d90e700e6384c14182851de601c477e543ba13e50b47098eb121ce063c020933b0e2501c60138071048a3cb476f8fd3254208ec7858f2f0bf23c7420784831e264b1c7928635287606c40dc81b51d123cac735850f226550ee06e805f05224d4c3af872d0026049aa1cc08505223fd293dc0f90989088630e822125b625ea5a0cb4119e6195c59b4b418caa194c58d479f968249ea20acf910f3e1052a1bd3fd0c193ede7db8386a86b0f04445543383a605b43bc50c986b64324713517fa85245fc713477986b61de4a1454319382194c4e2542f96ae194c5a8495b8c2e256aa16c0ef20b547ce3098f9a9b1f348c3248cca8acf363c8f9434186b60bcc7a58747112a203c40c81ad01fe4bf43bd878b0e663d241a083850e9a0214148818920520384149856703b1088611085d4a8572f843298c0ca49319343278bda844308fc11085dca1374b6c924503b82da133484d83408ed7016c2e9903a859f0384167876b03b9423e069908e8fb71acc3ed542986b60d02a13ccc90c8a332aa12ca970c9a2a72a11cba30c8e2eb2a10c64718ed451e6b29147146d505e3369376a7731a9c35693b8a7ef044c9d945038d6a133c2b28502861314742958401092a10149088ea88297052c184422f834e08ba9ddc0f7282d401e0d39006829306a40a453898c1e4e229c2c60f27094bbe83992eea6a702149a9505188f241424adc95b0eed001e0d88006928f11ec4a3537f88424dfa9d7c45f275d42ee23a93ba86570cac85d522b850248aa2dfc6cd0b7d4e7e30a939e9b1b16f46c6532b81a64caa9f8c2df050d4d3601c934c84d706241354197832e4fc22c1c6c90b054c9e0409326830b070c0c252fb81da4442368c2fd0da149de03392fa8fff12043ff46198d8218624a1c1a912853c6e2388f1a92b7256c93b537f89123d7271fce3f2579425e31d8641092e425a9a2c0e9222149962a792649f83015c7e0422f81aa4dfa114c1af2689003e27f8063001e4fdc116822f1fa9003e3ce800f0e1a08a4039534784ea4d1a9e3c05507460f720cdc1c70216066c9e34f93856218e44ac43e98d4a3e4a159c3e91e3908f6159823ca83f1af41f385a9045a17a23c7c5a90b621e3a0f3c1e70729507635d88caa837073c805d00b1e9950662bf90dea36b01ec04e80fa9d6f1a2475b43058d96483c18283752369505e2469152a82b0ed49004f0d9e1a4c4aa09c67b22151d7e042875e9ebb16947ae54119da20cf476b540f82da0d02a06cb01235a194c3278b030c362c227d3c4cf08c211ac29e8fa71f21390e72186ea9f6f3edc190540b86d2390c90f4603a1fe18f41ac8602a8130bcc400540788ea12baa02c0fb280710e425f46ff89961bfa002c475000950060d481d88d4316a435c86a0a7ff4bac2c288aca54317d498c45798d8e15e434186e69c870e4c1c892ed0dd1375e03692a09bab375c2318dd49507390c5418a96a7fb43a42004a87856642c2541ca831c860ef454353fb80b24272721ce43150540c63369030a7f318742eb53f7890213fc1f953f58d8e1baa826d04d0dd542ee0e482b306fd1c5e23e871684a707dc85d8252a38702cc05e81ec821f043c8e1528185fa44dc94050ad847e42b29f9c10b02fd4fc608581bb02fd13de10f84f727df260c18b53ed89be13747aa53eb8cda43fa9f4c6c70d7e189a97ac61525e900c6018801f04494f9e0e68776a7cb098414553e3844625229f0c6530c8e337a9edc13927b54f7e33686e8a7bb19ac4b450a185be1a6a338c67121414c7e9548316a48f16d430992469f9716f430682010c793c3698f90da8c07093c19f45bf8b7e0ffc3014ef585fa3f2a746cf0d1dea0cf474653db843a25228a7c08f0922453a932c1c724c94f660e38fcc930b0b7c1c844f787a20f5c27b8984825f0c0c097896ea7af09944bd90c2a3831a8c353826127aa47041ab487d899621f29eac2610c814f4e10e813d062d4f4623b81b90fcd454e15b9152a78b03849e24ccf8a76333a96cc1c525b1435607190d4a79f3f0c7e853cd80aa4b1a2f3c0db0bcd4f2e05c8236a6db166c9b653c98ba610cc31253c78a8e05fa9d4cfc31fd945a61008fd105151d568b48fd10c1e4c82109c411275107c612181f1007a4ea410987550e154f1614b8ff4a08b11d42069044a78716dc2ed506781ee1a2c2469066a74f0e849d3515f835a457a9b6c49126d9482631c8e2ea407122c2cc85868aeb15d405846018dbe1aba2fec5fd0c021aba2bac7d90ae93d7e0d68f5e8847108c8464307860e480c90453c188f20a8c7fa53bf801e0fb29dec7b9095915ce2c58572a777103485153b9a2ca09ba302c5bd0c721812997c0dd265d4ede39b879d07e1419e21c9066a76b037c81e53b38392054a9d8c0f520bd4ebe239839b08913d7e23b8f5ea75b019c07880cea75706ac14a87e68537021414d8ff4a753)))) (q (q (q (ReplayFast.packedGroup 6 0x4a67cd83de80f7013403d81f9025205947e14c399c363cf42338f3493e34e7400893be8fff020c7f8454d8a9a124492d45bfa76e051a2d9ceb31c2a062c74542b588e6118c2569011013108de0428081010e381a0abc0830ffd01ee0fc804d00ce01ec4f8815718720c4c7da811305fa08dc2d9931301920ad42df81529873055c9d449f183f227c47f682390d960cca4f8c1f900f610a40b2831305fa48f49c1433385fa0cca4f7c4cf187101ee03d90ee93d3023c4f08f0c89bf1abc26ec4df09ba00da4f2ceb71d4d278e5d88c7b06b6305a4f0c3af226d0b4e1c182d2916f06a445b47dd88f21a2425947c1820e404a175c0f5071a0baa3d0d1a1019a49ea277c4ef1eed105e29989e90a4a279c29689e50a6a278420b89ed24de27c425387a11f221ef43f091ad0b1a18442b189eb26b2191c4f747a1876a0f0472044178a4a279c29689e50a6a278435c83e713c627c489389a113d639241e085a90f821f743d087ed0b96105c12185e893c714cc4f4852513ce14b44f2853513c20f9c2538415077a278a720ce4113d539264f285350a4a27848c889e68a974f541308889272a152c35f81190d5d38f606584549b2312f434b49cd83ee0a6412a492584d64b7c03947a98f52069c0d78e4c8f533bdc724472da6aa36740d48d908e4f171412f863c8deb098414446f3892624921dbc0831f050cf60e2834b27250cae6438cc7078233b2142c0b7019613120ddc391072a07a48a9415b87c618fa094d3cb00f9049e79991a51dc5014e02690f2800f38f41428fb50376440c7448101010601a47e18319062616cc0fe8303000e3bf4800914b1fa2384c7798edf008206340fb806300a6049c1cb803700b63c4c1cc8f1d0252144c0a94129839206f41c98fde824f0404041923e80a701040348271043a4aa41cb86f30e26025487380d30251001e189831903763ed47e185b3050a440c74480691c7a001c7858053043a3f4c9548edf072e056c09380dd01c204a60948dcc82b70a1471e80411c260cac8ef412780c609c40808083024e384c1418ef303ee3ae437a87050e5a400c09183b71b9904a60ad8eb0824f04040c6902080a70c4c0dd80071e161a9c35683191c7a0a147da91031d12040402993351c263bcc020818d01ae09d48104007863238f41428fb50376440c744810101060a540d8812700a6384c020818d01ae001c7798f5122923b7c15880631e5e048c39387390fce445c0b984831e4a14e47ad8f1c824f0c641428fb5037638f409391031d1206c41ac82b9020204a46e6815b1d620e3c0c480e1070627347ee833d00823bcc1418e128253201409441bb850a1ea40dd80e923be0c62129c6e925da1baa0ddc3191c7a384c02087a91cd603fc1428fb5037609c4189830321da3a240c682531dfa035c81042538f520a147da81bb06260c0c8768e891f8609c4735827f22d23bcc76f902304a63c2a0ddce3d1c2601043d48e6b01fe0a147da8f2b1dfa4f3c76f90231e1643e43988fd90246063474481bb2039408e0df838d05520dfc17e86cb06693cae71e8e13008239ac7da8f2b03f63d448a48f971dbe0324785831f20463a240c680ff20fe3fa2811c285203b43f41894f2b9c2638f43d482851f6a3bcc795818d1d1243b408b83129e5709d406b8e3d008239ac07f902080a70a14029832b013d1ea671e8e6b1d620c647958e130f5205a2795c0ff0082063c091872b0e264d2a142cfb51c7a061c7e1828506320c4c7588303203a39ac7958e1320e2010406a90231e153cae79587a9063140760af8f2a8f131e240d14f2b86320a147588fc3030e3ed471e8dcd0076036c80e8f0b204639ac3c48f2aa04706ac07f81231fba1c9c1c1872f1dfa43e47e88edea03b0a14189830306323ed4838901d204541c60d185591a55408e7da8fc306323f4c76f8e3d1b9a00ec1898303030e429c77e90030e0a3f6409180ff020239ac74481c3226643d4829428582ce0a1280ed0a703ca0e52195cfb51c7a02e405b80eb01d2039c77e8eb11b9a00ec19581871f860c4c35686a704ae3b7c81190711e150cae0748eb11c7a039c6e6803b01d63bf40688fb5203a39ac8818e89020206240d381231fba1cb41c083830e123c2c801832b1dbd40760748eb11c7a039c6e6803b01d63bf406880b7017206a471e80ff1f6a3f0c18990fd1d1206247ee838107060dfc78547a981ce43bc79643b7830e38da039c03b01b601ca142c15d1c7a373401d83191f86061c7da8e6b01fe0a140f281231d121c9c396872f0e721c241db8edf203a400c78591051df90ede7e982011e1642bc77942859c7a00ec0c380ff02461cb4384872b0e261c9c02f83130d4e1ab418c8fc31f6a0664709808101a64cac04a809704e20a143d48efd1e26452c7e883b71de645dc76f4f2b9f863ed42d980691c7a3a2408080830076017c1898303063207f40c381230e4e3cac06980dd1c263bf402993cf229600dc76f8ef3072e45da795ce3d0076061c744810102461cb43848fc300de0c4c181831900ea049c3d48f13081e3c74289815302ba4b8405b90c68f5307f402d82250ba63cb23c4c55903090a1607f80d70082048c393872b0e5e1c4c04a82751de63d4499a8edf21f23c2a093c12702be3732093c313063208747e18fb50b660c0c205821700e2138c10f8e3d024e) (ReplayFast.packedGroup 6 0x4cc0b4419980d2019c7a684cb101e1ef4273811d110e132c7a6880f0f7a139c7c88047023a205c3f284f90b12030c05a806900ce0fa42c8829f1c3a1c147ec816903da061c866812301fe04046f481991c950fa61fe91c6868706b40ec429f80da01a40338d9709fe372a007c4a9024e13a414f8f15026e3c5408e891f004e209c036806b00d2019c482884704560d0c099883903a64ba47278ead1d2e369c1f48591090206dc1cc803f1136037c0074847920a152c48f458f9066219a2a5cf15023a009c29086ff12110fa60358069065e0d64852429f818602d414f887500d201ac14f832f06b2073c09384a9123e009c1f4884712110a7e2a58905039e12a448f8027024e226c14f80271e961d1c407835906b61ef445d90cf1f6a49b4484429f8952247c35b854b039e030c05a806d00d208ac0f691c70ac6402435686a7053d152e29480c3016a152a0a1c1430b1d13a642984e890eb42e40f644e9818602d427488750a52152a43ac4a9123e009c44d86b70daa203c3de89050b42242c42e8f911211219e42e890a89d33c542748137120913a678a811d0952247c013889b0d6e1b5440787bd0b4213a448584cb10ba24222a5c55f03d912a68d384a88a9324443298900895314d48d684a90c22031405a861505da2b9c35f80c7018614cc0a084c50ac641347da816310ea1522254c535235a12a430d85330282158c8f6866d004e245c32389108a93217c323886689531afc25486e70ac614cc0a044a98a4a46b429a8625018a031c34285b7016a0bb435f80c300da00a4012801b0a5a14cc11589990282158c8268fb502c604cc17f8f810d5e152c25484e1013e152443a885510c6216c8d5885707ce30e243ac22b024e3bfc92843e980d201ac1f4806d0aee24ba093c12711b9214e365918c824f23bc29a812711ea188c47d8853018a02d4176806b00ce36c410f865110e923be47788f5824e031405a806b00ce214c1768f0091df049c57188fa91c74d94891489780d6019c6d84127824e23d498288dc824f2374093861d11de194c4714127912e01b40358126912f23e444b806900d60cbc370918c91f319b447c88dd00d6214c46b861d0c8e23ba573c06d00d616f433d91b895c7184c32688ee8b5f16bc3c744f1a2060d8c899434f8d5e0d3c9a0435586d20d54a0543fd8d6a1adc45240bfa5d6390a029c3fd030602fc28e852b026e3ebc29486ab1f863acc18c8fb109e217541128023061218247e183191fda1aac2ea80530d4e390c7cb93f7119e05a40f492af25d62b8c31e8b3e91072b9c6ef88831e7d2b8e33f8b3e87fb02fc28e852b1f5e1a9c29683030d5604dc7e183191f622b8c7e993f7119e0e541b7837103d2033c6f6862b0c523d541fe868323712b8e05f8b4d1f5d060e05f851d0a563ebc29683031d6604dc18c8fb1043a087c01b8ae30752157c6ed89850c56060a6edc6ab1f860c647e993f7119e0e540f481e123be425c1f28288919f3d94811816883073ec409b8faf06060c642af8557030601c4467839095c73ebc3568137060602fc18c821f0a5601c4353852d0d563ec45718ddb2296157c71c90ed071a3a3271cc1370632376c7d786a70a5602fc1818f651f8614740b493b31c85376e7d786ad0d4e1aac296852b017e04dc18c821f15c6376c1818eb3043a0e540f48e43006e1aac71c863b0c7a113c4c54e39a6123bc26edcddb05ba07a41ca4ddb826e3f0c18c8faf0d5a1a9c355852d0a5602fc10f8ae30a3a416c5a693f702d24eec8a990a10cfe3bc25a6c6a71c85182635586a70d5a1824931938295c718ac3138979130a07a475b8204817f14ac7d786a70a5a1aac35681371f8600bc05f88350612095c43088b9113218ac3044ae180b643ca158c63b0c820ac49a048cfa2963a321f2c2af277101c62948faf026e01c42ab851d1d6a3ec4467852d06063acc18c8b4d0446465c77b8ddb07ca2f5c32b8ae287cb0f945ea865715c10f9635a86d5101e1f3435586ad0a063d1c1f284430765376e5f1865715d92d362ab851d1d6a14b47d88b4d093a0f346ed8bf7269e2fba6edcddb0ca62f526edd34f0ca62f5a5a6cfb100e214ac75a852d079a2d3409b85570a3a157c7d880070942273c5ea8bd70aca140c7c4900b081a062471c4ae79c8e4e3c6ed40719f6204dc296831915ce087c03883cd981e194c5f140719f6204dc18c8eb31f5e0c0c467805b15ce3bdc1e6821f00e22d365e48653177d01c675a8fb1026e0c647598fc31f5e0c0c467805b15ce3bdc1d183cd043e0ed410684e316921adc36a88170fca2d345ed84a1255601c40e78979097d2d3636a880f0fd6193432385cb0ca62f845ef85a926a22f725a4cb490ca62d32573c1370632016c7d888cf1f5e0c0c7598eb915ce3bde01b80271ded2b9e7d883d117b6195c5734ef7806e14ac45d4eb9826e0c64759805b208d3ade33a91529d6b3acc75a813706323ec47d783030456233c02d803717b20f4475b4eb59f622f6475a91971d6f194c5ff4eb59f622f6432b8ae49d670c047d74e8b8d924a1c87f86930d2a1b9c1bc90569cdb4ffc97590fe9c930d6c465917b1f91390623187f28bcf3cc479084811e423ad47968e6d0bce3742718c1cd1d51386e03d88f69bfb37f40c6818b1c6137f66f181891bf9385631d92e69c0f11e4242847f1e81)) (q (ReplayFast.packedGroup 6 0x131c652866d2062152c36385bd1e464d443bb930d1eb60dbc2c7c03523ed152e3368caf196a40c45b186b705e63244266854b19523f2432b880f16061dec40091210b4e1274301934f1939152e33685498c4e13ee2cf8692895712ac3298ca48957194c25544e99eb60e7410244ab8882031c6488c1f0956131e3248cb0895732d4266866d095632bc79193510eee158c22183590a7a1a7473444ab8cda13347e4880f0ef61ef43e685a108ca14f42b186e70d461b2c4b884ab16c5118600786cb0eca42a43734441818e2f245e88bc1078611043238bcc88832f145e085a10f86205c7e48f4b17962d1c36385bd26a20bf41ce86ae83cf003c7218371017e0b5c0f343fda496323a1f4cf5b28250e76352925b0a9a4312115c1c9209905f67ad8204818f031c645864d1909050631291ac818f193c3298cb2818b18a42eb40c399324a2465a40b5801e41a2038c67b12d101b69ef93eb20ca1a9c351835324ca18ea035c5c3261901a600792ee80cf19ec754405d869a0602014c00f02724ac2013c2332521006e6ea8d84801f003c299800f0a6a009c007805d06221a9c36e81410ac6218c356822b016a00a400d88551212225c2b291ed121642fc41386f30bca0a2a02ec00f0a4a14d44af800f0a6614d40a0856323da46b402e80270a91017600791a7028202d4036806b00d24a7410f861b217e009c44088551236245443b822d058e3952012c399078d003e061800f018e019c012807100ba102c29b4071804e14ac42a40678a4601c2007c067018a02d40be800f05d20a7e10f8e0a801f003c033802505be213432b885682fb003c012806710be193443582df0caa2132033c025255a031c115802510de019c007849d0a46216c35a84c71f8e1642063c53100e1019e038853100e2148c012885b01861ad40388067076a009429586d710b1019e0618071081601b403384410a56148c02ec4e904560094034806700ba208c42c885b10621ad426586d5101e205c3de87e522563e4408e8047023e3f0c0b48fb5109e073c4288591281211ac2e4839d0f1e1d1442f40c3804a21ba038d2ad004b009448f80c300e2009400781eb0a962412061c071004a397c012895f00e200940078027018608ac7a5880f0f7a1adc48280270b1e047478a81cf238e158c431831280e30094038851d12bd01c629480708187462c44d4071845600947a6880f0f9a009c00784e900e220e4487855712150096429800f1092207c291852b09d214c411580c7018601a40338029004a05f414f88c51126231c7a5880f102e1ef43f2912b023a05a41898867039e1ab435385630aca23242a986e71182115c3368fa311a90a7e061802509d205f4291881f07fa14ac298822b081601a4033829f127a22947a5880f0f7a0fa48e38f95039e05a408e84eb08d6248a1f4c8a51e96205c3f2880d0ede203c3de82f307fa003c03480670ac60fa40b48313039e1a9c2c886eb08ee0d641c68321112a232c8ca81b711d616fa1f4c8a507fa003c0638029023a058c2738833072613244a883590aa60c8422b8ae712ad0a7e0618025001e13a40be8523103e0ff42958531045611841f486d5053e203c406877b0f7a1dbc2d9811d02c644ac1c988b5114646a41ac82f306462b9c27d833f129618cc40045b38daa205c3f2880d0ede003c034806702d20c4c0e782f10d4e16443758359071a16cc191832109fe46522d9c6d5101e1ef44518f9108d6227a1f4c523103e0ff4298822b10ce058c7ca849d001e0e54291852b09d214c4115840b00ce373c41e90010b660fa2230c523103e0ff429584e90a6208ac06380c3016a006c2b185870a8a0284433811d02c63e544388f4b101e1ef4895892108de11847084871801e227c45889790cae21c2433c81f0a6208ac0348067283605a240fc00f1272193c32986570c92265c4c0888f13260b7c40f48499f6a058c911483f8996502241ec06710ea219a1f4c00f0702212441e883f0d6a1b6426583e9101e20343de87c52256141401d9336916b01ac74b80db00da01a40339397110f10e4771487580da01ac034806710ea090c74b80db272d21d67498ecb0b163b22433cda71b9e162c6e6486380da01a44bb485d88da333a423c621235920a62078ebe89d3003c034806703ca13a2413c00f018600942a98559243e05f240fc61d12e51efe23a83ec8e8b218c3098854815302a403a44a9a38e06664b6874682870d648324127a2ea13aa007c143024e0664413822b0952003c49e86b51e9a205c3f28745107a074c41492e88e8b01a403384e9127a3d3440c878b039e058c85c8fb51146211c462400f8a46003a254c52b001d06660a1800f095214ac4a74143801e14c409384a903321d1400780c5018601b4034806704561efc85c813302d23ed40e7852306fe25747318f07070e13fc0a147bf895208ac09381990e8a003c03480671ede207c2918169070e257408e87be8e8b030c035806906b20cbc45a835b11b23ed4794811d026605ac9f9884910ba2574433822b0e8a0642433c0c3004a3e820ccc1990456209e298800e8333214c2c48127001e0664413852307fa22941f486d510321e2c41481331f6a231c423c35b070d20a6093806d00d601a40338f6f1c9e3ab474b8da710524092413c199024e003c0e781d30a4601a4033883f09d3) (ReplayFast.packedGroup 6 0x32c0f64911a032359a484c0350046089242dcd312256345226ac4d50d5d12ee25a84bb019d064e42d80cf032646d244fc15d066904f609e889e8ceb04d41124607874248421fbc67507ee181a482c48927f924060e680ce913f04c401b489389ba224a40ec2fd1f861f463f183108f8f136444f43fd87fa31f20f3c4cd03cd1e163c282288eff114c31d47458efe442a05fc251017d12ae874881c841319b410493de8953321c1168a80868b161c826406b855e01aa036c66d00d9031e2b284cf1f3d01a63e88068817f1114267816d068a1502034c0bf018e01a42ad85570f8e1d1425484aa8f8f031c03485570ab6321432b8649160632c4254c7c70d921a7205fc4a9120202fc482890900d1242e0b68f88921304dc7e185570ca632046418bbf28662d7a482c901017e32a45e481d300d204dc2ab8ca502da3f0c3bc8b62920301a42af89f90ca627d2104c20900d523ee73986e891f305b47a748f585ce3a9a477c1371f85237605c8f6691b32364231845f1c192366788846d1c21006e00d893f08be11b46c3488f85223b42433c83510cd1f4602980688c07413496c86ea86ab03ac176413f8d521ab4a1b40bf8a5201a609f80bf00d20d522e1c17f27e600c44a443698b06223a1aac13f017e0da4364835486d314dc09f80bf06d2388a05fc7d1017e12a63018c1e817f12a429285c3018e04fc05f87450f8e12aa05fc5c3018e04fc64286570c922c0c3e38cb0801f003c05f44df801e137a26ec00f09b923560078e8a86ab003c1aa48cb801e27a20ddc00f0375060e007818280a7003c02948c9801e3f02129c00f04a5088600782208297003c0a548c7801e426a462c00f277523060078f0c9177003c72148b5801e4f5a27bc00f09ed22c6007931e915b003c9f648a7801e42b2452c00f229d043e007810e9147003c4aa489f801e4a0a44dc00f256d225e00792f49127003c9404671801e19c2447c00f1cd922060078fee90ef003c9e64875801e4c1a438c00f22a521be0078dec847f003c11f486b801e4bda16bc00f05ad219e00792ea90c7003c989485f801e22b208dc00f0235216e00791be90b3003c9594857801e4b1a368c00f0da10d96007836490ab003c9544853801e4a12186c00f06192146007897a909f003c4c5484d801e3faa41ec00f22a120e600791429063003c8864193801e064a413c00f2229208e0078f789017003c7cc47e3801e202a37bc00f1ea9033e00780ce806f003c01b44d5801e135234ec66d04c21bda2d9c65906b243fa254c5c30d3a031c09f85b309521d14007907305fe1b2494385830ac215f426b93771e461bac8e683791c421a7c0c98553069a0a2431391c8895304fc3648cb5195227e40e984a90fc315f42b044a99e4647446578b630d6612a22d9c7e10d3a1d1409f90730b6612aa3f0cc850fc2195c58147e1801e1a7409f8559194a13346428cb5018e160c83986c9250e0bfc0ba80cf013a16cc6588445237e42e409981a316c605ac7d28f4a8f8f19b446882610d561a8c860835724ca1b9a34ec5370b8714cc2e180c70d3a04fa37bc06b0dcd1a7625587450cda155413088d100d61a8c37345c3818e003c65a8913027e0bfc6428521193a455c3e786570c922c0c658855527ba19b41308ca50c4e1a5403593952382437c0c945bf8b86494a2d9c00f27b60bfc444819d02ee4f9405a821724a6046a2c0c1d3098f4c5c8ab87e2827f04fc06387c7098e1afca0c9373001e1afc05f80b703d24a12263c7d10f8e149409f80c70f8e131c255800f0aaa1afca0c866d111a4f7c8f685630b02150c2a285b321824cd4157819306fe1a5c24e85bf0ca631fa2dfc4cb0b1a16fc3f045b38ca6320a263c0c7027e321437b8c85098e031c3e3813f0d3a14cc65484cb13f2307c35f866d27be47b42b185810a8a4ba486087e1055e1ef42d9837e903f0abc9ef47d19922194c63e47c78f8e1b5e25586d68f8f031c09f94170aaa14da3c7d4130b7a1dfe7bd860c8efb473c2a947458caa40e237bcc9d282e131a255c65309551b5e2638c848d3b156409f46038ca630622f2c22d1f6d152e83d94288a0b1a9c355830127be3e5c4b844e9839e25e2230c26f1c5e0abc37444418d92229a0f3d4090b92168209fc0c7088204fc0f384611912191c64244618882031c09f81e70ca6131a0f3c6bf0cda22349ef91ed06e20dbc035820922420e742b0848b03cd04fe22080c7027e321425586bf0cda4f7c8f681cd00d60abc1bf8525001e1afc481866d23da4f7c0e6806b055e08241ce8587017637b48a590da873b003c9d2911b237908261578209073a4cd209fc13f0ca6324209fc441018e194c09f84e9098d04fe2638caf194a19b48f6806b049e45ac09f86b90a4a327209fc66d23da158c35f93df039a0d645e484cd08c204fc2a5833f0b4e1dfc31d87d124f904fe2b184cd05e20cd409f850f193a14143e385bf8f7a16ce273811d1f8501ae860806b12e111861ac8bc916c60dfc17982af0a96169c4b84441818e110463e8c81190a2efc23084ab09d31ddc33986c70b7a13a49a84461990a1184255c647191111866468c85099a321c2558b5f120619b4313897308c21a4a2a5c7f121c21df4221833f049e4302255c6b30b520bcc37b4441818e11042a584aa8b1f16f49a893571eb6163c22a454b8ca6))) (q (q (ReplayFast.packedGroup 6 0x1ef43258649246248dc58789b703a644ac97490a5023a158c1ac894920ee447c37642218d6e1b5440c878b101a1f1440a87ed101e1dec10f91dd044219143248bd517a62f843ed91d5177e0c745ee4221843e22e435b86d5101e1ef44bb8949023a04b445383b509d60d7411091d50bd115a60c884d30ad23eec417c6b70daa203c3258649246e2c3c56f84cb0c6737ac31994088ad304cc0bb81910da604bc29b435d979224820bbd1e502ee064426986471de21adc36a88170fca20343e288150fda1a1c32491db23ae47ec495892719a22a5c0e992e9214a40942c885630ad215ac1ae82cb1e4640fc18e8cec82ef064435b84d30daa203c0bb8647096a37ac8fd86490c6620fc66844b58c922f6a0bbc19124c205dc77741e38d4e38bc1f286e882ef41cc17f93db042e1564323813302ea05dc79483571cce0ddc14181a303c6213c42f886f0d2a1a5c25a93e882ef061c35b86d5101e1f343de816b02ee21ec01b839712c2341c66d882f15ce256c03449619f12340491a8cd0905f1adc36a880f0f7a341c4b08d2912c63524265912b1f2216b4417804712f62bbe17b82f520e921ee6868ce5246a350a0c8c52909a62bbc2af813709ee06443258649246226dc5b18ade8323134c35b86d5101e2bbc2af813709ee205c3f2874305fe24fc7c6816b0c96192491889b7161e21ec0e9834725d206448528591008203642b4856b06ba20825b1c1d31f512bbe2af84d30c8e19248ed91d719a2074c263855719b517a635b86d5102a1fb43248cc718fa33042f485ad195125ee3de86b7099644ac40082f7024517a6663822d151d0a3684f90fb0519134e2f48c1f09a614a463f85310d6e1b5410f897b0b6a176c1da8c830af61914628497b902a1fb461f8c511b0e29d24a7c21f1172465c18883cf07aa2152269cc1b0bd2307c2988b6309a62f1435b86d5101a1f1440a87ed12f6192c4a7831d15dd134e35b86d5101e1ef42aa84d3187e30dc62684e7105e0474178896e987f087c40a87ed101e1ef435b897b13333e4489583b5023a26642ed4c1f98361adc36a880f0bd214c460f44d3988e134a60dc5290bd129ce10f897712920474473c12d09d60ed445345e99b1e17a447388c693331aac4b7497b983630fc6578a7291cf04dc27b8c84918f1b4c29b45e98bd21adc36a88150fda14ac4bd88c718a22f1410f8a7523e6361a463c6b70daa20543f6880f0f7a31fc45c821f118e25bc355830311cd231e08e8135025a44ac463497b990a1f6e45c897a8bd3365c20586b70daa203c3de852b0c92191c4798c4b133230f408e857b099617a44ad8c688bd31adc36a88150fda1d6c2d6882f05e20c5c1068a7b045a092c12485e901ba4c02185c22d0fb50976185825d1b9f0d5c9ca93f29b2f191c3228c6c825f22e410f812f12de1aac473c30110a2176a463c8e7047e08844638c4314e6184c9358c3e983f1ef43238c3d1896307c9208c2c9b1f191c3248c2c9b0f49ac6264d8580ae36aa4c0c9811a2d32f61628b2895eb0b1c57a4cb58c922eca659c64914e132c614591c505190f461e88854995f16b41168ca987ce17a2652cfd30402448a64ec0b905c232669dc828697832f04a144b2f965e4aac58b4c918d921f843754c8f9a96194c66f4c858c9619245784c838c8a310a63fc6450c962bf261cc6450c9230ca18ec4cb0d6e0c725e4cf4b101e1ef43228f9120c1216645c85d70d562162283c64b0c922b5a18ec5ad105e0f9c2f4831d0a0d21669268858978b192c57a4ae9a59e2ba25e0c1891f511f7607287dc8eab1acc72445c181a64d1a2b9c4770ae513be16f875483b7038c0ed400581b60012013c5c1004d01760e2805c874b0e9427742eb85520baa5c3d38910d52d8e9c2886a87cb0d241f24b4d86524fda5a3c05f1fa91b4608390dc82e306c40b846a98d521b4245ac08d11692ce607093aa960706b486a4573835a15ca0edc1ad03b513de45c84f6914f22e44534af9a84619343228ba095cf0ef492085a11a511a96352813e93f31b3435589f910a90f8602c83e089ab1b1c26a46838d06003a571c3c116d5135645184d493f30ffc30649ef899e50224f4c55519bd26be1bc92c327e9134e4f78c36827b134c09e49a1a812203a4cccc4b225630f24cbc6c709bd065636a9025101e0ae43a181950519264e111924693171adc3598b9e9303194c664491392264fc24bdc221043e2594096831692ef087409a89488fa30bfc3e88fb492db26bc0498a9a8b0b0de42c249578d66255a4b2c6ab06020c0c4aac85112c90d9e4aa836691f3133447c4969867a07144afd125062504e6188831902722152014c02910aa0c4a4aec16d23310fde1b784bb0d32202c10183f692af1ad435b8b8692ab195c3248b3886cf33d45ba8b15185e0d9c5ee495192260a1a4a7cc710c962be24a5c94b16021924583494b8c96195c644493f826e252249ec0ed23bd136e26d86f6927324e465e864b161124e63228651160d02fe17980be86cf09446f5436586ce0d94429c1e910a517c60b1839286fb0df42f8492f92ea4264491c67f08a92486a13864f1b1d1d964d08a5f02da29da33cc6770d250dee1bd86790ec9247e328864f1629246e619865715f9245e0858f8c829f0dac0a7832e922b074c9554913a3be0a22462d309214223144c241ed8176) (ReplayFast.packedGroup 6 0x1adc08d830b0daa20643c588170fca203c3de874306ba079c07282ff24620e2c91b882f1f1a05ac1af89b9162e074c1a3846f0b210e2e072923105fe1adc08d86d510321e2c40b87e5101e1d0c1ae893f0a563e344a5816b07160d7e32b835f14150e2e4dc81d3165d0d7e0e98347202a25b21aec0e502360c2c35b86d510321e2c40b87e5101a1dbc407877b1f76061c574923105e60d6ca148f4906724c441c3838506463ee414881f703aa09dc12a875f162e1d8c24f86d10b190c2e072811b15f5079e07291e483330234044898c832b1ef40f341758b922002072c17502361adc27b86d5101e20643bd87bd0f1616cc072821f23ba0654664882f17bd065608d81750d6e13dc36a880f0f7a16cc072877b10321e2c10f91dd0332193c0ca830b17d2155425a430b8b0a03920cac6d5102e1f940ca8c031826074c3ed92ab1799065610f86d5101e1ef44a4811d063a06540e98d108333087c7c089da81cb046c0ba84f70d6e1b54407877b0ad23bc42f480e519ce155466f8503023605d427b85b30ad2260477885e901ca339c0cc811d1292083408d817509ee1adc36a880f0b6615a44c08ef10bd233bc0728ce70aaa337c2668199023e048454d8931126a24cc34388150fda1d6c2908cd50af60eec8fa85c912b6200467a82f506163d1493486f107d60afc3fb866683331adc36a880f0f7a046c895852119a9039649889330d0e1adc36a88190f16205c3f281d30b220e2c3a391c7093a11dc07282b9052a0d7c0cc835d0d3517a608d865302ea13dc35b86d5101e16cc2b489810bd235643de85211a66490429886d68bd3194c35b86d5102e1f94407874303a616443a38fa908de0d64605924f068d16ce2d98529026e064435b86d510321e2c40a87ed0eb6203c3f58ef10bd2339c6778a9b03a60e2c3a382bf05960d641af835b0eee2f7c2ab8cf512924f842d4830b045a083426392690b96092c241840f0e3517a677886b70daa20643c5880f0e86194c6ac8ac503a60e2c3a382b906b20d6c3bb8c0b0aae359c4a48f291a96474c1168ca502d6131c1a38d3308de11a487f8eeb0d163bb22d9c1910ad3282c3298a268a0718c45ef44f78ad205d408d8c310d6e087c0c88c410daa203c3de831d14e625bc35583010bb6193c63b8c9d22224b520bac55d032605d225ac17717f105d628184f9023612d435b86d5101e20343b7877b04e216cc77881750bd22f7a0bac51d199224d4677855905fe323c91c91f50d9205d42c184f68b67140c27c86b7096a1b54406876f101e1dec138811b0ca616cc60585e985e60d6ca148f49067222543c289cc8b6714744c08ef112fa156417f8c8f24720ef436481750b0613dc36b45038a0616cc25a811b0d6e1b5440c878b101e1ef43bd821f14e618cc8ee8bf08b67140c35b86d5101e1ef40c3811b0b6624cc6778cd51262132c7c883c5077617244bd8aef100116ce35b86d5101e1ef4281811b0b66194c6998f9108d64d3c2ac8c8e8b6734b443e8d588a07046c2d981911a22340c4908b871a3a1564684850307ce1f6c64a45b38236157c4c045a78a5601a22b4c11b1862194c63544b5823612d463b864f186112d608d8c310d6e046c25a851d18821b5440787bd0ca631ac3ed8c21077a15642d08c58896b046c627811b18621adc08d86d5101e1ef42af8c410ca618cc6354441a13e36da0ccc1d303324ba21b3c4cd13410c7608e813511cd05de41985a1023a0ed49f74127a1fa257a08dc1770a4205dc18e8f4b102e1f9408d81270c92192c9188441136d049e18e811b1f7605dc28e91e50c923d2c406876f09f2192c91b8b3f15be29041798e27096a0d9ca0a8126896b3d2c407877b0c9648dc56f835b28523ea42b48895099a40a208dc31d1e9620643c5880f0f7a1dec0bb811b096a087c0c891dd0c92169c2f481d30b6517a6661882f17b116ce85283591921169e4e7882f1401161610f8f80896b046c0bb831d1e96205c3f291db23ae11060e992e9214a158c220411b8236064e10f92a282373bc40bb851d063a3d2c40a87ed101e1b4c32491fb0ab2191c4968a9719b613342b484b505fe25dc930821702361b242c18585250e494c01987c70326169c676862724d2196446a44f7a50e064e25d8192863b0c7464244d38dee08fc929431d9b1e064410f81770d6e1b544078815101a1ef43f6876f1966192461c8c2723aa29cc6178cb50b5a49a42d9941c832304dc27b417789a62cfc31784d302ee064429886b70daa20343e288150fda203c3de92370c9619244a58b0f1f220c741da92011629134e0c884d30c5e17a435b86d5101e1dec40c878b043e47743de8921043e18cc417864517e517a6269862f043e06443ed91d50d6e1b54407877b10321e2c10f91dd0f7a17a4319882f0c922f52317c86f02ee06442698ef10d6e1b54407877b0aaa47ec31786470c92475c25a8cdb0c6305b4a14462f8aaa1adc36a880f0f7a18bc0b58f2906b2475c32487470c8e06248958cd08c5f1adc36a88150fda203c3e686490c8e336c6688a97099e446429f862f0c62158c9348f23122121be2ae8176896b191c25a482fa0e6252408e8135025a13ac11f91b08c67087c4cc45698d6e18ca1aed03f08164fa2110c5b5132d05de0c884d302ee088441784d3032205dc2b482210d6e1b5440b87e5101e)) (q (ReplayFast.packedGroup 6 0x321a0a0c04b0c36185436d814102c243cc9b98ae1004610141218395072207840f4885f00d2219c373848b0565094e77d8ef9081e3712121c04b0c3605040b08fb50db61b5c9b986b500621b04129839282c3012c36d861b0282015c0b1830f0be208941ca803503fe0b8c43386af28323dda0a0c04b05be25e44c281e902c60c4c1f2891280970504025863302832cfc0b0814106220c043538f81053d05860a083110d56176c7784141848624e416e824302c2050429b898f1c460aa417480bb01f2444c25a43dfa4fe0f7a121c2dd043e0f620b0c2dd02c20e042e9933304850b760b082dd0db21b4c29b898f1c4607ac1548619023a1d0c17480f909ee328437f8c948e871b64369853705ba087c2cf871b89ee01a236cc71b0db235b238dc161043e440436cd1ad05bb0b749999197167d1b5e7e182fd26421b460ac83348d834ecc46746b59fa23f4c1c842dd82c20e04121429fa5ce0154888937921ca02e464c428b8bee4ff20b0c161009618cc0b0c28b02c20a7c59f416185ba058418c828b02c60c6409a83110602436c36983810d064034766853707b24de45418e231d7a38646ec833d1bca3a3a341c98f0a6d0a2e0b08311063204d416e9333118e263c355828b167d05860b0821f167d058616e86d326e20b7499986d30a6e263c71190010552186402b8683044a0ba482e803501f205841ef84050d37220c03446838da614dc999827107b2167c6e88f171c2e3cb427b846d22e50586112803503fe1b1c909404b8632012c0b0807d01e20e52333d0e91efe4ff2324c8750746086c1ef46358b5618cea1691788c330c4c5a68168840b030410245039fa61b048798835004608144388618840b1a0c7548495040908e6312821b0446087c15482e90166218c01980b7071a14cc36d823902a605a418785030ac118c670184131c0118be01d80391bc5055e6c08dbd01b236546cf8db902ae36fa2f4d3811b75172606d81dc8b67016402d83188b57059418c45a18af2100227bcf2d1ba2104c78b42b3856613dc7678dcc8a0f3cbc79286351de512d66e88f2d08223c821afc6ab07650cfe897914d23d90b7619f85a085174de48cb821f05ba48cc7c08e2f05150cfe32285331c460d644c781eb146e3504692835f0996047427387bb200a0cfa16ed197043e0b741ed83a3222248cc7c08e14867f34942658cbf10920db460b8bb105e60cfc35e850704a235c45a182dd096916860a085368ad3128467f45078b5650d20a0c36d0281140e36d86250436173c26f44f7a35e10346e44415969a0c4a0a0c415235a1afc28191310282218445d836f09ee0e5428382dd167d140e8d686bf25f21b9c34280c10a06189227bc16303d20c4c18c88a509ed141e25a82e88a071afc45d836f235a453434280bb245a12d485f839502c60c4c18c84f78d5a1aac18192d30ded12d64249197043e48cc88892e6893f3a240c58e12882b46b43088ef084ef104c755424384ee090a1f5c2ab0d090e2e372820484ef14d46bc424384ee090c6bc435f9f6a0c644b490011109090e29691ad04863bc21aec7bd0aca1e62121c6db0a4a184411c8243194232545b28cb71512132c1ae8319043e24e21aec11d0be2139c1ac87bb0ede50744248bcc8473436c7e182fd043605642f882390669090e30885330a4a090c5108a33142a284451684a707ce10541da91970ca226e2121c5330486500c003835f1ac6486467d42438c22058c1ca82a702ca14941ae8bad1a7a35cc567822d07ce090c6db8edb08264a4c76c435d8be2058c1ca82a902ca04d430885330a4a0e2c55f8aa515962abc25383e706ba10541da9192871714cc121835f894e128c67342438be2058c1ca82a90c220a9c0b281350a6614941ae84bf1d9237341218ede86bb184436d830f0ba6173c10d821f20021abc174902b1c2602cc05b80bb1e263734758818b09be0464203840f1d2109de13b8c78868f12fc00342778a6a14cc6108c7718c6129c61884bf04ee001c79681370a4a18446208c4f18e20c2e1de83e7082909de6188c2118c6129c63583bf000e3c4c0f3c13707b105ae514816d1a99046e4f5816d18ad0396072811b25e2039408d8b5b02ee271c5cc81d316ee079c0b586d903222e04457880f102e1ef43f2831d1f464aac4b78bad12ca2d920f3c0e502362e843298b7682ef046c07292f101ca046c5bb80e5023605dc3278bac82ef046c0728b7701ca046c0bb851d1702194c5d081e716ca0ef45c38ba71f92203c3de85a10ab22e420f3c52302ef046c0728b890d6a1b5440787bd02ee2d940f38b8124822dda0f3c11b01ca2e240bb8b6517322ddc250934f0aae2e420bbc0e5023605dc2958b8082ef039408d86b50daa203c3de8f91076a2ddc3298ba10c3a1774072811b16ee194c5d0821f02d7195c56c411b81ca046c0b586d90c8a1924283880f16f22dac10f87bd063a252418b802102ee1aac64e92d516de176c2ac911082d7046c07281910a0d046e07286470c922dca072c0e5167e046c07281e702d60c2c29486b70daa20543ad880f0f7a09dc91b865715362e1c67a925d13d208340bb427782d6046c07285290d6e1b5440787bd0a4214c458b8b21164e4904583416b81ca046c1ae86b706161b5440788190ef61e2c0b58ae924620d6c7a48387070a074c13b89b882d7) (ReplayFast.packedGroup 6 0xe541c986ad0d4e1aac180937312d20b8c80682b110c6027c76683a302a900b609f814f028204b409a8017053e07a40f080af03d619c4016937d04490a7e09f814f028204b409a801712f20e541c981eb0cde1a3c335840705420a7c32490c30d350a86046836522950a7e32090990b8a08920f5c205011a36ac05a92ca829f005c09f814f06220c647c086ab06060c0409a937310c60a7c0f481eb03c219c431d84530ac10a7e4bc83950d1a4b24102414f829e4dc405f8979072a0e4c02b812d0d1a081404681fb229636ac4318365089e20b20a7c14f06220c647c086ab0602058c1ca89790d1a4b2431e414f8a66053c0f481e102c60c4c7da93730d5619c431d863d25ba452c34b414f8c360e5405f89790d1a015c0968dab040904fe09f90db002e0e0418883191f020c0409a829f05423f140b18683201a3b3429b8e2307b24de45418969029d0a8600b813f06220a7c3158301063204d418193c310ae504c314429f827e0c6409a831106020c0c35386ad1f02005c36e85330be225a414f86252786215c41685610dca154a14fc13f06221a9c36e86ab002e0a7c7bd85f30c750a7e09f83190be20c4418090db227e1a9c3558d8b002d0a6676d84111dbd09de51f8657150109467bd85f3105904fe424813e82af2b8c5b9412b81ea04aa09fc13f235a4dc409f91ad002e14dc4c7914b02ae16dc4c4909882af04fc8d68537017e04b402b898f2296005c1ec815707b214dc2cf8205229a1a6a102c63d0c7e023c05a4157817e015c4c7914b02ae41746c64157861e4d9c0ab859f21d61a6a09fc13f040a4dc2121c3af0bd5081609f82430722005c102937d0436087c2e78f970c7a190424981ba840b1b6c12180170c4a16f41c881e902c63f0c18986ad040a140c42789508487005c07a914b04a2090c3154251843e0942121c0f503c2058c1214251a17e25d2121cfc306263f443558243217e25d432191cb0c49090e10f90ab0c7a1894047867d05ad04fe1ca914b002e04fc3158629047319ec4ba413fa296005c1c986db017e08e41548057061e16f430886af02ae0ba482e80bb0cf604fa0abc5bd11561f8c1d7864080c7428478492ba809748448a683a12401005e31a801700960504031813521b60c441808157046f058c0a041578d56175c1c08979072a0e4c171900d067a027c76683d902ab2a0c0a7cebd1d1e38646f28dd880c7005c031814186261a9c36e9371017f18641c9406382c6018a057c8991189018e0ac8063015e05048a6859f002e02fa0a0c04b00c6005c27d40af8096005c0318159061e167c27d80af017f164c2f340afa42217fc8744063802e46b429b40178c6a050434180170622012c34686a7028214dc2c986e6802f05043418141009613bc00b8fc31f6a0c4c18186c11c4614da00bc141025a005c0b18154802f056400b401b80ae3df435788c90b72089200bc30f00960b7c7c6801700ae0b7416d895920021a4434681410d0e0e040b180630a6e3dec2c485930aaa02bc00d8c8916022efc4fa8c8104a205b46d040af815e3ac475780df08e608da057c0db04ee02bc72882371d11018e187804b05be3e3400b805705ba0b6c4ac84ef20021a443468141070214dc031814f02ae090c2aa8589264e116422d8471006a12a4112822d0c1e32dc5e58b0513f6327c64380bf194d090e2c486870aaa1164238824301a6036c6fb4243846e3c4c79792b91e3908de25987b30e0e4cac70e8e0c82af2a243258a3e829f16241c085930aaa1164238814f1b6a370414e8156829f1ea4993814f1d3639bc7268ea11d4637d474a810709fe034c71540638096050429b858907261a4434682df0d0e0e042c985550936018c405836b00d2183c11b81a50532006c644824316bd0a6613b8ead1ce2393c7588eaf09e62364667427781b617243a687510e0e1ee49958075089600fc2598f12846f1ea411b814f0bd2006c64442379d3639bc7268ea11d3237d474f885d1d39053e06d85c90e9a1c1c9958075007e3802031c919120622f443c883b11a6243200bc04b05be015c16e812d05b6256427786910d1a05041ef8017029e018c0aa838d224643b20aac393054214da0a7d3b302a9018e0a0804b0d1a1a4427782df00ae0b741ef8f7b20020b6c4ac86870702058c11b85370b12164c0a7806304ee1cb414c801b0636374c6c18e07053d0c6e6bf8daf1b5a381c06c86fa84ef18c413b831b082623647888e651e323a1423f894286373c4c7928507093e119c505414f829e17a46d28d811b3e006c82c414f9db2104c76f4017a0020c3c02582df05b62564343814f225a049c0ac831b1ef608dc1c08335065e1b3c1c6840708e214dc2c48017095218cc13bc2771d6118ce31886330826236473289431d0918ce7448e6b093e1e8a318ce0d0826384a254c0630e5a0a64254829f1b2636746d680d90ffd12a63968d7f1afa35ec6c480e30ffd005e00b8da51b0236546cf80d50f81005e3d48631002e3a642098e9e802f034c01c85c90e9a1d4439987b909523fa40c58e531cb6397400b8e58895339f473f8e7b1ee10f7e02582df00ae0b7434882b285bb174c1ef42a1838a3e8214fc0d51fc10a6614c82a11b85050602586150c36050418c8163072a1a4419f806907b20aca13ccec11bfe09e476842438a0e23642544161845a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50e97481d30ac6050c1c3461d847e2552228c66d0b6e25d4416876308a218723becb9d1ac245fc603461d81724b449c8861d09811d8e8a4802104cd1d7e3148fc4895319b425486a312e218ec2e4906509224c342c380350192099a3a1c0e50f3d1bee37d8c148e5b2da45bd8b95175e1c6e1de895c8df7354c3608d748d6b1654968429f8d6a355414f92271ac91ad635a865115fd1ad635a865115ba2cf457689bd0d822cb218fcb31063e48ba35ac65114911a8636a880f0ef61f3437d86a10cae1ad45988afd0e03074c4dd46fb8ca2193c5788ad715be2c3c58689b717821bfa36cc5b70c661b6486192e323064b0449746d98a5618a236bc0e51ad91b0e6858b831a422aa45f586c182da45fa2e2c5c51636193c5a146b58d42195c5948b2b098e2cc2350cce919c23d1c66b469b8ca2193c5204379859a40920bcc37902f11a4e2778d8c89b7136c5ff4683a202191c8b0467d85e63fda338c7010d410df6365837c8c93192463746098c9a35dc6a08c171a4a35c45d8867109961822338ca37182e278c5d8940f1aa919be2f3881f09b9199697c8684863f3014632835b1735030e18f80c289bb19b426e93de8c972ee45ff81d313ad1926607835b1749190ea0182b28c7f129c2518a048c6b31bc3298c348c67190431d8681229118c64ca884b11b6224449d88d312cd146e4e0835b139d0b8e364857d09ae4134375851b038a0b8a30ccdef1c4a378a304c2f30f021a822f8c5a9099623a22f5c6a312e117a645c823e8bcf3d4c7eb86e88bb30dfc47d45d79a563f340e386ec853f278c14f4181830207140e386ea8b933e5c157837f006a38f22e2c6570ca233fa2dcd29f006d16ce3b6805127c9141e19386410c7a008c49145038dd2137685886e6842700f41094215874e0852158c6ad0d4e0ac41d1855508aa4ce4065904c875f13741d744fb840a023405a877f006d13de1bc883889e733dc69c887d1a3d13be33d86c700ce2a1c37444db86b62e5a26ccbff13ae4ba45dc44d392ae19345ae8c5b18e6314425ac2f3099e1992104c66d0d92505c10444a98cda082610486e6893f194c5f0449b98da193c616445b88b6194432a8c6c88b72bf43268af6889f194c32a8af08897481413493f2881f36a44208413105109a6064826927290fee1f190550c7504e609c8b430c9a2cda1ebd14d1bf21a4a1e8c3d707a10f7e0f691a28543369c1508eaa87671364361435f8d5a0d7a1c5c2d7071635c2136c63904d90d961b286530caa2c321d7c45307650e2e326865319fd0c9e9bd8286863f0c7c1938d1a86cb2c7c32b8cc4864f0ef41e08cf2863f0efc1e08ccc85c7142c3be41559e86055216dd3c310ae0ac216bc64f0c9a33ca153c5f905650a862078eac853f34945d88a371aaa40ec60b427784ee1944327864d162509de13b8b350cae33c213bc6530caa2c6209cc6510caa35c2007c635001d00a609c8217043a00a2007c00f1f76003c0f28395001e09dc18c8169214e1e2213bc133001d07a668683bd19c902fe1df83c11985003e0078521017d078618790e8801f0db405f8525001d05367358f0b063e3b7a09fc1590a35003e00782e300a607a431482a7053e0c647da831310c2452c3558303029a0f8c1b281e1043e426491283eb04ee18a409f41e190c20c4c18c80bf064e087442a851307f605a40f082d6829b452c15386290542088c10f922505b6192484c83eb029a09de13b8f1f196e235c5b242db8c52175214fc00f03d20b8c02980bf053e015c18782db025a0e2c8b884d3064d0e2e1c580be85b70c3c02b812d0542087c8b884d285430f64150429f8c5212fc18883af10c21aac22585d9063616cc6eb84b483d3003c171829f06320c4c7e881e90c123ed418c80bf0a26142c46793f483d30c6418980bf20023f4425f862b0ba6088c10f917113f217cc85f80b703d243f41598885136a19444fe429f801e0b8c05f83df0b6a0a7c02b830f0436087c8b882da853f02fc18883df00a604d414f83ff25e621548cb8834853f02fc1ef816306221ab42da829f07250f7e02982e30c5601a41ec82e3027d0ebe1888ecd060240321c5c21725ae461a193d2251212100a007c2e3097e0f7c18c800f0c523fb478083af06350536314844e801f0f7c18986a70d5a0c6402982e308b6087c41a800f064e22ea007c0bf07be0c4c355831905c6014c353845b0446087c41a885507fe0e2c16e814d23d612fc4fc8493093607a4007449b871e03ec0b482b721a5116e25f862b07b21c6a227c4bf0969112e25f83d900d22a0c14c8f3a87bf058c1ca429f82b20a7a1d7c299000d0e2e1ff860886d71b34451860c86cb16cc6eb42e386ca0b8c05f82df106a0da21b2c39503d202fc9b9836882c31b5440a875b04920d9432b816086cb2c141168ad4865f473492984da86372a043278a8a82c305845af42e989ae473216dd19d0f8e00da150c627097e1a6a14fc6cd0716146a14cc2990942129c54e42999582128c54a40bf8c6a02fa11bc8a30c4902fe05f801683d712242624155997e32342528cac829f125475441418abe0f6205fc1e5026602fa00bc053002d04fe25f84f6815f08049508974813f0a646db4063a76a40f40698e12802f18d400b402da59a25d43134017827e005c1c0814f028204d401690db046e0c447c08fc500c6) (ReplayFast.packedGroup 6 0x47e17986d5101a1dbc988880f0c9a09b4327929719da24ac265857b0dfe389ca048121023e30b42d7840b001d0d961b28d190ca6332a1b2c64d0c9e331213fc04b04be50ac025924904bf087c9e18fc5086618a20b5c0c702d615820fbc8b9043e16dc9e18fc50a0e18a412f885107aa0f3c09688b082d71d8c0b581f7018e0d94228804b04b609fa228c60905610f4e35a8c4486cb05ac0fb83cc82d71d8c0b54339899a49c2136cac70c9e2a5a0b5c1f70096031c19c826d04b60de41b2816a84db07dc13f826d06f30de41e8c6530c9a2de21bccba30c9e2dca136c27f067207dc063836504d909fe0fb827f00950dbe329864d06e230cc3aa8cf686cb0bcc4ab86d509a6203c406864d06b61ef43b784f31f5a0dc2136c33903ee012c13f816b92ae1b5440788190ef61e2c24d826d06b650a41c2816b02da0b344d6433983ee012c5a4833904b60d945ed864f1819096e35586a709ba096c4b8433983ee012c063833906ca09fe33685490cda12e434b82d909ba1a8c4b8827f06210d96326849e86bf1ef48c8865317a50ce65f38bf717722fbc5ed89d7099a455c37f864f0af611943e78c0d0a7a4464336856303124a3c37641f78096087c2db93c31f8a141c12d825f03ee10cc00741f7843e3f149e188b902361a9c18184dd10a218a208dc21f0621031e02581830aae3ebc35382f1009606442ad811b00a607540fb82b1018e2e345ca8bab1396133c48785a91f39031e16d805307a2114402980c685b7014c52e83d315710ac66a78ac9145635ac5d286c118dd07de0298c1114da2d3c4ef8bbd181e08b40e98fb70c9a0d649ef8c1683ab0de4603411b809606442ad862d04e2046c15881f703aa0ce41af41d592ae07541b741f786be0ce40fb42b185620b6c1b242b192ae0ac452a445193e6286451884cf0ce2389a063c16d08a231d40638c5288a3074c3bc43d3959a2acc4d980c78b52031a1e8c2f31aa2287462e8ab9045a0d6c1c8c1d31f6d0de66338d471586288c0b6877c86e3194ca12435f92ae1b54407881710321f343f2878b06e21934a18835f16a6243c5a2435f86be243c0a18b8a86bf0d7c4df437196aa270c0a1864d17250dbe4ab8a531496267452881d30aca471a1b2c65316e10ce64ab82db0daa203c3e6833905e60d941b7837113ce27b4267927086e3243c3298c2886df3ea43aa81d30ca628221b2c3650ca630aa1b2cfa90eaa074c50d433992ae0b6c36a88190f16205c3f2833906ca194c5d9436592ae1b5440c878b102e1f9440a87ed06be27444ec941f0b4d0d7e0e981430c9a131c5f94339976a274c0e9814306f22fea16dc9570daa203c406877b0ede0b6c19c835f18c231242d489ee86bf50a4713816d143d0ce662a8e271a890b6e3298bd883ef299452f8a630b02267a0eac2db0daa203440c876f0f160d7c1ad8deb1f520ce41c2864d03ee07543b3435f8eca3e2453a42db94ee2d8c4d442b1956a299c55584b51579046e02581910ab6060c08d429f86de0dc425d912084db336c3278d4c825733943278d5a8237255c095811b04da0a7c1798bb90c961d1a136cb5704da2e5a14fc1ff0daa20343b78321045a31a48b78a2483ff317c6ab875517fd046e4ab81ff02362d5c136c9c5171e16045c2411b8daa20343b7826d0236312c1ad8bee8237205c3f2880f0f9a159480d84d906b6046a136cd4917ee389c62b41ff89b6317a095cab7135a29a4556890b1575014e0298b8d0d722eaa029c6bb0d7a34ea025c05300964792029c04b0256141413b404b809604ac029800f106a259459f405383fe04ac025883506061bdc00786ab0c66114c29880530ac107fe09583030096003c180883510a2260a025c12b03fe09b414f80e50dae012c29b883512c9012e18186ab0d4e155c1e9863123c61bdc1e8835f009644bc373429f84da07fc09583030d5614149be86330dee110c22982b1053e255c35042b182561414355826d060618cc9be86f708a61b62136c1ff02561aac13682b10dae4fe429b42b181ca1aac2ed83d10aae18c2136c30306021aac35386ad0a0a3f149e182db07aa18a20ffc6c303fe04ac2aa86ab0a0a18cc2ad85c512ae1e8c34d41ff82561b0c35582b1278504ae095836506260c4402b883504da36ac11281ff0f8d09b602b800f025a1872095c27706260d9418880570f822cfc188821b106a16dc26f8633025615141368f970dd904ae4ba86e1072204ac1c943659f5e1144189811d1682255c1b286d5101e1ef489585c9164a194c58745c98caa195c66844519f5e1f042e487e308a21b0a30ec21b0c391f8e2e289570d361e1418f891a8a37195c619431f8f0a1b5440688190ede1e2c3d49015245e0c7c32b851a8d371a6c52386571539146e0e9851a8df703945d78c790df628d23e0c5c91f5e15822e4c5c9062604d41888dab044a07fc3e087c792e247923e0c2770b9317243b1c531001d17262e486c381ca485a35ac6c3142517262aa85b7062604dc18886330f8225c42e487630d6a41923e2c22d1bfd1f061898311043616dc319812d10ea430c29886288f471e8c36a880d0ede1e143d4cafd15d62cec7138ada8f47110c36a880f0f9a1e1432b8ce1199628348db8be08f33357451581d318dd1e1648f86510c9e2b5c56f875515e11e065648653153d1dfe538865314f5)) (q (ReplayFast.packedGroup 6 0x5c09980e50392012c34d87851235012e00b813301ca072434d878502721adc025835b17c2195c57541c9843e04bc3af4143974a389c6b5411fa3b233f2035c4dd00d61b9a057c143023d00661b8826c802f005c364801903aa02bc2be94170dd6072482641d58b064dcc1b480b710a502be00b8521015e15820e4c1c905c506ee8b284608033005c00c8523001d019e1f093a3062d006600c80170376019c34185bd0cf613bc1fc4067837635e400c85b5002e1b2433d84ef105a019c30641bb8032005c36480e50b7a19ec277860d07f220b4033c3ff0cf64c3a00cc0670032278c6bb8bb1182e28dc5698c7b045a1aec8bf82f302da35542aa91471f6d006603382d7003235e20bec6b31f9216a41b3406782fa019c0728019030206465ae8bbb06de31b20c0c1810d6e1b548bd942b1c4e0dbc6b4418187a22e8a0bec06701ca00641b88ac680cf019c0728019023d05d65d986531771019e03380e50286006612f80188287193c3269249018f33b43aa8b7280cf019c3278a7080cf019c3278a61152a268c5b18a4c80cf006407280170d9213e42c48f69219e15dc2aa868120a606040fb80b7034a072431182ed12a23c9c03380c7023f193c3268c2c818f0b347308f051d023c0c083853b0ade38cc0a340678c9e509200cc5c50032019c0638139023e246a09ccadb0cae2de208fc6b7063d031e53e8a6b1582296c5b189b080cf1e1400c865100cd02be28e801680cf28f44cd8a3914762d8c521404b8daa203440c876f0f161ea4917851a8033148400bc0190096005c79187770ce60734033835f06fd019e05c82d9055e254200bc01700ce02bc00c80c70d061b1c2de867b0c7a080408f8536818f019c057804b003204e429b40af802e006402580c702e9019e00b801900ce35e200bc0190096005c77880c70031005e9ad8139002e0394010c67b004202bc8dd41398c264d6a033c6c70b7a19ec03394130aaa495c2a6817c818f1b1c2de867b0c7a08046c680c70e89012e00c804b001e20d409c8f230eee19cc30b81cd07ed04e609c8b3300321b1c02581390bce20d400785b50c26264c45d8203231e0fd443188550436082a09cc04b00321b1c33d86e90b7a003c101811f9b1a031e213860c80ff25d4416861304021812025c0190d8e012c3378835259a21ac3a1404b8dae006402586c70b7a19ec27786930c1a0084309813880971b1c07285bd0cf613bc349860d084e0086128862a8033012c010886100320b7c03f8677037501fe14f8984803300640ea838a803300640ea8af9018e01fc0a181d5009600840c88227023e44e2113c01903aa2be400c80c700fe050c0ea804b00420644113811f92ae047a113cd170c9a348a0eac021001e253c02541918322188c5a4812b11ae30243298bdc8323253c007407f803235bc03f41438ec6008203fca9b0c9e2b3a010c0c70032012c0c8802100fe03940ea814280ff012c00c80c70322008407281d5044e01fc1ad86490c8e31e2113cc150c8e303a0eac7db0a6d008607280530aaa34140ea86fb0042191c13f402181ca014c68283d303aa1bec10f8021258a1f6c11d8227169e1cb44e54227844e0ac416d8a311aa21c6c65d42db85e616b4a0487f10ee21f3c7138c5d11f227ca158cc1117ea2ff45e8822d088a0ef41f38ee725263ba2113cbe3141e33e461a86c119c507560728ad1159a297453689b314fe2ae42d682f302da152a0c8c019030703946bc40c78096060c02585570ab6031c00c819103aa089c8ec86fa84ff0ac4607422794da0b6c564417583221a0a0b5d005285104ae11d8fed26b9031e02580190306039200cc04b018e05ac2aa812b111a19b413f83d506b20a7c00c83cd00fe050e5d2865316f501fe02982f300fe014c17981430ca633ac5078cf9186a08b41c84143959a2acc55485f1153d01fe5648d6b0f3217946374019809604ac446866d02d60f54063827f0aaa18b40a1801900fe089c0ba429f853e003a113c95706b21b54329880f16e22db44e087bd232201a414f8b5103a642920bac65316d501fe5b98b97138a2e7c5c28b7f1f92203c40b87bd0fca3e44920846b00d2164414f81d316ad00661ac82f312ae006403f82270ca61b54407880d0ede507466984cb02ea15ea113c6530daa2a4454c880f099649c203fc07f02431b54406876f283a194c663407f8ca62a3a00cc95706ca0de47a582f3101e20343de876f064250741919311044e01fc5128ced1a62216c47584cb0af6048440083b900310de64d686d5101e205c3bd87bd0fca0de21eac66d27be4c0c8324379952e2ab455d8f91225611ac5e0859109d229ea1b2caa31a2a1d5461e835f86ca003a0a1c04b018e04ac0b5855506f2194c4e7837904fe255c33686d50ca6203c40b881917b22f541af87e50f1601a41b2814317650de613f866d17ce2ffc5f78bdb13ae3d342bd881710320ef43f2878b00d20d940a18bb886cb448421c930884ff19b410f85b7105a4fe48f0801704b625ba095c12b0096097c1c5412b8096097c1bc827f12ae012c063816b0aaa097c1b2811f8daa203c08f83d5025628a21eac65314060f54504412b8c9e281a08fc6d5101e1ef408f812b0ca613cc66b83d58b5220fa095c6d5102e1f94406876f025609b46788d351ad215ec713941d08d631b41ac91290b21) (ReplayFast.packedGroup 6 0xbfc036835106ee0d5c01680210d9241cc2df806b09ae05ec12b86af00fe02d42db8557026a019c4a49277282e188c2918069097e220c8c2815a80d70bfc8398dcf025e16dc035406d802e008436482ff20e63e047da805703f6043c6d586af003616dc48b402d8a42008600b8849004215640538143014e008400b82ff005a22240bd806d043a02ba036c5b3129100b600b802102f2029c0168ca5041a41cc2aa80c300da0d641bb81191682031415c8957018e1b5437e88150eb60924227942f045a31a208cc66d0d8e256c3c740c78daa20643c580c505720e143bf40c58cda25cc34b84bb0c4d030e0538276815f005c17f907326ca02d41a88641040a1b842a840a7814e0394016821f242d029e00b8021005a088c10d80a7015e04b47da40a7802e00b4111821b004241cc2aa82ff115a16dc3578557043e029c061817905ce3ed409684fb00a614dc0b28163280a22d2061c3510dc225d2057c66d09f501fe2de867b1b1a17b48dc404b8dc24602010c0211f76005a016cf81002d008600b82ff20e600b4010804b1b9e097412c807f015e1ddc79189af018e1582057c017005a0084038818280ff0bfc83993d302621352025c017005a008403880e505fe25bc08f4021805a005c17f804b1b9e00846c2801705fe373c10086c720e624fc096813511461abc7bb803521d2362c22540218d8e005c17f907310d616d401086af127e0e9490e93c30895012e01686c7002e25240258b870eee3c8c3399287025e163c7c5404b802e3294010812f03f601fc6c6804b0c5501fe17f80af2409012e363867b084e3f2a010c017194a1b1c17f85b504361abc025867b1b1a01fc010404ba40a09a408c402d802e0bfc016804b1b9e04dc13080e5018a15842c281210a62189c03483d701863cdc09c8f3923e219e422c40c78dc61b941ce40c5809600b400b82ff1b9e0984072825d12ee41cc09680370d06087c45385e9079e0312025c017005a0bfc4b7804b018e050e072811e827333641f38d51242a35d2063c2610bd61a72025c04b0ac2012c00b82ff005a25bc31180c70305048629883d8818f0bfc4b7894912ee098444488e3272a05fc1bb8033116614c40348405018e1bd473a91a11105031e71b893d1105012e00b82ff005a25bc3118183129225dc17f896f04c22224471939506ee05fc01980c71cea0bb48d0804a818f00cc14489511c6e24f4025c0bb081214ac0349325110500b606381370ac2031c00b82ff1b9e00b422581fb1f0100b600b82ff018e373c1009361026a04b402590730cda099413180b5005a00dc31d82b91fbe424c426918107463d6c9f993ad097a1ac41a983590a623e0410681210272050c15989fe82870acc6468b69161632ec04987c482730acc546412182420acc0b041218dfa0acc53740af84d2170a016c66d12e61a5c6c884b70972165401684f720c9012e00b80c70b8a0bfc6e7820126c204d40968137023a0b9c83980e504ca00dc1cb869b1f0236ac02581651e01012e2e3820d05ce18a42e9840b009602bc48d404b92ae1b5440788150f7a1d6c0a1804b027244ac0908b2882870b3477c8e09049a034c327820e825f0bfc1ab93950b85048632b925d19ed031e7da8016815f19443278af080330d4c0cd86ea802f005c2ac801880a71a0433f80ce8033005c029801880d70cbc18b4053a01204cc0f2831906060e541c990a720e1012e0258ccb0cae2c8a025c6510c9e2c3200cc017025e00640bb811e8033006400b855f0aba04bc0c0804b00d618d40298d050f020f34057865319f22dec2d4867d1c4d02be6ae8d4f19e6346c0a18d370eea15943f28fa70b1901ae33686c900d64faa025c017030204bc2af855d00961dfc5ac8175285e1b54407880d0ede02bc3298190815f1f343de82f3185a31a462b88f118be30f411684cd09ce13941929409008e03fc1dc84650b623d1c844404b802e04cc00c812f009615742af81810cda096c18b820d0c5a02bc0be81870392031c0908b6b16ea2dbc44e88a10d663f242d484cd101e1fac3de88010b9620cc17c82fb07760f1491f41218d6e0d6c3aa86d5024233740ca880e8393005c0998019025e012c2ae855f030219b412d8317041a18b4057817d0ca6262c0e481d5172e2e7c5c78fc9099a447440787cf0f7a1394232853d1e8e158c8218b8483ab194c3aa81ff1a9248e426686d5223a119440787cf0a7a3d1c3de8341106507265bf87551a2905f65a486b70daa20543ad880f0f7a05f45ee8bdb17a622fc5eb88c30b5208b47a28833247213342b3880104960b2c02383bb05ee25320bec6b70daa205c3f288150eb6203c3e687bd0ca630245ff8bf717ce08b491c84cd1066092c1de846508d616444028540815f02bc0e48a4d15322a5c547817d15250726329898b1576295c55b8aa3247211942358f951bd6486c2b1824f26361b9a057c0af14d104be00c80170266012c4b7821f0d4e0c0412d81e310b20a1c16c868d0a05012e00b80190aba012c0bb9216809708242544019809600641c5404b803204bc2da8d790d8e012a097c0190716006400b81330b8a25bc10f812f0d56031200cc0e50032060636385bd009719ec27783e90c1900660258181003106465a88c2f1856309c5d982f3067102be3298a608033006405781908303006405781808097))) (q (q (ReplayFast.packedGroup 6 0x3b4c14b80f31b6e017c0768dff0072020407b8e9701a210b413182650e3a1c441348b4700b64a9c2e983dd121209c48738e3504db13d41284269810236dc01c8db1168d099607b8e97016e06b40d38ee11cf2151c901426381ee3a5c13181ad03523b842878e5684c7054476d848301f23b4c14b865901e636dc0768dff007202040688b47085a03cc6db80f91da602cc9538db10ba6016c1ee803306d61494313425f9c8a38d20a8c0f91da60a5c0798db701da37fc01c808101ee3a5c06880bb016610641d089291f0e13e484285130a123b8472b8485035a2d1c1498db101fa3df40a8425d9b6e3b7c04f841321b23b62097c6bf23da42c43744071802e1afc9ac93630cf601c49ab86e9025e38c4110883884b73a0c007415582aa4b6c30f923284b3285c1f38a2e805b00b434242018d7e46b4100862484af036c83e42518ba60f62125c54f261908fe0c6810101060194241829701621cfc0b9853908a9064e04290b6827b08fc2ea411f823e005a018d29b00624f0a08fc0690d7e40d40078c231516064c5e780c705fe1afc034891d19723e047da91ad041a087c10d85cf22c6047458486af023e0b14264813d16ce3d1464b84e70f7a1d620c9c259001e308c0c9825116ce0d6c54589fd00d2074c125838716121e1c10f8773055a095a125c00f18462a2c16290c9049632e212cc0e51955064e034825903262c2212cc6571915095e7138cb884a314cc65580691516003c85c81771f86308c4fe8b0905ce058c905424d80d2005c0078c1d150a093464f91ad0c36328c166825116c206541168ed305ce087c8cb8f81051a2f0c0b7835b00410946007801700d246b430d817705ce2a1460e8ca3059a42e407289f71f86326c0b181d31d4d08069b382010f1d093600b824ba5fe01a2097c5bd0d9e3f0c393812f21b6015c2dc4249882208ea11ec17918da29ec1638af6847718bc03a4239915a226a03cc0db00f108d621e8f650d2d08ce032808708f63fd2113cc6d1452074c6ad422588da3d848224221817202dc1bf42158be6453206bc0d72871082e10a820b2359086694f86f7061e0eca10ac0271519082e034861b06350826239845f10110816206940684070d2c89d41ff8e5e1e5427f8481273608c20fbc03f00ea387406d8e9e837f06fc0e09154819303240fb41f983f20b341638af283f32c8c1628c4282df05bc15481f7816e0bb20ccc19915ea31420f4d2a11f562a1c8f641e5819a41220f1c0f505d9075605b90fc839302e485a4199859a32f20cac23d26323eaa0c8cda31d12104474341839c1e360c2088e12830344bc8a686e682fb1264390417b9db61204770417982f20b147de4179948a0b245634177843e436a0a1cfc30286436a0bac4a10615058633291ec82b718646d9840d1bfa39dc6fe8df31c5105562dd82190bb5054602d803682871b149378159024104fe29a800e82430bf409083328273188436e411f8d96047a08cc5c706560f0c08c413182aa35942b48cbe825f278488541219f9e0cd208fc375066100ae0158cb082330efc649410f87ce2cea060c5c7018103ee296801681cb14cc00b40c7a3ce005a062c0e31ebd030e0d2858681830efc03440bf852e4a5205ac0bf03d102be06c82b480570144015407fa6ea423a033c29507060b3a018c76d00aa4f92015c327217a02e413740278da6005a010cdc71d8900760db8e3e802f005c85c80170d9600748398375241e3e047da8305241a0cc40bd81f9026a224c8b5401d802e00ac00e88ef00ce3c8c94687e0803b005c01582fd06da019c3bb8b8706b200747e1812d026a0c4410b88cb26a200844498de70572047c4be883711c9008600b802b00ce3f0c09b80210ac100760158067002e01fc00e85550aae009c30b8536804f19cc5c382fd004e19d4189401d8056019c5c3807f121219cc791801705fa0df400e85870182125418388c0803b00ac0338b8700fe242400b82fd00621b2c29484e1240e007484040a7866a01b60ac8fc280cf00ac03f806d002e0bf4365837b22c61b42015c01706da0bf4057802b1dea47fc11a8067103a02344c84067815e00ac00b8ef502a21484119836d05fa019c03f807b044a04d402d81690a4607b48d180690c56220c28485fc80cf005c17e80af00563bd47a8936304e6436c43986a8805702bc00b836d00fe00ac0338fc3042e087409681991125019e03f80af002e029c11980671212417400ec01d1181019e03f80a71ea2005c057823300560bf41118221047221ca015c07f0056087c00b80af042e232ca098ef08057005c17e807f015e1b2c053802b00da04dc096813500ce4172015c07f014e01ec00b80af046a0db417382fd06fa1b2c2f785f50d5e23bc0158fc3026a417430985370af23aa406793610b2e165407d40678b6a019c2ea40af802e1b2c17e80a700fe3f3c19981590625029e00b86cb05fa0cd40ac806c80ff436c00b406d9f86005a035c23f09bd019e2e88214805700ac01784e0805b4df402940218b263c8a00dc0b72451005e00b82ff20120084364801705fe41cc00d802d09ae15f47da813f21d21f4200dc0210d92005c17f907300da0d5c01684d702f6019c00d8f8080cf005c17f80210d9200b426b86af00da0d5c0bd884900ce03943cf907327c608fa016c02d004214742b04067802e) (ReplayFast.packedGroup 6 0xfc22f839b04df4ebc32383c884bb08640098edf01a212b4231845f1bfe3b640758ed3052e09ba03bc0131dbe3b8410c80011bfe039c07580e91b6e3b4c12e87dd00ee3b947718edd274e082476c425d9b6e3a5c0098edf04320344001c05f0f661ebc3838b03000601d203bcf5b0432004c76f87dd1dca3b8c2f9869f05d24c8a000c0131dbe3b8423b821901a202ec04080011cae01840db87e70e4a1ebc3c184ad08da118c76c8edd1eb614e42b684f92225000604080131dbe3b8423b821901a202ec05c80b300023a5c07793b11b6e3b4c02f8039050e0edc9e88e791dae097403b906f0e1a11b43dc8ed90fba09be77293a71dc509760888db700723b4c10c80131dbe0344953932b0e0a1c3438887b904de1f7412e4287807208640098edf01a21c0c3d78077095a1f74953825d88da3b949d38ed8801b36dc01c805f1da602040098edf08ee086406880b908c602bc256906f04e209d43d78db11da20edc9e891491cf20d3476b40018102004c76f8ee108ee086405c825d09f20a1c3c68b0300be00040068db701e23b4c14f8edd08c602bc224827104fa09d43168ec112b23b4214fc05f1b6e3dec2158ee2850f08640098edf01a202ec3d784ad08da444c76c425d9dc206b404080131dbe11dc10c80d1050e1f9c93987af0a7212b4231825c850f086402f8db70852144c48342639c6a042c76e421984323b8a12ecf5b1db9086610c840b00263b7c05d8263274e08542f984f90a1609741f18ee101ce03bc46c8dff1d2e03e438787d30ae5098e10c80bb1dca098c1438ed921b217dc3734293831e3f8c97e428784c63b840098edf08f203442098db701e2039c0778ed31bfe3a5c344846d01f2162c945426380263b7c23c821908160344842935f1db23b74209808708be36dc0b380f101ce057c74b8ed31bfe395c07c829700c206a47fd42198816004c76f80d1013e3b6c07880e701de019423a840d1da637fc74b8ed91dc6020407b871101da3b9414b82118e3a06a40a8c15f1cad04a61d186f308ae0f74768862d0ba607cc76040f7809e03e42318edd074603dc1ed84f51c6903e672281651c6903b602780e71bfe02040778e9701e23b4c0098edf08ea01940768edd074605940af8e351cae03fc07b87130e1e1ccc59c8231050d03de1ee85a30ba63b02076c0e71bfe004c76f846301de03b474b40f385860772076c16502be38d472b818f0082391407f8ffc8027034407c80ed01e63b4c6ff8db700720544772801300ea423c953868b01ee204443440f782a23b9407c8ed301e636dc0768dff0026423c953868b0072034403a80f71d2e0a4c205932f1d8202ec05c80b304224e9c10a85f3104a3b8476c84f90a2614441f186850c5218941cb83ad1cae3b74316846708fa08642248e350f4e1ccc95e401382a23b9407980f71d2e03b46ff80f91da602ec05c80b30e061c14383878d0e22004c2058293053e38d41588ee1056a04a476c8ee30d1617cc41283e30d0a0e5c76e862d08ce11f4224412989ea3d641d08929274e01642ff85fb0252142413142b5881636dc02f808110d205ec27a8b3901ae3b8c76b8ed104a23b04831818703163e3c8ad8e7885631664771868b280509966d58ed08423102c28582151dc5051e77193a71db5042e0c3818b1cf2042c177413d9f263b4203fc5c700d1004e0a88ee501ee3a5c0768dff01660a4c14f8e3504ca10840098edd00fe3b84842850b042a484475d8023027a01a2009c0f91da603b46ff80f71d2e03cc6db81511dca0a4c14f8e3504ca10840ac8e570e0a1d4c381872f007202ec05983a91ef60f8c4128f8709f214248758f01028e043400988c904223b0203fc0f71d2e0544772829301a203e476980ed1bfe03cc6db829f1c6a1c243a7870300be02dc8af829505223b5c768807f03ae061c0c58e790216456203fc0f91da603cc6db80ed1bfe0afc15e846900fd0a7e382871126950a4e0d681ab050f3b84134c6e51dad099676d87090e9e1c0c39781511dca03cc6db805f01ee3a5c0768dff01f23b4c068826508f605ec76e826909f2143c72b8229028e39e407e90d10dca061c13fd04f1dad09a62cc86e524ca3b5c73c838321ad0996381808116723b5c3728ee103fe07860ac8e5682a303cc6db80ed1bfe00e4068815104d221a403a82691db6120c0f08ee101f23b4c14b80f31b6e017c0768dff010203dc74b80d10e0609943f381a71cf109a60f08ee102a23b6407c8ed3052e03cc6db805f01da37fc01c80f71d2e02ec05b850b084244c420092031ef6177c1cb85391dba11fc233860b088e39e43d587ad04ca1fe438c908f0cd20b1c88441e181f23b4c14b80f31b6e017c0768dff0072020407b8e9701a212140d6871d0fce1c443a48b4703c238d40c790e7058a075a0f0c0f71d2e06b40768dff010203cc6db848501a203e4769829702a2017c3a087071dc610e413b886904d202cc02b81591cae09fc27c85090a220a4c7be80fd03c200da13fc4231bf20eac18785ec84ef4cac6db42658e0a1c4438181511db203e4769829701e636dc02f80ed1bfe00e404080f71d2e03441328b390fce3b5c0d48e57022209bc2338edd0a9e37840c281870b8209ce1a68ed084df026404b8275030e456c7684265890611fc76d917d1db9098e94f88c882a3054476d848301f2)) (q (ReplayFast.packedGroup 6 0x864068825d04861c4c3a687a70f66074476c825f095a08bc23182639cf24cfc76e425f80263b7c2c4801b0a7211bc12ac0d1016e391404b894704c5074623a846d21e21944257413d81263b6c001821900263b7c06880e701d636dc06b8ed9027a012c03a803b1dc638d4219826c827b004c76f800301263b6c06b8ed908ea086406887030e161c3437c87b9027a12cc0e88ee2848713e428780051cad07460748e9701d63b4c07380131dbe11d4032821901a210cc08f81291dae1b9477281d11dba4f1c2e980270c3647e20e8c29700ca445c0e882d500d2084e2e98db0827b000c04980e901ae3b6474b80eb1da6004c76f8edb08ea019410c86891dca3b8c219826902530d641c18b39071e237a06bc0e91d2e03ac76980e71b6e004c76f8edb08ea019410c80d1017602e401f910700ea177c381870d0e0e1e343dc80d70d0e1a2477286e50d0a3b5c31681ab05364ebc76886391db9035e0098edf0f2a42ec27c80e91d2e03ac769847500ca0864068931509663b742c492651cf2020c0d38b39015f4f1476b809b8dca3b92049c00301763b8c2858427051644ba001c0bb0006017476d8ee3084e01dc10a84070d4a17b203bc4270a221424255405d816e02e405d80131dbe3b842c58e97104e37fc0778db7007203d4769821900ba3b7403b84a508da026c76c8ee50746460c14b80930ed24a9c87b8db081273b7c2368ed91da609c413e827501263b04768805b1b5615642e98f010d3226c203bc05d1dba02dc05c80bb00263b7c2c58e97104e37fc0778db701ea3b4c23b807704e209f413a8ec11da23e4c4ac8ee50c5a0a5c344881b20f21eda03bc0b7017202ec0098edf0b163a5c4138dff01de36dc01c805f01ea3b4c23b821901a21fcc38987191fe61c1c3dc829f269a012c2578687058220842b590bb07e23b642ef93c880bb004c76f858b1d2e03d476980b7017202ec4138dff01de36dc23b8219073e118c02e8e410e261c3c7f9878d1c0a1594223405d80263b7c231821901a202e4138827d04ea3b0476889590c5a11243d3878d0e0e1ebc9a682c7095d000e0098edf1dc211dc10c805d1db6000c6ff80771d2e03bc07a8db71da600e40088edd08c6003405782bb20dd00460778db7007203d4769801100263b7c23b821901a2026c256906f0f6236c438887f304e209d409e409b81ea3b4c0778db700263b7c23b8219017611b41128ed91da20e8c22b862d0136090c3b0409b84ea0a441d1806504aa07cc0f78ec110ea026c06b81b3036e39e40888e5681371c1c87b829e80ef0044040806500263b7c23b821901a202ec0d6807716063fd438e87af04ba3ffc2568db708c611b40788edd1db23b4c0278ee3086e04a203bc01100263b7c23b8219042636dc0788ed3052a0a4476b8ed100ee1ecc3d88ff30f4a1c4404d8edd073e118c7028717088e13fc73c85391cae0d340c2409b80263b7c06880b90c7208940218ec103f625649048271069a097c04d422588da1bcc1d18ed880ef08640098edf01a212b425984630d0e3b8c03b8edc842706b40098edf08ee086406880bb04ba1ecc3eb84ad08c611b476e826f1db100460098edf08ee08640688ee500223b4c0788db704263b7423184ad04ba1eca109cee500223b4c0788db701ea3a5c032821900263b7c1098225100e090c3d9422580223b4c07a8e97035a03c46db80131dbe11dc10c80d10176197c1128ed904ba1f5c137c5710a72460a12ec21904871c1c99542139b6e3a5c04080131dbe0864581870326550046040806500263b7c10c82970d121f7406287b31d2e1c1c07782768007017476d80651dc208640098edf01d603a47698e9700063b7404380111dca0a5c34480c480233b741cf80e71b6e004c76f8ee10432084c0088ed8842700fc104845f0f661ec43c987a504dd004676e808701d23a5c0d680eb1da6039c6db806500263b7c10c80bb017200447688291102603142ef86870d0a3b8c84c843300d1004602a8edd01d23a5c0758ed301ce004c76f801100960a0c6d580f38ba63b8a025cdb71b62084c7604011835a01940098edf08ee086406887030e121c348af874f0f7203cc259400381d23a5c0d680eb1da601940098edf08ee0864068800309661f743438ee31dca01dc7688291287200447f9804a80ef1bcc1218f26802303ac769806501a202ec00883990e3a3b647ff8055086604a2025c21900263b7c0758ed30fba3b9423b80d10d3e12cc34380e91d2e06b40738db7017602dc1f687f509f213fc2ef8e571e4e3b449a987d90ae214e492d84550d5e00cc3658152800703a474b80e71b6e004c76f821901a2000c0758ed301760a5414b82911dae3b9476886390096115a02ecee100ee017476e83a904ba37fc075828684bb3b8403b805d1dba0ea412e8db701e20a1e769829705223b943798ed084bb017476e80ad00263b7c23b825d0e061f4c99e8f5a84bf062c73c425d84324caa02ec0131dbe11dc10c825d0f661ec438387930f4a1c4402e8ed301d603c413b8dfe80bb08640098edf052a0a5c1488ed71dca3b441438dff08c6010c76081fb00ba3b649d3805b053e36dc07782b104be3a5a02ec87f1a7e14e429d818700ba39e2158c0bb01660e8420f803708063e1c2fd929e853f4a9c9a6428781ce36dc7718ee50432004c76f93a71db2) (ReplayFast.packedGroup 6 0x1ee40fb825f1db61f7476c90d90be63b9200dc0030432004c76f80d101da010c74b810d00963b6404d8db703ee00fc38187050e121ce4388874f008a39e404e8d3f115207646ff858901d6006c7698539070605cc76b810701f102760258ed90432004c021809b1b6e07dc38687b90e121d3c00180ed1d2e043476f80d1013a37fc0758ed3015e006c2c487dd03ba042c77240af813a37fc0218e97008a39e40c48e3500a2000c0258ed90136035c10c80131b6e07dc381878d1dbe02cc29c887f1dba0ea442a404580963b6410c80130086026c6db81f70e061e3402280031dbe02dc08b817f21a206d204ec04b1db208640098043013636dc0fb87030f1a011474b80031dbe02dc0c580af1cf23b7408b817f0a7221fa04dc04500863a5c00180b701ce37fc089809a808b012c76c80431d2e08640098edf030e027473c80f701e2039c7698dff008a11b469f87190f72414477286e51dae0e3c1c1829511c23064305847508523b6a07bc09d1cf2061c0258ed9000603b40218e97021a08640098edf01a236dc0fb803f219a1c0c38488a91bfe1ce43a780eb03b23b4c2c4838300363b5c29c8b4d02e6041c72b409d830e012c76c800301da010c74b810d0d561a9c356821900263b7c06880b901ee36dc02f81f7219a1c1c6ff80eb01ae0274769834f22fa3b4476e8473287103de0c3809b80963b6400180ed00863a5c086821900263b7c06880f101ce3b4c6ff846d1a7e1c5438c874f0f72414477286e504fd012e00180ed00863a5c086821900263b7c068804b1b6e03c40738ed31bfe020484284351db6019423a81d101ee059471a81a30082051c04a870f02521f9c04d8ed681ef010c74b804b1b6e039c6ff81d1086a03c476980ed000608640098edf01a202dc05c81f3169a0cf472b8e79204e03dc77141f39da63a5c76b838f2095074600180b7030e044e0c590fd1cf104360d581a91dae03e65a68e56815f063c07c4057a00e39e2025c0431d2e015c72b81a900de017c00180131dbe03448428edb08ea07440758ed300961c1ca1c8ed1040e02bc04380831dba39e408b8876815f01bc0218e97210a3b6c0e880eb1da6017c02b8e570352004c76f847500961c1c08680ae809701bc001821900263b7c0688075009600ec12a410d80de010c74b90851db607440758ed300263b7c23a805f04322ce4381804b04da097a02bc00301da02dc08982fd02a5010e02b8ed9016602ec05c883d1da602dc4138dff01de36dc00186a70d5a08640098edf26561c0c3ae804308c63b741d1824b248639e431681fd1006063471a810d00b200dc46482071d8207cc76841fd800602e4059827104fa09d47608ed103fa016c18682668087086499587050e22000c05c9173008609c413a8ec11da207f417f826680af02cc05d80b9107a3b4c05b88271bfe03bc6db80030d4e1ab410c80131dbe034423682691cf243348b9818d04e209f471a8ec1021a015c4649081072e171c1074269816e02e405d88271bfe004c76f846d016620f476980ef1b6e03b40a387f30e1e1e342cd801b24ca06d629c826e828f000c35586a70d5a02e4138827504d103b60098edf09f2051c76c80ed1b6e38743818795217606d2137c87f1db903b607681b58a163b6a076c1471db2039c6ff804500263b7c23684f921761e5c3d2871101d9051e0098edf036a11e423a81471dc909a61a78ed084bf36dc10c932b00f237fc0758f00836b13e400180131dbe02dc0da850b0a1e3b6c72b82691b6e002439a825e84d33b6c10c80d101e203bc7698e97035227c404dc2970135097e114913d1cf109561878e34836b3b5c05980bb0172095474b883d1da60a5427c821901a2142c2878edb1cae06d44f842559dae13e410c80d1035609546db80f11da60a54285850f1db627c472b425580263b7c121c50b04863b6a09ec41d1dc5042e1c1826881f3042c71a40ed81ce37fc0778e971c8a38d406880b7012e09540c3818b0a72024e9f98e788007000c0498edb027a37fc12f80ed01f23b6211fc43f1dc503e60098edf08da03bc74b80f11da6086411f8ee520a21ec438880f8847f01940098edf08ea11b413480ef1d2e03c4769808116721c3c07c40f380fe0f22076c25f01de3a5c0788ed3027a37fc04080131dbe024c76d847500ca000c06880bb009e10d407684631dba0e8c99c824b07b614e473c84f5034e38d4135823f0e7e3b940588225111d03b612f843501e23b4c09e8dff00263b7c0498edb043203cc76080430e321ee48288ee501da3b8a079c25f086a0864079806884bf04f46ff80131dbe024c76d8003043202ec05c80b31b6e074474b883d04be3b8c137827704da3b6213bc0131dbe11d410c80d107324cac01c87050e1a1e443dc83c90c9a12ba137ced31d82012c80f804284db10cc2e9806884bf02cc05d80030172024c76d813d03a23a5c41e8ed31b6e37fc10c80131dbe118c2368edd1db20e8c12f8707053e43dc025425f800604f46ff80131dbe118c76e846d1db20e8c1258e79263a153405980bb0172024c76d81d11d2e20f4769847500ca158c10c87b304be1294136916d023e10cc78091ad1562402c569426d8a1a143c3578e570c6e06bc3a08ee484bf04f46ff80131dbe000c2318edd0a9a08643ee8ee50d3e18020e8cdff1b6e00e40098edf08ea)))) (q (q (q (ReplayFast.packedGroup 6 0x1d4414787a50f72033c9d784b1092e197477240439c3a40dc1044005810a026c0028ed909ea0e849794005800a010c2cf8ede8133026434585f3042a147c31440998b323da47548df88087026c04281651b6e010c23b84731dc24d7c76e408582ca36dc76d809b01323b7c04f847500863b6427a80431db2037c04280050b12000488892f31bfe0e8c9958edd0e1a118c9de409b800a14bc00b4043810a00142c480431c3a40dc404401b81a64cac00d87091dc21d3c1a140998b3e0012049ced10b823b4a042c55d000901e6289809e80cf3b9414b8ed280274cac06990ca800b001444380128037038c99587050e121c443a78e1f045e098a002c0130036004c012800480bb00049e282951dca208c76b403fa14e3b32002c1591cae058c74b8edf02ca36dc00284ff1dc211d40718ed9007e38741cc91070e061c14383872f00ba066c73c405d800a13f428081a900be038c04181071fd21bc417a85b110021fa43b893c10641010e000846d217a37fa01cced9004b10cc77140138086059400980251db201e40338085007221a402e8ee31dbe18542928df880cf009476c8001217a37fc23680671dbd0216009852502ca36dc06d80251db21afc03485c7206a083c0c083991db501e60b28db7004a3b640c380791dbe06848668dfe80f305946db80db0342009476c81651b6e00fc0c380011bfe019c04b87130e0e4cac843886880cf0004233925f0392220476e4013804a3b64009853702c613e40b281591d2e36dc72b80db007e019c343808500ea1c0c386872f0f7208a403c811d0266003c0138c25195a403c4ff408582ca009476c8001007221a48438ede80f3090c4038ee080cf009476c801302ca36dc01f81631d2e036c0ac8e570a6e13e408e805d00ea1c0c382872f0f2205243fd8015021201442e383cb09ce12fc3e18edf102e3d2c098405d804a3b64000803910d207ac76f40518c563b8a01ec39f04664cb4224828f0cbe18b477286e51ce500960b28db7002601440b18e9701b6056472b8537004a3b6c0328059076a047497983d9072e0e8c76e808708f6017476f809f000a13fc28084fd00c60ff427587bb0f9646b412886db1d82439401e934905e21c0c382888b0f2a1e340fa87f50de216b4083853f0899018e30d91ac80bb12fc30d8ee280a3009476d800109f205946db816302b23a5c72b80051dbe12fc2c184c0809718a431386910425009602c9083002714ac009401b80223b6a009c0131dbe006c0098edf09ea3b6401c84e30a3a05946db803f1c3a1c143c88025078e3b6c1cd8f7b1db900e620981651b6d006e27a8ed9000211b46ff813b2179004e00084f5110e421c25f84c11daa3b6c770816510d2160c12684ff03c100462138ee2801b0aac249905e800703649d08096800300446ff80e71b6e017c0758ed300363b840068e97035a004c76f858b000211dc001821901a202dc0258ed1007209c41418db100f2019c38187090e1a3b5c3a787b9040607744038e7905860eda025c05f035a162c23b808505224d4ca1c80c50e9e1c1c0ee82cd00f100e60088dff01ce36dc02f80eb1da6006c770800d1d2e06b40098edf0b1611dc00186ab0d4e1ab406880b9040e099c1a783491cf23b5c04183832661004600d8ee1001a3a5c0d680131dbe162c23b821901a2004425687b50e9e076401c8e35001a3a5c00080b7030e062c049401180263b7c23680111db100e60098edf00363b840068e970b1611dc10c80d10082063c04d8ed9002249e404b40118002004c76f80bb08c600e2006c01b1dc2000c05d80b70172209c07a8dff1da6003471a80110e7a012c1388275028e3b4473c81b3040e099c0c681010675012e0088713016e02e405d88271bfe03bc6db800100263b7c8788e411db200e68c18edc802302dc05c80bb104e37fc077825d1b6d0036000801b1dc2000c0cb8e7903660c3c05b80b90176209c6ff808101de36dc01c80f51da6004c76f801b1dc211dc10c80d11b623b049a6806304fa1c1414b82910e223b947688e410132089476e40018a7200040068e79002237fc0c68e350316010e0b18e968023006c00186ad0a7200342a98e790002061c05980e91d2e062471a805126c20c3c17f88550602114c015400d800600040c381d48003004c76f801b1dc211dc10c80d1008637fc0258e9701de03d46db8ed3000200340ae8e5700ba4d0c0088e7880bb00e402f80810e7a1cfc383871501624d3415d8094802303d476980ef1b6e08640a38802801b006c02e8edb1dc2000c0d981b7037239e472b8ed7065244d2000c04b1d2e03d407780431bfe006c770809d015a00040068edb00223b7204ec0d100263b7c10c801b1dc211dc0218dff00963a5c0778db701ea3b4c057809b1db215b404e80d782ba395a057c0390fae1f543ec87070e221ed49a68095058e12ca04ec01b1dc202ec27c84ff22263b6a04dc46d24f234fa025c01b1dc206b40098edf0b1603440ec801b1dc206b40098edf0b1611dc3a480458fa615c2021c0131dbe006c77084770006086406880e701d603a46db8ed31d2e017c2c58043008a3b5c1c78383052a076c3a4812927a214c44764045835a2d3427c856d0f061d440ec404380263b7c00d8ee101d23a5c2c580eb1da6039c6db821901a202ec72b94010e9a1d243a8870703fe) (ReplayFast.packedGroup 6 0x3e4243842d0029004e0028e35037a070c02b8e96801b410403a400b9b6e002c76080010d0e1a443458ed31b623b9406e8297265e1c2c37c8ff905a237fc1389166801710bc00085d3001a12dc005400d8ba610bc1ec852700a1002e260855b07b1000e77180031da603c46db8093012e016c0028e35009e040473c80ff1cae174c005880304e209d4132400b80b6022c205809f00f20e843b58405226613b40a5400381e2001471a804f01fe395c0498003012209c4005840b013e01e41d092250801002e078809104e236dc049809700b6001471a804f020239e404580ff1cae002c07e80031dbe0364020800100264cac23187071dba0e8c42b824b03f63b84768847700363a5c00682eb1dca3b5c0dc819281e3024c04b800120da3b8a04bcee3012e024c0008f62812f000c0788097012336dc0028e35009e03fc72b81011cf2024c00180911006102c04f807907421014200913302ba1b3c0f283630f1213c204bc27101220004078929904f1013e76f80d9000a38d4020804f1b6e025c76e8ffd1c3d025e0278db701263b7c06c80051c6a0104048800901f23b6c3948248809f024c76f80d9000a38d4027843502ce3a5c0af8e5701de3b6c23a81071dba0e8c0858009012d042e02089531fb5025e04780031dbe03642c4858b1dc212449328e79012e1284252811e812f01840028e350082000404b860b02e20a3c4808ed6820f036402084631ffa025a077c09302ce3a5c0af8e5703523b7c0028e35210a041c77080f90b163b74231838881273b7c76c8d3f0e261cac8668db7000a38d40208123000a38d407f815080071a1c76f80d9000a38d4020809301de13e40838edb00063b640b380091d2e057c76e8e5708c64bf48878096800711d40014107800a38d402084290a16144c7708e5701ea03fc39887111fb234fc0928ed909c6013c84140ef81261a1c76f80d9000a38d402080ef1db610a47bd8edd08c611cc04b870f0e321e343dc84b1020e059c8428e970b163b82083c58908523dec76e8edf1db221fc29c81071dc2162c084c1671d2d041e898849527ce161a077c6871dbe001471a804108ea03bc76c800388da103400140ef8126000421a938a81271a1c76f80d9000a38d40208db7219a3b64077932b00261c0c38684630e721ee476e808f001203e476d8475096616240838ee124ca4ce473c853904d6024c74b4107900e07fc06b8e9681f3106c7bd40ef9dbe36dc8668ed90d0e0364205809f01de0e848428ee31dba3c6c7708e1f08c61c4c38c87330f7212c42c480f52526185407bc3a1061214da07ac0051c6a13e4289936f1cad03c66db8ec11da636c43e440298002444404783a30052459a004c025074613e40028e35001203bc9af85131dc2395c0db92bd0e6a1c2499580f11b6d00260048edf090e00560408f5d1d2d00260048db70a3a03da004c0d901ea3b6c23a80051c6a01041d184f900ea1c0c3ca83ed002a002472b850f1dc2006c07c8e968037001471a818f0b16006a07cc4f907463b6c07a80d9000a38d4020807508ea1c0c3ca83ed002a035c004c0090e6a08a41188e7904963b8207bc3a3009e0f6a07ac3a3093a102c04f80f1809e14741ed40ef88160f8c1d1848f08ae16f40008f5b0aaa155c9c383db07b23b7c02d82ad1312009c30781308127001471a818d02021c0c38287390e22024c0b940ed890e221c7ae4093800a38d40c68001036606c47708ed70922213c418809281d7395c05281a9000a38d40758ed908ce0e242c4843b01c103ae27c8e5712523b6c6ee882a81c300048438ed5108502960028e3501fe063c020907f25f9027697e8e5681033b6c243800101c202946db843b1bba13047708081013902960708edb090e001471a800100de036c07587030e121e543a780ed030e063c6ff80a1130e4bec05280230a9e3b6443484571dc205ec1cc81ff07da395c27c81c3220644cc440826106e503b6243800101da221c26040ed8b1216640ec81ad1dc103ae06d80051c6a00ec0378487000201cc03a840b10d2130c1d18ee321ee1a446d840e1800a38d473c81010312069c0768db70076036c070874d0e961c1c39d807502e603ac43440e19db603b46db80db000a38d401d8e79034e0624243849d088600040ec85890982102c2168075200e3b64381870724361e5439780e10452428c72b81cb02f503b6243800108763eca070c0011102121c0028e350e7a41ac0708ed3109a0aa4a0840e1800a38d408081a70e7a05cc29c8001110203b477280e11dae0abc0778edb0752108422e91410b7a438a077c1a70106019424193c481db0aac15b8ed301c23b5a075c5391ead0386070904e8103162404085a51d2d0206040848100ca001471a8001035a03540c7907d03b20a3c3a688810e66070c72b84ff257903a672b80ff0461039e27f8150810b02141d0813d0b424a4a062c46307b601546ff40ad800a38d40e581c1038e395c74b8e7903125002042c5891dbe3b6404280ad034a3b642c48edf000a38d42148f7b1dba117c0b38e97071202766ff855d1c6d021676c85891dbe021404e80af82ce36da042ced90b123b7c74b8085015b36dc04ec0431dba026e0088f7a810b10a47bd81511db23b7c76e845f08e6021c0718589000a38d4000806103520e246ff80891c6e061ca00907d0e96)) (q (ReplayFast.packedGroup 6 0x3b4a01fc6910d16019a014c1cf000a00a42188168805300a4205804f00123b7400d847d035a021c0028e35086236dc02f803b01b600fc73c81c31dc6014c02b8edb0a720e7c8d9818500ba2d1c12b82330b1215947f983f30bbe012c25f861b028101760458001051e033c2468ee505460a741398ed680af00a42188db71dc600fc73c80db00be102c02780091dba006c23e81ad039e021c0298edb00ba0f9c02b82570e4616243fc84bf0d0e1a2c3348ee480bb10c4771803f1cf2073c02b80091dba10c46db80db00be006c23e81ad010e15d202bc1110386022c0028001051e033c2468ee5052e0a8c14e8ed31dae3b44348834d22b648ac3c440538a2624a201fcdb701b6001471a803b00be013c0048edd003611f40d680870a762494135873f0e721c540588749051e075c1c082bf1da640cc8f4803f04e202546ff4029809e015c73c808b00a6070c01480091dba006c23e81ad000a38d4000805f0076036c03a87030e121e543c6915f0e9e0a3c0ec80cf091a12247728edb073e381499685650cc21132029c01b000a38d472b805d1b6e00ec06d80750e061cbc0ff805280bb015c73c80091dba03ac6ff819d25f5015e00d80091dba001471a81010a76401c1358db70e7a1ccc0af8e570462014e97e8edb09f224a2027c0051c6a061c0c792fb1bfd00f66ff803788ce0cda012d3690e39006e770801b004a00dc0278003007a027a027cee1004a01060008d9a807b427c6ff40379dc200940008d9b000a38d4770804f1b6e00ec06d80750e061ce439787070082002476e801b1db611ec0328087000637fc02a80371cae03fc0d481450fce014c0e381cd1cf23b5c1b0906a806f3b8402080031bfe01540448025007a093400d8edb00123b7423d839f000a38d40278db70076036c03a87030f2a0fbc35c870700ca021c00081cb00a6069c08681ab1cf23b5c088913310460cb477283a70bc200dc0f786ef0206041481784d080a702240048edd08f6019404380010fce0a3c02e80cf1da61264772819300a34574768404f80820094000938a8007001471a818f0005012606a80db088237fa020c0010082122c012804f098101060048edd00363b6c23d839f004a3b6402780410f621c1402483ef00ca073c0438edf03ee038c22f93151b6e084434385df000a38d402380091dba0a3c32f8ee509321a1431680690b8e4622027ced900123b7400d8edb08f6001471a85890b323b7c071845f008612b46db87b10f6a1c443a78e451bfe38dc0c3815f2802395a024c02500123b7400d8edb073e11ec3cb8ff30f6601042c485991dbe038c22f84ac8083001471a804700123b7400080411daa3b7a020c79108be03ca01ec01b1db6002476e8005009238d2012c01b1db6002476e80051c6a102c0128041007a012627c850f1c0a012472b4041804a3b640048edd0b12166476f8043047e36da01ec8871db2102c0048edd00363b6c1cf847b1dbe038c22f8ee3087e36dc70e91070e061c3438385df0f2a1e343dc887f0892081429c86870cb63b9436f8499018600f200dc1cf0022000400d850b010a142c24a8401004644c4000801b1dbe421476c804f25fe0102027c50b092a10040118001000a006c29b85570abe14642c380a102d2071c6ff888501dd010603e8db7082601a200dc4950b3210842604009800a38d40208e97001237fc0c78003009e108400d935f1dc1013e0048dff00823a5c0028e35031e0204001401b80823a5c0d680091bfe001471a818f0006121c06a80010842006c27c85131cae0a4c2c484c0808b0184019c05f1cae00a60af8db68013010474b80091db2001471a8001009e3b7c0718033019611c42488ee1005206b42c581d9030e062471b80a11cf236dc00f8e1d008a05fa019c04f1dbe010474b80091db2001471a8057006613e4285850f1db6395c23a840d214601267c292fc8067015c0278edf00823a5c0028e3500a200cc76d8f5b1ef645f429c84291cf2401c6db403380ae164c0198db725ca09c471b81870092013c76f847500ca015c0208e9701c6001471a92651cf2020c08081a70ab2161c22c81cd1dae3f9c768863922ba3b9476982a30d120b4a019c04f1dbe014402b80411d2e001471a80330b1249944028e788067013c76f80091db23874384874f08ea019402b80411d2e038c04780051c6a000405680cf051e01e473c854f0496116401980230762014c2eb88d1014501e604181a70312095a02bc0411d2e013c76f80e300123b640008ee108ee06b42c5802903b2061c71b80a11b6e008c70e8455008b1c0c29c80448053002476c874d0e921c1c0148e1d1b6e015c76d84291ef5015e0048ed90e9a1c1c70e8db71fe63b8407390ba80a3002476c840b081a3dec76d404f80823a5c000848701020ea48e7842107c63e1c9b5908701324c2a020c0ed1dbe0104027809b1db5013e06b84750082013c0048ed902ce36dc70e87030e5e1c1c06f805f000208c4770859b24ca229473c828f010606bc7fa404f800a38d407f80d68083002476c80290e063874057402989f2002476c87950e5e42ec76d850b01ea3b8200dc4211ef5005611884ff0e6e1e748514009800a38d40148dff001203e476d80151dbe000c06c818f031a3a5c73c81671b6e027c11d870302ba395c0ff936d1dc100560148dff0012) (ReplayFast.packedGroup 6 0x3400f8e04801b004c0028e351b6e00ec0068e5701fe002476e8edb073e11ec03280031d2e021c205809f1dc6419c77280411dc206dc118908b0e621cdc0f787a50f3a11241f9862d10ca198438f80dd01a63b4c6ff82812441004e6db800d1cae002476e8edb08f6000c74b84f909fe3b84009840b013e0f9c7b68f751dc61a1c29c9067007e251c7728fbf0f55004e0018e970b3607040028e350076002476e8edb073e11ec0098edf01be01d4381870d0f2a1e343dc932d128e1124257865b0a724964772401380063a5c000801c801b001471a8e5701fe002476e8edb08f6000c74b8001001a3b7c0098ed9003621a400a8ee1003b221c00e401f8f361e7439a870d01524af200dc0030211004e72b800d1dbe3b6c009801b1bfd00762ce8ed48037000c74b80af01a6001471a80ff00123b7423d80031d2e021c000842d0b4a12fc76a80e11dc206dc38f803f1dc5004e0068edf00063a5c0cf92fa801b002476e80031d2e118c22f8dff1db2067c9a24003800a38d4000801b035a003476f800301c6162c6ff801d1db244440c381d90e9a1ccc0098edb005a03a2009c00d1dbe000c6ff801d1db2000400f91110026002476e83a10abe031200fc00d000637fc009801f00be110200fc01b001a3b7c2c580e300123b7423e81ad010e007c83e8187001a000c6ff801d1db20004888401f801a000c6ff801d1db201540098089003e395c011802d004a3b9414b80291da500b60068edb005a057c04f402d80123b741cf87071fe6003476f80e3000a38d43df802d256a36da012c3a120aa484436685fb0a2e226a011c00d000637fc00e8ed900363b7c2c580e3035a00043a681d9030e444200fc28f001a006c76f858b01c606b4000801f1da6009434380291dca008c399874d205a0772011c0051c6a03fc00e8ed90026008c00d4029801a000c6ff801d1db2015414e8050804b001471a80ff003a3b64009800d000637fc00d8edf0b16038c0048edd08fa06b425887b30f6e1ed439987f90e9e4bf411881d909f23b6c0c3911325261d5c24b85df1dca2194331401f800a38d407f801d1db2004c00d800d1dbe162c07180091dba11f40d68087017e3b9400f84b10f661ccc011d2fd046213e43038eda803f001471a80ff003a3b6400d800d1dbe162c07181ad05863b8c0ee93a70e9a3b6c3998230803b004c00680031bfe006c76f858b00123b7402184408027006c0068edf0b16002476e80131db6007476c8043085236da00ec013027a3b6a009c40b0072002476e839f0036003476f858b01c611f422f8043095a36dc3d9802d1fe61efa006c01b035a002476e80051c6a00a476c8047001a004c205843b084236dc76d80db00ea1c1c1194013801a00a476c801b035a002476e80051c6a004c00e8dff01aa119c722802f0e261c3c2b2873322be4bf4019401d801a00a400d81ad00123b740028e35003e3b6c0248233003a1ccc012401f801a002476e801b08fa06b404380010046144c07a8e570e6a018401e80b0803b00340028e3500523b64023801b035a002476e804904663fcc38380448027004c00680091dba00a476c839b000a38d4023801b08fa06b401b8dff003a3b6c0248233003e3fcc38387a5088e0ef4022c0751c0a00b46db401d80123b7423e80051c6a000401184f90a26395c00e8589210d00de1cd84671c8a49d42234023a11a008c843855d0141007e00680091dba006c23e81ad010e0194024871c8027001471a80291db2011c00d80091dba007c73c8101031214ec0098124805f119c1c4401f8b3e007c25f402590d2057c073809c803f00a476c80091dba001471a801f0196070c72b80ff006e37fc01e80051c6a03fc00680091dba006c23e81ad0ac6021c38f84f909fe3b6c7918406803f00340028e3500523b6402380091dba006c23e81ad010e012c00f80251bfe00f40178db700be3fd4383873300ea21a4771848901ea101c30a8536807b036c2204025801a00a476c80091dba006c23e81ad010e001471a80d508ce0114012401f9db2002476e80051c6a00042ab817f003e03f4050803c809700bc0c3800d000a38d40148ed9008e002476e801b08fa06b40438db700be036c99d8ff4805f002476e909f1bfe057c07540139be209aa006c001001a13e40098db7087600b47168eda805b039c00d4013910e01bc00684f90052002400988691dc6122420385f30bee3b9488593fd05460a7476b83e51da1004e014806f001a13e414780051db2006c0e78001005a3b6c244908d005e033c0098168805b001471a8047015601d4381828f00123b7423e8001220e07fc2ef8e57009e3b4c009804b091a1a3c016806880973b9432f8ee3007e047a009c0091dba070c91d8012801b02ac0028e3500523b6402380091dba012c72b80531b6e015c02e8edb10d2003202ec28f00021224289908d080e00bc8698ee31dae17cc1518ee480af001471a80291db2011c0048edd003611f420580750e061e5485184211db5014e0258150809f000414a8291052e3b5c7688ee5011a3f92025c0291db2001471a801b25fa012c6db80a51bfe427c0028e3501fe002476e847d0816109400a8eda80971cd438487330e9a02ac14780051c6a00a476c8047003606b4000806f00ea01cc434840b1dc6122401f84c50b1207741c082bf2066))) (q (q (ReplayFast.packedGroup 6 0x11e17e8fc3103a059487482a080870b9c0bc8ea68017002c0fc88f48067059c44f83df054d009600b91ad0056184429a800f002642e400d8227004a010c32a80328087005c009852d0015009600b91ad0056184429a801b001e009422d402b802642e400b85350036047c013800f0a4a46b435f8625030205dc17380210056105c62888fd18e60f9c77d8ead008605940ac8dcb0242091c7634043a1720bf447b8e3b0436088c2e781210312137c8d98e86805700ac12c804303a63a9c0cc82c5021d010e6af83e71a5d00ce3808b3080573bec7568033058a1c02010c15d02c6048447b40138036009c00b8535001e00fc010802b25fe010c56d80131675010e00d80170d7e14d4292800f004e0084173802b25fe060401f811f00922d7402180468093009c00992ff0cae33da023c2c51df5010e5d483e7171500ae010801b1666008e00d8017235a14d431285250cf60802010c0170a6a006c08f800f235a1494296802118ca310c62880230c4a31b4012c0252841008e97f8c3302ea31ca010c0170a6a003c01f801b0a4a46b435f852d00864bfc08d821f02aa465c7c781810d5a1aac17f92a306321584015802300b2215c01e855309f61b940138db1023e005401089c906b6277200cc169008a1ab43558018808b0c4c0b4830321e9010e00b8535001e006c8d68625004a3bc2017c01720120c0c0998fbb0a6a003c0b3909f005d00de00d8037018e39d2020c20b023e0b1c92a403f807e005a006c00d1bf6373201fd1ad03d232947c0402f802e1afc01740378036005c73a816f05563eaa019c2cd058a2cc2017c1a30c0615649ec402d8d7e0d1200dc0170d7e00b442391ef003600cc01d803f20b614b40b280b7006e3ed4017904c807f16ac00d403da6520cf48aa403b85fa057c19a4033802e065403d816511ed006e07d80370066127400b801b0566005c8f788470d7e14940c04037802e46b4423861b07b100d617e93fb202e23da019c0170286005c29291ad006a1a2c7d580370066056420a4037802e46b401a868b1bba47b2019c0170d7e211c8d6861b006a1a2c7d5852d0a4a47b40e692030ab200b485983d923de06542cc91310ac61a4400d868702d2047476a80d10a8a00ec019803702ae03041de8b7e80773664129886d0542000414b803b150602d41168119065634546348031144900ee7878e651e22178c45b403784a600041228dc8806b005c8f78847003600d401b9131007100be00b816501ca149442391ef226246b430d831920b608d402690f30cda00ba01cc03b000d00de01a801723de46b4423801b233600dc17e8039000d00de00b91ad233600d48f78847003600dc17f8fb5007300e401dc165056500e600b86bf00ee060201bc0170d7e00b400d884723de00d48aa82210a4a0cfc159816520b60c6201ac017108e46b430d81e7000d00ce5278a5514a21f7c52c402f802e1afc05b80bb0b0e150c2a38559235a006c17086e50d163ca40dd82891c6e0aca016c139001d00a652581d31339009e0728ac1005e26c4013811f005229f4016811d026e2a9c54e8031922a0ef449b402f826600b6013811f01ca0a641a34027804e14d45694029804e04fc5694025915601c200dc8470035000e0e58002804710dc146401f806a0eba00ec05b05b9006e0318068800b005c29a801b000a007c011801d1801008e2ef8005003e186c5e3852517da0f5c1f38f20803f301400f865115c9007e00f8c0514ce0b341c08023178e009476187a11d92128c5ec4025843e0012011c023041a4a8a011c20d004e301c00280250c36008a012ce0b0009008e0078bb7180a299c166800513aa009c60382ad180200945e380230b9a300c1fd80151df60f9c2928bec802b003c3d080c9054a0d5473a81e3024e0052012c005278617746018023800a186c3228c04803f003c5db4005802e007c0118004803f2ffc0a1801e800b00145334023a5fe2ffc01186471805008e01186150cd64e7c9cc869480474bfc5ff801f8c9a3012002cb4b180208b4002401d919a21aa00dc027180d00663758b4d0d5d005647f818303160642009c22d0001004610f8326801714d417e81771f861b149fd812d0286436c10e821702ca149433391ad0c8601a2004c0170012050c689800b163a00240bb864d1a1900265be8009257e003609580008013005c12d89410022344c00b88971a1e0034004401196fa30ec3268d0d002e002c58e8aa1059a004410f82ad1a1e0e14864878717ca1fbc018926b1a2100460058b1d002e0d641ad8be50d7e087c17f8019062d00365be8fed257e0002005c0170ca2344c8d682710c3647f2004c5df002e436c5be92bf000b065400040038a2a0452000c00100220032000c0011dbe0034001937f1d2d00060048edd00023b641cd801b1b6e037c209845f00fe083a000c00d0742000427c840124224a4c0a7800c8003001471a801b1b6e017c00680031d2e002476e808700023b8c9d38ee508fe002c76f80df002642142898ee11cae03d407f81b70e621ccc8a293c103261c4414782971dae3b44769838d05ca09c41408e411bfd004e009800d1dc64e9c1d08401092a47b407b4013801600347718085274e3da2005cee3003600340008489210e002c261400d80063a5c0ae801b1cae3b6c0048edd000a38d46db803b0026) (ReplayFast.packedGroup 5 0xc4401085cf046d001608e800f0d5a0c041878db10416009415983b510ae154c00284a70012074c4d389a513520d74895400994ea1d948488a76800b00240028d2713562ad453c87bb02da05aa012c02914a9008600b85350036003c35f904d050a032c05e8013025a14948d691ed042a0c4400c82b300d24bfc10f86f702c246043194019802e14d48d6852d04a1004e00b91550002073c29a800f0d7e3ed41158168800f00040e780170a4a1afc85c9009026600bc00c4001802e14d4296800121723eec099802f000e004c010804507b20092010c01b002e46b429a80130c4a000485c90090d56003c01f8fbb0a4a1afc0ef904d02fa15647b94013800e005c0008535217200bc9518525235a006c35f92ff0ba606043214007800242e40178133002e4a8c0c38535001e46b400d80690ba6087ca0182e70082001c7538ef91b8a067c8668e088003005c29a800f235a006c009820b00d2171c01385d3004200040158167271a3a4c1208ea68043005c29a801300d246b401385d325fe1afc0ca916b004205dc7528e9304f65032015c20b000236c43d082e70ffa3ac41388da703e23a4a013c0170a6a004c03492ff0036003c29286bf232e0b9c0208ea7037e058c0f691c311ba00847da8319005a088c00f4025802e14d40078525235a006c35f91ed209a0854142840e803f005c2928535235a003c097821500361afc97f85cf0472007c2ec40138016005c29a800f235a1afc296801b0026009c0128167037e05740b187fd07be23747da8007094e128c0158031209a008430880348063005c29a800f235a1afc29686e5066600fc1288db1152900ae00b81631f6a14d400791ad0d7e04bc17e88f7074e43da013d1ad274e42148f640258026002c00b8535235a14b400d83d90a6a003ca0188ff1d62427c9c684a709464a9475392451621004e00b8535001e14948d6801b0d7e004c0c080251d563ab420694031d6100960b383df0565004e00b8535001e46b400d80250026059c0b183df11ba3ed415985f3025d004e00b91ad0c223aac00982ff004e17cc1508ead02ca1034758843d0631009e00580170a6a003c00d8fab23da08840b78f6b13ca3ac2009c0170a6a003c292801b0d7e009c00983130622059409a812d042e199c1504027802e3aac00591ad0a4a14d435f852d078200242538eb1062210f448282a0804b005c8d68611001614d400786bf0a5a006c17e80330c9a003c0098fc3008e0474422896b11e624b4018894480270b9c11e8ea68017005c29a800f235a1afc296801b004e047c00982fd217200ac3088035004a00cc755800b078225fc023804318d9)) (q (ReplayFast.packedGroup 4 0x2cc05c80b7017641342c3801f21e500260ad863f0071001670d803a8007005c35f800305fa029c00b86bf0a6a14b40018005006a01a400d91ad0c4a17e43214005800a000c00b92ff0d7e01b40904005a1b6000e00081cf002e46b435f80050012000c0068135233d000e181812d02d20c540019094801b00240028007002e14d4007800d019a032c91692670afe12640bf837f105a0bfc7c0811b1f19003600b85250a6a1afc00492ff030246b400d800d0416190c00b91ad0036500c00b8009235a174c29a800f0002001c00680250416149401f801b0022009414c869b1f024a9418c911102b208840a640119f0203240b7815305320532006c0170a4a14d435f800925fe0604007803f000e000400591ad0a5a006c00985d30b9a3e046d8816f0f420b9c7d5801107d60c64006824f0042005431f4021801e0ff418e87bb0c9e401460c8b5f1e922efa009c5c7001e465c1738db128060acc0208ef91df6371477e839901b6083c23691eb1c11002600d80231de1001600b8535235a149435f852d003647b410a8013026a001417f800900d242743214009802e3e0483982ff025a04d400386bf0a5a086c0358560800b005c35f852d0a6a14940058001000e003c01f91ad23da08540098135025a006c8aa816f209a0a140e28005017a) (ReplayFast.packedGroup 2 0x1ca005c35f91ad0a6a1494007800b0002073c0038003213e05947da8005001a00dc9528319062601a4877843d00320c0c01e80b9025e0854004400d8006059418c80170a6a003c35f800302ca00147da91ad0a4a14b4877804d003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29960 : (runProg 6 (evenMask 217) (s29960,get4 s29960 0) p29960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h46 h52 h54 h64 h76 h84 h90 h92 h94 h102 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s29960 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R Z5002 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,Z5567,Z1813,Z1813⟩,⟨Z2659,Z6963,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4218,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R (R Z5127 u84 84) u102 102),Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R Z5655 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2866 127),(R Z7351 u52 52),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4470 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5247 u102 102),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2209,Z5755,Z2209,Z2209⟩,⟨Z3339,(R (R (R Z7695 u28 28) u52 52) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z649,Z4686,Z649,Z649⟩,⟨Z1606,Z5469,Z1606,Z1606⟩,⟨(R u127 Z2443 127),Z6718,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,Z5038,Z909,Z909⟩,⟨(R u108 Z1849 108),Z5594,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2709,Z7030,Z2709,Z2709⟩⟩,⟨⟨(R Z295 u102 102),(R Z4327 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1148 7),(R Z5150 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2041,Z5676,Z2041,Z2041⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7420,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z458,(R Z4514 u102 102),Z458,Z458⟩,⟨(R Z1363 u28 28),Z5273,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5781,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3386,(R (R (R Z7752 u28 28) u52 52) u92 92),Z3386,Z3386⟩⟩,⟨⟨(R u110 Z696 110),(R Z4908 u84 84),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u65 Z1689 65),Z5495,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u110 (R u108 Z2493 108) 110),Z6767,(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4092,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z971,(R (R Z5062 u84 84) u102 102),Z971,Z971⟩,⟨Z1867,Z5613,Z1867,Z1867⟩,⟨(R (R Z2770 u118 118) u125 125),Z7147,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4378 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1189,(R Z5175 u84 84),Z1189,Z1189⟩,⟨(R Z2078 u102 102),(R Z5708 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z3046 121),(R (R Z7491 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z509,Z4564,Z509,Z509⟩,⟨(R (R Z1470 u30 30) u61 61),Z5308,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5814,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3447,Z7834,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z740 71),(R Z4955 u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1726,Z5522,Z1726,Z1726⟩,⟨(R u121 Z2548 121),Z6817,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1058,(R (R Z5104 u84 84) u102 102),Z1058,Z1058⟩,⟨(R u54 Z1927 54),Z5633,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2838,(R Z7246 u52 52),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z342 7),(R Z4425 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1224,Z5226,Z1224,Z1224⟩,⟨Z2131,(R Z5729 u102 102),Z2131,Z2131⟩,⟨(R u127 Z3255 127),(R (R Z7594 u28 28) u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z583 76),Z4625,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1564,Z5445,Z1564,Z1564⟩,⟨(R u110 (R Z2396 u102 102) 110),Z5845,(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,Z3521⟩,⟨⟨(R u76 Z790 76),Z4979,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1763 u102 102),(R Z5539 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2625,(R Z6881 u52 52),Z2625,Z2625⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3841,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z5007 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1817,Z5572,Z1817,Z1817⟩,⟨Z2663,(R (R Z6982 u28 28) u92 92),Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4235,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5134 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2010 71),(R Z5659 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2888,(R (R Z7357 u28 28) u92 92),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z402 1),Z4478,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1277 121),Z5255,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2217 108),Z5764,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3355,(R (R Z7735 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨Z653,Z4699,Z653,Z653⟩,⟨(R (R Z1631 u28 28) u64 64),Z5477,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2454,Z6726,Z2454,Z2454⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3939,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,Z5044,Z922,Z922⟩,⟨(R u108 Z1853 108),(R Z5599 u102 102),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2717 u84 84),Z7063,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u7 Z304 7),Z4342,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R Z5155 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2048,Z5687,Z2048,Z2048⟩,⟨(R u121 Z2961 121),(R (R Z7444 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z4530 u102 102),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1379,Z5282,Z1379,Z1379⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5790,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3413,(R (R Z7758 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z710 7),(R Z4913 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),Z5500,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),Z6785,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4114,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5071 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1894,Z5618,Z1894,Z1894⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7175,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4390,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1197,(R Z5181 u84 84),Z1197,Z1197⟩,⟨Z2083,(R Z5713 u102 102),Z2083,Z2083⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z7526 u28 28) u92 92),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R Z518 u12 12),Z4571,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1484,(R Z5420 u102 102),Z1484,Z1484⟩,⟨(R u110 Z2326 110),Z5823,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3469⟩,⟨⟨(R u71 Z748 71),Z4963,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1735,Z5526,Z1735,Z1735⟩,⟨(R u54 Z2566 54),(R (R Z6840 u28 28) u92 92),(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4176 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,(R Z5109 u84 84),Z1072,Z1072⟩,⟨(R u54 Z1934 54),Z5638,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R Z2850 u63 63),(R (R Z7251 u28 28) u92 92),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z362 71),Z4440,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1231 u84 84),Z5231,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5735 u102 102),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7612,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4650,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u127 Z1583 127),Z5452,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2406,Z5854,Z2406,Z2406⟩,Z3547⟩,⟨⟨(R u76 Z801 76),Z4984,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1779,Z5547,Z1779,Z1779⟩,⟨(R Z2637 u52 52),(R (R Z6907 u28 28) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z885 u26 26),Z5017,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1825,Z5579,Z1825,Z1825⟩,⟨Z2694,(R (R Z6995 u28 28) u92 92),Z2694,Z2694⟩⟩,⟨⟨Z247,Z4248,Z247,Z247⟩,⟨(R u7 Z1132 7),(R (R Z5139 u84 84) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z5666,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2923,Z7378,Z2923,Z2923⟩⟩,⟨⟨(R u65 Z424 65),Z4490,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R Z5261 u102 102),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,⟨(R u108 Z2223 108),Z5770,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3373,(R (R Z7742 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4712,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5484,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6748,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4050 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,Z5049,Z940,Z940⟩,⟨Z1857,(R Z5604 u102 102),Z1857,Z1857⟩,⟨(R u54 Z2725 54),Z7077,(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u7 Z317 7),Z4358,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5162 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2054,Z5694,Z2054,Z2054⟩,⟨Z3018,(R (R Z7448 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u90 Z476 90),(R Z4537 u102 102),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1389 u92 92),Z5295,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5802,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3424,(R (R (R Z7766 u28 28) u52 52) u92 92),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z719 7),(R Z4918 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z5506,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2522 57),(R (R Z6796 u28 28) u92 92),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4134 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R Z5093 u84 84),Z1032,Z1032⟩,⟨Z1911,Z5622,Z1911,Z1911⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7199,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z334,Z4403,Z334,Z334⟩,⟨Z1205,(R Z5188 u84 84),Z1205,Z1205⟩,⟨(R u57 Z2099 57),(R Z5719 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3060 121),(R (R Z7568 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4590,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5432 u102 102),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2339,Z5830,Z2339,Z2339⟩,Z3475⟩,⟨⟨Z768,Z4970,Z768,Z768⟩,⟨Z1746,Z5530,Z1746,Z1746⟩,⟨Z2596,(R (R (R Z6846 u28 28) u52 52) u92 92),Z2596,Z2596⟩,Z3739⟩⟩,⟨⟨⟨Z157,Z4194,Z157,Z157⟩,⟨Z1076,(R (R Z5116 u84 84) u102 102),Z1076,Z1076⟩,⟨Z1977,Z5643,Z1977,Z1977⟩,⟨Z2855,(R (R Z7297 u28 28) u92 92),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z366 71),Z4447,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R Z5236 u102 102),Z1235,Z1235⟩,⟨(R u110 (R u108 Z2173 108) 110),(R Z5740 u102 102),(R u110 (R u108 Z2173 108) 110),(R u110 (R u108 Z2173 108) 110)⟩,⟨Z3319,(R (R Z7645 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z620,Z4658,Z620,Z620⟩,⟨(R u127 Z1589 127),(R Z5457 u102 102),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2425 u63 63),Z5860,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3574⟩,⟨⟨(R u1 Z814 1),Z4988,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,Z5555,Z1790,Z1790⟩,⟨Z2644,Z6925,Z2644,Z2644⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,Z5027,Z897,Z897⟩,⟨Z1845,(R Z5587 u102 102),Z1845,Z1845⟩,⟨Z2700,(R Z7014 u52 52),Z2700,Z2700⟩⟩,⟨⟨Z270,Z4320,Z270,Z270⟩,⟨(R u7 Z1141 7),(R (R Z5143 u84 84) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z5670,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2929 u128 128),Z7415,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4500,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R Z5265 u102 102),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122)⟩,⟨Z2233,Z5776,Z2233,Z2233⟩,⟨Z3380,(R (R Z7747 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z680,Z4724,Z680,Z680⟩,⟨(R u1 Z1663 1),Z5490,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2485 108),Z6757,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4074,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R Z5058 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z1861 108),Z5609,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2761,(R (R Z7129 u28 28) u92 92),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z321 71),Z4372,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5170 u84 84),Z1182,Z1182⟩,⟨Z2073,Z5699,Z2073,Z2073⟩,⟨(R u57 Z3032 57),Z7461,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4546 u102 102),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1393,Z5303,Z1393,Z1393⟩,⟨Z2295,Z5808,Z2295,Z2295⟩,⟨Z3441,(R Z7806 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z725 7),Z4933,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1717,Z5515,Z1717,Z1717⟩,⟨(R u121 Z2541 121),Z6811,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4150 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1051,(R Z5097 u84 84),Z1051,Z1051⟩,⟨(R Z1921 u102 102),Z5628,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2825,Z7221,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),Z4414,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1212,Z5218,Z1212,Z1212⟩,⟨(R u121 Z2123 121),(R Z5723 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z7589 u28 28) u92 92),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4603,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1553,Z5438,Z1553,Z1553⟩,⟨(R u126 (R u110 Z2384 110) 126),Z5839,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3509⟩,⟨⟨(R Z780 u12 12),Z4974,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1759 u102 102),(R Z5535 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2610 u122 122),(R Z6861 u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3754⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4208,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1082,(R Z5120 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z5648,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2860 127),(R (R Z7322 u28 28) u92 92),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4454,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1253 57),Z5242,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2189,(R Z5745 u102 102),Z2189,Z2189⟩,⟨Z3326,(R (R Z7689 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨Z641,Z4675,Z641,Z641⟩,⟨(R u127 Z1595 127),(R Z5461 u102 102),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2435 127),Z5869,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3589⟩,⟨⟨(R u65 Z840 65),Z4996,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,Z5562,Z1799,Z1799⟩,⟨Z2649,Z6938,Z2649,Z2649⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R Z5003 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,Z5568,Z1814,Z1814⟩,⟨Z2660,Z6966,Z2660,Z2660⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4226,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z5128 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1996 7),(R Z5656 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2868 127),(R (R Z7353 u28 28) u92 92),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4472 u102 102),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5252,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2210 u44 44),Z5757,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3351,(R Z7721 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z650,Z4695,Z650,Z650⟩,⟨Z1614,Z5471,Z1614,Z1614⟩,⟨(R u127 Z2444 127),(R (R Z6721 u28 28) u92 92),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3903 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z910 90),Z5040,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1850,Z5595,Z1850,Z1850⟩,⟨(R Z2714 u84 84),(R (R Z7058 u28 28) u92 92),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R Z296 u102 102),Z4330,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1149 7),(R Z5151 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2042,Z5677,Z2042,Z2042⟩,⟨(R u121 Z2955 121),Z7422,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4518 u102 102),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1364 u28 28),Z5274,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5783,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3388,(R (R Z7753 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4910 u84 84) u102 102),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1692 65),Z5496,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u110 Z2495 110),(R (R Z6769 u28 28) u92 92),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4094,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,(R Z5066 u84 84),Z973,Z973⟩,⟨Z1871,Z5614,Z1871,Z1871⟩,⟨(R Z2771 u125 125),Z7164,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4379 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1191,(R Z5176 u84 84),Z1191,Z1191⟩,⟨(R Z2079 u102 102),(R Z5710 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z3047 121),(R (R Z7512 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z512,Z4566,Z512,Z512⟩,⟨(R (R Z1471 u30 30) u61 61),Z5310,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u110 Z2322 110),Z5817,(R u110 Z2322 110),(R u110 Z2322 110)⟩,Z3452⟩,⟨⟨(R u71 Z742 71),Z4958,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,Z5523,Z1729,Z1729⟩,⟨(R u121 Z2550 121),Z6828,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4170 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1064,(R Z5106 u84 84),Z1064,Z1064⟩,⟨Z1928,Z5634,Z1928,Z1928⟩,⟨(R Z2846 u63 63),(R (R Z7248 u28 28) u92 92),(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4426 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1228,Z5227,Z1228,Z1228⟩,⟨Z2136,(R Z5730 u102 102),Z2136,Z2136⟩,⟨(R u127 Z3256 127),(R (R (R Z7595 u28 28) u52 52) u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4627,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1580,Z5448,Z1580,Z1580⟩,⟨Z2401,Z5847,Z2401,Z2401⟩,Z3522⟩,⟨⟨(R u76 Z795 76),(R Z4980 u102 102),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1764 u102 102),(R Z5540 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2632,(R (R Z6891 u28 28) u92 92),Z2632,Z2632⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z859,(R Z5008 u102 102),Z859,Z859⟩,⟨Z1818,Z5573,Z1818,Z1818⟩,⟨Z2664,(R (R Z6992 u28 28) u92 92),Z2664,Z2664⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4240,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5135 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2012 71),(R Z5660 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2910,(R (R Z7359 u28 28) u92 92),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z418 65),Z4482,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),Z5256,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2220 108),Z5766,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3357,(R (R Z7736 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z654,Z4700,Z654,Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5478,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2463,(R (R Z6738 u28 28) u92 92),Z2463,Z2463⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3947,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z924,Z5045,Z924,Z924⟩,⟨Z1854,(R Z5600 u102 102),Z1854,Z1854⟩,⟨(R Z2718 u84 84),(R (R Z7072 u28 28) u92 92),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u7 Z305 7),Z4348,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),(R Z5158 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2049,Z5690,Z2049,Z2049⟩,⟨(R u121 Z2962 121),(R (R Z7445 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4531 u102 102),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1384,Z5289,Z1384,Z1384⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5794,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3415,(R (R Z7760 u28 28) u92 92),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z713 7),(R Z4914 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),Z5501,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),Z6786,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4116,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5089 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1895,Z5619,Z1895,Z1895⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z7178 u28 28) u92 92),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4394,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1199,(R Z5183 u84 84),Z1199,Z1199⟩,⟨(R u57 Z2086 57),(R Z5714 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7528 u28 28) u92 92),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u76 Z522 76),Z4574,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1485,Z5424,Z1485,Z1485⟩,⟨(R u110 Z2330 110),Z5824,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3470⟩,⟨⟨(R u71 Z749 71),Z4964,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1736,Z5527,Z1736,Z1736⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6841 u28 28) u92 92),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4178 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1073,(R Z5112 u84 84),Z1073,Z1073⟩,⟨(R u54 Z1936 54),Z5639,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2852,(R (R Z7252 u28 28) u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z363 71),Z4442,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1232,Z5232,Z1232,Z1232⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5736 u102 102),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7618,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z599,Z4652,Z599,Z599⟩,⟨Z1585,(R Z5454 u102 102),Z1585,Z1585⟩,⟨Z2408,Z5855,Z2408,Z2408⟩,Z3548⟩,⟨⟨(R u76 Z803 76),Z4985,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1782,Z5549,Z1782,Z1782⟩,⟨Z2640,Z6920,Z2640,Z2640⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z887,Z5019,Z887,Z887⟩,⟨Z1831,Z5581,Z1831,Z1831⟩,⟨Z2695,(R (R Z6996 u28 28) u92 92),Z2695,Z2695⟩⟩,⟨⟨Z267,Z4314,Z267,Z267⟩,⟨(R u7 Z1135 7),(R (R Z5140 u84 84) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z5667,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2925 u118 118) u128 128),(R (R Z7401 u28 28) u92 92),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4492,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R Z5262 u102 102),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122)⟩,⟨(R u108 Z2224 108),Z5771,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3375,(R (R Z7743 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4714,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5485,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u110 (R u108 Z2481 108) 110),Z6749,(R u110 (R u108 Z2481 108) 110),(R u110 (R u108 Z2481 108) 110)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,Z5051,Z958,Z958⟩,⟨(R u108 Z1858 108),(R Z5605 u102 102),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u54 Z2726 54),Z7090,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u71 Z318 71),Z4360,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5163 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2055,Z5695,Z2055,Z2055⟩,⟨(R u57 Z3020 57),(R (R Z7450 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4539 u102 102),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R Z1390 u92 92),Z5299,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5803,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3425,(R (R (R Z7768 u28 28) u52 52) u92 92),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z720 7),(R Z4919 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R Z5510 u102 102),Z1706,Z1706⟩,⟨Z2530,Z6799,Z2530,Z2530⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4138 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,(R Z5094 u84 84),Z1044,Z1044⟩,⟨Z1914,Z5623,Z1914,Z1914⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7215,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4408,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1206,(R Z5190 u84 84),Z1206,Z1206⟩,⟨(R u121 Z2117 121),(R Z5720 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,(R (R Z7578 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨Z545,Z4594,Z545,Z545⟩,⟨(R (R Z1496 u94 94) u125 125),Z5434,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),Z5833,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3489⟩,⟨⟨Z774,Z4971,Z774,Z774⟩,⟨Z1752,(R Z5532 u102 102),Z1752,Z1752⟩,⟨Z2602,(R (R Z6847 u28 28) u92 92),Z2602,Z2602⟩,Z3750⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4196,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1077,(R Z5117 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z5644,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2856 127),Z7299,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4448,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),Z5237,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u110 (R u108 Z2175 108) 110),(R Z5741 u102 102),(R u110 (R u108 Z2175 108) 110),(R u110 (R u108 Z2175 108) 110)⟩,⟨Z3321,(R (R Z7647 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z621,Z4662,Z621,Z621⟩,⟨Z1590,(R Z5458 u102 102),Z1590,Z1590⟩,⟨(R Z2426 u63 63),Z5863,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3575⟩,⟨⟨(R u1 Z817 1),Z4989,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,Z5556,Z1791,Z1791⟩,⟨Z2645,Z6927,Z2645,Z2645⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z899 90),Z5031,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u108 Z1846 108),Z5588,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2703,Z7017,Z2703,Z2703⟩⟩,⟨⟨Z271,Z4322,Z271,Z271⟩,⟨(R u7 Z1143 7),(R (R Z5144 u84 84) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2024,Z5673,Z2024,Z2024⟩,⟨(R (R Z2930 u118 118) u128 128),Z7416,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨Z436,Z4502,Z436,Z436⟩,⟨Z1341,(R Z5266 u102 102),Z1341,Z1341⟩,⟨Z2241,Z5777,Z2241,Z2241⟩,⟨Z3382,(R (R Z7748 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u110 Z685 110),(R Z4904 u84 84),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u1 Z1666 1),Z5491,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2487 108),(R Z6762 u52 52),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4076,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R Z5059 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z1862 108),Z5610,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7130 u28 28) u92 92),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4374,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1183,(R Z5172 u84 84),Z1183,Z1183⟩,⟨Z2075,Z5700,Z2075,Z2075⟩,⟨(R u57 Z3033 57),Z7463,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4548 u102 102),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1447,Z5304,Z1447,Z1447⟩,⟨Z2310,Z5809,Z2310,Z2310⟩,⟨Z3443,(R Z7810 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z733 71),Z4934,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1720,Z5518,Z1720,Z1720⟩,⟨(R u121 Z2542 121),Z6812,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4154 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1053,(R Z5099 u84 84),Z1053,Z1053⟩,⟨(R Z1922 u102 102),Z5629,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2826,Z7222,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z339 7),Z4416,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1217,Z5219,Z1217,Z1217⟩,⟨(R u121 Z2125 121),(R Z5726 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u108 Z3105 108),(R (R Z7590 u28 28) u92 92),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u76 Z577 76),Z4610,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1554,Z5439,Z1554,Z1554⟩,⟨(R u126 (R u110 Z2386 110) 126),Z5840,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3512⟩,⟨⟨Z782,Z4975,Z782,Z782⟩,⟨(R Z1760 u102 102),(R Z5536 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6867 u52 52),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3756⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4209 u102 102),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u54 Z1083 54),(R Z5121 u84 84),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u7 Z1990 7),Z5650,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2862 127),Z7324,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z386,Z4458,Z386,Z386⟩,⟨(R u57 Z1254 57),Z5243,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2202,(R Z5747 u102 102),Z2202,Z2202⟩,⟨Z3328,(R (R Z7690 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z644,Z4676,Z644,Z644⟩,⟨(R u127 Z1597 127),(R Z5462 u102 102),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2437 127),Z6714,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3591⟩,⟨⟨(R u65 Z843 65),Z4997,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1802,Z5563,Z1802,Z1802⟩,⟨Z2651,Z6939,Z2651,Z2651⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3839,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z5005 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1815,Z5569,Z1815,Z1815⟩,⟨Z2661,(R Z6969 u52 52),Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4232,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R Z5129 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R Z5657 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2874,(R (R Z7354 u28 28) u92 92),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z396 1),Z4474,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1274 121),Z5253,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2212 u44 44),Z5759,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3352,(R Z7730 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z651,Z4696,Z651,Z651⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5475,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2446 127),Z6723,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3915,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),Z5042,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1851,Z5596,Z1851,Z1851⟩,⟨(R Z2715 u84 84),Z7060,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R Z297 u102 102),Z4334,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1158 71),(R Z5153 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2044,Z5681,Z2044,Z2044⟩,⟨(R u121 Z2956 121),(R (R Z7424 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4526 u102 102),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1365 u28 28),Z5279,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5786,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3390,(R (R Z7754 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨Z705,(R Z4911 u84 84),Z705,Z705⟩,⟨(R u65 Z1694 65),Z5497,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2498 108),Z6780,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4100,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z976,(R Z5067 u84 84),Z976,Z976⟩,⟨Z1879,Z5615,Z1879,Z1879⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z7165 u52 52),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4382,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1193,(R Z5179 u84 84),Z1193,Z1193⟩,⟨Z2081,(R Z5711 u102 102),Z2081,Z2081⟩,⟨(R u121 Z3048 121),(R (R Z7522 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4568,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5418,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u110 Z2323 110),Z5818,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3454⟩,⟨⟨(R u71 Z745 71),Z4960,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1732,Z5524,Z1732,Z1732⟩,⟨(R u121 Z2551 121),(R (R Z6829 u28 28) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1067,(R Z5107 u84 84),Z1067,Z1067⟩,⟨(R u54 Z1930 54),Z5635,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2848,(R (R Z7249 u28 28) u92 92),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z344 7),(R Z4428 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),Z5228,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5732 u102 102),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u127 Z3257 127),(R (R Z7596 u28 28) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4631,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1581,Z5450,Z1581,Z1581⟩,⟨Z2402,Z5850,Z2402,Z2402⟩,Z3524⟩,⟨⟨(R u76 Z796 76),Z4981,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1765,Z5544,Z1765,Z1765⟩,⟨(R Z2634 u52 52),Z6892,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3858,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z864,(R Z5009 u102 102),Z864,Z864⟩,⟨Z1819,Z5574,Z1819,Z1819⟩,⟨Z2665,(R (R Z6993 u28 28) u92 92),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4244,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5136 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2013 71),(R Z5661 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2911,(R (R (R Z7360 u28 28) u52 52) u92 92),Z2911,Z2911⟩⟩,⟨⟨(R u65 Z421 65),Z4484,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R Z5258 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2221 108),Z5768,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3359,(R (R (R Z7739 u28 28) u52 52) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z657,Z4703,Z657,Z657⟩,⟨Z1640,Z5479,Z1640,Z1640⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6740,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3955,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,Z5047,Z926,Z926⟩,⟨(R u108 Z1855 108),(R Z5602 u102 102),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2719,Z7074,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z314 7),Z4351,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R Z5159 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,Z5691,Z2052,Z2052⟩,⟨(R u121 Z2963 121),(R (R Z7446 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4532 u102 102),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1386,Z5290,Z1386,Z1386⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5798,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3417,(R (R (R Z7761 u28 28) u52 52) u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z714 7),(R Z4915 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),Z5503,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),Z6788,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4122 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5091 u84 84) u102 102),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1897,Z5620,Z1897,Z1897⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7189,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4396,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1200,(R Z5185 u84 84),Z1200,Z1200⟩,⟨(R u57 Z2089 57),(R Z5715 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3058 121),(R (R (R Z7529 u28 28) u52 52) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z523 76),Z4578,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1487,Z5425,Z1487,Z1487⟩,⟨Z2332,Z5825,Z2332,Z2332⟩,Z3471⟩,⟨⟨(R u71 Z751 71),Z4966,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1740,Z5528,Z1740,Z1740⟩,⟨Z2589,(R (R Z6843 u28 28) u92 92),Z2589,Z2589⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4180 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1074,(R Z5113 u84 84),Z1074,Z1074⟩,⟨Z1937,Z5640,Z1937,Z1937⟩,⟨(R u127 Z2853 127),(R (R (R Z7255 u28 28) u52 52) u92 92),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4443,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1233 u84 84),Z5233,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u108 Z2164 108),(R Z5738 u102 102),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7621 u52 52),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z609,Z4654,Z609,Z609⟩,⟨(R u127 Z1586 127),(R Z5455 u102 102),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2423,Z5857,Z2423,Z2423⟩,Z3550⟩,⟨⟨Z808,Z4986,Z808,Z808⟩,⟨Z1787,Z5552,Z1787,Z1787⟩,⟨Z2642,(R (R Z6922 u28 28) u92 92),Z2642,Z2642⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z888 u26 26),Z5025,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5582,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2697,(R (R Z6998 u28 28) u92 92),Z2697,Z2697⟩⟩,⟨⟨Z268,Z4316,Z268,Z268⟩,⟨(R u7 Z1137 7),(R (R Z5141 u84 84) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z5668,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2926 u118 118) u128 128),Z7411,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4494,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),(R Z5263 u102 102),(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨Z2228,Z5774,Z2228,Z2228⟩,⟨Z3376,(R (R Z7745 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4716,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5486,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u110 Z2482 110),Z6751,(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4068,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z961,Z5052,Z961,Z961⟩,⟨(R u108 Z1859 108),(R Z5606 u102 102),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2735,(R (R Z7097 u28 28) u92 92),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),Z4362,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z5165 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2062,Z5696,Z2062,Z2062⟩,⟨(R u57 Z3021 57),(R (R (R Z7451 u28 28) u52 52) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4540 u102 102),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R Z1391 u92 92),Z5300,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5804,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3427,Z7798,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),Z4925,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z5513,Z1712,Z1712⟩,⟨(R u121 Z2535 121),Z6806,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4142 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,(R Z5095 u84 84),Z1046,Z1046⟩,⟨(R Z1919 u102 102),Z5625,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7216,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4410,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1207,Z5210,Z1207,Z1207⟩,⟨(R u121 Z2119 121),(R Z5721 u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7581,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z573 76),Z4598,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5435,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z5835,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3495⟩,⟨⟨Z778,Z4972,Z778,Z778⟩,⟨Z1754,(R Z5533 u102 102),Z1754,Z1754⟩,⟨(R (R Z2607 u118 118) u122 122),Z6857,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3752⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4202,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1079,(R Z5118 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z5645,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2857,Z7300,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z368 71),Z4450,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1250 57),Z5238,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2177 108),(R Z5743 u102 102),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3323,(R (R (R Z7650 u28 28) u52 52) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z628,Z4666,Z628,Z628⟩,⟨(R u127 Z1592 127),(R Z5459 u102 102),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2427 u63 63),Z5864,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3578⟩,⟨⟨(R u1 Z821 1),(R Z4991 u102 102),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1794,Z5557,Z1794,Z1794⟩,⟨Z2646,Z6933,Z2646,Z2646⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z907 90),Z5034,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1847,Z5589,Z1847,Z1847⟩,⟨Z2704,Z7022,Z2704,Z2704⟩⟩,⟨⟨Z287,(R Z4325 u102 102),Z287,Z287⟩,⟨(R u7 Z1145 7),(R (R Z5145 u84 84) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,Z5674,Z2030,Z2030⟩,⟨(R u57 Z2940 57),Z7417,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,Z4504,Z440,Z440⟩,⟨Z1355,Z5270,Z1355,Z1355⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5779,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3384,(R (R Z7749 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R u110 Z687 110),(R Z4906 u84 84),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u1 Z1669 1),Z5492,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2489,Z6764,Z2489,Z2489⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4082,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z968 u84 84),(R Z5060 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1863,Z5611,Z1863,Z1863⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7132 u28 28) u92 92),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4376,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1184,(R Z5173 u84 84),Z1184,Z1184⟩,⟨Z2076,Z5702,Z2076,Z2076⟩,⟨(R u57 Z3034 57),(R Z7466 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 Z486 90),Z4554,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1461,Z5305,Z1461,Z1461⟩,⟨(R (R Z2316 u46 46) u61 61),Z5811,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3445,Z7818,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z736 71),Z4935,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1723,Z5519,Z1723,Z1723⟩,⟨(R u121 Z2544 121),Z6813,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3708⟩⟩,⟨⟨⟨Z88,(R Z4162 u84 84),Z88,Z88⟩,⟨Z1054,(R Z5100 u84 84),Z1054,Z1054⟩,⟨Z1923,Z5630,Z1923,Z1923⟩,⟨Z2829,Z7226,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z340 7),Z4422,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,Z5220,Z1222,Z1222⟩,⟨(R u121 Z2126 121),(R Z5727 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R Z7591 u28 28) u92 92),(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4614,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1558,Z5440,Z1558,Z1558⟩,⟨(R u126 (R u110 Z2390 110) 126),Z5841,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3517⟩,⟨⟨(R Z783 u12 12),Z4976,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1761 u102 102),(R Z5537 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2612 u118 118) u122 122),Z6869,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3757⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4212 u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1088,(R Z5124 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z5653 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,Z7326,Z2863,Z2863⟩⟩,⟨⟨Z387,Z4460,Z387,Z387⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5244,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2204,(R Z5748 u102 102),Z2204,Z2204⟩,⟨Z3333,(R (R Z7692 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z646,Z4680,Z646,Z646⟩,⟨(R u127 Z1598 127),Z5466,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2439 127),Z6715,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3593⟩,⟨⟨(R u65 Z845 65),Z4999,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1803,Z5564,Z1803,Z1803⟩,⟨Z2655,Z6941,Z2655,Z2655⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z5006 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1816,Z5570,Z1816,Z1816⟩,⟨Z2662,Z6976,Z2662,Z2662⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4234,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5132 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2007 71),(R Z5658 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2878,(R (R Z7355 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z398 1),Z4477,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z5254,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2213 u44 44),Z5762,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3353,(R (R Z7734 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z652,Z4698,Z652,Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5476,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2449,Z6725,Z2449,Z2449⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3927,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z919,Z5043,Z919,Z919⟩,⟨(R u108 Z1852 108),(R Z5598 u102 102),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2716 u84 84),Z7061,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R Z298 u102 102),Z4340,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1161 71),(R Z5154 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2047,Z5682,Z2047,Z2047⟩,⟨(R u121 Z2957 121),(R (R Z7434 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4529 u102 102),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1378,Z5281,Z1378,Z1378⟩,⟨(R u108 Z2280 108),Z5789,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3412,(R (R (R Z7757 u28 28) u52 52) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z707 7),(R Z4912 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),Z5499,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,(R (R Z6783 u28 28) u92 92),Z2507,Z2507⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4103,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z982,(R Z5070 u84 84),Z982,Z982⟩,⟨Z1893,Z5617,Z1893,Z1893⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7170 u52 52),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4386,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1195,(R Z5180 u84 84),Z1195,Z1195⟩,⟨(R Z2082 u102 102),(R Z5712 u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7524 u28 28) u92 92),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z515 u12 12),Z4570,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1473 u61 61),Z5419,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u110 Z2325 110),Z5821,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3456⟩,⟨⟨(R u71 Z746 71),Z4962,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1734,Z5525,Z1734,Z1734⟩,⟨Z2560,(R (R Z6839 u28 28) u92 92),Z2560,Z2560⟩,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4174 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,(R Z5108 u84 84),Z1070,Z1070⟩,⟨Z1931,Z5636,Z1931,Z1931⟩,⟨(R Z2849 u63 63),(R (R Z7250 u28 28) u92 92),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4432,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1230 u84 84),Z5229,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5734 u102 102),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7606,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4644,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1582,Z5451,Z1582,Z1582⟩,⟨Z2403,Z5853,Z2403,Z2403⟩,Z3546⟩,⟨⟨Z798,Z4982,Z798,Z798⟩,⟨Z1773,Z5545,Z1773,Z1773⟩,⟨(R Z2635 u52 52),Z6894,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z877,(R Z5010 u102 102),Z877,Z877⟩,⟨Z1822,Z5575,Z1822,Z1822⟩,⟨Z2693,(R (R Z6994 u28 28) u92 92),Z2693,Z2693⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4246,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R (R Z5138 u84 84) u102 102),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z5665,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2914,(R Z7375 u52 52),Z2914,Z2914⟩⟩,⟨⟨(R u65 Z422 65),Z4486,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 Z1322 90),(R Z5259 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2222 108),Z5769,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3372,(R (R Z7741 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z663,Z4704,Z663,Z663⟩,⟨(R (R Z1653 u92 92) u94 94),Z5482,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6741,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3967,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,Z5048,Z935,Z935⟩,⟨Z1856,(R Z5603 u102 102),Z1856,Z1856⟩,⟨(R u54 Z2722 54),Z7075,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u7 Z315 7),Z4356,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R Z5161 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2053,Z5693,Z2053,Z2053⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7447 u28 28) u92 92),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4535 u102 102),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1388 u92 92),Z5294,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u108 Z2285 108),Z5799,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3422,(R (R Z7762 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z716 7),(R Z4917 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z5504,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2521 57),Z6792,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4130 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R Z5092 u84 84),Z1023,Z1023⟩,⟨Z1909,Z5621,Z1909,Z1909⟩,⟨(R u62 (R u54 Z2786 54) 62),(R (R Z7192 u28 28) u92 92),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4400,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1203,(R Z5187 u84 84),Z1203,Z1203⟩,⟨(R u57 Z2095 57),(R Z5717 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),Z7539,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4582,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1490,Z5429,Z1490,Z1490⟩,⟨Z2336,Z5826,Z2336,Z2336⟩,Z3472⟩,⟨⟨Z758,(R Z4968 u102 102),Z758,Z758⟩,⟨Z1741,Z5529,Z1741,Z1741⟩,⟨Z2590,(R (R Z6845 u28 28) u92 92),Z2590,Z2590⟩,Z3737⟩⟩,⟨⟨⟨Z141,(R Z4182 u84 84),Z141,Z141⟩,⟨Z1075,(R Z5115 u84 84),Z1075,Z1075⟩,⟨(R u54 Z1940 54),Z5641,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2854,Z7294,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z365 71),Z4446,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1234 u84 84),Z5235,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2171,(R Z5739 u102 102),Z2171,Z2171⟩,⟨Z3317,(R (R Z7644 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z615,Z4655,Z615,Z615⟩,⟨(R u127 Z1588 127),(R Z5456 u102 102),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2424 u63 63),Z5858,(R Z2424 u63 63),(R Z2424 u63 63)⟩,Z3572⟩,⟨⟨Z811,Z4987,Z811,Z811⟩,⟨Z1788,Z5553,Z1788,Z1788⟩,⟨Z2643,Z6924,Z2643,Z2643⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 Z895 90),Z5026,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5584,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2698,(R (R (R Z6999 u28 28) u52 52) u92 92),Z2698,Z2698⟩⟩,⟨⟨Z269,Z4318,Z269,Z269⟩,⟨(R u7 Z1139 7),(R (R Z5142 u84 84) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z5669,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R Z7413 u28 28) u92 92),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4498,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5264 u102 102),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2230,Z5775,Z2230,Z2230⟩,⟨Z3378,(R (R (R Z7746 u28 28) u52 52) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z679,Z4722,Z679,Z679⟩,⟨Z1659,Z5488,Z1659,Z1659⟩,⟨(R u110 Z2484 110),(R (R Z6754 u28 28) u92 92),(R u110 Z2484 110),(R u110 Z2484 110)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4072,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),Z5054,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1860,Z5608,Z1860,Z1860⟩,⟨Z2757,Z7102,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z320 71),Z4364,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R Z5166 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2064,Z5698,Z2064,Z2064⟩,⟨(R u57 Z3022 57),(R (R Z7452 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4542 u102 102),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R Z1392 u92 92),Z5301,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u108 Z2289 108),Z5805,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3430,(R Z7801 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z723 7),(R Z4926 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1713,Z5514,Z1713,Z1713⟩,⟨(R u121 Z2538 121),(R (R Z6808 u28 28) u92 92),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4146 u84 84) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1049,(R Z5096 u84 84),Z1049,Z1049⟩,⟨(R Z1920 u102 102),Z5626,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z7217 u28 28) u92 92),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4412,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,(R Z5211 u102 102),Z1210,Z1210⟩,⟨(R u121 Z2121 121),(R Z5722 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7588 u28 28) u92 92),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),Z4602,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5437,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z5838,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3498⟩,⟨⟨(R Z779 u12 12),Z4973,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1758,(R Z5534 u102 102),Z1758,Z1758⟩,⟨(R (R Z2608 u118 118) u122 122),Z6858,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3753⟩⟩,⟨⟨⟨Z164,Z4206,Z164,Z164⟩,⟨(R u54 Z1080 54),(R Z5119 u84 84),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1986 7),Z5647,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2859 127),Z7302,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4451,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1251 57),Z5241,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u110 Z2180 110),(R Z5744 u102 102),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3325,(R (R Z7688 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z631,Z4674,Z631,Z631⟩,⟨(R u127 Z1594 127),(R Z5460 u102 102),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2433 127),Z5866,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3579⟩,⟨⟨(R u1 Z823 1),Z4993,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,Z5560,Z1797,Z1797⟩,⟨Z2647,(R (R Z6936 u28 28) u92 92),Z2647,Z2647⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z908 90),Z5037,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1848,Z5592,Z1848,Z1848⟩,⟨Z2706,Z7026,Z2706,Z2706⟩⟩,⟨⟨Z294,(R Z4326 u102 102),Z294,Z294⟩,⟨(R u7 Z1146 7),(R (R Z5146 u84 84) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2032,Z5675,Z2032,Z2032⟩,⟨(R u57 Z2941 57),Z7418,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z447,Z4506,Z447,Z447⟩,⟨Z1358,Z5271,Z1358,Z1358⟩,⟨(R u108 Z2274 108),Z5780,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3385,(R (R Z7751 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨(R u110 Z693 110),(R Z4907 u84 84),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u1 Z1672 1),Z5494,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u110 (R u108 Z2491 108) 110),Z6766,(R u110 (R u108 Z2491 108) 110),(R u110 (R u108 Z2491 108) 110)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4086,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,(R Z5061 u84 84),Z969,Z969⟩,⟨(R u108 Z1864 108),Z5612,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7145,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4377 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1187,(R Z5174 u84 84),Z1187,Z1187⟩,⟨(R Z2077 u102 102),Z5705,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7469,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z493,Z4562,Z493,Z493⟩,⟨(R (R Z1469 u30 30) u61 61),Z5307,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5812,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3446,(R Z7825 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z739 71),Z4952,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1724,(R Z5521 u102 102),Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z6815,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4166 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1056,(R Z5102 u84 84),Z1056,Z1056⟩,⟨Z1925,Z5632,Z1925,Z1925⟩,⟨Z2832,(R (R Z7238 u28 28) u92 92),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z341 7),Z4423,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1223,(R Z5224 u102 102),Z1223,Z1223⟩,⟨(R u121 Z2128 121),(R Z5728 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z3254 127),(R (R Z7592 u28 28) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4622,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1559,(R Z5443 u102 102),Z1559,Z1559⟩,⟨(R u126 (R u110 Z2393 110) 126),Z5844,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3519⟩,⟨⟨(R u76 Z785 76),Z4977,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1762,(R Z5538 u102 102),Z1762,Z1762⟩,⟨Z2613,(R Z6876 u52 52),Z2613,Z2613⟩,Z3758⟩⟩,⟨⟨⟨Z194,Z4214,Z194,Z194⟩,⟨Z1103,(R Z5125 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z5654 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2865 127),Z7327,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4462,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5245,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2207,(R Z5750 u102 102),Z2207,Z2207⟩,⟨Z3337,(R (R Z7694 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z647,Z4684,Z647,Z647⟩,⟨Z1600,Z5467,Z1600,Z1600⟩,⟨(R u127 Z2441 127),Z6716,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3595⟩,⟨⟨(R u65 Z847 65),Z5000,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1805,Z5566,Z1805,Z1805⟩,⟨Z2656,(R (R Z6961 u28 28) u92 92),Z2656,Z2656⟩,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29960 ok29960)
