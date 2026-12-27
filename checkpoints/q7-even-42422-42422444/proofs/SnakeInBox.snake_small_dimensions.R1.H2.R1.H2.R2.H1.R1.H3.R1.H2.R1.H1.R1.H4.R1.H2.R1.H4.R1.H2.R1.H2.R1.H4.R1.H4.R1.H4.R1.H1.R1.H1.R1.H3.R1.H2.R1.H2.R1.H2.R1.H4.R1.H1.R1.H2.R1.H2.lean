import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s37849 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244351) (lf 8560054946807259938842) (lf 90117)) (node (lf 15369281669) (lf 139647037456470) (lf 15369281669) (lf 15369281669)) (node (lf 125907840311491) (lf 1144026463994560588) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273482311) (lf 6272640657369000624136) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 614411) (lf 3309935) (lf 999900283352629284) (lf 614411)) (node (lf 97318390243469) (lf 9150395803058917769260) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 9150593986731289870426) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856897071) (lf 6493947545257412608012) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12013707411) (lf 864790093561856052) (lf 891817192172601406) (lf 12013707411)) (node (lf 101716973740181) (lf 8043618184630142189620) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569923) (lf 134702523645972) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161192) (lf 7453223277486374420500) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14832279693) (lf 981890280943468608) (lf 14832279693) (lf 14832279693)) (node (lf 140200686117039) (lf 8412670162993851039802) (lf 140200686117039) (lf 140200686117039)) (node (lf 105784551419033653416149022) (lf 134703329247300) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293449) (lf 7453232285785140805654) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335431) (lf 3260743) (lf 7453223284083444187168) (lf 1335431)) (node (lf 12416589991) (lf 1144034160575987723) (lf 12416589991) (lf 12416589991)) (node (lf 12027736546106338197510) (lf 1144026463994773580) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526567) (lf 909828288926007304) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 13758734477) (lf 3539321) (lf 855785095410728998) (lf 13758734477)) (node (lf 4228243495) (lf 9371810775139363586092) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 9371981940512506298464) (lf 7449747535) (lf 7449747535)) (node (lf 7584211049) (lf 8191102043237306908684) (lf 7584211049) (lf 7584211049))) (node (node (lf 10182981059645083369476) (lf 1026919677798285323) (lf 1071967774337515594) (lf 10182981059645083369476)) (node (lf 1396180759026647062) (lf 8412634130898297126964) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 12618104422856248672326) (lf 1103490770423824406) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007261) (lf 999900282278887444) (lf 2007261) (lf 2007261))) (node (node (lf 6375858207) (lf 112155958018059) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389105) (lf 9371981919621785370682) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556818464) (lf 1103503968053215306) (lf 193520556818464) (lf 193520556818464)) (node (lf 3408153) (lf 891813891356016662) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 1044936279357980704) (lf 4630618117)) (node (lf 828759099600830600) (lf 125353386180708) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15637995657) (lf 1026937270790029396) (lf 15637995657) (lf 15637995657)) (node (lf 66528037642341) (lf 8191291192222633558024) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 927837190414745734) (lf 136348502523915) (lf 7674755353052736733222) (lf 927837190414745734)) (node (lf 62126769446957) (lf 9371900847131911159852) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040845519) (lf 1103464381204840456) (lf 16040845519) (lf 16040845519)) (node (lf 1666396739890462770) (lf 7305766414088694906892) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1543675913) (lf 918836583665713163) (lf 8560226103384309628990) (lf 1543675913)) (node (lf 105015911276699) (lf 1144013269855027252) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765570287405265141786) (lf 1103509462792863776) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1153061708850118878) (lf 6272586621870053474326) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 2885984291) (lf 981901276059746388) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933595480224) (lf 105560633163840) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9445746397716005126304) (lf 7010429355525432049672) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211559) (lf 7453376400973216923670) (lf 3211559) (lf 3211559)))) (node (node (node (lf 73735) (lf 3375457) (lf 7010510435711887654948) (lf 73735)) (node (lf 12550758563) (lf 136347495825415) (lf 12550758563) (lf 12550758563)) (node (lf 12175256455500754599946) (lf 123152819290198) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040681643) (lf 8191020978444014092300) (lf 16040681643) (lf 16040681643))) (node (node (lf 14026940557) (lf 1008900880973791243) (lf 7453367404769078444074) (lf 14026940557)) (node (lf 3959857203) (lf 1008900882047959084) (lf 3959857203) (lf 3959857203)) (node (lf 14027432081) (lf 1103463281961631756) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 7305586274501646270484) (lf 2023543) (lf 2023543))) (node (node (lf 981886983751221386) (lf 102262098051083) (lf 8781695136252470034526) (lf 981886983751221386)) (node (lf 1548469) (lf 1144013269855240244) (lf 1548469) (lf 1548469)) (node (lf 1843421) (lf 1103490771497566246) (lf 1843421) (lf 1843421)) (node (lf 3252619) (lf 8781370837496880168982) (lf 3252619) (lf 3252619))) (node (node (lf 29140078338053) (lf 119852807929867) (lf 29140078338053) (lf 29140078338053)) (node (lf 14161633475) (lf 1116998268758130752) (lf 14161633475) (lf 14161633475)) (node (lf 6778806341) (lf 8559964864919107715080) (lf 6778806341) (lf 6778806341)) (node (lf 3391797) (lf 7453205266386399789082) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286731) (lf 3408193) (lf 909828290133966874) (lf 286731)) (node (lf 1368103) (lf 1008926172358901850) (lf 1368103) (lf 1368103)) (node (lf 13758931077) (lf 9150566957436944203852) (lf 13758931077) (lf 13758931077)) (node (lf 57731273252903) (lf 7453232278088559411208) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1663115) (lf 3359091) (lf 8191210142822503530532) (lf 1663115)) (node (lf 792728653582860428) (lf 7822257251347178405932) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 9371972930014716657754) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143398363182) (lf 8781343810401557757964) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14161207443) (lf 918833285130780683) (lf 1044939579503476798) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 9371783757939645825076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 186922681647172) (lf 1103492969312894996) (lf 186922681647172) (lf 186922681647172)) (node (lf 141303956300009) (lf 7453232284685629177876) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 990895282853200012) (lf 1026926274868150283) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1144019871287689390) (lf 102262098280506) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 123710025195727) (lf 134705074077790) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244301) (lf 8781397859094644441110) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3195211) (lf 7674593220167616217120) (lf 1597579)) (node (lf 15637880999) (lf 1035951066443415563) (lf 15637880999) (lf 15637880999)) (node (lf 15503777987) (lf 1026937269984608340) (lf 15503777987) (lf 15503777987)) (node (lf 131407143297191) (lf 1071957875511640072) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647199) (lf 3359103) (lf 936849888703545382) (lf 647199)) (node (lf 11879702695) (lf 8265060173910305767468) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 1035953266137808996) (lf 6375989319) (lf 6375989319)) (node (lf 62129856913457) (lf 7305676342096147333132) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12147925125) (lf 98965107114036) (lf 1044957171689521246) (lf 12147925125)) (node (lf 16711622837) (lf 9371864822732938641460) (lf 16711622837) (lf 16711622837)) (node (lf 1843413) (lf 1103512760656707606) (lf 1843413) (lf 1843413)) (node (lf 2089087) (lf 7674701299961603538964) (lf 2089087) (lf 2089087))) (node (node (lf 4362346513) (lf 1008918476045942860) (lf 4362346513) (lf 4362346513)) (node (lf 141300197744817) (lf 918839882871832640) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321425) (lf 1103509466953613406) (lf 15101321425) (lf 15101321425)) (node (lf 3195163) (lf 1044936278686892054) (lf 3195163) (lf 3195163)))) (node (node (node (lf 78582687194285503361908741) (lf 3490135) (lf 8781505950983259668512) (lf 78582687194285503361908741)) (node (lf 1044936280432230536) (lf 1117018059967332363) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1908933) (lf 9150621005030519259220) (lf 1908933) (lf 1908933)) (node (lf 1621361844068098148) (lf 5682263784414951669772) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 3288473613) (lf 837764092583575563) (lf 8191291208715307974694) (lf 3288473613)) (node (lf 11216124835161333678096) (lf 1035922479141011500) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62128917192781) (lf 1103473177297993736) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007219) (lf 7453367388276404027404) (lf 2007219) (lf 2007219))) (node (node (lf 153933104447496) (lf 954865384912748602) (lf 8781695118660283990078) (lf 153933104447496)) (node (lf 855787295844221082) (lf 9371927873127721943092) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245001371) (lf 1103478676735262756) (lf 122610245001371) (lf 122610245001371)) (node (lf 1148553160883421374) (lf 7674539171474529533974) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6644097059) (lf 1026937269984591883) (lf 6644097059) (lf 6644097059)) (node (lf 5033730115) (lf 8486484164185122619456) (lf 5033730115) (lf 5033730115)) (node (lf 6913024067) (lf 8191020976244990836744) (lf 6913024067) (lf 6913024067)) (node (lf 3162411) (lf 8781541974282720559126) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122439) (lf 3514795) (lf 7010528450110397169700) (lf 1122439)) (node (lf 26941055131661) (lf 139647037456496) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980291) (lf 125351842578518) (lf 13758980291) (lf 13758980291)) (node (lf 15973564586) (lf 6272568601973985820684) (lf 15973564586) (lf 15973564586))) (node (node (lf 11879587985) (lf 1035922479140667403) (lf 8560199070791429079082) (lf 11879587985)) (node (lf 12550840499) (lf 1026915280557473836) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 1103475376589717516) (lf 1728595) (lf 1728595)) (node (lf 991351) (lf 8559964871516177481748) (lf 991351) (lf 991351))) (node (node (lf 14832378011) (lf 1116994971498381370) (lf 14832378011) (lf 14832378011)) (node (lf 69823350956091) (lf 8412580091001303466042) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826911) (lf 1103512761730449446) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 828752501456273430) (lf 3326211) (lf 3326211))) (node (node (lf 10773348923200854310916) (lf 125351037157387) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412128323) (lf 8043735291414593568844) (lf 46734412128323) (lf 46734412128323)) (node (lf 7047258149) (lf 6125039683181291503624) (lf 7047258149) (lf 7047258149)) (node (lf 3522869) (lf 6272640667264605274138) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 7453340374375221149722) (lf 77978150488493595035746308)) (node (lf 11745419427) (lf 1035947770123173978) (lf 11745419427) (lf 11745419427)) (node (lf 125908377247941) (lf 9150593979034708475980) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 8781397851398063046664) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017446539126980612) (lf 3539315) (lf 8781559996377811468324) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 837764096207568940) (lf 1433647) (lf 1433647)) (node (lf 936861435992506508) (lf 1144034160576168026) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718439) (lf 828752500785184780) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 98965106901044) (lf 909835988728627270) (lf 1220629)) (node (lf 4228276263) (lf 8412580087702768582708) (lf 4228276263) (lf 4228276263)) (node (lf 186922681532436) (lf 1103466581167652886) (lf 186922681532436) (lf 186922681532436)) (node (lf 17249018089) (lf 7453250299084138692628) (lf 17249018089) (lf 17249018089))) (node (node (lf 2214846487) (lf 105560632983563) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 8412724206189379584058) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269373646) (lf 1103509464806129726) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162383) (lf 8191120063133374562326) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 7010555469509138186272) (lf 7158066364012550996100)) (node (lf 15637815461) (lf 1117015860944044043) (lf 15637815461) (lf 15637815461)) (node (lf 1630405) (lf 8265123246295321624660) (lf 1630405) (lf 1630405)) (node (lf 8781695141208057757862) (lf 7453367386077380771848) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187975) (lf 3506559) (lf 7305766428382346068006) (lf 1187975)) (node (lf 12819226795) (lf 9150503889449974857772) (lf 12819226795) (lf 12819226795)) (node (lf 14027448519) (lf 1144039658134306916) (lf 14027448519) (lf 14027448519)) (node (lf 7583965233) (lf 8781415867995595816972) (lf 7583965233) (lf 7583965233))) (node (node (lf 1237015) (lf 1116991671687872523) (lf 7674728344649111994430) (lf 1237015)) (node (lf 34638576050203) (lf 8486457135990288580660) (lf 34638576050203) (lf 34638576050203)) (node (lf 16644833492) (lf 1103473178908606496) (lf 16644833492) (lf 16644833492)) (node (lf 1720444884563509310) (lf 7674737328758622568468) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10625756967207516225552) (lf 1035940071326973963) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115557105825) (lf 9371864829330008408128) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025113761) (lf 6124949611188743929864) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326235) (lf 7674701301061115166742) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 7674755349754201849888) (lf 10000375941)) (node (lf 10994466657705893576714) (lf 126452897808486) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1712265) (lf 9372062998708729348180) (lf 1712265) (lf 1712265)) (node (lf 16712016103) (lf 6272559594774731063308) (lf 16712016103) (lf 16712016103))) (node (node (lf 5435957257) (lf 918828887084204043) (lf 7010555475006696325162) (lf 5435957257)) (node (lf 12953460911) (lf 8265123224305089069100) (lf 12953460911) (lf 12953460911)) (node (lf 12396716465226540220432) (lf 1103486371437723656) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1859795) (lf 7674755338759085572108) (lf 1859795) (lf 1859795))) (node (node (lf 10404224882845061103626) (lf 981886982408585274) (lf 8781587036667273412678) (lf 10404224882845061103626)) (node (lf 12953559227) (lf 8486529193584326639668) (lf 12953559227) (lf 12953559227)) (node (lf 999920078253801626) (lf 1103492970386636836) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17249018081) (lf 828750302432985110) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013838499) (lf 116555749425159) (lf 12013838499) (lf 12013838499)) (node (lf 6644359235) (lf 1008911877164236864) (lf 6644359235) (lf 6644359235)) (node (lf 15369789635) (lf 6272568599774962565128) (lf 15369789635) (lf 15369789635)) (node (lf 3309867) (lf 8781559988681230073878) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3178857) (lf 8781415881189735350308) (lf 1122313)) (node (lf 3020251149) (lf 7084360466799689891884) (lf 3020251149) (lf 3020251149)) (node (lf 14698504387) (lf 1117019159478976598) (lf 14698504387) (lf 14698504387)) (node (lf 925773) (lf 7231799293808627335180) (lf 925773) (lf 925773))) (node (node (lf 1204243) (lf 1116987274648551468) (lf 936849889374634032) (lf 1204243)) (node (lf 12550824083) (lf 9150620983040286703660) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 1103490769752735756) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 828750302298767380) (lf 7986798679) (lf 7986798679))) (node (node (lf 12684845197) (lf 918839882200645639) (lf 12684845197) (lf 12684845197)) (node (lf 4228341807) (lf 7822338323837052616762) (lf 4228341807) (lf 4228341807)) (node (lf 53332690001999) (lf 1103509463463952426) (lf 53332690001999) (lf 53332690001999)) (node (lf 3482023) (lf 8191093041535610290198) (lf 3482023) (lf 3482023))) (node (node (lf 15369281699) (lf 126450683002891) (lf 15369281699) (lf 15369281699)) (node (lf 11953940565911115702338) (lf 9150539935839179931724) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 125909316706469) (lf 7453205256490795139080) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473719) (lf 7453232287984164061210) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 8560199061995336056858) (lf 1335429)) (node (lf 11879637157) (lf 1117012563415990362) (lf 11879637157) (lf 11879637157)) (node (lf 1630279) (lf 9371972922318135263308) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 7674638242969750470664) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552868493) (lf 3424633) (lf 7453250308979743342630) (lf 112711552868493)) (node (lf 7449485359) (lf 864785692227010604) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 9150612004428334268512) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 828753600296828940) (lf 17114718383) (lf 17114718383))) (node (node (lf 3556941829) (lf 981883680853491723) (lf 1071965575314260038) (lf 3556941829)) (node (lf 7986274327) (lf 7822338320538517733428) (lf 7986274327) (lf 7986274327)) (node (lf 52232641470535) (lf 1103475377260806166) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445854497302812360888) (lf 855785094202769428) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 4228112411) (lf 1144019866924613643) (lf 4228112411) (lf 4228112411)) (node (lf 175926222913568) (lf 9150611983537613340730) (lf 175926222913568) (lf 175926222913568)) (node (lf 139652943790286) (lf 1103503967784779846) (lf 139652943790286) (lf 139652943790286)) (node (lf 3293455) (lf 8191147084731138834454) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 891813892027105312) (lf 2483101701)) (node (lf 12416589961) (lf 1035953267681312868) (lf 12416589961) (lf 12416589961)) (node (lf 15638077639) (lf 9150566961834990714964) (lf 15638077639) (lf 15638077639)) (node (lf 1908841) (lf 7674755336560062316552) (lf 1908841) (lf 1908841))) (node (node (lf 1695883) (lf 116557292929035) (lf 7453376409769309945894) (lf 1695883)) (node (lf 16040583343) (lf 8265096202707324796972) (lf 16040583343) (lf 16040583343)) (node (lf 14966972619) (lf 9372063008604333998182) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 882806691430170636) (lf 974899) (lf 974899))) (node (node (lf 10134634630) (lf 1144013270727770164) (lf 7453376422963449479230) (lf 10134634630)) (node (lf 1414164371814563866) (lf 981883680853770292) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224275530) (lf 1103489671583268896) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140204310388959) (lf 8781559987581718446100) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 123708011454609) (lf 1144026464598868044) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197630113) (lf 954868681635692608) (lf 141300197630113) (lf 141300197630113)) (node (lf 17248821457) (lf 5534689829625983565832) (lf 17248821457) (lf 17248821457)) (node (lf 3178789) (lf 7453367393773962166294) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3244383) (lf 8191291205416773091360) (lf 13221666949)) (node (lf 11611234467) (lf 1117019159478976523) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 119854284357718) (lf 1663051) (lf 1663051)) (node (lf 1908965) (lf 7231790286609372577804) (lf 1908965) (lf 1908965))) (node (node (lf 82209907429036952849055752) (lf 94567060389932) (lf 909828291207708714) (lf 82209907429036952849055752)) (node (lf 12953460881) (lf 9150566939844758159404) (lf 12953460881) (lf 12953460881)) (node (lf 14027448525) (lf 1103496267042521096) (lf 14027448525) (lf 14027448525)) (node (lf 2040053) (lf 8781650055176219508748) (lf 2040053) (lf 2040053))) (node (node (lf 12550627475) (lf 1035930177937129530) (lf 8560226109981379395658) (lf 12550627475)) (node (lf 12953559221) (lf 1035926877858742324) (lf 12953559221) (lf 12953559221)) (node (lf 14832853197) (lf 1103478676869480486) (lf 14832853197) (lf 14832853197)) (node (lf 3162371) (lf 7453205264187376533526) (lf 3162371) (lf 3162371))) (node (node (lf 12013887651) (lf 1117009263874179083) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 9371972915721065496640) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 7305586267904576503816) (lf 15504007331) (lf 15504007331)) (node (lf 3260721) (lf 8560289131788860375062) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1138699) (lf 3342697) (lf 855785095276511268) (lf 1138699)) (node (lf 3020201997) (lf 8043591158634331406380) (lf 3020201997) (lf 3020201997)) (node (lf 44535388921869) (lf 1144050653250650198) (lf 44535388921869) (lf 44535388921869)) (node (lf 630829) (lf 8559964867118130970636) (lf 630829) (lf 630829))) (node (node (lf 1812127763) (lf 1144008871808172043) (lf 7453376415266868084784) (lf 1812127763)) (node (lf 169328347856916) (lf 7084387492795500675124) (lf 169328347856916) (lf 169328347856916)) (node (lf 6107586579) (lf 1103469879568367636) (lf 6107586579) (lf 6107586579)) (node (lf 16712130791) (lf 8191075026037589147668) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832378005) (lf 954868679756480523) (lf 14832378005) (lf 14832378005)) (node (lf 8523341855) (lf 8412634134196832010298) (lf 8523341855) (lf 8523341855)) (node (lf 52232909938767) (lf 1103496269726875696) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178761) (lf 828753600967917590) (lf 3178761) (lf 3178761))) (node (node (lf 11611185285) (lf 7516897291) (lf 11611185285) (lf 11611185285)) (node (lf 13758931139) (lf 1026932871938097228) (lf 13758931139) (lf 13758931139)) (node (lf 9003056068993060733092) (lf 6272631650169745866760) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440955) (lf 7010528444612839030810) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3277119) (lf 8781415875692177211418) (lf 155653)) (node (lf 99517413499013) (lf 139646433148939) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182403) (lf 8265123241897275113548) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273482279) (lf 828753600028393480) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1155211) (lf 3342703) (lf 1044936279626416164) (lf 1155211)) (node (lf 103915728511117) (lf 9371756731943835041836) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082885) (lf 8486529214475047567450) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574767) (lf 7010456379322219577356) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161191059) (lf 864790088797028363) (lf 909831590682116158) (lf 14161191059)) (node (lf 99517816152213) (lf 8412553066105004310580) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569875) (lf 1103486372243030036) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161192) (lf 7674584206371291693076) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 846764701211852940) (lf 981890277923356683) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 140200551866543) (lf 954865383100809274) (lf 140200551866543) (lf 140200551866543)) (node (lf 105785658228184424664121374) (lf 134703463465030) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326217) (lf 7674593214670058078230) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597575) (lf 3293511) (lf 828753601639006240) (lf 1597575)) (node (lf 11879637129) (lf 1144034161448697946) (lf 11879637129) (lf 11879637129)) (node (lf 12027736550504854511622) (lf 9372062994310682837068) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 127008828350631) (lf 936849886690279432) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 882806693175001126) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 7822338316140471222316) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 1117015860944175200) (lf 5302214727) (lf 5302214727)) (node (lf 7584211025) (lf 6494019602851450667020) (lf 7584211025) (lf 7584211025))) (node (node (lf 12147925139) (lf 1026919680415924276) (lf 999913478834339920) (lf 12147925139)) (node (lf 1396180759831953430) (lf 8486421107193269551156) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 12618104422856248672278) (lf 1103492969447112726) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007229) (lf 1044936278552674324) (lf 2007229) (lf 2007229))) (node (node (lf 1318945) (lf 981896874993221643) (lf 1318945) (lf 1318945)) (node (lf 106115691389089) (lf 1116994970223247418) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457250336) (lf 1103509465611436106) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490073) (lf 909828289865531414) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 1071957877122252832) (lf 2483200005)) (node (lf 1044936280432230564) (lf 125351842578443) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1712325) (lf 9150611997831264501844) (lf 1712325) (lf 1712325)) (node (lf 1621357445551800420) (lf 8560226073697495678984) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1187857) (lf 139647037456395) (lf 8191264187117543702566) (lf 1187857)) (node (lf 11215908654132681342992) (lf 981879282807259180) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1712209) (lf 1103466580228128776) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 7453340366678639755276) (lf 2023669) (lf 2023669))) (node (node (lf 2214780937) (lf 918836587893719098) (lf 8781587032269226901566) (lf 2214780937)) (node (lf 105015911211163) (lf 8265123228703135580212) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350219) (lf 1103512761327796256) (lf 122610379350219) (lf 122610379350219)) (node (lf 1153061708850118846) (lf 828747003898052630) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 6644080675) (lf 981901273039798283) (lf 6644080675) (lf 6644080675)) (node (lf 9445602264933327044768) (lf 1144019866924793920) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1859683) (lf 7305577260705321746440) (lf 1859683) (lf 1859683)) (node (lf 3227943) (lf 7674737329858134196246) (lf 3227943) (lf 3227943)))) (node (node (node (lf 188423) (lf 3408225) (lf 7453232293481722200100) (lf 188423)) (node (lf 6862972516324592599178) (lf 136348502524016) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410416455883) (lf 1117015860944044118) (lf 120410416455883) (lf 120410416455883)) (node (lf 15235375275) (lf 8559955859918876213260) (lf 15235375275) (lf 15235375275))) (node (node (lf 10805715081) (lf 1026915279751708683) (lf 7453376411968333201450) (lf 10805715081)) (node (lf 483379) (lf 9150593961442522431532) (lf 483379) (lf 483379)) (node (lf 123709085556881) (lf 1103464381473275916) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523817079) (lf 7453160227091591118868) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805797013) (lf 102263910432826) (lf 10805797013) (lf 10805797013)) (node (lf 1548461) (lf 7527136375461634375738) (lf 1548461) (lf 1548461)) (node (lf 14832804045) (lf 1103496269055787046) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 6125057705276382412822) (lf 3260675) (lf 3260675))) (node (node (lf 55528894341157) (lf 123154362794070) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235375299) (lf 1144019866925006912) (lf 15235375299) (lf 15235375299)) (node (lf 6778806309) (lf 8781325793804024987656) (lf 6778806309) (lf 6778806309)) (node (lf 3424565) (lf 6272631660065350516762) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548875) (lf 3440961) (lf 936849887898239002) (lf 548875)) (node (lf 6912532515) (lf 1008926169741606923) (lf 6912532515) (lf 6912532515)) (node (lf 15369674949) (lf 9371927886321861476428) (lf 15369674949) (lf 15369674949)) (node (lf 61029808365639) (lf 7674593206973476683784) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1155085) (lf 3391859) (lf 7453376408669798318116) (lf 1155085)) (node (lf 846773498580123788) (lf 8043618180232095678508) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912724033677) (lf 1035947768579670106) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503584177088541343790) (lf 828750301761896460) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 12013756563) (lf 918833289358835764) (lf 909834889216999492) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 7527136372163099492404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 186922681647124) (lf 1103496267847827476) (lf 186922681647124) (lf 186922681647124)) (node (lf 17249018103) (lf 7674593213570546450452) (lf 17249018103) (lf 17249018103))) (node (node (lf 990895282450497676) (lf 1035933476472012864) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 139650863194286) (lf 1144016568389910586) (lf 139650863194286) (lf 139650863194286)) (node (lf 140202833862875) (lf 134705745166440) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260685) (lf 6494019608349008805910) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3244363) (lf 8191102054232423186464) (lf 1335443)) (node (lf 15637733513) (lf 123154362925152) (lf 15637733513) (lf 15637733513)) (node (lf 15503843527) (lf 116555749441620) (lf 15503843527) (lf 15503843527)) (node (lf 135805189808295) (lf 7453340364479616499720) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647215) (lf 3383707) (lf 999900283486847014) (lf 647215)) (node (lf 12819243183) (lf 8412634126500250615852) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 9150621013826612281444) (lf 7449731143) (lf 7449731143)) (node (lf 62129856716849) (lf 7453250294686092181516) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14295408773) (lf 98963563118603) (lf 1071978769453793374) (lf 14295408773)) (node (lf 16711688377) (lf 954862082821095476) (lf 16711688377) (lf 16711688377)) (node (lf 16711950549) (lf 134702523695130) (lf 16711950549) (lf 16711950549)) (node (lf 69826438225983) (lf 8781505944386189901844) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6509830161) (lf 1026932871938015239) (lf 6509830161) (lf 6509830161)) (node (lf 141300197744801) (lf 8043699256020504772672) (lf 141300197744801) (lf 141300197744801)) (node (lf 17248821471) (lf 1103512766159634536) (lf 17248821471) (lf 17248821471)) (node (lf 3244315) (lf 1071957876451164182) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9463472261) (lf 3539287) (lf 7453367399271520305184) (lf 9463472261)) (node (lf 1044936280432214152) (lf 1117018061242564708) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1613961) (lf 9371981933915436531796) (lf 1613961) (lf 1613961)) (node (lf 136904835916005) (lf 5903624713299868942348) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5435957261) (lf 837764098019508268) (lf 8560289140584953397286) (lf 5435957261)) (node (lf 11216124835161333661712) (lf 94565516886060) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 62128917192721) (lf 1103475376321282056) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023651) (lf 7453376395475658784780) (lf 2023651) (lf 2023651))) (node (node (lf 153933775552520) (lf 102263641784378) (lf 8781541999571487998020) (lf 153933775552520)) (node (lf 855787295844155546) (lf 8412724202890844700724) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 120410684874907) (lf 134702523777060) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249067257) (lf 8559982887014198624278) (lf 17249067257) (lf 17249067257))) (node (node (lf 6644129827) (lf 1026937272601968724) (lf 6644129827) (lf 6644129827)) (node (lf 6644342851) (lf 981890279399964736) (lf 6644342851) (lf 6644342851)) (node (lf 6913024035) (lf 8559955857719852957704) (lf 6913024035) (lf 6913024035)) (node (lf 3195179) (lf 7674755344256643710998) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1237127) (lf 3539297) (lf 7305676355290286866468) (lf 1237127)) (node (lf 3288703019) (lf 139646433361931) (lf 3288703019) (lf 3288703019)) (node (lf 14698520779) (lf 1117018059967332438) (lf 14698520779) (lf 14698520779)) (node (lf 15168258218) (lf 6493929530858903093260) (lf 15168258218) (lf 15168258218))) (node (node (lf 14027071633) (lf 94565516541959) (lf 8781559999676346351658) (lf 14027071633)) (node (lf 12148170915) (lf 9150611975841031946284) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 1103478675124649996) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 8781325800401094754324) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094669) (lf 1144016568994218042) (lf 10403094669) (lf 10403094669)) (node (lf 4362592303) (lf 8486367067296275890234) (lf 4362592303) (lf 4362592303)) (node (lf 53332690034775) (lf 1103478677137915946) (lf 53332690034775) (lf 53332690034775)) (node (lf 3350935) (lf 7305649325995941199894) (lf 3350935) (lf 3350935))) (node (node (lf 10773348927598900822020) (lf 125353654517846) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55531042021443) (lf 8265096220299510841420) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139018789) (lf 828750301493461000) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359031) (lf 828753601236353050) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 7674701303260138422298) (lf 1106053)) (node (lf 15503515811) (lf 1035947767908483083) (lf 15503515811) (lf 15503515811)) (node (lf 117111747289221) (lf 8486529206778466173004) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798918) (lf 6494019600652427411464) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887797121270329483274) (lf 3252619) (lf 6494019617145101828134) (lf 9887797121270329483274)) (node (lf 3288719403) (lf 9150422824656682041388) (lf 3288719403) (lf 3288719403)) (node (lf 990906280989769868) (lf 9372063002007264231514) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040911055) (lf 7010501415318493364236) (lf 16040911055) (lf 16040911055))) (node (node (lf 3556941843) (lf 98961818288139) (lf 936857586492899398) (lf 3556941843)) (node (lf 4228276247) (lf 8486367063997741006900) (lf 4228276247) (lf 4228276247)) (node (lf 14295916693) (lf 1103469879702585366) (lf 14295916693) (lf 14295916693)) (node (lf 141303956185273) (lf 7674611227969055965204) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4228128799) (lf 1116998269764829248) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 1008908578629353530) (lf 175926223028272) (lf 175926223028272)) (node (lf 139653010940122) (lf 1103490773510832196) (lf 139653010940122) (lf 139653010940122)) (node (lf 3211535) (lf 7305703369191469744150) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3244369) (lf 7453277327278972731424) (lf 1089541)) (node (lf 12416491657) (lf 1144037459715145824) (lf 12416491657) (lf 12416491657)) (node (lf 15637995717) (lf 8412697198885266473044) (lf 15637995717) (lf 15637995717)) (node (lf 9076843046387410583718) (lf 7453376393276635529224) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433745) (lf 3539327) (lf 7453340380972290916390) (lf 1433745)) (node (lf 16040452267) (lf 9371864818334892130348) (lf 16040452267) (lf 16040452267)) (node (lf 14966989007) (lf 9372063007504822370404) (lf 14966989007) (lf 14966989007)) (node (lf 62129454063665) (lf 828759097855049740) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 188435) (lf 1116991672963498036) (lf 8191237178713918963774) (lf 188435)) (node (lf 32439015923739) (lf 954862084565925940) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 1103478676466827296) (lf 1794139) (lf 1794139)) (node (lf 141304358953183) (lf 7674755343157132083220) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12953329809) (lf 112157702848523) (lf 12953329809) (lf 12953329809)) (node (lf 106115288670369) (lf 954868679890862144) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101305041) (lf 6272523563778688778248) (lf 15101305041) (lf 15101305041)) (node (lf 3178785) (lf 8191210135125922136086) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074117765) (lf 3490139) (lf 8191264183819008819232) (lf 11074117765)) (node (lf 10994520702001000833034) (lf 126451354222603) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 15638077577) (lf 1008926169741606998) (lf 15638077577) (lf 15638077577)) (node (lf 1908967) (lf 6493920523659648335884) (lf 1908967) (lf 1908967))) (node (node (lf 3288604689) (lf 918828891312324652) (lf 7305703380186586021930) (lf 3288604689)) (node (lf 12953460909) (lf 8412697176895033917484) (lf 12953460909) (lf 12953460909)) (node (lf 101553901350691461298487312) (lf 1103489669972656136) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859763) (lf 8191264172823892541452) (lf 1859763) (lf 1859763))) (node (node (lf 10404368998033136959498) (lf 981886982677020730) (lf 8560289158177139441734) (lf 10404368998033136959498)) (node (lf 12685107381) (lf 1026919678603984948) (lf 12685107381) (lf 12685107381)) (node (lf 990912328639266970) (lf 1103496268921569316) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249018049) (lf 7010483406417541988374) (lf 17249018049) (lf 17249018049))) (node (node (lf 15235063971) (lf 116557293158484) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 8486529200181396406336) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 6493929528659879837704) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 8191291199919214952470) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1188959098322862084) (lf 3211625) (lf 828759099465662500) (lf 1188959098322862084)) (node (lf 26941055082509) (lf 7527082324569524437036) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043708269824413548682) (lf 1144040757645852758) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 925741) (lf 7305586270103599759372) (lf 925741) (lf 925741))) (node (node (lf 1812111379) (lf 1116987273641295883) (lf 999900284157935664) (lf 1812111379)) (node (lf 837768498751226002) (lf 1116987273641852972) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5839151171) (lf 1103496267310956556) (lf 5839151171) (lf 5839151171)) (node (lf 974951) (lf 7305631310497920057364) (lf 974951) (lf 974951))) (node (node (lf 14832328845) (lf 918839886160166976) (lf 14832328845) (lf 14832328845)) (node (lf 4228341791) (lf 918836584336949306) (lf 4228341791) (lf 4228341791)) (node (lf 69825498701911) (lf 134702523875376) (lf 69825498701911) (lf 69825498701911)) (node (lf 3514795) (lf 8560027923010472411158) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499043) (lf 126453166162006) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953868503918561476612) (lf 9371900864724097204300) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 128108474179749) (lf 7674566185375712411656) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522871) (lf 8191102050933888303130) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 8560226083593100328986) (lf 1597573)) (node (lf 12416508069) (lf 1117012562409111563) (lf 12416508069) (lf 12416508069)) (node (lf 56630687883331) (lf 1035940071998275660) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777063) (lf 8560081958509419560968) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11610988677) (lf 3449251) (lf 828759099599880230) (lf 11610988677)) (node (lf 3154468903) (lf 8265006130714777223212) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 9371972933313251541088) (lf 5436465227) (lf 5436465227)) (node (lf 140203773452495) (lf 7010510422517748121612) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5704425477) (lf 981883684142137396) (lf 936859785516154954) (lf 5704425477)) (node (lf 1396149972701069334) (lf 918833285802065972) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 52232641470487) (lf 1103478675795738646) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105589) (lf 891813891221798932) (lf 2105589) (lf 2105589))) (node (node (lf 6375596059) (lf 1144019867797536832) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421881) (lf 9371972912422530613306) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843297) (lf 1103509465343000646) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 8781442895090918227990) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 909828290536620064) (lf 4630585349)) (node (lf 15637881009) (lf 1035953265466703883) (lf 15637881009) (lf 15637881009)) (node (lf 14027382921) (lf 8412724220483030745172) (lf 14027382921) (lf 14027382921)) (node (lf 62129454243941) (lf 8191264170624869285896) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1433735) (lf 9060401163) (lf 7674737338654227218470) (lf 1433735)) (node (lf 1450033) (lf 8412670155297269645356) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 1144050653250650224) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 909828289194442764) (lf 811091) (lf 811091))) (node (node (lf 10134634630) (lf 864793392096739386) (lf 8560181067388035842110) (lf 10134634630)) (node (lf 1414162721943142426) (lf 1008905279020646452) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275482) (lf 1103490771094913056) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 140204310388927) (lf 8191291198819703324692) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 123158188531856) (lf 1144026463994478603) (lf 123158188531856) (lf 123158188531856)) (node (lf 7121298999747529801888) (lf 9371900858127027437632) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101206689) (lf 6124985639985762959368) (lf 15101206689) (lf 15101206689)) (node (lf 3195173) (lf 7674728322658879438870) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3277151) (lf 8781695102167609573408) (lf 13221798021)) (node (lf 12550774955) (lf 1117019160754192486) (lf 12550774955) (lf 12550774955)) (node (lf 99739700883462732043010058) (lf 1117012562409111638) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040041) (lf 7305577262904345001996) (lf 2040041) (lf 2040041))) (node (node (lf 9731940489) (lf 94567328825388) (lf 936849888971980842) (lf 9731940489)) (node (lf 864788446912544912) (lf 9371927868729675431980) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085573325) (lf 1103503963624030216) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007269) (lf 6124994653782087483412) (lf 2007269) (lf 2007269))) (node (node (lf 14698111123) (lf 1035930175722176523) (lf 8781587038866296668234) (lf 14698111123)) (node (lf 12953559213) (lf 9150620987438333214772) (lf 12953559213) (lf 12953559213)) (node (lf 1810651) (lf 134702523793446) (lf 1810651) (lf 1810651)) (node (lf 3187075) (lf 7674566193072293806102) (lf 3187075) (lf 3187075))) (node (node (lf 15235113123) (lf 1117009265149542484) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 1035933474928508992) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 7453160220494521352200) (lf 1859779) (lf 1859779)) (node (lf 3309873) (lf 8781695096670051434518) (lf 3309873) (lf 3309873)))) (node (node (node (lf 106507) (lf 3162479) (lf 882806693040783396) (lf 106507)) (node (lf 97318390292645) (lf 8264952087519248678956) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167996997) (lf 8412724223781565628506) (lf 5167996997) (lf 5167996997)) (node (lf 1957999) (lf 8781325796003048243212) (lf 1957999) (lf 1957999))) (node (node (lf 5570224147) (lf 837768495797583924) (lf 7674755358550294872112) (lf 5570224147)) (node (lf 1387137825643986964) (lf 7527109350565335220276) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698586323) (lf 1103472078591655956) (lf 14698586323) (lf 14698586323)) (node (lf 17114783975) (lf 8560009907512451268628) (lf 17114783975) (lf 17114783975))) (node (node (lf 12684894349) (lf 105562176667712) (lf 12684894349) (lf 12684894349)) (node (lf 96114251527134608856825886) (lf 918836586081779770) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825364451415) (lf 1103503966308384816) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211529) (lf 7010510428015306260502) (lf 3211529) (lf 3211529))) (node (node (lf 15369347237) (lf 9329049686) (lf 15369347237) (lf 15369347237)) (node (lf 14295802051) (lf 1035940071327055948) (lf 14295802051) (lf 14295802051)) (node (lf 1099004218327990436) (lf 6493992579054663139336) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3506491) (lf 7305676349792728727578) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 7453277323980437848090) (lf 286725)) (node (lf 125905692565637) (lf 139647305891926) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295867589) (lf 8412697194487219961932) (lf 14295867589) (lf 14295867589)) (node (lf 61029942616135) (lf 7010510420318724866056) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1269899) (lf 3457393) (lf 7453340379872779288612) (lf 1269899)) (node (lf 103915460010125) (lf 7084387488397454164012) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301387) (lf 1026940569324912730) (lf 121510062301387) (lf 121510062301387)) (node (lf 69826438291535) (lf 7453178237092054122508) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403111059) (lf 864790093830291508) (lf 936853188446388286) (lf 10403111059)) (node (lf 103916265447573) (lf 837768494254080052) (lf 103916265447573) (lf 103916265447573)) (node (lf 981901281160872082) (lf 1103489670777962516) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 25233924214) (lf 828753600833699860) (lf 25233924214) (lf 25233924214))) (node (node (lf 990879889287708812) (lf 1008911878707740736) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 105565935583406) (lf 9371900854828492554298) (lf 105565935583406) (lf 105565935583406)) (node (lf 105785658228184424395685918) (lf 134703731900490) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178765) (lf 8191102048734865047574) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3342663) (lf 7305658338692754096160) (lf 1204363)) (node (lf 15637815463) (lf 1026943869403299936) (lf 15637815463) (lf 15637815463)) (node (lf 98531217821735768159698950) (lf 981901273039814740) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941383) (lf 999900281473581064) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253969) (lf 3219847) (lf 891813892429758502) (lf 253969)) (node (lf 7449600047) (lf 918828887755554860) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 1144037459111051360) (lf 6375989323) (lf 6375989323)) (node (lf 7584210993) (lf 828755799320117260) (lf 7584210993) (lf 7584210993))) (node (node (lf 14295408787) (lf 1035926879402246196) (lf 1044949475108126800) (lf 14295408787)) (node (lf 12953526453) (lf 918833287546896436) (lf 12953526453) (lf 12953526453)) (node (lf 12618104419007622332438) (lf 1103496267982045206) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1810621) (lf 7231979442191768993812) (lf 1810621) (lf 1810621))) (node (node (lf 4362346527) (lf 981896878281670732) (lf 4362346527) (lf 4362346527)) (node (lf 141300197744825) (lf 1144016568390123578) (lf 141300197744825) (lf 141300197744825)) (node (lf 193520556703776) (lf 1103509466014089296) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522841) (lf 936849887629803542) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 7453340377673756033056) (lf 4630683653)) (node (lf 1044931881714614408) (lf 125353654616164) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15638077637) (lf 9371972926716181774420) (lf 15638077637) (lf 15638077637)) (node (lf 1621361843598311524) (lf 8781650052977196253192) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1140957193) (lf 810742494416699403) (lf 8560199068592405823526) (lf 1140957193)) (node (lf 11216124826914795126800) (lf 1008900880974135340) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843434573) (lf 1103469878763061256) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007267) (lf 8191210129628363997196) (lf 2007267) (lf 2007267))) (node (node (lf 2214764553) (lf 954865384644313146) (lf 8560289153779092930622) (lf 2214764553)) (node (lf 102816351084699) (lf 8412697181293080428596) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066955) (lf 1103473179177041956) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153061708849987774) (lf 7305604289999667413014) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 2886000675) (lf 1008922873824018516) (lf 2886000675) (lf 2886000675)) (node (lf 9445602263833815416992) (lf 8265123235300205346880) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6913040483) (lf 7453151213295266594824) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 8191246163922941165590) (lf 3309863) (lf 3309863)))) (node (node (node (lf 319495) (lf 3440993) (lf 6494019616045590200356) (lf 319495)) (node (lf 1417261) (lf 136347495825419) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 1144037459110920278) (lf 13893214411) (lf 13893214411)) (node (lf 15973761226) (lf 8781316788803793485836) (lf 15973761226) (lf 15973761226))) (node (node (lf 11879456905) (lf 1026915282369413164) (lf 7674755355251759988778) (lf 11879456905)) (node (lf 417827) (lf 9371954890327439704108) (lf 417827) (lf 417827)) (node (lf 15101206673) (lf 1103472078054785036) (lf 15101206673) (lf 15101206673)) (node (lf 8121147495) (lf 7674521155976508391444) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805797005) (lf 1116994971229945914) (lf 10805797005) (lf 10805797005)) (node (lf 1564735) (lf 7822284280641524072506) (lf 1564735) (lf 1564735)) (node (lf 1810645) (lf 1103503965637296166) (lf 1810645) (lf 1810645)) (node (lf 3293443) (lf 6272631657866327261206) (lf 3293443) (lf 3293443))) (node (node (lf 10773132750418740527108) (lf 123151745466379) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8338874188302428700867) (lf 9372062987713613070400) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 55531981545509) (lf 6125012661583527231496) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473717) (lf 6493992588950267789338) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286739) (lf 3506497) (lf 999900282681540634) (lf 286739)) (node (lf 6912598055) (lf 1008926172627337306) (lf 6912598055) (lf 6912598055)) (node (lf 14295801989) (lf 8412724216084984234060) (lf 14295801989) (lf 14295801989)) (node (lf 61029808365607) (lf 8191102041038283653128) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 9887652990688889487364) (lf 3424627) (lf 7674755351953225105444) (lf 9887652990688889487364)) (node (lf 846771849111306380) (lf 8264979109117012951084) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990906280989769924) (lf 9371981937213971415130) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 110621361578709332299202606) (lf 7453205258689818394636) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14161240211) (lf 954862086109429812) (lf 936856486981271620) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 864790090273521716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1531270608053633044) (lf 1103509461987557396) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 141303956299961) (lf 8191102047635353419796) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 990895282853150860) (lf 1035933474257109003) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 139650796044462) (lf 8412697184591615311930) (lf 139650796044462) (lf 139650796044462)) (node (lf 140202833862863) (lf 134706147819630) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293453) (lf 7305676347593705472022) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3342667) (lf 8560036935707285307424) (lf 1597587)) (node (lf 12416589989) (lf 123152819290123) (lf 12416589989) (lf 12416589989)) (node (lf 1035941177349128326) (lf 1117009263874195540) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394310) (lf 7674701293364533772296) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81605370723245044590002182) (lf 3408255) (lf 1044936279760633894) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 8486421102795223040044) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 9371981942711529554020) (lf 7449862223) (lf 7449862223)) (node (lf 7584161873) (lf 8191120057635816423436) (lf 7584161873) (lf 7584161873))) (node (node (lf 14295670933) (lf 98965375549492) (lf 1071984267011932264) (lf 14295670933)) (node (lf 136352328261812) (lf 8043735278220454035508) (lf 136352328261812) (lf 136352328261812)) (node (lf 2040021) (lf 1103509462390210586) (lf 2040021) (lf 2040021)) (node (lf 1720444884563640414) (lf 7674728321559367811092) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6510092321) (lf 1026932871938015243) (lf 6510092321) (lf 6510092321)) (node (lf 106115557171377) (lf 8412634137495366893632) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321377) (lf 5460866824533992112136) (lf 15101321377) (lf 15101321377)) (node (lf 3277083) (lf 7305766419586253045782) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 7453376406470775062560) (lf 10000343173)) (node (lf 1400875) (lf 1144039658738401380) (lf 1400875) (lf 1400875)) (node (lf 15637979273) (lf 1117009263874408532) (lf 15637979273) (lf 15637979273)) (node (lf 15638257893) (lf 6051198665889813790732) (lf 15638257893) (lf 15638257893))) (node (node (lf 2214731785) (lf 864785695515344940) (lf 8781650069469870669862) (lf 2214731785)) (node (lf 11879702701) (lf 1116987273641639980) (lf 11879702701) (lf 11879702701)) (node (lf 12396716473473078771788) (lf 1103478674856214536) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2023635) (lf 8191246158425383026700) (lf 2023635) (lf 2023635))) (node (node (lf 153933775536136) (lf 102260353220619) (lf 7674755370644922777670) (lf 153933775536136)) (node (lf 846779546229620890) (lf 1008905280094470196) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253867210) (lf 1103489671851704356) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17249067233) (lf 8781343815899115896854) (lf 17249067233) (lf 17249067233))) (node (node (lf 11208532131) (lf 1035944471588290644) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 8412724209487914467392) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 5903633718300100444168) (lf 15504023779) (lf 15504023779)) (node (lf 3244331) (lf 8191264178321450680342) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1368199) (lf 3391845) (lf 7453250307880231714852) (lf 1368199)) (node (lf 24741897609229) (lf 1144050653854679160) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198019) (lf 1144039658134208598) (lf 13893198019) (lf 13893198019)) (node (lf 130857051963562) (lf 828744804203675660) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14027202705) (lf 94567060602924) (lf 8560226092389193351210) (lf 14027202705)) (node (lf 12148170899) (lf 9371972904725949218860) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 134702523580428) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 7453178241490100633620) (lf 8523800663) (lf 8523800663))) (node (node (lf 12684845205) (lf 1144016568389681163) (lf 12684845205) (lf 12684845205)) (node (lf 4362592287) (lf 864793390553235514) (lf 4362592287) (lf 4362592287)) (node (lf 53332690034767) (lf 134702523826218) (lf 53332690034767) (lf 53332690034767)) (node (lf 3449251) (lf 7453223278585886048278) (lf 3449251) (lf 3449251))) (node (node (lf 11611185315) (lf 126450683002887) (lf 11611185315) (lf 11611185315)) (node (lf 55531042086981) (lf 8412670172889455689804) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 7010483398720960593928) (lf 6778560549) (lf 6778560549)) (node (lf 3408183) (lf 7010510430214329516058) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 7453376403172240179226) (lf 1138821)) (node (lf 15503581351) (lf 119855828041818) (lf 15503581351) (lf 15503581351)) (node (lf 125907840311429) (lf 1026932872743518284) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798886) (lf 7453250292487068925960) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11611021453) (lf 3375481) (lf 828755801064947750) (lf 11611021453)) (node (lf 3288719399) (lf 9371783753541599313964) (lf 3288719399) (lf 3288719399)) (node (lf 990904631520952460) (lf 8486529217773582450784) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911023) (lf 7453223273088327909388) (lf 16040911023) (lf 16040911023))) (node (node (lf 5704425491) (lf 98965375336500) (lf 999907981276201030) (lf 5704425491)) (node (lf 3422871575) (lf 864790092018352180) (lf 3422871575) (lf 3422871575)) (node (lf 14295802005) (lf 1103472078725873686) (lf 14295802005) (lf 14295802005)) (node (lf 17249018041) (lf 7453277320681902964756) (lf 17249018041) (lf 17249018041))) (node (node (lf 6375612447) (lf 1116998270033264704) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 8486529196882861523002) (lf 175926223028256) (lf 175926223028256)) (node (lf 1144037465621479630) (lf 1103509465208782916) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244303) (lf 7453277321781414592534) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3293521) (lf 7674638256163890004000) (lf 872488965)) (node (lf 15637880997) (lf 1144037459110920203) (lf 15637880997) (lf 15637880997)) (node (lf 13356277897) (lf 8486484175180238897236) (lf 13356277897) (lf 13356277897)) (node (lf 9076870068535266164902) (lf 8191246156226359771144) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695889) (lf 98965106622475) (lf 8191210143922015158310) (lf 1695889)) (node (lf 12819226791) (lf 954857684774584364) (lf 12819226791) (lf 12819226791)) (node (lf 16040730831) (lf 1117019159479058534) (lf 16040730831) (lf 16040730831)) (node (lf 13577312605488242360368) (lf 7010555458514021908492) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 253975) (lf 1144013270459334708) (lf 8560172060188781084734) (lf 253975)) (node (lf 1414164371814629418) (lf 9150539922645040398388) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909905947) (lf 134702523744288) (lf 52232909905947) (lf 52232909905947)) (node (lf 141304358887647) (lf 8191264177221939052564) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15100813457) (lf 1117004866834595916) (lf 15100813457) (lf 15100813457)) (node (lf 141300197695665) (lf 8043735284817523802176) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101304993) (lf 6493884492663606050824) (lf 15101304993) (lf 15101304993)) (node (lf 3211553) (lf 8560145016600784257046) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 8560199065293870940192) (lf 13221601413)) (node (lf 10994520702000933650442) (lf 126453166243942) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1908873) (lf 1026940568519524438) (lf 1908873) (lf 1908873)) (node (lf 16712016101) (lf 828743704692031500) (lf 16712016101) (lf 16712016101))) (node (node (lf 5436088337) (lf 954857684640038923) (lf 7453277332776530870314) (lf 5436088337)) (node (lf 11879686289) (lf 8486484153190006341676) (lf 11879686289) (lf 11879686289)) (node (lf 12396716473473078771728) (lf 1103490769484300296) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1728691) (lf 8560199054298754662412) (lf 1728691) (lf 1728691))) (node (node (lf 10404369013426501148682) (lf 1008908580172857402) (lf 8781650087062056714310) (lf 10404369013426501148682)) (node (lf 12685107373) (lf 9150611980239078457396) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 1103509463061299236) (lf 15101305051) (lf 15101305051)) (node (lf 17248821441) (lf 7231844335302459260950) (lf 17248821441) (lf 17248821441))) (node (node (lf 11476983971) (lf 116555749425163) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 1026926275673751616) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 828744803935240200) (lf 1892579) (lf 1892579)) (node (lf 3211569) (lf 8560226081394077073430) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122437) (lf 3228009) (lf 7010555471708161441828) (lf 1122437)) (node (lf 3288703013) (lf 7822230229749414133804) (lf 3288703013) (lf 3288703013)) (node (lf 1679437) (lf 136347495825494) (lf 1679437) (lf 1679437)) (node (lf 827469) (lf 7453160222693544607756) (lf 827469) (lf 827469))) (node (node (lf 3422724115) (lf 1116987274916986924) (lf 1044936280431722544) (lf 3422724115)) (node (lf 1482805) (lf 1144008871808729132) (lf 1482805) (lf 1482805)) (node (lf 5839151123) (lf 1103509461450686476) (lf 5839151123) (lf 5839151123)) (node (lf 974935) (lf 7453205263087864905748) (lf 974935) (lf 974935))) (node (node (lf 10805747853) (lf 918839882200645643) (lf 10805747853) (lf 10805747853)) (node (lf 8523341883) (lf 8043699252721969889338) (lf 8523341883) (lf 8523341883)) (node (lf 53332690001951) (lf 1103489672657010736) (lf 53332690001951) (lf 53332690001951)) (node (lf 3547567) (lf 8781388851895389683734) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565667) (lf 7516897287) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940561512599404548) (lf 981896874993303628) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1099005867797004484) (lf 8191075019440519381000) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3359035) (lf 6494019610548032061466) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 8781587012478017601562) (lf 1138823)) (node (lf 11208532105) (lf 1117012563684425818) (lf 11208532105) (lf 11208532105)) (node (lf 56630687948871) (lf 9150621000632472748108) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 855785093397463048) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13758472325) (lf 3473785) (lf 7305703377987562766374) (lf 13758472325)) (node (lf 4228243499) (lf 8412580083304722071596) (lf 4228243499) (lf 4228243499)) (node (lf 5436465223) (lf 1035951067114553440) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452463) (lf 7305658327697637818380) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5704687637) (lf 1008905281637974068) (lf 999910180299456586) (lf 5704687637)) (node (lf 1396180759832051750) (lf 8043699249423435006004) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 47834326425623) (lf 134702523662358) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105565) (lf 909828289731313684) (lf 2105565) (lf 2105565))) (node (node (lf 4228112407) (lf 954875276826345483) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421873) (lf 1035930176393625658) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332689952801) (lf 1103512763877933126) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490065) (lf 855785094336987158) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 936849888300892192) (lf 1409392645)) (node (lf 15637815433) (lf 1035953267949748324) (lf 15637815433) (lf 15637815433)) (node (lf 1908935) (lf 1008922872280514644) (lf 1908935) (lf 1908935)) (node (lf 66527500755045) (lf 8560199052099731406856) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695879) (lf 123154362793995) (lf 8191246172719034187814) (lf 1695879)) (node (lf 35737416622125) (lf 954857686519414828) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966972615) (lf 1103458883646619656) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 936849886958714892) (lf 811059) (lf 811059))) (node (node (lf 1237126) (lf 864793387331960843) (lf 8560199081786545356862) (lf 1237126)) (node (lf 105016045559979) (lf 1026919677798563892) (lf 105016045559979) (lf 105016045559979)) (node (lf 1558297154224209946) (lf 1103492970118201376) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 140204310257855) (lf 8560226080294565445652) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1335331) (lf 116557292945492) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595545776) (lf 981890277923536960) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248821409) (lf 6493920521460625080328) (lf 17248821409) (lf 17248821409)) (node (lf 3227941) (lf 8191237156723686408214) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 6272640672762163413028) (lf 7231862348606289805445)) (node (lf 11745452195) (lf 1144040758250029158) (lf 11745452195) (lf 11745452195)) (node (lf 12175202411205714526218) (lf 1026943867054456918) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040878283) (lf 7453151215494289850380) (lf 16040878283) (lf 16040878283))) (node (node (lf 10805715085) (lf 981879282806915083) (lf 1044936280029069354) (lf 10805715085)) (node (lf 1466419) (lf 8412724198492798189612) (lf 1466419) (lf 1466419)) (node (lf 15101206735) (lf 1103509461182251016) (lf 15101206735) (lf 15101206735)) (node (lf 2007253) (lf 6493929535256949604372) (lf 2007253) (lf 2007253))) (node (node (lf 14698373275) (lf 1035930178205564986) (lf 8560289160376162697290) (lf 14698373275)) (node (lf 1581245) (lf 9371981916323250487348) (lf 1581245) (lf 1581245)) (node (lf 15101305045) (lf 1103486373450989606) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 8191075027137100775446) (lf 3195139) (lf 3195139))) (node (node (lf 8338730055520019054755) (lf 1144030862645379156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 9150620994035402981440) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 7674521149379438624776) (lf 1859747) (lf 1859747)) (node (lf 3326257) (lf 6272613645666841002010) (lf 3326257) (lf 3326257)))) (node (node (node (lf 221195) (lf 3244399) (lf 909828290805055524) (lf 221195)) (node (lf 97318390292621) (lf 8412526040109193527340) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 8486511200076538052698) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574823) (lf 6051225687487578062860) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10134659219) (lf 837768490630152203) (lf 8560199074089963962416) (lf 10134659219)) (node (lf 169328347742228) (lf 7822257255745224917044) (lf 169328347742228) (lf 169328347742228)) (node (lf 14295916739) (lf 1103473178103300116) (lf 14295916739) (lf 14295916739)) (node (lf 139654621749478) (lf 6272631656766815633428) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 14832377997) (lf 105558888153099) (lf 14832377997) (lf 14832377997)) (node (lf 106115691405487) (lf 9371864826031473524794) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364418639) (lf 1103509463866605616) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227913) (lf 7231871356900223533078) (lf 3227913) (lf 3227913))) (node (node (lf 12148056197) (lf 136348502523990) (lf 12148056197) (lf 12148056197)) (node (lf 15369543875) (lf 112157702930508) (lf 15369543875) (lf 15369543875)) (node (lf 1099005867796758692) (lf 7010501413119470108680) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3522875) (lf 7453250302382673575962) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 7674638252865355120666) (lf 548869)) (node (lf 8412526040113556504708) (lf 1008926169741606919) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369609413) (lf 981896876469731404) (lf 15369609413) (lf 15369609413)) (node (lf 61029942616103) (lf 7305658325498614562824) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1400971) (lf 3482023) (lf 7674701308757696561188) (lf 1400971)) (node (lf 846773498580123812) (lf 7527109346167288709164) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912724082829) (lf 9150612001129799385178) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438291503) (lf 8191048000041778364428) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013723795) (lf 918833285130780679) (lf 999903583229689918) (lf 12013723795)) (node (lf 101716973625493) (lf 9150422829054728552500) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 1103490770289606676) (lf 1744981) (lf 1744981)) (node (lf 25233924200) (lf 7305658332095684329492) (lf 25233924200) (lf 25233924200))) (node (node (lf 990895282853200020) (lf 1026926277217255488) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 139650863194298) (lf 1026922976333447226) (lf 139650863194298) (lf 139650863194298)) (node (lf 105785658223678075989245982) (lf 134704134553680) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195149) (lf 8560036930209727168534) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3162443) (lf 7453232291282698944544) (lf 1335435)) (node (lf 12416508041) (lf 1035951068658057312) (lf 12416508041) (lf 12416508041)) (node (lf 13893165251) (lf 1008922871206690900) (lf 13893165251) (lf 13893165251)) (node (lf 135805726941351) (lf 1044936277747367944) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647185) (lf 3416479) (lf 909828290939273254) (lf 647185)) (node (lf 11879702699) (lf 8043699245025388494892) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 9372063005305799114848) (lf 7449731147) (lf 7449731147)) (node (lf 62129856913489) (lf 7010528436916257636364) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136283283) (lf 1035926877187244043) (lf 1071971072872398928) (lf 117110136283283)) (node (lf 136902151184565) (lf 9150503893848021368884) (lf 136902151184565) (lf 136902151184565)) (node (lf 12618104422856248573974) (lf 1103509462121775126) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140753864720572) (lf 7453340371076686266388) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 6509830175) (lf 1008918473160097803) (lf 6509830175) (lf 6509830175)) (node (lf 106115691323553) (lf 9372062984415078187066) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025212113) (lf 1103512764549021776) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162395) (lf 999900282413105174) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 7674701306558673305632) (lf 4630814725)) (node (lf 1044936279761125512) (lf 1117018060974129252) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14027366537) (lf 1035944470044786772) (lf 14027366537) (lf 14027366537)) (node (lf 1621361844068098150) (lf 5534689831825006821388) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 2214731789) (lf 810742500255236140) (lf 8781559997477323096102) (lf 2214731789)) (node (lf 91882494649641645491191824) (lf 1026915279752052780) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62128917192783) (lf 1103472077786349576) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007251) (lf 8560145011103226118156) (lf 2007251) (lf 2007251))) (node (node (lf 153933775552532) (lf 954865381221548043) (lf 8781650082664010203198) (lf 153933775552532)) (node (lf 855787295844221098) (lf 981883682330198068) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610245066907) (lf 1103475378200330276) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153061708313116862) (lf 7453178242589612261398) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 3422871587) (lf 1026937272333533268) (lf 3422871587) (lf 3422871587)) (node (lf 4765294659) (lf 8412697187890150195264) (lf 4765294659) (lf 4765294659)) (node (lf 6778806307) (lf 7674512142180183867400) (lf 6778806307) (lf 6778806307)) (node (lf 3326247) (lf 8560181045397803286550) (lf 3326247) (lf 3326247)))) (node (node (node (lf 581639) (lf 3490145) (lf 828755800930730020) (lf 581639)) (node (lf 26941055131685) (lf 136348770959472) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410282221763) (lf 1035953265466703958) (lf 120410282221763) (lf 120410282221763)) (node (lf 15973761194) (lf 6051207673089068548108) (lf 15973761194) (lf 15973761194))) (node (node (lf 14026940553) (lf 1035922481355735084) (lf 8191264189316566958122) (lf 14026940553)) (node (lf 417811) (lf 8486529189186280128556) (lf 417811) (lf 417811)) (node (lf 1008921229322190992) (lf 1103473177566429196) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147479) (lf 8191029990041315360788) (lf 8121147479) (lf 8121147479))) (node (node (lf 12684894363) (lf 1116994970222805003) (lf 12684894363) (lf 12684894363)) (node (lf 4362592315) (lf 864793388808405050) (lf 4362592315) (lf 4362592315)) (node (lf 1810637) (lf 1103509463195516966) (lf 1810637) (lf 1810637)) (node (lf 3318163) (lf 6493992586751244533782) (lf 3318163) (lf 3318163))) (node (node (lf 10773348927599370608674) (lf 125353386082390) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1613893) (lf 954875276960628812) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 7453178234893030866952) (lf 7047258181) (lf 7047258181)) (node (lf 3506485) (lf 7453223280784909303834) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548899) (lf 3522881) (lf 1044936278955327514) (lf 548899)) (node (lf 10847144907794593103878) (lf 1026940568519524363) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15369543813) (lf 1008918474234003532) (lf 15369543813) (lf 15369543813)) (node (lf 56631493189671) (lf 8560036922513145774088) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 9887797105876965343236) (lf 3506547) (lf 8560199067492894195748) (lf 9887797105876965343236)) (node (lf 846773498580074636) (lf 8412553061706957799468) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8117504253868195217548) (lf 1117012562409291866) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584176538181550126) (lf 6272631652368769122316) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7748434236364146507923) (lf 954862082686615563) (lf 1044942878038360132) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 8043645206227906461748) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1531270608053633044) (lf 1103512760522489876) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130745) (lf 6494019607249497178132) (lf 16712130745) (lf 16712130745))) (node (node (lf 2214846491) (lf 105562176880704) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 981886980865081402) (lf 1581121) (lf 1581121)) (node (lf 140202699612367) (lf 1103492972131467326) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326221) (lf 7453250300183650320406) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597603) (lf 3178833) (lf 7453250305681208459296) (lf 1597603)) (node (lf 11879620745) (lf 1117015861950873696) (lf 11879620745) (lf 11879620745)) (node (lf 14027382981) (lf 1144030862041071700) (lf 14027382981) (lf 14027382981)) (node (lf 9076870068535266394278) (lf 8781505937789120135176) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187979) (lf 3441023) (lf 1071957877524906022) (lf 1187979)) (node (lf 11745452199) (lf 918828889500385324) (lf 11745452199) (lf 11745452199)) (node (lf 14027448523) (lf 1117018059967430756) (lf 14027448523) (lf 14027448523)) (node (lf 7584161841) (lf 8560054939110678544396) (lf 7584161841) (lf 7584161841))) (node (node (lf 954862087049461892) (lf 1116991672695062580) (lf 7453367415764194721854) (lf 954862087049461892)) (node (lf 1531963) (lf 8412670159695316156468) (lf 1531963) (lf 1531963)) (node (lf 2040033) (lf 1103472079396962336) (lf 2040033) (lf 2040033)) (node (lf 1720444884563640382) (lf 7453376399873705295892) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 53330676293649) (lf 1026932874555457612) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115557171361) (lf 918839884616663104) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345490641) (lf 6051162634893771505672) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293467) (lf 7453340372176197894166) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 8560181050895361425440) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 1144039658134208523) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1908945) (lf 1144030862041284692) (lf 1908945) (lf 1908945)) (node (lf 15638257893) (lf 6124985642184786214924) (lf 15638257893) (lf 15638257893))) (node (node (lf 3288473609) (lf 864785690750451723) (lf 828759099868315690) (lf 3288473609)) (node (lf 106114751783085) (lf 1144008871808516140) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396644407632502292496) (lf 134702523547656) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023603) (lf 8781541968785162420236) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 102263910219834) (lf 8191291226307494019142) (lf 1269787)) (node (lf 855786745484361882) (lf 9371954894725486215220) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253867162) (lf 1103490771363348516) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 17249067201) (lf 6125039690877872898070) (lf 17249067201) (lf 17249067201))) (node (node (lf 11476967587) (lf 1035944469373550603) (lf 11476967587) (lf 11476967587)) (node (lf 5570617411) (lf 8486511185782886891584) (lf 5570617411) (lf 5570617411)) (node (lf 1876195) (lf 6124994647185017716744) (lf 1876195) (lf 1876195)) (node (lf 3260715) (lf 8560199059796312801302) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1630343) (lf 3457383) (lf 8560054952304818077732) (lf 1630343)) (node (lf 3020251173) (lf 1144050653250650123) (lf 3020251173) (lf 3020251173)) (node (lf 14698537163) (lf 126451354222678) (lf 14698537163) (lf 14698537163)) (node (lf 925797) (lf 7010438364923710062604) (lf 925797) (lf 925797))) (node (node (lf 7674638256168252833928) (lf 94565516541963) (lf 909828291610361904) (lf 7674638256168252833928)) (node (lf 12550824099) (lf 1035922479812231212) (lf 12550824099) (lf 12550824099)) (node (lf 5704933443) (lf 1103486371706159116) (lf 5704933443) (lf 5704933443)) (node (lf 1040503) (lf 6125039689778361270292) (lf 1040503) (lf 1040503))) (node (node (lf 14832328853) (lf 1144016569262653498) (lf 14832328853) (lf 14832328853)) (node (lf 8523358271) (lf 9150449853951027707962) (lf 8523358271) (lf 8523358271)) (node (lf 69825498701915) (lf 1103492970789290026) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457285) (lf 7674584207470803320854) (lf 3457285) (lf 3457285))) (node (node (lf 12148056227) (lf 126452897726550) (lf 12148056227) (lf 12148056227)) (node (lf 46734412128261) (lf 954875278705459276) (lf 46734412128261) (lf 46734412128261)) (node (lf 13134550210374361710628) (lf 7305631303900850290696) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3424567) (lf 7305658335394219212826) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 7674755346455666966554) (lf 1204357)) (node (lf 1035923583015338118) (lf 119854284357643) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670172895966150788) (lf 9150611993433217990732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214755541699262988326) (lf 7453277314084833198088) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 13758505101) (lf 3408249) (lf 7010528451209908797478) (lf 13758505101)) (node (lf 4228259887) (lf 7527136367765052981292) (lf 4228259887) (lf 4228259887)) (node (lf 990906280989720716) (lf 1026943867859796064) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17114718415) (lf 6272640659568023879692) (lf 17114718415) (lf 17114718415))) (node (node (lf 46732801122323) (lf 981883683873701940) (lf 1044943977549987910) (lf 46732801122323)) (node (lf 4228177943) (lf 9371810779537410097204) (lf 4228177943) (lf 4228177943)) (node (lf 9003002017000365523092) (lf 1103473178237517846) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712016057) (lf 7674638249566820237332) (lf 16712016057) (lf 16712016057))) (node (node (lf 2080595991) (lf 1144019867529101376) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 1026922977138868282) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 139653010940110) (lf 1103496271203270726) (lf 139653010940110) (lf 139653010940110)) (node (lf 3260687) (lf 7674638250666331865110) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409359877) (lf 3342673) (lf 855785095008075808) (lf 1409359877)) (node (lf 15637717129) (lf 1144037459983581280) (lf 15637717129) (lf 15637717129)) (node (lf 1712327) (lf 981901274516242516) (lf 1712327) (lf 1712327)) (node (lf 9076870067985174806694) (lf 8781541966586139164680) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433739) (lf 105562176487435) (lf 7453367402570055188518) (lf 1433739)) (node (lf 16040452263) (lf 8043735273822407524396) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 1144040757645934694) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 7453277316283856453644) (lf 974931) (lf 974931))) (node (node (lf 712727) (lf 1144013269854748683) (lf 8781532989073698357310) (lf 712727)) (node (lf 1414164371814629402) (lf 9371900851529957670964) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909840411) (lf 1103486373048336416) (lf 52232909840411) (lf 52232909840411)) (node (lf 141304358887615) (lf 8560199058696801173524) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15101075617) (lf 1117004865827602443) (lf 15101075617) (lf 15101075617)) (node (lf 141300197695649) (lf 8412670166292385923136) (lf 141300197695649) (lf 141300197695649)) (node (lf 123709890896033) (lf 7453115184498247565320) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277089) (lf 8781505945485701529622) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074183301) (lf 3162463) (lf 8781559994178788212768) (lf 11074183301)) (node (lf 11745468587) (lf 1117019160485757030) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476048404616) (lf 1035947767908483158) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16712016101) (lf 7010429357724455305228) (lf 16712016101) (lf 16712016101))) (node (node (lf 5436219409) (lf 954857688331354156) (lf 8781442906086034505770) (lf 5436219409)) (node (lf 106114751766673) (lf 981879284283686956) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396716473473078755344) (lf 1103492968507588616) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1108019663920054450) (lf 8781559983183671934988) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85232590957989897410068490) (lf 1026922976333217803) (lf 8781695123058330501190) (lf 85232590957989897410068490)) (node (lf 1548475) (lf 9371972909123995729972) (lf 1548475) (lf 1548475)) (node (lf 14832853205) (lf 1103512761596231716) (lf 14832853205) (lf 14832853205)) (node (lf 1157564758855778496) (lf 7305631311597431685142) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 12013854883) (lf 1117009264881107028) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 9150611986836148224064) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 7010438362724686807048) (lf 15504007363) (lf 15504007363)) (node (lf 3244337) (lf 8781587010278994346006) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1187977) (lf 3309929) (lf 7453277329477995986980) (lf 1187977)) (node (lf 3288702989) (lf 810742496698466348) (lf 3288702989) (lf 3288702989)) (node (lf 44535388921925) (lf 139646433362006) (lf 44535388921925) (lf 44535388921925)) (node (lf 827437) (lf 7674521151578461880332) (lf 827437) (lf 827437))) (node (node (lf 5570207763) (lf 1144008872412823596) (lf 7453340386469849055280) (lf 5570207763)) (node (lf 169328347856932) (lf 9372062976718496792620) (lf 169328347856932) (lf 169328347856932)) (node (lf 6107586627) (lf 1103464382010146836) (lf 6107586627) (lf 6107586627)) (node (lf 17114800375) (lf 7674566191972782178324) (lf 17114800375) (lf 17114800375))) (node (node (lf 12684894357) (lf 954868683179196480) (lf 12684894357) (lf 12684894357)) (node (lf 8523341871) (lf 8265060181606887161914) (lf 8523341871) (lf 8523341871)) (node (lf 69825498701855) (lf 1103490772168654896) (lf 69825498701855) (lf 69825498701855)) (node (lf 3383707) (lf 6494001593950499291158) (lf 3383707) (lf 3383707))) (node (node (lf 12148121765) (lf 9060614230) (lf 12148121765) (lf 12148121765)) (node (lf 11953940565910645915652) (lf 1008918473160179788) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1099005867797004452) (lf 8560009900915381501960) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3391803) (lf 828755800259641370) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 828752502127362080) (lf 1204359)) (node (lf 15637733541) (lf 1144034161180262490) (lf 15637733541) (lf 15637733541)) (node (lf 12027664488512300269574) (lf 1117004865827897420) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407143526599) (lf 891813890416492552) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552835717) (lf 3506553) (lf 7453277330577507614758) (lf 112711552835717)) (node (lf 7449468971) (lf 864785693971841068) (lf 7449468971) (lf 7449468971)) (node (lf 6376005711) (lf 9150621011627589025888) (lf 6376005711) (lf 6376005711)) (node (lf 1144045712428351662) (lf 7453232280287582666764) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 46732801122309) (lf 1026919680147488820) (lf 1044946176573243466) (lf 46732801122309)) (node (lf 1396180759832051734) (lf 8265060178308352278580) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 52232641372183) (lf 1103489670912180246) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105533) (lf 936849887495585812) (lf 2105533) (lf 2105533))) (node (node (lf 6375596055) (lf 112159246434380) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421857) (lf 9150620990736868098106) (lf 106115691421857) (lf 106115691421857)) (node (lf 193520556818512) (lf 1103496271471706186) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195157) (lf 882806692101259286) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 999900283084193824) (lf 2483134469)) (node (lf 15637880969) (lf 125351842578439) (lf 15637880969) (lf 15637880969)) (node (lf 1630345) (lf 8486529211176512684116) (lf 1630345) (lf 1630345)) (node (lf 66528037642343) (lf 8781559980984648679432) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695919) (lf 126452897726475) (lf 8781541983078813581350) (lf 1695919)) (node (lf 35737416605713) (lf 9150539918246993887276) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714439) (lf 1103463281693196296) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 1044936278015803404) (lf 679987) (lf 679987))) (node (node (lf 2214780949) (lf 864793392365174842) (lf 8191291221909447508030) (lf 2214780949)) (node (lf 105015911276715) (lf 98963563397172) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558295504352788506) (lf 1103496268653133856) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 140203773386943) (lf 8781587009179482718228) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2617548835) (lf 116554004594699) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933595545760) (lf 1026926274868330560) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345375905) (lf 828743704423596040) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162407) (lf 8781532967083465801750) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3342687) (lf 828753601907441700) (lf 1105927)) (node (lf 12550791339) (lf 1144040757645852683) (lf 12550791339) (lf 12550791339)) (node (lf 12175256455500821782538) (lf 1035951066443415638) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040878251) (lf 7674512144379207122956) (lf 16040878251) (lf 16040878251))) (node (node (lf 11879456909) (lf 981879286095626284) (lf 7453340383171314171946) (lf 11879456909)) (node (lf 434227) (lf 8486511174787770613804) (lf 434227) (lf 434227)) (node (lf 15101206733) (lf 1103512759717183496) (lf 15101206733) (lf 15101206733)) (node (lf 2007221) (lf 828744804740546580) (lf 2007221) (lf 2007221))) (node (node (lf 120409073868947) (lf 102262098051079) (lf 8781695125257353756746) (lf 120409073868947)) (node (lf 12685058221) (lf 1116991671688364084) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 1103489671985922086) (lf 15101305037) (lf 15101305037)) (node (lf 3227907) (lf 8560009908611962896406) (lf 3227907) (lf 3227907))) (node (node (lf 1351717) (lf 119855827861590) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 9371981922920320254016) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 8191029983444245594120) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 828750302701420570) (lf 3375413) (lf 3375413)))) (node (node (node (lf 352267) (lf 3285391) (lf 936849888569327652) (lf 352267)) (node (lf 95119232770189) (lf 810742498443296812) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448837) (lf 1008926170815397978) (lf 5436448837) (lf 5436448837)) (node (lf 62129856897103) (lf 6272586616372495335436) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10403094675) (lf 837768496066019380) (lf 8781560002974881234992) (lf 10403094675)) (node (lf 101716973740197) (lf 837768492509249588) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 1103478675661520916) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 6493992585651732906004) (lf 2039929) (lf 2039929))) (node (node (lf 12684796045) (lf 105562445103168) (lf 12684796045) (lf 12684796045)) (node (lf 140200686117051) (lf 8043735281518988918842) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825364418591) (lf 1103512762401538096) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260681) (lf 7305658333195195957270) (lf 3260681) (lf 3260681))) (node (node (lf 15369412773) (lf 136348770959446) (lf 15369412773) (lf 15369412773)) (node (lf 117111747289283) (lf 1117004865827684428) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 7453223270889304653832) (lf 1892455) (lf 1892455)) (node (lf 3211583) (lf 7674611231267590848538) (lf 3211583) (lf 3211583)))))))
set_option maxRecDepth 524288 in
private def p37849 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b5606780ad25aa12a47e58fc1085e3ee401d807282ab01f40aa52e98d9619aa1e1c3c325d2427c84c8e091fe23a7c14b807f25dd4ba618b92e91e8d4bbe19880cf006a09a49428252885b01bc21643c3a16643dc80890df1c563b0c032829500fa0714067803504d20f0c12852ed82ae4a2412a52eb8b5a165a944d2890f594ba603e806505420c5c7ca8ddb1f1e39d40678331038a00d412a83c38f9a224c3be807287770f0c38f83baa5cf429c18b8fa2a5cb15cc561482d900a20b23d3c8a30f4d4b8e03d80c904e600fc04652e18a5e0cb23e2c893114a1ef43e187d503d2083c31d82c48ecb00443b287c4a5bf00b420b52dd810a4b3a96dc02f082d499e93382548c6f12f431b52d98bd632a296bc065041d4b5606b849f01591e5e3cb80aca5a703b4968c4b101814b3e07692cd896603023b5c76b01214b2e16880c0a5931aac268413b80de04ea963c81b0ef14b163d4881ca58703b440f52bf903a20a64528828903f021c15380c08f230184056879111461de40398005114d1e5605687910f2a228c4498779103e4afc20f52c180da0aa406052bf800e01ca95ec1e90cde0b1295dc03501214ae606784a30ec14ade24d8061079a108295ac06108414ace06784a90c121d82958c82f09a11e6e3cd80aca55f02b43c888a30ef201ca8c8c59d23214ab693088328ec301843b052ab84ce0b0a915c7910159229e915820e9117229c44586c0a55349843eb52a78b3a2792952c39105914a8e2ce84d4900721fc4015231802202b4918875ca54321743e848179126205a94fc1cf05154a7607e8138904b2014412476b8ed602b294dc793015948ce19880ad246605428c8c0ad09aa46443c85299a5020e6294bd2610f11093e198824ea52b13c42b5853aa52715ac64d529185560e22947c07f049d4a361b48392a51722b43fbc8a70fed4a2643f87cea50f20dc402878ea50b0234941c7d110ba1e32940c89910151d9642e8764a44713b491147738ee620fa8dcd1b90b4149fe3718702a4fb22b4427c8a7109d226644d88988f331e640565201909221a4458483b914e20ea8d5c2e105f11f263e491ab05851fd690087f4a4f7485417b52798dda15cc398527785c20bda93ac7e9102249ce450916aa4e30bdc937c7e9102249b64508704a4d70b8c1ba8336915322ac4549216a4d312d4060413980d604e2933c0ad24621f2a932c8a30f91498e44987c2a4c3224c3be525f8b3606c292ec7d30591496e45587f4a4b3485438152418f9649041624787914a1e1a913d2270589495e03f8065038a492c12887c124ab22943e55253836e0f1291dc06524951efe0c780ad011e1dae3c888a30f091d9e41280ad0ed61e6a3adc7bf0f8a1d6c3b38779104648ea928c79501591d8605687910f2a1d6c3b08779103e48ee91d8072a49f224c40f524d8f8a2174411524b838a083a924c3cd0a3e1092923c0eb248b16ec0dd5243811a0b0c3c39241914a1f5291fc089247b12bc06047db8ece1f6a91dc007084148e643f87aca45f48bc3df523791461efa3d4c8a50f51206e451881aa46b054c05692338f5248c64528792a45f228c3bc479f914a1e7a916c7670f8948ae3e280ad0ece1e620b0c085020a0582914c2c3244f02b43e988a30f212216059838c8ee31dc44425225a2e21c028bac08502c11fce37191748eeb1dd43f951e7a3ce1fd28e4c35d0ace4722911c50b244320fc38287738ee6227a90fc6e3243b485c3bbc7771151486e04b8496a43320fc17087730fce0be290bc6e30e6147568ea87f4a42b225c3f0c8a70fc1484e44b87048edb22643b6880b07251dde3bb88950e09484615d8392a41f13ac285520d86c21c9a905c0bf0b2d482635f82f8a40f1b8c382520583a600c2901c1ad0b4148063bb8806a3ff1684275886523fb20f428551fb90ce1dcc4068394a3f313b429d51f78dde1cc28fac1ad072947ce1ca831f23e3201c3f5c8ab0fd547be2cf91ed9076229c43151eb89e214ea3f1c7e3072a1db440551e99152479e45587dea3cb0b7c17c51e38ab21c9a8f0c4eb238d477e09b831e911b2234360483d913620f28eec6f70e85476e086810b0dad476607583c48f471dcc3d151d790a621a43fd484d915621328eac8ab1129474e3b687ef063d474629091cf9072210e4558842a39b226c3f151cb8ace025c0da8188a39306cc04b8188a38f1bd48e2c1370a4546063629180a3870d7439351c18562098a8dfc55908d612328dec7012377167c8dcc899113621922fac6db0be946de3a58718a36b1bbc1b7831ca36713ac28451b186fe0d228c6c3db231946be16291ad8f7e46ae45187d2a3530d541a651a7897a16428d2c74f23470d6c39351a186a60ba4184519f817202f401841d383a2074c36b519d8dee164a8cdc4c1018146662af849290af228c42b51978abe125a8cac3b1232703a416d5191914620ba8c7c2ad0d3d463604484b708e516be2df85b70e4d169e2d785a70e4d462e36f81ff0bf9120e04483d5090612bc23951898d8e461e2b3918586c61c9a8c1c6c723030d748bfc5670e4d45f60ea826290db229c436517b8c5245928bcc103021a061a8bbc4dd09ca03028bac70322e71cbc8b8c89522df22ac454516d8dce1c128b5c6e90e0945a627e84ff0061459e1718367066945960ea82af042d458e2b584f10a71) (ReplayFast.packedGroup 6 0x90c229911aa62349049888f3784a21f343de803f1e6d4c6e0e2825324820a4c128887b25fe4af476a87c50d66011c76884471d914c6615c9317897e0302890d121223d4906149924104a14c561e3875ea627126433f80c10572415a988d021046640ea97ec1c50526099c97e8250a61f1cfc2cb530d8d6608d471e530b8e7e4c2615c838aa60f00ac083830b040d4c1620391810be94c0e6918726a1230ae40604d518096037413280a308ea05ec13381c505260e8c119823f1aa2423c0dd85af0b36423435984d7106620c4931925524760954303832f21224c0615c8384a2431acc354911b25aa448297fd08f0d661824846843b21154bf60e282930f9a49543ea82c50f7a010c79bc66f03d13cbe79b86b30c123ccc21d8f2e8efb21243b743c38efa409c1e18e091f030514784929d02863e0297dc7750d811eb61d2832d0e960e1a1e1c77d204e034c14980ad0f5a3a7c13483c3257b00fc0e090b7811a4a0c12847ada04e034c0c790b71e121eb485350c580fe099c0e087c88f5b036c041829300fe08cc94e90631f02099c0e0806304a249543d6929aa16f034c8538293046608fc83190c504ce070402182510f9a49543de87d503d20b142f590b68efb1df495e90a6a16f1acc85b52bd9d3e4af483180c904d208cc704803525494af60648269052600fc0e082510f9a49543de87d525794be64078394a5ef0f641eb86d6a5eb066c43450c785721cdc1c5477da18e38243be92f3828204f47c052f18fd61f7a969c0cf052600e413381c12593094445587cca18f02b40ba8f09218e429a95dc0dd0272041c1a68727075606ec3a68386a5731ef43e650c780d203740418293046608fc83190c504ce070402190c704a21f3492a87bd0faa07a416285eb01ae42de85b844721814ad6433859ea567032401f8273114d4a9604688ab0f114a8e2d685bb21ce127c8725257806e01ca924c0f31121490e9268420a45700d403948aba4c201ca3e4c2930f911f4614e87d0914f01ec921476b80f61daa452c065114d1efe06387be9147035c964489b81024ae2449c29525651d6e033875a91230a74107424f80fe093a447c0d1099d223624f92a291130a5c9524887894a4922441c06f25a5220624e92b490ff01ec95d487b8536495a039c06100e5054603e8150812301ec048425180fe09420a9c07d02a5055e03e81568843019c210408d80f6023222ec08108b9107e033841e884b019c212442380ce108a22dc08108b5117e040845e811f01ec047409380f6024a12ac07f04a91186040846090f3226c44648479136211a3f7c89b0fdd1d7e449875e90eb224c43a47bd91261ef2434c8a324551d664518758904f228c43d48119146209a407c811101d1ff640887fc8fd320443f447a590221e9206cc86901b1219e434886690a721a4429484990d2212241fc869107d0126443804890df221c437476991561da2402c805110521de402887890bf201442f4837900a20da40cc8051031217642e888090b7217443b481590fe216a3dbc87f0f6d1d76452875c8f77229440a479d914a1eea360c8910d811dbe44786c08ed3222436040d98f3a0362024c76f009100463b480108ec71d8c008475f8ebe00423aec75d00211d663ac8010a557063c95551c1810e47028dbc6d9236d469e2d691a688e7022423940a38106028a2fbc6db0bed0c3636f830ca2f701b48bd421780da085a131c08704c545f6043917c8bfb1b6c2fe45f98db617e22fdc6db0bf5145e36e851686171b7c185430f8dbe0c3a184c6df06111c6636c8718a3431b7c8d0516580da4592976c74d0e4d431e35486b3218e430496ac2b924d11eb6034849901820ae486384a109561eb23e4c7c904a14aae03e80f302a14a162ed8030830b1c9c362866a815b04f40564183830a1c940c147cb876e1c9a3e2c0650f9a1f143e5525f84d23aea925c2331d291f4603f833104aa1f4442e878d041e000c0464f27852e3c9a87bc0f102713c9e069839105851ffe82a843b0c1241323e1d28504a1094e13482671d2904f6035813c841f01fc0cc833104a502b6056820f216643dc86f91030ffe0a5492b823f087e1f0c89e47ff84ce08cc84247c38c1244e2107c20f200a427c86a8f950f6b01f40cc833101f20a840e282538ffe0952107c20f04a61ed414b807f038a0c5c7a38e75066209543e687cb112622943de87c30faa3e8c13480c9038a01941198f6d007e492c16281e90c7608fc7e74253852e42647f88f811d3e01fc0cc833101f209a412987ff8fa221743d781508f5b430421d90b8841f1eb410787b5862e3e3a107c20f062e3d1a107c1c500fe0a5c19882550f9a1f2c3e88893114a21743e187d50f5e1ed406b8317038a019414b8fa31f9608fc7e7843b041e18247e047b58662066414b92e7062e4bbc1198f591eda0e4495547ad9fe23e0407c819921320cc403f829702a21eb443f87cf04aa07041e1d0630466429a056c3c3015a38ac7d78143028241140ba8f268f2701f497640ad878602b47048f810f26050c813479382ea0504784477d82ea3c22056c3c300ca0a8418b8f471f2a376c7c7807d0332033c19881c504aa1f343e587d11126229442e877d0f261ed43ff87af015a12640aa853325aa3f349788f5907220dec394925f0b294bc60cc92ef80fa05d40a880f31dc5)) (q (ReplayFast.packedGroup 6 0xa5416287d70f7a498c96b860921c610d487080470bd607a2684cd091fe2405c0e280d7047e08cc80c8fe70d663cba684c07106651ece15c869e8f5b00ac10344d388a2012c12980d3031e0f0c0e28065052601fc2698799114a4a8412882650146159c2468435089a4562269d11b093a10fc888433384a60f0c056833309a602cc06d80e11c724a746ed80f901a6063c0e28065052601fc847879910d24a843ed87b304aa0cbc3d68385071e0b2435581b11c7e1674684508fa53a376c07c818f038a0a4c24f84a11c7638fc39f87ada6360e32269c0ad0786094c19984d319ae034c0c781c500ca0a4c03f87ad211e38e466b915b1bfe4576183817f03024c8a8adc499038a099c43d92410bfe19fc71f82b90d3e1cfc71d84a9229b10dc719508f99ae020c0e28065052601fc84687ad8f324a84128825504ce0cbc6ff817f03020c1c3d6508d893212742508e331c7e422e037909089a74a7402880d3031e0714149823f0466495c98a832f08a2020c06981c500ca0a4c03f908b2476134c3cc8869254220bc128826504ce028c84692ff22b5422e06982930f821f1c91b9255106e1f4c128826504ce028c847908d08ea1acc26b81ad0591134e8a6806901a60a4c91d84d3093a12848ae843f211545760e28267218a49041c7915d070d453624f84a9087e45328aec4d30d66457c39f915ca4af0714149800301f23db47e782670f8a09428adc47509a13cbe13392408d1721743454d098e7e38ea199c1c505260ccc12882671a123cba79bd15b070934261198d0886670ccc797cdc5027e4aea199c365047e08cc1998d099e0204fc09e8f6c86670a4c3e692632476071437987cf24721ef4069818f00ca01fc13392411e5e03cc09f92ab0086054c19981e90ebe0c7c2e284f725f51f0e33585cf0bba081a129c3c3038a0a4c12980cf1a123cdc3e18e8c9e6f342412983c3015a3cdc05980cf038a0a4c92b87c31d75495e92b80cf038a0a4c1d1929d264a1e14993826910fe4ca63389240a64f071473a819724cb03e49889314a4af071414992571d7609a4993926504a1495e067829307464c943bc932724ae3972993c779019e48aa992c1c524ca4c7612a9311865e0e1279bcd0904a60f0c0568f37019e071414993111d764c4e0e2806500fe0e8c94e81bb1cea166c0cb85bb0b5a3b44769849f0f321e5c950881504aa04dc19785850e520e1a79bc3c3038a094c05693111a123cdc75d5311819e0a4c3e1c07f04d200d43e14f37874606ec2b0818b0e3e0d5c1b08387070a0cb415c86f70b5a1d02684c253019e0f0c0568d09263a3bd481d93130166038479b9050a23f14cc0a94f37a53a3d6407c8197038a0194149807f1e6e099c810932504aa0cbc1c68385071e447c3cc87db26220b22992c7cf24aa48e494d8151093e1284197905320ae1cfc1c64f37838a0194149807f04a21f249209255071e1aac94d8f3707154c4e68480ad0786094c98e93131de94c8e98f8726a6274a747ac8083019e09ac989531f874a1c54196531381f2065c0e28065052601fc43d82510f9249043e79255071e48e494d815126260cbc05d8384a63b050409e8f58a6370cbc98ac15125120952988c2350d66415297ec32f02a11eb63d68726a4bf414488fc4a11e6f127c82b873f20a5342612980ad1a1203746c2817b02fa3cdc22081ba9e6f05f40bd83ab0e4d342606e83a3037615840ba817b027a34240a08d23088117ce2f982489d931b7c36c832c9a133424220c5bd0e4d094e1e181c5052611041298e8d1be209a4064931084a73cdc06b80c91b6e3b442238ec904a63aea74ac8250841094e0e282930466094c74a8251008e1f343de81e90bd6412e11f8ed49e6f0714149807f209636dc13487c924820e3c79b8e211bfe08d471e86b3248e38e2825d04b25fa08dc88f911b0876497c986d15910f5447e92f81c524821acc88f52fd838a0a4c12992411d763cdc83e504b84661ffe11f931a88830f0c14984411be21ffc05380d720a2111c229843b2096415482683c71aa31824921923a8fff40ec0e28233047e408482a826710f649043ff86b320a111061e180ad0882035c6a88e391c4203741d19244a2b70ae43a04d5181ae0374056808300963544119823722b6099405193232629456e034887b09a610ec8acd11f0c1244426a8c0d7263a035c6a88267263d35460bd80dd074606ec025823f00d2035c041887b09a6137c14380a289a745643048607229a4c648ad444181ba02b41e1844102ea371497e8dff00a6354413280a31c4211d40bd8cd701ba0e8c0dd85af1c72134c95dc13d1bb5134e2cd8065052601fc0cb85ad1c76127c434882f261a134a6a8c17b19ae03740e2807f0f9249041c781bb1c424c342d78e38888303740568083078601a40258441046608dc6a8826501464aec991c4df03760eac8c0866aa57708dc119829325c205f40bd82331b0a4aea98ac23322354b860e2807f25c2446a3b2c3c70eca48ea970d11f1f46065c21f91110c12448624e88a49aa307148909240888335441218441089a4b84133907ca5c30714032829300fe09443e681751e3a41f4888910b01e6010c98a4d5181ba071414983a3047e35440dd817510f609449208f2f0f9a4bfc02187bd03ca0bd49705321878e10823ffc23f0ffd4c7e228908ca63b) (q (ReplayFast.packedGroup 6 0x8f497090c105560e9c1c590eb037612642c690ff2221430687782529c7738ec813c2391bcd38ee1d98f0901d2071411c81bb26060aac09e8ddb032e16b471d849f22213e06761875f21093c064488f0101e61d7c72e4f099c7208e488d425384a638247848f81204d0f761ef83dd0dad3c261298e09015a3c2406890c101d2429c831c3b324893c2685382531c1202b49798f0902ea3a7c831803504da4a92919c07f053a48ca995c3610611499e03f829d0662499a994d25504a948be91792d6a64f490c96b52e7a5ce440a1d8c3b907621c9a992c12f0aca0622991c3a9263f3614393531d818e3aea98dc3a7037615848cac18b06c6465298cc87910a214e298ad03b01aa446a87cd29d21f14c0e71592491b894c062768538a5ff023433c808e827703f409d52fb8d961c6296ac23921b14b2624f8868a57b0aac1c243ad875a1c9a95dd297011d3c069248f00a5730ab416d52b18d2e1d0292bcddb1c424a748af8dc5065e03cc98a524b9b6e1d7c1168dfea457099416d519b8b9e17d28afc2ab22bb0e841c25121831e065c7ac511d874e0aac0bd83850272041c1a651118536071403f80650f324a8498e50ff8336447287ecde721f708e4804427184e21f4287cc23925cd43be88181c5112203cc78e50eb80d6030285bc199031e411284fc5630e4d418e116906284a7094c853507785564b3a819c1c104a24ae40f44fb98d3e3d1e2ea866a9e2b0f1c20f4253847202b6056825321dd3ade25488a49c2f20143e34d0980d64b52129c0ad04a643623ffd2d7001e1082217c4c1085d1b0625e842c898b0ae48cd43c38b9e19aa199c5d50c65094e05690090786071414a833304d20944950878d019201fc03280ad04a6063c7dc87990f8a024c0208e212216111c88d84c524810cce0569009015a3aec12980ad066638840a281431e3a4a747d144d3838a01fc22a843f08a245648889121223510be39f87b28667036c26980ad815a0ccc217909f21aa1b0481987ff1e2a385a3ffceb7213e0a6c81980c70ebe08cc83b475f84da4af2360d0d5038a0a6c75b83a30d82385c06280350f8a09b483b8d09053601cc3bc9237264a48ec05b80bb01661d7a3e6d32521d11f1601a80c5216d1b061d190d505363adc0718233037641dc13692bd019616ec87d442f866602b41e182950d8210bc7fe8e85038a1f34776929d1e8e1f140a18de68f8b034c7fe81c5052a3a14134825104663f9c01f87c5047e40623e6c0d3007a1f32217c42f0ffe3e3e0a281431e224a747c7508b85c20cd23ffc295038a1ffc01a8fb88fff051472e929d028639d2217c0d30ffe3aac2178e14a097120404747ffa09643ac3ff908aa1d7412c01981c5031e01f406981a3052a019409f87ff1b6e371413492bd008209446ff8e3124aa0c1c28a929b025e009422180ef211a38e23ffc7ff01a609a40e2829504a24a843c6932901251ffe92580d303be1ffa845cdb71bb600f494e8dc4a097071406982951f7236dc92581c5052a099c12887c520953ee606987cd84d242da360c3c3052a0ccc3608ffd1d0a071413480c904a21f349308fb92456379a7dcc233257a3f9a360c3c3052a019419980ad04a63aac81780c90d8238547dc83a300fa065c9238eab006a439484592aea1d31de4039508b89324a8c250849f21d64c3c8734fb9827a3e3a360c0c9085f0a54119906d037e09cc01f808d0f121e343de92630fb607a496b82c50c7608fc87443c39fe20f0c84c43338d820ccc70b842f1e2a40ca7cac2f70fc220241c94f15828a050c78a929d1f29342611a90fc885f04f40ba8f9502823c52199c6c1066638542178f11253a3e3c0ba8143205d10be09e81411f1d0a16142872686671b0487c9257211643e40698d09015a0ccc87f929d028610bc2278fce885f4a7421782671eda05fc0c08307263e4c0a217c1c50526094443d87cd0c1249847e08073085e00ec7dc508ba116037436092b124ae422c06e92b11a1202b419980c3038a43fc94e81431a46457c8ae8f6ca563094c7f0508b8d8243e484592579bce46be0a28eed253a050c7a3508ba1f2342405683332116005c0288139028a050c771508b81a6071484590ff253a050c8af82351ed9457e149826700724b22845d0ff253a422c0a18fcea1174a740c780d3038a0194149807f0106050c7e586b3248209940518475211e126424e84a11f82422c7e8515b8db21c9a87fc145028604f477150f98d82094c6f38fe102ea3bb4871c13d02823d1a360c4510d81438614a86070d5246bc96b4f2f8c1221ea684c3c31fe11b0605686c1213e43ec041806901b63424802807d21aa0a6c0e2823f21fa3cbc819818f01aa1d7c4524f2f81b6012c11f90fd21aa0a6c0e2900500d2020c1d181bb02ea166c09e8f151f2a03cc0cb9315065e1d7c43d923b04ca1f1c051883708ea342426686a7260243fa684c4990942030415c90fe8ebf181c30490ff263243e2360c0ad1a12426487280d71ffa01f414a80650096036c0348083047e08cc874906d0d663cbc13280a308ea1b04817818f0ebe423e43492b08ebf126425080c1057243aa360c1bf0d66035c7fe807d052a01941d181bb02ea166c09e8f1109ae3e3c0798043106620c441a81970ebe498c3d487db02a24b5c0a982c905c61bcc30184f722ce1ff43604f2f837e) (ReplayFast.packedGroup 6 0x94e2b0818c841f3b5c3088eca8303041409c41558d4e181434440ad84ce070492040a5815a029484c92d51c2a05547c7902e82ab43640aa83b301d235bc0dd817f82f205dc2204155a5aa38547fe80e9076606ec2d690e7033616ec87280d10b7a15849518f11006e01f4032815503160d5c8af90df05424aba0aacd6f11210296056825302aa030c05280cd01a2031410790511d1a40ec7f081c504e205fc94e8f5882ff060469e87b5208a0aac1d0823b20aa05fc39387150b720b6c3ab82650e6e21ec303905684e33f843af8ef52492411409c915f020e0d5c1a6420f841e418c804906304e205d475d4271a0c6134c75d90ef010601ac15583a71a1241dc0dd817b071616fc3a086c30b5d083e768813d1f9605040ba8f32814b02b487e80a504a602b41078271050638840aa8253015a08bc11e843b0f821d9498e8f2e8ecb0554061843b015a08f4129817f03020aac8ac887b04ca4c8c16d42838472408411c80f9047608b471e87651bfd09c614d81c508a23712107c0a502aa02b498a820f0472035471c40a582aa09c40528de702ea421474280cb202d02961388283014a421471040a584e24a74052427185064024141827108a23882138c28302aa02b405282710fa122460bd872684e3447413847d1a1820a0e0569027027a02940aa80c320c602b2052c155015a029406a8f08814b02b41418155014a094c14d81c5015a1f4444882ab074e49947d148919c4208f421f87c08fa33c2406583b3018606ec2b085bd0fa208e46db47d1847205ec66b87268507083c81d4271a236032c75d420f847237c20aac283041e05548d78fe082ab083c1418253015a224413881550fa24a7414d81c500fe448471881431f463f3411d8fcf1dda3b8c4524e318536071403f903b047610dc75b47d1a53a0aac8908e3102863e8c1d091110fa21cfc7e884ab1c7538c671f85a90966165c39f9057095610dc8264155815a094c141820f04e222440aa929d216e07140328e3124ce38cc0a18fcd1ddb12a471d4155841e02b4129828304e205544484ee38c1238ee21b8fc08f9f17749424155a53a12cc85b829b038a38c419882550f9e48e42d481551c5714cc2c847d18b521e4e25985968b6f00e4039427184e222442db929d055644843e881431f4638ac3c947d185561f4471d45b791224a7413882ab0536071489085b71c7e050c3c98fa29c7f0aac71dd03b0f270e8488845b785561e4c0a18fa30b6e0e8439f838a8f27126489082ab1eb2497c07c903b07420e242cc832f0f2509c613888909b1f187c31286d684e34a7413847c589aa19c42674271a16e07140328e3124ce09c418b8e2a84e3071471890b700ca499c24c8d8f071e38cc0a18fcb0b6e12741568fc10f8a037c1388e748f8b01bc06080830f8a39d2719c3171eb138c682281431f5d363e14d81c500ca0cc4933825509321f3c91c880306f61ca42cc853302a91e4e2998792912304f43af47d1a0a2127c829475f8ebe3d640a28ee28ebf05040a18ef4841f0a0c129829b015a083c8718eed201205d41168e850ebe3f9a3e2d22b0fa1083e05682530506083c44882ab074e05e40bb838b0f8a03a41d381bb0e9a4c7a3e2c20f074e0aac14d80e902ea0714989922b0f8922466c79103038a224407880f902723e8a6c7c29b02ea363c14d81c5112203e494e8e750ebe08b47b645b79f9612847e8420f81d2083c7198e3b05560e9c0dd838b0b6e38c271dd0ef1c67083c3e6c3b301d24912107c0e9041e1f3415583a703760e2c2b08e31a32a134c155808321d612642c690ff05564442269c4d31f451f3610790ee89a7050478e420f81d20ecc10781bb05560a6c09e84d31dc600dc3e644d3832e050479985ad2222127c79a420f8536071410784d31b1f08b47c044d3845a3c02107c3b301d20a6c0e28065041e134c6c781bb02fa05ec22044d38536071403283310332499c12a84990f9e48e418b84d29c573f2c24f8fcc89a7020c060806b25dd083e07482ad037605f40bd820f1b1e1102107c19924ce083c0798f3309423ce2141c253053607140568e3b09a6379c6f88dc51c42379c846829b031e43e4715924b05560e840c0911119ae12641418e3f09564532141c2ab01da3ee416d873705061c9a3b2c29b038a019403f8437088638cc7188609008e1d9287dc5650e4d42367108e3921f238ac14d908d01be492a846c29b031e492c1d0829b038a019403f8083211a4a6c3cc9255245a0944132823b25724b5c71e86071c7d43e63da9021a53a376a6e2cdf1031e371409f925726053cbe746902120aa41341368f2e9d6f415482690530c12066c75b47c1853607148ac910324760cc499487c089a702b412984d321f541f62b380a289a708e414d903b031e134a71dc253053602b471d907d225e421612980ad045e08e4229843b02ea44e487c9084a27303a415583a705b60994986507d81d2071483e8de726060e9c922507da1f603a411c90ef05560e9c0dd85b7232a01a404191769c7702b4129829b1c7641f4897c1751b6e1d7c6ff822d1c4141f60568239045e094c14d81751d761d7c83e508585363b0c842913d007e09b4819887b0bd618248978435227138ee05682531c76388405682531c76402405682531c7603a495290ef05564c6a952c0ad04a638ec074829b0106)))) (q (q (ReplayFast.packedGroup 6 0x5747718a5311d201f4040807b1e3a3db47424f3985620e2a474ca530ab611fc52c86d90e66297c03e807f0e4e1d443a988e9145226340c5815d12b7256c1b483390ffa22cc93c89f091d319cc47480a11e713c762ad816b0e6601f4040807f1e3a11ac2a985511ffa1b4433282b3211b130434f4fc181c2139a79ac0a1051d3c4607080a29c7315bc2d04a3b85d20d3223fca5308fe19bc51d49b18af6150223fc47f0e66297c8b58897112a20ec427916f1c7228a479a8f11136242345098fc1139e173c86f846b09d20f0c33282b30d3e12d428483e7237d3f067e090e4a11b01f40408de70a7e273c27490e4a0a313ec28b4eb786d20ce271ccf1d1d6e02048b58897109e01f423f90e7139e379c5098559113e219c41d87f700fe38e405090ef20a242344ad50ef8ab202840ae818aa1bf156437185cf08d6153486f8664a1cf1ccc52f807d01023f0483b8a130aae102c28b50e58822145a871c35903fe0c3a86fc67b0ad21cb282bc2df06de0c7a82ac3590e4d3bd61ac830a8a1f10442fd447f822211fc5148ef51426437c493850f12b6415445fc7f9239a46aa287c561117e01e403e807b00fe0d5c28789cf0dba1c9c52986710ce619bc4d888e920ae28ea287c73314be1b8c03e80811bce13b442891cd113220f417e87030a1e077c31c85e907ce17f451d50df9dea284c088812d216e273a831c25b23513bd623f8a2902221ccc52f86e31dea13a427d89cf0a1620e441f916f24b6227c380905512b6418c39786a114a53bd623f8a290aaa044477a854d1eda294a77ac5550e66297c371856913e23bd4456873121be256c1b4898d0eaa470c03e807f0dbe1b7449389cf05c213ac19d850b107a1fe286fc73314be15a43718ef5115a418c39850858b9e1992831c3650aaa1ccc52f835702ba0d2436487270eaa0dbc4c64ef58b1215543f087f720aa256c0ae8ef4a0ab1ccc52f904580fa49aa7e7c1b7077d3bd645f807906ae3bd41a4834d056203047d791cb031226c404a8fce9deb0b74174905488ff418c4e781111dea044423f9063139e421485b8a130b3e15a48b588970fee20ec28586bf208943662ac846b0a99411603e807f208914f62ad853ca10b1ccc52f84e90a1627c441d85732109418e23f873314be418c27d8fc11426213c2b7908590c6167a831c47f02221ccc52f86e30aca04b44938705112e227c3f088672356167c4ad85690ade284c29ec15d0a9d11fe23f89cf02221ccc52f86e300fa02048318701112e22543f0884f22de421429e873114260d9409689272356256c1ab815d06920b7417c508588fe273c4278fc10fc204443998a5f0ad215bc50985570a9e04b40ae89272356256a831c73314be418c84250c18ba600c2842c73314be1b8c382889522de1cb43538a52a0ef15bc29e4fc180fa020427484fb1f8111fe2618111216e284c83b8863107614441f3847f237e26c283bc111216e284c8429076a16f01f40408de709da42668fe8850a10b0444842895b0e66297c371921300fa01fc3fb883b0a16423635f833aa10b156c2ce81a30e66297c371835702ba0624028870502221ccc52f86e3117e01e444b8895107645bc28585110e6213a41b2855306920404177803108ce11fc4d850778e66297c2d090638ae627c2822c55b067641142a7505385620e2277ac86310ca20ec44c850b0d6e1c12776c1ad0b491cce5298f391dea28ec7768a530e3a22fc03c807d010201ec33988e901421ccc509846b078612547428259080210540ad80308e673bd451d8eed0e661fec42987f9239a1c7403e808120a614fc6f386bf139e104428b8111025a415282bc5cf01421c7c12d866b051a39fc234820503ea056401847339dea1ccc51d505585f2249a826c12b0a2d38fe2e985d100611cce776874d1452415444f8867209a1ccc509856914a6167c26184c91362101c8df47339dda4134399873514a61c6c03e807f20a619cc33788e91476173c36b866705ba096c71f504da09a284c82b889720a9415e776874d145201f4427929513e14156776874b22d62962829ceed0e9a28a4529871f0e3a01f404084e90a7e2144427883d10c619c4339866f136223a451d80a120a2273c20889f1092e15ac261859ea0a3142c284811107ce063424b81a309861692826ceed0e3a22fc03c904d0da23c444d8846b0cd6199415986970182025c2708492a09b3bb4529871d1eda1532822c15d12b540be27d854ca04f1b342a650218db61c9a71cc07d00fe0d541af8e389f9f19e44744fcb86aa1c9a7e0c53f14253ee694083949f5f06d40604f8f825a0c327c0c6db23093db62358f398ce226c279ac07d010215542ae8f349ddb3bb42b38f1c9e6b284c6f389ce9e5f0d941ca4f1d93623c463388a529e1311ac36286649e03096c3334eed9dda28ec77ac66f14a53bb636d87271dc70d8c75bc8e90ce6294a71fc33b12b538f62e785f69c77096c1a34e3992b6249c719c2e1067538c616983bc9c431cf41a44e15a52a37c44284dff83460efa6f8c8990e09379e276853e9b8b0ac41a1838c9adf0194411924f245a494400492d69a7b020425388689a13020c06e80c08fa3159c8e4835d0182020c0c447c18ab2154a3dac3cd0ecb10843afd2c700e516be25e8547036a1642269c0eb259910ee01d8283819e01ca138c5d50cc9) (q (ReplayFast.packedGroup 6 0x14e2835c36301420a2a834c3fd081e00c2832c01725bd41761b783949e8f02240438f469fc71be47c8c7530e313d060528083010e0b4c0fb82889d6b07dc1874ea5a45e01ca4b1d0dd1d7e09a487a40a5814a258a751c839118f210c29140a5814a14bc4634a378112021c97448c7918e28da749c64d0be9029646380a5146f4cdc47a4a2386b20c22506c2731d49236e0bc83b0814b1d4c052835d0db2236c8bf88e49353044428549a586ba123e3a9915a814b0dc43a98a37262a02240418087010a288c2b48e71141a1bdc09b8719089e112405289a9091e2692738c089010a156c2a849a99d2639dc23b8e70934b26a42b589a49d2711e423e8fba94470dc43a98a230dee3a4a247c567091d288e1b89315017202dc1c68597144528de05b8027042e3a8c37c87189447021c042900d220e0cc409b8f90941b28dc5068573144528de2b5857b146d3abe09b8fa69d4702dc0138651042d123e0448083089e11242474e978ea63a4e32d87189293022404189489d1f1dbc41f85089a7b20fc3b749db8ace124a4d7c89722d5239633c89ae918f4cd446348cb8112021c1e148c7918e232a46bc1ff0bed232e46b82e30dd2232a469c55526a1232e04480870e0a225c47288d31196222c2e1866a9197022404284e909da1f0446f48c79196020c042835d03160444096916b118e225c3f091aa9197158c3e5c8e511a50dc619589db06e2232c99c83250f96159446382e311ae047469e47cb864a231c17186e90f96235c08e88fe8f970c9436e835d0f963f924a4c4df09252396044808711c923fe93782f891cb19d41e188e491970dc4465832b13b64cf40ef894902220c1c47f8e8185be49d417d494986b6020c043808503060ecc14543718656276c1b889489cfb0d740418085269d252619289489a7b49d417c494991fe0b7c041808506ba45ac44b87e105f2044408e818b0aca25221b8d3150106021c042832506ba3f941d983a31cfa3a04192835d1fca0ecc1d18e7d016e02240418079010e009c7478d3d06e23a4c1398e69062e3a5a749cf8b062e424a1b8c229042e089c1b84d3d8106021c86882731d4d0dc62ff819906e20dd469e8eab1cd23a8c7578db300c6226c0678ea90c523ac43548e929a7b17fc139803f1f16384c86a8063018a1ed4869862921ae34f48744e93894e1a3442e87989d1f0c941ae8fe507660e8c73e838f016e02240418087004e3a4c834905d1eca3a3c836906503320dc41148217044e018c064906f0bfe37e444d906b0c5241c43548d3d24b93a4e1328089002a021c01393429cfb09940448083002a021c0138e7d06623ad49a18e929d0339fc7a08ff51ff20c5c1398fe904363f8a73ec2650112005404380271d024d0c73e535386ea1fca75ac26d04ce3ad283ac8970fc249da740c083010a09b41338e809d273a4c1349074a6a30224042858b0aa14d3e2b081b7031126be04480870cee26ba82ed0691eca0c5c82e534d89da142a9a5c089010a155c99f4a1d8dea477a4edc96905c60d740418025002a021419289331fca0edc4ed818b025e1b7439349db8aca156c4ed8a1d269313b408e93478a164d1617c93258fd221027f2c083004a00540429325030539f60418087010a39f47f182691fc94d0e1e18206a683020c043828aa67f13ec2a9533d86ba4cee041808705194cbe1af932ea6730d6c041808726614cde3398a66a66b02240438673078619dc522533386ce0dd44cd47b589461ed24d7c3c3135d4cc6169828aa65f07dc14653298dd24ca2996c3370fee1fb28e9d1d3115d4c7e98f831ea6530c7c991c705263f1dd445050558dbe415298ec56f0a754c6e978831ea3e71ba4171836723e54c560128138939f0d6c4e74963919619cc4b1531380aa028a986c71b260707640ed86d6a57f128c1e68425257e1182979c0ed09cd4bbe03281bf0eb14b8625383cd0c22109296ac081094a21a2966c2a1034249420f2c1bf03c94ab602892a581be09f405152a38dd61cba947c0e9018109ee153827b250b073c131526785560e9c1c248a991522252932d139018202141a6525f88f211dc72c5257a5da0e2a925cfb922d549261ab8726a48b49f429d522b81d6037472f43239f8e3f243038f7e86370c6c35c8322a43b14dc22d51af84d246ba8fec057025d46be0469283251d46563148216a2bf1d443935159816606ea8a6d2390f16023a89ed2ad09a144e604382b1018144be0859174a2431d743bd511d80b600c2888c74d0e81440e16b835b01320a2a87fc2930382099c12850fd8956181421050f98d560b22877c34305620e12873c3432381439606f80a29edb47344054f1d877e05e43934ee386ea48726ffc5670142063252fd16f0e5929661b28dfe945315cc93c8a138b4227c643388b0939f0b4c1e2498d83ee0c22474c55d0e4d1cce20385f488ff23a4509873314be01f4040847f145215bc83b8851108e27c4493c4f1238d11fe23f8a5911d2284c771898d0ea60d743998a5f00fa02040db852b13e2273c376857b1bce42dc429811d1162249c398832706ca0efa771c47f14b21ccc52f807d01023b8c514852b13e2273c37684eb0af6379c428884723893b8e3998a5f14a701f4040895b8ade41dc4278863240523a623f8a590ab63b8c36c87270ea626343a88a290e66297c03e807f12b6) (ReplayFast.packedGroup 6 0x4f8e1db83af0e4d4ace139829525664f8c1c787890f7a079417a832ca7c709cc04653e185820e629efc22d0bed4f763a587268b73156424945b38b6616e29edc07f038a1d729ecc0c7011d4f5e2fa93d58da2145a9e9c609052a034c6b784250016003c9b645b98b721c9a9e8c069003e004c36f86dd025e32fa1dac27301210eb61da83aca79f19f41b792a2a79b21043f482fca79702ec3aa874d07154f260e288a4a4770a6c91d48a9915249fa9e3c01f00261b7c36e812ea4df49bc8d553c5a76228aa9e1c5cf0bf54f0644b93bf8fc247920e3c1c9038e1da29dec7730e014eee2e685f6a7171b7c9c547bf80fa1efa31ac7e105f918c631a86cb0c614ee605881baa76f002c21253b58e0e1dcc8d953ad8dc61cb29d5c46b0cc94e3e0508496a7070e8c0dd5381837e4db290bc369242d45861ab83889ea70f3422d4ea391e224bc0f18a469beb04fc2d04db981621d6e0dd93a68633196c3ad813706321d6c0a081431b72130c037806913c614b422b89bd07ce16848f685108eb70c648b080b1037636e4261806f00d21d6c0a2852d08ae4e0c1f3938f0dea13ac751850c8eb7034405e806f00da01ac7ae8f5f1eae3d3c2cb849d0c121d6c3b28df525ad1d9600780050ec937d615182a11ec21cfc7a94319a2c202c40dd8db9098601bc03580690632377c6e693ab271e14b422b938307ce13ac03580691bc201bc6ec806d1b9e182405e8ddf0b2e1bd49c085230c6618d442485c30e7e1dbc1888dd68633458405881bb1b72130c037806d00d204dc4bd89e3271e14b422b8df51bee37a46f783e72756182418b831927024eb46f651b78dee46da6e1c3571b854ece1fa87bb0ef54ec63378a24a74f01ac03493a6a75f0d7487d539b8ef2206c20f51618cb61d4c6dc84c300de01a4296845707ce0cac38c86e10df24eac9cd9161270218248945381939a27bc275813727013e5616f8f94a5534aa416253ada61618d29d5c0bd275537d60588069035a06ec6fa53ab8dee165a9d3cef1274e36fc0358069275304fc6ea53a780d63bc40348deaa74b007c0098361025d3bc67788143028a3b7a778cef102823d429d1cddd027e371a9d0c143207d454e058835d0375372603580691bbe37d409f8dc89b7336e405e8597274601ac8a993a527423abc4f753a59b7202f42cb852d00d21b64058806b003e004c38a93a51bbe3f4c273832b03763d740a28ee7271604ba9d2cdb9017a165c2968069003e004c9d393a5064e04bc09b8dc9137a047448853a5817a165c0588069003e004c0dd8df5027e4e946e453a78162007c009814102860cac0dd8ef9274b0ca40975161816201b40358069003e004c7068f850282050c8558f0d205604bc19381baa2a702f405d806f00da17fc34f90cda2a6432c85e86052199454e8b091530c0e45528b0c6090c2245829d1c717089e448a52fca5f10c14e86037806d273f1be4199539b80de44529cbc731256b4ad4458539586de47dc9c8c3931bff203c4594dcb86c637fa6e1c55b02ba061a6dcd397272a4dfc37b871721a20ca4037806d00d2007c0098dcb035a24749cd852d025e4e0c6e18db9023a4e446e4873f0c694e6e036806b00d2373c9c6c13713c5372e37b937f0e2e43449cb9395065201b4034801f002624049cd898b0a5a04bc9c1938d1b8701bc034801f002604bc9c1811d1b8618246e5539ba6fe0ca437b871721a224049cb939500de01b4034801f002618d4296812f270604746e48dbb0e7e36e60358069003e004c0979383023a36e418b8dc0a72f1bdc9bf871721a20ca42969396a72b4dfc38b83290dee43442969395272f4e5c9cd539d8fc20be29cdc06d00d224344e289770b460b7c431886b0fc2203c17b839903be0aec1225397803e004c09780b1037601bc036939b023a3bcc77d8eef0c124e5a9cdc911123a13ac2d19399a6ea471a9cac01f00264dfc194852d025e1bdc38b90d100de01b49ca9397a7221a4431a539580de01b40358143028a3b6c77086091dd14e4e0a181451dc94e46513898b124a27340d682df023a168c17c91cd10c94e3e4f181ad12f54e3608e8dbaa7170d848bf538986fe0d441e053878fce219c2d14945928a047447d53858ab61c9a9c1c9c5035a25da9c0c523239f473c284537f8dee196c8db503980de01ac0348e1f9f42387c0a19038a6fb01ac034937b9f4a388c0a1903ca6f301bc03693778b9a18ca9bac84310c14dce2759371239e471a9b8c11d241d4dbe33086630c594db614a88a4a6d71d6c96b5369a3e20e529b3c1bf26cb0a8c96b5363899e4d864558832a6bf126c23b845b07e6205c415535d8baa19b29adc0b503754d6634985d50c594d5e24491af87aa11ca0a8c54722e90036198826926ae0544001800d235d4d5e3d7923925421e2c127800501194d561ab917ea6a314dc0ab51af852646ba9a7c063033e1e629a3c3a3075e0d1a9a1c3e30dad4cf62a4918ca66f016428a8416a66b042409c52e9835a3ee438352df8372138c2e0527586c6062412980ff22e9306e60d8675195148be91787faa4bb053c19b522f90a614ea8adc3510e4d435e37d8740a1ab1b9438046b98eaa468a35bc6b70d724d1a869c5610b8143461958f90a12706240c38051014541c623584949d271734749506f8e3a1194249412785da049c186506d8ade))) (q (ReplayFast.packedGroup 6 0x55ee8fa95799eda0be29bfc32926fd55de16d8244aaeb0064015812eaae704b40c654efa9de148aa44c4d929114c5e03793168a0b00bc282533f8aca057499f557182ba549a0b7c16f0e4d55be2b585a0a9e313c42b594f1252955b61ee842caad704dc5fb5345823a4d12ab4c1870312559e028812eaa0f00bca83556585be4d22ab1c0b50b2d55862648b1aa97304dc90781ad2971557e2648eeca2e745cc382555d8dce3852aadc0bf056655663a785910e8d555e9cc859eaaab1bec3a1555381d606eaaa8d4ef22c5553e088830caa9b07fc2fc554b89e215ac8e35549843618ca79cc34d1e720d22a5ec11d297953d60a794f4aa8f04749a65545842618ca409c75910260fd2aa1c5690e8955060d68398a4431ba491093e88ec748e43b151bba3761c12a9fc18703160374051531d89da4c72a9ec2010bf954ee2039508aa730b7c374831caa6f12cc231848caa6b12e42cb401d810a0074a92550780561414a835533aa3a0d1aa98c57326e554be25c84bb296d54b6a968b490ad62d02a96c5730ade2ce2a94c06900de02c405e9528aa570efc11683c0aa53139c22b552786ae544aa92c3490696021ca8e5523810a021c1a55521815e06ec7f2551f816a1642a8ec2ef05e200c2a8dc0850106062aa8cc5d303b9545e0dd8188a94b5294a85551586fe0efaa89c187031603740dd551185661d0aa87c3e50061543632f86d6aa171d3c1bf8744aa1319642fa55078db60bbc2e986d6aa0b06cc1e05391a7221cbaa81c57b2759540636d9354a9ff520c1b79390a9fb044447f54fb829e14faa7cc6510e3153de3288fe2a9eb068c0c354f384ea52c2a78c851108e471aa77c84710a152de3a594b6a93715bca4d54ed86de49e2631c57b0ade318a209c563013a104c24b54eb85be23faa74c22f2101539e0888634a9cb15ec62e54e38da60d1aa70d1b90e09537e2e981f10bed53762788ab4a9b71db438154d987160d1a7cac36f1f2952ee15d94baa9af13ac62d521b8ace486aa6ac85d1045534e08e850aa9a3047431a54cf85be222c90954cd823a1adaa65c137159d532636186c50c59531e42d8822a98b15cc39654c385be1bcc3b450c18bfa17dc20a90c0a4230d9490854c1a96209d41c9547389d651cc8f254bf83c649ee93d916aa4e30b7c93854bda68a4dc2a5dc1a3073152e642087a5028d52de37b8740a96b2afca59c1e329630b7c17b54298ab60d5ca14534387c24d0aa57c6c70e4d52b625d80c0a9570b7ca53547585760a1a35bc6b728e952a633a8b56a94f077c17b54a58d9e46c28ffc57323fd528e1f691b2a5f34be445954a187aa510a93dc2df24f551461ad94508c6b18d4382549f824a00c2a4ec6a50725526e2b98c54a09b158c209904ca9331b8c6f8549786ce492aa4ac74b2871524e1b7924aa92329a4515857313ed38ce0a78e32a91f00b400d812ea91b00ac8ba548b85be0beaa44c4e10181457e36c915ea90f4a643825485823a488aa41c6ef06de1cbaa40c0eb031151fe3a78740a3cf479c845547d86d249fc8ea908aa42b46ac90a927e87c70f8c1ea85f4a8f7076c0e785f6a1ab18fc86a4e93880e3a4aa37c5cd28dd51e633e863f0fe551de31c8706a8eb1c1444b92098fc220ec9045473a64a142aa38c1df07ce17eaa37c64f0c5951b693d8706a8d7192c2e69464a8d31bac33e872ca8cf15ac9b954658df218b2612c56f0ae6309231ac635112d518e2bd8c5ea8c33db41cc545f81ae423aa2ec84d10c1516e3618726a8b308d41de545785ae0a3aa2ace3323ce49daa29c36917315146169828ea89f193c2fb544d8812125aa25d3c122d5512620a82050bf5511e33e92a2a88b1824912544383f617eaa20c7f722cd50fe0fd85fca87b07ec2fb491f923e19bc494543b8ca618c2a1cc6f70e8950de63a866f18d550d616a828ea4134824285542b81ae489a9b1c0d126c549d62b09274801b0a5c0064ee38dde3b8a919c19924654c1e07e9306914f032445347c980fe1f229afc3c926bd43e606b90f8a59b0194966415589560552451c4a11145501e3739406a80b020ca0243b5807e0ed29edc06527b54d460cd9350a0e31564838504b807207924d8c0cb20950a7627889b0849f0a74127488d81aa2232444c0d31111221e0338886a807156ca1553e78aae500a9ecc5bd27cd00f601e93d8a71f159c9c749498abe25228cac2b7232950ce1b791f6a1c70c94871487f818a21fa8d8c3512361505e1749416a3bb1d2c8ee517d855e45f2a18c053040d50bea128956a85b18449b5542b82ba1542a14c15d284f153c36a834ca84b01f403f8e32a8471304a10c2b30181507e264859ea83b068c16983c08ee71dcc8b6541b8cb64342a0cc1b721a5500e0ae9402a82f0d4c1a354158da618caa09c0cf26d5504617483530691503e1338f26a6d71d949b5540d89821cfc2ca540b8e9a1d12a04c6410c7e2e52a03c4eb0a4905460868150a80b01a406d84c4a80713ec2a754018bb200c2912c6e3244a1cb29ffc38d07160d441a653fd821a152c8ba53fb808e17ac1fa53f9897215242ca53f78bb611a433253f5839a085a9f9c25b050d4fc603e80f9032e48c29f7d24f083d4d963089364a0fb02c4009907ca7db159c0c653eb8ac6145a9f4c4ed0a111dde3bb872ca7cf0edc9dc53df84764f7a9f2c8671019) (q (ReplayFast.packedGroup 6 0x3540a553c5a762289cb228f770c22183c4e28a2f0dce1c0444b806b0dfa591c32c93c4ac8f3f6c39d87391f6a3f64188851911154ec64e28531145e1b9c3808895108645bc05e806f00da194c318867b27621b3436786fb1466165ca4195d526a61fcc4c28a0912aa0d942ab854d06a219841a353b19456194c9bc93b0ac8b271451786e70e022254421889d10de01bc0358fc71f42149411d844f0d763e4c7e18a2b0d56184a9cfc95527ce28229c6c6530c654c8e25485829eef01ac034806d1b9e345c4e28a2f0dce02f42988f7926463ddc0a28f851e9e16449ec91530aae1c9a7bbc06b00de01b47bf84a9138a28bc29880691b9e1b9c45e805f264600dc0a28f4f27720e8c1d98f7b1eee06840678297255d4c8e036806b1db64c8c096891ca64727149918a2ea2434484039532385be4c8c19049c580da01ac00f8013273e4e3429689c52c8a0ca448e812f023a3b6ab22d38d00da01ac7bc939fa71a196c0368069273e2474194824703ee01b40348249017602c4037806b1f523e843048a272b0a0b6a9cfc2f50a5a247400f8013138a04bc08e806f00da01ac7748ee10c124e7c513564385c60d9c18e4e3b86aa38eab20cf0104b6538a87cc29921f154563a79514abfb0284afe55e18ab65782a0cc75528314fce1aa93f2876b03241da54398e9650e2af6c55b2bd958661a99618a56703149594f1d86ba3c72921c61124864d92a30d461235558fe16b82cf018158ae3a685552c554d169b882e1268950e637b8741057250e2b1ec36322bd26361af898c8d3b1bec34e8742ac7717d4a6f9068ac730d7c39356378dce484ab1ac0eb24d158ce3578398ac6306e4b164fb99f721c0a474c74d11d158be156928eac5b0e04060562b8b161702a8ac3512a2955e6abc960e91af173446b5457812a515aa8bc0850106545ab14c08301121252b13c0850112154aafcc085010602bcafc56258d9a1b3c087401d86ae02dc1c5801cac47036c05144038ba2100c2fa400d81920032b10c145027e374a313c6270dad582e1ae81b704a554960738248a75313ec27f917499031594b05803098c706340c480ff23f9309e02c812e97cb318c6138c80974f2e9c5f24ef180620564a924deba1063afc13690dc9b7f3bc46f593a91b7d587e1338392a19f0214043834ca0cf1c7c0c64a0da19e2834833548da91a098aa8bc0af2a2d585e0449616ac3b1e4c2a855ed82b657b2153c2a7055a199ab0dc2a704c526c602089b0ac330ba4185561787aa00c21f0c3e108e542762e7909c8fc71f8c17b56158fee222c29a8336ac2754d42a956118dde415a5d3c367174d583e1b48394a9af56dca6b8c38ac1b52c49789056ac1704940ac9526a63f1b8c98f920696df0dbc5b7560982121b5aa50c0b3071145ce091803095cb0bac1768030959f2b9456d856b159d4276a5086669eef427428f8f7698b71b8c8b947778dc61dda5b7c37516dd309e2b98c5a984b3094613528b86d21cc49458338ac0f04b418756059466287c2b58a00ac0715a49124c318142276a613cc270af630c25b2c37516c958063f788ae8207040408186d6abff053ca7851ff823a47faafec567092957ee2ad854cabf306ec0c155f792aa15cc4a555f5a0ea49faa50c5cf0cd612ec0fd94a0abe70da4a2355f1812a062293acfaf0182025493a55ed8a06153aa50c3630bee0a1c327918ea84f0dd457c464d86c6173c12d86670c9a52840ae855b284e4c2c1a554a1abda528293ec36f24f957b612d95e786c602840fd828c8c9b173c12d86670cd612ec04495e52bce1b3caf6864cabdf26d43388a628c9b528436d825b0b9e19ac33384bb2bca579c36780890ace51248358469234a5474326918eabdb57941b1815d0ab6509c1a584c5085e19363269378a943096c2e7866b0cce12eca508472abd70df406055e98ac21ae2af3c08906c646a41a3815d06fa030401184732a020ea483555e586c6025416b828aabc70dbc3f955c3804a570a5acc63d0c822d62af0c15d0aa5577e0b18f38abbb02cc1c555db83be0902aecc56106ae4bb2aebc47726c557562bd95c4aba71ba438055d189da13ac62c55cf8eaa4152a3bc89f28ed5736155838aab970dbc1c955c986ca492aae3c4ed09d62ef2ae2c4f12389570e00a812f2a35570657981e316bd56fe37692010e5956f619383beab7715a4a0c54ef89e253ba922c6ed0af613c4922872cab730d5c8afc56122bd537627694dcab6f13b42788c2caa230e0ca888346ab6b138c26d80c0935313a44d451b9834646e2ad9c365265156c62248244a803175ca0055458bb25512ad7c15d069156b61ff8516ab571bb409b9433240348042914e158dce46c40a78e14a93349e4a4c88aeab53231c44a55a7835a04dc7a855a583de07f401855a3885618caad0c38b05720ad4318527d8ade4c7493e91f6ab3f4a1c267559d90221e12a67c6e9299d566e4218894a9df1bd409b94ee8edf1bd416f876eab3354140605597a5e20be2acac4f129df53bc29d55938f2e20542c055918dda13c42bd92450e61563e41d920e853b15ec14e927d2865563604e93ecab170b7cac4c11d05f1561e0a781869427284c39847ad80ae1eb2ac2c32b29ed560e0159568ab0304440a351cf87da473c8e34a5f94be1682abfc56f0ae63162972c56f25c955f6a1991e92961) (ReplayFast.packedGroup 6 0x1b0c1e888ff06ba1b8437d8705113e219c44a87eb112e18541b2873b0b3e168406a889d10861fac42787f70fc2017c16f831d063e24944f7895909e2458c94a91ab24ee422c29081c7079a128c021829b27e124960a1806f00d238d43088e44913b277c16f91de8c2b185400f91750e9e1b84382889f10ce225442188970fc216840d1889d1296249c4a8489d8d8646ac088872720fa060a30ac74f0dc21c1444f8867283a16821e8c74f079e0c8c26586e10d861b3c17394a5029e0f4430a915b0aca270470a89bc8c2b1c1444b883b109e47e49b889de879f0c8c26583cf113a185247fc55b238522763a786e106ba2084361813713be52149d789bc90431b0c9c246bd85c20cda30ac32309961b84366891d0c2a280435e95f705c223fc088811d0ab626f440ec517080a102c4cf867513cd200e44f90d48c2b0f3c28d82e70ae6132c48e83230dc21b2c366916d112e1f8441d86bd12d60b8493b91ab1116077c088855b0c2a27748d983e70bca17ec52646bd923a15a41e8c6cd0a790f3e2b4832305ce132c36683cf123a0f442b986bba2da225c41d87e126e227742ab86138c26044430ac517080a102c4dc86751499184e8d585718a7a25aa27cce9500210f462658323079e280448e85690d9a0b7c99483750a7a57da1e7c32309960f4416f86fb13de1d3c3948569071e1b84037806b0e0a4ca444b889d112a0d943f0886f0fd61d1c190867b041a082c1e786bd0ae2171430189e70cb23f1a1e7c1a11176017c35d857109520f3c20f881d1042200c40a837b0b0e46ac93b84f900861d722b8c6e10c26147631f89f687a31bec19182e709961b842b585710c2a284416f916d265222543f5832107a213ac28e89cc87a30a844218525038e1da41e893268c2b132c19186e10c2a1c1444a87eb1086149416f83210d7b183ca67461585ce15ac26586ff0d761afc28c86150a3a14c230ac6e1017a45b4994889d06ca21bcaac867b0c2618fc50a451d8e9e1b0c4e2432385ce1b0c4888a2b0e9e0c8c2b589170a3a13ac4e2890c8a3b24441918a2b099615a43a786e10e0a225c44e889510de1fac09b851d0df62494370832106361af41b287470cf6185431f89288a3b210c37085250df6249403586110c1e18246fb43239456132c488806f00da01ac191851d026e3dfa757c4eb0a4114762658a2b064624443708705112a1fac75786bf0a3a0c82757c6e1099624443828a33912a210c8e343238df6249448886e100d60c8c308860f0c121c0444b8895146637deb238659123d28ce28e83150ed10c8e37d89250dc201bc036806b14661ce409b852706462124a3b4a3380de01ac5194a2b85ce244405e806f00d6165c49a8573145628ce09b8fc494570b9c48889350ae602f42cb84cb00da01ac5158f85026e2442515c6e100de01b451789251456147451986390c6219ec3bb4a3380d6194c7ec4a2f8c225112515d21f062e56a48b644cb85ce132c497891106321bdc2b98934944f28bc5314a0991161fb419049e38cde291a265c4cb130b14c400f801306321bdc387891d025e4e9c8a989558ab6123a48ec2e72c0a15cc2b789de899714b4265473d8836107491844cb93fa247409b82e705be2304283838f017a01b4035805f14c6255437d8a5713c628244c285910e7a14cc5128a2b083a28cc7c4820d0c12289c7ed8549089e196411a823b1e9a3f5c5238f751f36066426581e3245128ce036806b0c0a18447c3844f089246fc7c18a2f899226d2515c06f00da01ac7e48323089e08ec7e186ab1f25289e03580690c2218246f18fd11fb6113c2248fd71f7e00ec9af4a2580de01b40358fb71ef618447d64a098e9e0b7c37086cd0ad215ac3a38a1906ca0dfc2ab854f063e25940a7932c93c71bec52b874f14c604dc3618739130a15ac50c89c58aae470a4c2c06f00da01ac7c28fc50c123f6422784490cb208d47e98f7109923a8c9c789b492ab27f409b82e70dc21b3405e806f00da165c53688bd0dfa194c318867b0e5a56fc45784f10fde286418f85570a9e0dd40ae8964923b27f417380bd00d624742cb88bd1d5d2476361874f123a158c8e1491d8df6295c53182e7017a02c4037806d00d626d427384c9222642a47d283170c22441439d9126917b29b42b989fc85cf0b9c4f14771827e0e5235ac6530d2218c227ac141027e37da188c2e10ed10b9e09b806d05ce18e403784f5144e18c433d89c50a6228bc3738705112a210c05e831089eb271451782e70c7e28aa188c3110df628cc2cb95d518b60dd49cf431180da0b9c31c806f06650b9e4e28a2f0dce1c04450880f113e1e8c44a8843112e21b47bb806b00d214c49d88a2704165914307861108364f1427a86bf05ba0c4416f82e305ce148c3f9891d12aa15a4519950b06a6261435a8dd50292378411a954e8d6b22f4035805f0d6a43a48908037007617bc5128659025a3ba235ac0cf019a0e5a27ad3b1144e591420d8f770c22183c10589c50a6228bc3738701113e1e8c44e8771112e1f84436888b09d213d42788a090aae5934b279653019e1ad45155653917a01ac02f90e9224200dc01d82fb0bde247451296518cb207fc7b9564f917a01bc034805f098659248749121007617bc51286590816115a874c03925de43a2b26c06b00d205246f081112c97112428b564981a2))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c4008522952f0b7c1958a97026e565c82b4ee99dd23be42978aa89df318e455288d714e646dca988ab29dd314b455148d78c72235c5588329236e2acc77487510ea62aa454b836f154a3bce0d68a289dd318e446b8ab11dce2aac19487190df22ab431d8aae9dcf0ca40ff8ee706121c7c97d85f69dcf1b4c2fb4e9586a60c3246bc8d7155a18fc55748d78c72235c5558641155d391625c84729c6b0dd45c84e218b9e513a70ac4710a9937de19595851bbf45941214dc980b6585a519c4871f8128ae377960c93831844303911693730a54a0949a586ae0d24364935492ab0214075923c912305f4448492580c24aba48bc0d7058a134441b87dc91f7128c1e6841e83b7098c0ed8664917b0eac1cf8726916b05140a18edc8ec7196471e45758cb2173ca1e41cb8b9e199a0e4c9251011069e0d381c90cb214820e4c1a705f60b9c058806d0aea07244bd81bb035a40e482090230c1227bc9bc8520839315d40e581c90e9e1d8c9d3853122a6168e36e90fa8aeb02f40e485750e9e0bec0d381cb13fa22d43a285910ec62444374916b112e0d742ad87e10b46252c0ae83490d92456a2d1c55b06ba02c4036806924de49dc08e81df137a09141d982d30b4606342029312916b27f4488806d00d20e8440ec6e9137249c23b1c1c90e9e007c009812f278e4eba2bac32d0397069c48881c905f60b9c037806d06321d2c2b487450e8222f429689bd023a196c8db81cb0aea3bec7798eef0c121a444f745758e9615a43a281ad12f60e6cab2895513bd072e0589382834f1bd40e482fb05ce02ec02f81a706321d2c2b485750ad61d141b28137134a22d448b88bd0a5a243427589c1070a23ec40e82e30fda222c3fb883b241e46cc08d811507960cdc19a815303961d8a4e0c2fb016228aa4d2c1370e960bec18c85690e8a0d94173856b0dea0b7c18f87ed0fc220ec9b888bd0a5a27048f282fb0e960c642b48745016226944a28a2baa1606ec6e149a58ab602ec19789a5070924d61ae895491571124123481d8e9e1d14a85836511f60b8c18f480186ca550a0d3c1c90e5214c40d386bb8e9e132e36e93ae86f74c14a9441a7826e0b9c058806d00d601a40dd832d274e132c7a88dd51ef2044428a82df035a069c0d58f9f132600ec99486bb05420dec45588008d771b9c93745a38dfe49bc298811120a1072635d82e70392207449a857322da225442185a30d7e471a508c67b124d1aee16f86bb0b470724173881d017a165c037806b00d2168a493c06f00da50ea2d1d16d112a45bc93c83770ae61ddc44f88670f461fac37381370642377c7e28a2f09564dacb2481ab0b451aee0e486bb1039178e14d826f0bc640ca35dd16d112a210c37386ff017a165c09b853114221aec48e8927143d284627484fb123a148a40ec1c9122220740888a012782481a4e2c5d51e0120760e48a01017a165c40e82e7142a46e4903481d8dfe247429884fb0aae207245ec01f002614b409741c9839227f448888bd023a14b44de48bd839227f44888a0105f60b9c45e8e9705ce0724500891113fa0cac45ec2df12f62614abd41c985ce072449789350ae60c620e4c9c505f60b9c037806d00d61bd416f813703920c642b9852d13ba13ac08e93711dbe3b8476d88390e2e1da42e1860f0c6629720e4c13705be271405e859705ce01bc036806b00d2008c53688bd0a6224ec5088a151f4e377c7c28fc51dce0dd40e483b30232259420284491f324f9c2398fd9019e3f3430487b4942b01ac6e48a151df2050c7734a15828205147ae4a1185ce02c403581bb132637240d68ef902823d724e2c2e7003e004c09789c50a5a22f24e2c01f002604bc28a80bd0b2e0b9c18c8a6d03931bb4497806f00da01ac16f81371f0a3f147de83c712760dd44b293e7143213c4aea95bf108a12ac92181c9111524ee37691d324f11d6e36a834886471b3c366815d0a7a0d5c71042fb85f624ec4fe83230162007c009852d0e1e04bc3ad493b86460bec49d82e7016201ac4e281bb065a569a4e2c32305f624ec17380b100d606ec0d681370e1e3d4249dc2e713260c6437b89970ae625ea17dc32305f6240437f86e1065a0b7ca7e8db88c6b14f449d42fb8dc20b9c17d87051142203c37f832300da01a40d6839905760cb46dc81112bb618d24dcc1df04890bee17d856905ce1b348b588970fee24442b5891713720d9c29e88fa937314f42ad88fb0a9e0b8c92e499f81ae0e624c2c36f12f50bee19182fb0e5202c40dd86ff017a01ac0348597065a0f3a17dc6ff06460cb46dc82fb0dc20444a75891085f70c8c05881bb0dfe0b9c05e832d05f6265c2cb81ad207d0bee1738323016206ec17d43d18ab655c217dc6e10dfe1c1444a88430fd6225c3f0832d00d640e49d3811109960f4439c82fa92a30574279c35706910bee16f8137238e0bec7d5832109e624a625581bf2485132e03595a712010f460358069079f3e9c9d08e248647132c1e783d1064624a45008a1f09e228cc8b6461388b21992191c0bd07a2165c19184cb0d9a26142ab8929140245b444b87e10c2524a626583cf0eee19ec03684cb0dfe0f4437e806f287524963fb86bc913b1bfc29847c193a619bc4e3452193ee19bc4f343d1817a0f4429085908c2b11ac3e045218e9e1b0c47f43d189960b9c191874f079e) (ReplayFast.packedGroup 6 0x27fe2b092ec933718f43208a54932b02dc1c692c492df0e8c1b84933926650ca4b4c6d10cd5055e0ab80b900523d1c216495d8e3a1c7ca8b493f84da09a477f490586a2433a0abcf47120a28ec05b80270c72085c502838502ae25a449f895d065246dc4b7836f2201055e4828a051e8e055c03889ff13362652502ca3b1e8127fe7a380b7004e085c4828a3b262a055c038838f070a28144cd8367149636d43048fad026e27fa525c90503fe56624cdc0b7004e085c05786391335281605b8905071e3d1c013821702ae01c4057863914b6266e1948247049207dc16d497f8112021c9ae49538d9e1b4c316490582ae24144a7ca670cde232c5254939a06e050c7ce491582823c62482c6391bf602dc0418025002a02147048fe503060d5c088812f070a4d2c6d99331120a245449c8a0512de0b8c1b391ab0dea04dc98d4915922a009409c894f12a60dbc7024915804a04e41b4897f1236381448a497f8dde46ac70887df02861fac82b4905816e0e146d98905127e266c17091ab25e225fa6d9cdb3292925fe3778375063e04dc4bf4e098c7237ec7044e1185c255e2704c0af0a5e06ea6fdc0b7010e021486892c50d9e1bdc9ff4db580c202240418079010e021484b8fed1d3642cc7bd90b120c20704062803501f20f348904db381724d2c29585909b5f36cc6fd8daf04ce36d26fdc26904da37ea0abc8cb02ad381609b857b1f6527ce113863282af055c4f98a4b0cde299a700c37f05a602926f2c0b7014a0e126edc6cf282936c643b87c693e7020c01280850c720a7c37b91b721a20ca4297852d207241f40c149eb9c9a17ac72c468f8b2e15542a9429f9e8e0a7a0abcf4713d6055c14fc0b701721a7c04480870cd1055e05b8027042e0224043872902ae27cc7008e091c22128c1e68605053e1a3c43e924f084127ce3948089004a021c30489f3027204dc6e88ddb1bc60a6c25183cd0d1e535487e49f38c1227ca0abc1570c1227cc3048089004a021c09c81371ba2376c25183cd200210820abc0b7004e085c01281570272373a0abc0b7004e085c0448e09079a128c0418db1010a37940438e010e52019c05c80f9032e4fbc706873f1c0a0cc491985910a66055ca09c7b1105a1182919c5a91c16032c91953ef810a37940cb80891c120f34251851f0a6e161c9f78858a7ab0224043866aa66302e42cc52c58106021c71880a506b64cc2718c087010a37e2709c35b1c610dc6043808506e237e61a8834a9477021c04283531475221e44392c526a136ce6d98df904e6384a4fdc6fb0baa504a4f5cf4727aa00944fd81391bb204dc4f549fb804a18ec09c8dd9026e27eaaccca4b0c76299a9eac025027227cc09b8dd885e700bc01682f2a353158c20893d50a1d119e1b1959888c70ffc2338494859f0b3cb1f95b508c646620afc5cf005a096c1788f01078646a425d815f08e559861af81f7050d597e1b481c92c1d5976232848cacb712ec3d956598db21b7436f8b5f023a3132b2bc1df049559562328664aca71b2439180870106433c14580a4ac9f12ec2a64b5196b22d4431f8b52ac9b15242c8564781a2033c6bc52c1a58218bab22c4b90982199292cc6e924b252c2accd63f2b3151dea3b8b54ac6b19bc621562f985219bc6155623852a4b5ab10ccdd2c1b08d46674c0dac1a30343388c96ac1b19d43378c0eac0b127c9b155f78912105aaedc5c5298530ee61e866f187556a6074828eab4f19c426a55978cde19c45fc557188f24d8aab2c6db0db21b74624cc43189a18ec624554f827200ac10b55438cde32aa71ace35193553ae36d86dd29d653f631f8641187d53ae36d86dd294b310431e8c46a90b044439087232a3551de3378b5ea8eb1c8436380b92c4e1642a27c5d50ccd51168568fa9062e4422a1dc5d50d22199aa16c36722ce0e4c1269474a1f71b741b190faa83b0dfc1de54138d2218b29f3c4c12c5d4f1e34894b6a78b11aca0153c1865a090a9d9c6fb0d2218ba9d8c6db11214ebe0cb818f1b9940d606880cd20694eb603080cf05261e5a9d0c357069a0c04178812ea73f15bc9d651bd8dce15ac8de520189d61bb493c857324014e76392828a8097012cb1151d1a36613ac8e8538386ea0b8c19a535f8aca145a996c087056658d2993c7230e42061a880d1010c124282981c295249b18247e45001a49a48ea5efc07f00fa40025b5cbdf06ea2daa97dc4ab28594b6e01d83c908fa4ecc957c0c500e549de3a7962d0e8924ce6ff905c86670ccc34f48f5949623d40f189328fb306c43db87d8a4df03e40a9525d8d2a0974333524386ba062291ed30304c548a625c8549235d47e698191c0a3bf18249b551d3879a128c2104dbd85c60cda45ac8b52c4236f28dcc07f00fa39fa8a9ce531c9a431472841db83b619a288bc13f1ca9435640c878ea0fb0134097503981c606ea7e8c4b707b610b27e6c60726ce1f1c43b86429f9335bc2108fc18016003c4524fbd8ce61a227cdc06300ca0c827ccc5550b16153a7bbc11d27393dd606792a900e53dc615b93f48ee71dcc8d94aad8bd249ea54bc05b25b6081a46bc8d714e62a5c5588aaf0c7e2ab431c8641155617342fb8f4d83be49ea77dc49b09a13ba602d8206952f2a9477488d714e614b455184eb023a04dc16f86f5152e0be455987df1df31bdc3a587eb1086)) (q (ReplayFast.packedGroup 6 0x392c73291951c9e0c5c72b82b923aa0302961c3171c9d18ae016862b0859381608491651ca201fc492462b827a391c01580bf093212f425884bf042e398472f8e651c9e067cb46843f1b5a381421e8e628c4f5a04727462390464bec6d64423803e0094061968d018212d472f42d78c4618ac36b41098056338414882d70c4e399410b84231c8e041c084845e88470094148801f0c4e399401582d7042e1a4c06085ff2586396c05580771b5a04dc0a184231caa392c412821b0f0655e472653519cbe48ac07392d1ace2392a961c2d72586189c73252c380564652313c62705ad1a3e00f802501ce4b42313c2992d0918869a88e5c88bf188431342d79c9e0a6c72882a11cae0b5c1a194130546399422f8e6108c31cfc34785030b31117e727829b1ca20a8c73286611cba0a8472b82d706863924197801f2586397c05580f10a6e4d443d8882d08c2117c1e6925f2d4b10c472d42d79c9e0a5472980250522504c1508e57003e030414d8e510056470416b8384a827393c1508e5705225a941c682a31cca12ec72e84bf1cb60f342608e61053639441508e57015603c419783431c9214dca099350ad4b0a8c34b8e64a5870a8c73284b52585543639d950cacf71d043658664a32306548c848058c0e0a8c96b87c7106e2014b3d44a7894212ac2538e5f1cb639740448882ad4717fc31488811cb55a86304823f1cc55a7e1569268ad3b394403f8267244d5a3606880d52d195a6e21f8dacad3301fc04096911ca15a5e11f9116ad2b425c6d65693889e398a702c2a31c095a463308e5cad1f034c067968d9c96208c6d6567f853259fab45c4371cb55a2625584a12cce396ab43c51f08455a16b408e52ad0742c4731568184423952b3fc6a9059159f601d84311cb159ee1518499097a12c425b868d1cc2397c72e80d1250e15dc26a567981a22492b3bc4bf085959ce07490eaa82b126c1e4845c93d739641e389ea8457088c1158e5302aa398a411c8231c13089c72a4823904610fc72d4d5181ae1acc70448239c9e425c7318609089639641e38d511cc212a42108823245a48ec72894151caa08e4b398e52a82b425c7318451087e397ca0a8e5aaceb08ec72a56738566021c0718069265a397caa780c0a35b1aac06b8291056a0ac47278e512636393491d91ad26c14db603f81c526d9517e355945eac1304e40839608ace3050c6d6566f87424c2ab36c143298d59ae28f94c6acd3206c8bd91651cb617fc2115191893e4642b33c4371cbd1a3e39f86610d1e16628aed15d1ca9599672a821b1c99598e98a8e4cabef01a407280c0ab33064c14b8868a5870a5414d8e53258639428ead22b093a126c24f84a11cb639747308e6523aa3f4288ed2f72239354603480e30896396421f84511cb6397c1e3849d08aa398c0ab94150982030414882b3056e39446a88e4eaa9f0a5406b84c10976398472e8081093a019caa7924f21324942aa7c3cd08aa10843048e6290fb019c72980d7007201cc3bc887d1c9e0a549978e65098212ec7308e5d25aa42660cf819b2132391a43ece5301ae00e40398779103621f42ff90b31cca130425d8e611cba23ec28f954f1c8d21f695b8e5d097621f4732557981c648ac6d694d58072514aa63c1391c8d514e0688072a6bb4d742105415889639641e38e6502aa1a9c729822f13d54fd672982391ca94fbe06b86b309a94f2630492d6a6c3099c162487d90fa22024f5c60513d643f49aed4c70c854cd603f93c8a66339448778e48a6374c6c997c0d71c2f0a8c97d40098d52181c14a932f0012385a997c29500ca1e6442e86889c0b181c7528e04a63736b498ac2331ca94bc609e8e469f7b397c2ff82951d4a055c03882bb19c21e4424e84a1093e396c7328e6100de475407784c51f793a9600080091d494a1e040849b0f2147563148e4f19c247547dece571f7a48ce18b8e46a3ab12f4880c73f25d53ef609c9335020e363a70bc6891c2e4b5a43ec3c71cb205542248e6282ab1aac14c80d702aa0b14302849d220221f47de51018d560a6406b8155058a181443a86770c85055614c81550fa542ce729829901ae4bec72790b321a3086c72a50b39ca642cc731829901ae393401c80730ef205564138154a1670a6406b92fb1c9e42c61148e54a13306047245097847e3952830c1570d4e1aa472f8e530556220a793c611078e12ac21247d99e4e0e440c987d8867b0cf41b191c0a0af0d8c04a818ca003514c5eb4ba1950a400433b903696d72dac1b38ba0a06f2f641b38b9aa00319dc7f6c36f06ea2da2550c36f16d52a167f68a8506ea2a827f6c36f06ce2a525d3d3f504952dbe5b78ba69ecf34541368ce29cd73d9c13682671cd53d9e73382691ecd3f9606780d11f2d3ece33a8ab09ef7159c24b4f418ace123278cc0d126c2382277fc3c721f93bee6d58d9b0c22359a74dc05b082d384602a86db0dba0f54afb4e0988ee3bea702c2a30f2135866b086070c1236726b0cd690c0a35826fdd28709a136d627690990a712f0e5c28367177529165c58367178528f60968a3c82af232c0ab4a3d86c21594a8d499b83fe3882392c4c90b490d3e0448087010a0d2c1a787250daa154a0abcf4702ae266c522863f1479266e4cd81569b6745ac8ea916694cf020c043932e94ab020c04285652485292e2b184112c51) (q (ReplayFast.packedGroup 6 0x217472f90971cc61aa498a844713d5217e07390971cc6055c03486090c0a393c73282b724d12176704885d25e11ffe14a849d0c124fbc419924f24c61ffa42ec2952d1e425c73188231c96064421f8e5b093a4932412c00902711f3624e932088bf396c72788251c9a1f34732932f02aa117a412c29500ce5a3424c80092636399425d84c11cba398404083cd21324944927966b083d1f3615d80bf2a9e21f46d647999ca61accb478217039a075472680ad1ca11d86030808105321264a2f892524be00cc1e9919e8c5710c472c8fd1087a00ec72e8e632d02394c3598f188c47030c039400fa46e206c9b2800f21f9188626182952d1e01842ff8ea510d23ef42508e630c3239922c2c66101023972241d6751cc509566d6822b819a392cb478e532d1a397c3e68e54821303b4b4f400999c2002472d82551c92042c0868109095612a4251849d1cca398472e8e5f0cba1b5c39c85a927f1042624185851cc21884315822b1c9e002472d813d1c8e04243118e4b0322050c1cd8dad2d42445a311c4830c463994b4c85851cc2188431580091cb604f472380630212208c6d681350f29188e24185851cc2002472d822b1c9e1844310862b027a391c084839b0322188c72544838c5608ac72780091cb604f472387610f32399430883171cae0aac1588e531ca246b491d8e5f0f8e20949708f271cba120c72c479984561e623b0c22b1c9e04f4723885d0ec2399242ec2551c92161473085491cba14cc315822b1c9e002472d8611257d18ae09e81371c8d117eb4a8e62845704f4723822b1c96050c88b82271b5908ae11580bf0b0a398412a8e490b5a056c2c8422b84aa3924086810b0056338422f862b045636b40048e5b2d0242ca22fce6508be085a115c0090456396a39bc4c122011a3e25c964c8c571614730813d1c8e007c0128e5f09664182310c01f004a030cb4680c10966397a2c2c5851c9e04f4723819f0012396c28f81092d02394c72a968f044e086c6d68e4d007201cc3c18e05124a20942ff93b68b0b1614729885d027a391c310831722ba395a310c25502b239222c2c13d1c8e067c0048e5b0a3e16146d688231c964f4cb4b8e628b0f18441cd4585ad1e04f4723819f0012396c28f8109073618443048e651cc604f47238e5504aa39240858143062e392c38b8e5707460cb415c8385046a3a521cdcd6f1f82109212ac39b04a9108e727813d24650e6e3478e65027a391c00f8025055a108c1cd80c12bee03a496844858286392a230c3172cde395a1cdc68f1cca04f4723819700fa002472d80630212126425d84c10f3639747308825073509563478e65027a391c0cb807d0012396c03181091ca65a3c916879b104a095425d84c11cba39841cdc3cd0a3e107a12ace532d1e04f47238197021201f4031922d0f36217c94d92550c56393c72a83171cae221c3478e65029e00b400b801f004a118473086211ca2476c3158e4f038a002472d813d1c8e147c3478e65032e04240168ce10e521cdc2c385850a6614dc72e847304aa0cbc1c283a30736392c393859d090a397a310c0091cb604f4723814f0d1e399472988870c56393c18b8e571caa1184730851f2d1e065c084807d00c648b43cd885f25361ea407886210e52161c29b96908c430e34330832f0c411186012801f005a005c39f930b071a0e6ca8e8461069948b609e8e470c56393c18b8e57110e1a3c732814f0012396c0168017003e009425484a31cc2397439f866123b70e34a8e93fea32b10bc73048878d1e399431587999c9e04f4723876185721e62347c62b1c9e04f472381970012396c084861109561d8418b868f1cad217609e8e4705561e6618b8e568ec3002472d862b1c9e184409e8e4701e2007c012876101865a34b4780c11cbe394c18b84b3095e395c72a8e611cba0e8498888868ec3002472d84ab0c56393c308813d1c8e065c03e806302121e643cd922d104a4d940078137084918ae015862b0ec25a3c72982a98552085a3b0c62b232a04f4723819700fa002472d810910ba399472a8229044e398c6d686050ec12176315802b10b946560048e5b005612ac732885d856e085a315d683029e002472d813d1c8e007c01286390c560adc42e8499093a41869a880c090bb04f4004814f0c7218ac15b84230bfe04f4723819700fa002472d81091caa089c3b08dac8c5758944a9862d0da2043a004c13d1c8e018c0848ce10c5617fc8ca80091c9e18a430e8e651cc6476c724807d032e4bec3cc87db10ba418472b96811ca61aa4b3f836f0d19418609e8e4700c64654670862b0012393c8ed8e49032e042403e92fb0f32217430e8e630c5239942ff90610d114bee31580091c9e085400f802501865a3406084b11cbd476e085810d05ad002609e8e47026a009409e8e47062e395c084862b0bfe46540048dad0d1e395497d8e530742220c72f968d266a476c72852fb801236b48ca862b0bfe0424b4787919d4a1e428edd0ef1c9201f43c8468f85560ac47298e512d1e4cd2004c13d1c8e4bec704862b232a04f472388231c9606449b6868f1cbe5a342ff8ce11caa08e4119823f1ca639347319381001201f47328e490c4a187c8ed536d8bfe0aac10a82b11ca6393c728968f26d94bee72b83171c1338247275195ad36126409e8e47003e009401581432d12) (ReplayFast.packedGroup 6 0x4a240a945af8cea2fda2d1c37505c604dc98f45858a7a54d4af044b185be3ddcb1b44a7993619bc652448584b619aa241c46b0cd511861ab85a288bf07ec710444781a6208a211c35d07810f4624f80cb08f214dc0a987b1247220b43c5845b000e023a1cdc71d20cd095606a92c8838b0154b0b41558d3e12ec335400f81060d5c04e8ef0801712249894009904a391c2238dad090a002400780e91ca60a5c72b82931ca20a6473282951c9e02ac4128e470016396c0aa87792cd2147c39b8e6082ab003c0748e5300120a5472795792cc9002e00482931ca20a64732829522f6393a004c00f001247542238155001e03bc004800b2d15055600488251c8e003c05980ed094e397c732849f02aa398472784611ca905560058e5b088e36b42508e650c5218aa005c8251c8e003c223849d24564b42004c00b1c9e00244128e47001e030c05984471b5a01840a18e551c96086c1d1922b01d23934aee83851ca605540e28e6105ae0cb412a8229296e396c73195790a3e1acc3bc96692d390b5e1748e9484ab0714004800b1c9e055400788251c8e111c6d681431c9603a47298e550746577410d8e4d2456030c030832d045252dc731917b0d665a720e2c009001e209472384471b5a050c72580e91caa02cc1d18385245616b49858e6521660f448d38e5a82ab111c6d688251c8e395400780b30286392c1d1838501d248ac0cb819f1c9239841a0930b02aa09547324155801e48ac4128e47033e39840cb8e49088e36b4670862b0b5e0b5a005c00f104a391c2238dad0286392c915800b0ef2161c72c84b1026e0554b52400b8012111c6d688251c8e39540a18e4b0746003c0618061001612c4434400b80fe01f49984009904a391c72b92c32d0a20947238e57258620947238e57033a111c6d68061001e030c00588690ef2071472c839b006600e472681cd001e02cc05880af088e36b400482170bfe00c4b0b83d31cba226c72d439b904a391c72b819d088e36b4030800f0186002c43487790735071600784471b5a00242c3922b0389002e4128e471cae4b0c00784231c9648ac2238dad00fe39440058001018645942ff8e550452398c35980730ef21e0440d88270fb6216cb5182c90c8e3994a49868c8847111c6d688250286391a1cdc4471b5a188c0074155801e030c2238dad00c20e6c2418e5f0f2a0004a29400f8962117c2118e5b00de003c0aa8e4f052a111c6d6968f0012188472885851cb200ec49280811cba12dc89c885f1cad16163108e51010e117c2118e5b00de003c0aa8e4f052a111c6d6968f00c2161492880811cba12dc06082b31cca189c2ff8ea48c4f108c72d81551c9e10cc23f86071cc5188622f800f02aa393c14a84471b5a5a3c030807f24a216162238dad0b0a397c93085871cb2108cb5245878076514a2c2c4232d15117e2118e5b08623964b3384471b5a00ec05484231cb6003c0aa8e4f0936514c72e87790c423f42211c009084602a422f44b1801204d4a6344238846397c2238dad001e5a3c0aa8e4f052a120c9b5445f8272117a241c6092d25117e723800f02aa393c14a968f08be399425581370b0d117e2118e5f001e05547278295088e36b4b498609113639743308e51247648dc3bc843b08863962211c419001e05547278295088e36b4b47932f08be1274732936b0bfe108c7288087056603040358e470906161403081370f29120e0ce84b11cad108e0aa8e4f088e36b40078295093a5a3c9b585ff265e399400484231cae120ca6384b1833e4652241c1551c9e01fc24e84471b5a003c14a968f00c200243ca8137298d108e0aa842284ab42cc72d415582aa0abc72882b71cca003cb4790b11cc61aa486880ad1c99055603681551cbe48fc72e848304aa396a241c1551cbe01b425880c102ae10e4731425582aa397c03682551cc212cc06081572d2509560aa8e5f00da5a4c00784471b5a055c06084b51cca181414c909911350556036800f057642c4731815701821e642238dad1cc6003cb47800902aa396c31484bd096e39947308e5d042604e412a876082ab003c0aa86931cc909560cf8e46845700ec78c400f9ca6003c24141c5acda392a007c627001e055c30386091cca396c1569316801f111c6d681c500d601b40378e470456393c72d83171cae39541168e4d037e00e40398779103648dc00792d71cca02acb3796871cc10716313885d1cca111c6d682a3038a207c7288255247648dc3bc88051cb612ac9b54805888e36b4b3e8072838b0a8c0ab84471b5a02fc24c887d26d6396c44184bd096e397c7308e5d0d4e4a1c402819b034207147248e571ca20d0c13d81bf1c9921f6223825490bb055c2238dad02120ab472f80c12d1a126425f84bb0982396c72e8e61256e020492787b50072393410c8e4f0d2e111c6d68009259a395cb36838b074e392a411c29924a1111e9fa9315212e398c43e8e6502ae01a442e8e5f01ce111c25880c11c9a382484b8e630d520a44b4788231c96181c0df92d721c2498c13387d71ca222241588e5690fb425c731815700d2217472f80e7088e12c4060968f0576208c72582b30572395c1c8931522a5217e18b94c6888f217472f80e7212e398c0ab88231c9601a472d885f088e399425a80c1056e0acc15c8e4f1ca2395c91d92630fae503cb3144479cb6)))) (q (q (ReplayFast.packedGroup 6 0x3a56b168e94ace3199433582b324794f5e208856327ad174e2e981cd0bed54b623c887e9c4f41047d481431c4d2d0e04280c0967754b459d8b42acdf59bc75e80d71d6559be06480cb21e159b61338e90a8ff0e14a3f838c9d0b01ec0408e84acd7151425c83e0acd345a428b566786ea2db2b32c4f1176916662cc8590acc71d3434e545d8dae3e8e2818501006139b67a88f431f4639b47d3818f07a116662cc874d0e85416e25086ab09a9413e07483a705b540b682d904f0c2240b2721c5cf28ba462a70dc48509763c0270cce191c361aac7214e198d4e1aa470c564d8bba09643334e1da2ca199a48ac9151c39508e1aa825b05153ad61af8eb4a793021ca1152f580fa4bd291ac07d24694aa60df93c8969f033c954843a96772d3c2bd8b3aa9cb539464d5075a0ea1c02b1dc6dd213d58e61bf963786a20d1a8b8d16b22e2520ab13caeb0cde2bca4b4c08912d2589a862c0c92189517e250945e927f24fc0045617997232ec31d8cb2abab0e1ca8e8f38ab7b2bc4579863b15d502e605c846f0aa2154c26286d10cd956b6251911aab0f1d0c9f38744aaf301fc14992509d5301fc03d8ea8a7131d3c9c455658daa13f427f95a50c554be697c94469f673ecc60b867915d53ece33b8fb2aab719dc33a88d6aa9f12ec8d7553d84b207720e4c14f039154de643866f191d435686a8394aa6b19bc5eb5325a64a4d32a87c66f16a9475e8eb9076aa0b19bca4f54ada95a2e5a72bc3c71cad20065db866f17711ee64318809035a20048fa41e98eb21ee40f450378ade40da400c8010b4107260e48394a9d70d9c171924b027e4ca2a70c4bb08e5531e15c8388983319c43378c18a98b2dec33a8b96a95b19bc3388b78a93f19d45d7545d8d2a09c2917d22f1b79515e0f681f90061486690c934ca87f0d9c584542186ce36f2a0ec66f1649504e2e7940d8cae50f29fac6630dad4fc68b28217056e072a81bc369243d3fb67f69036820f041c09c53d389424d8a9dec37524f1324e5f28c92a58b1bb4a624e019c024b12231c55708c54eee1ae9504a75b01fc9d653b786ba515a9d9ca3d2a4100360cc800c9ea7128c7a94e4d8abe393272fc0691cbd4e6e25e92eaa57303b495c536d8ac656b292ec5d5276517662ec925ca6d7173ca845365a9d6559281ac0cf20694d5e01a92ae946712bc519401d8052007296fc55f25bd1a6e3a6869aa05f155c81751b980f646e2773c6571dcd3bc61ab8ef0a6a3018c9f853358dda5752998c3812ab54cbe06787b4a60f005c983401d802a0072990c5592a6d4b7e3aa92dea63f199433584bf28412e9e5d38248a40b015c902531b852a4f2298bc35706c6586a1d4c343016645d4a4680ff20ad0e761ce83a90e4d4c56095812528014c46203848ca503583c94092068a73167c29c84c308b23d0297dc573272d4bc61b39268a5c3104420185f50da2174c9af904d293d4b5e3f7831ca5a30d9450e52cd8b8a172c40952c986ba0b64961c1b307893a563a78e94a50f04dc94352bf8ade4e5a956c6f92776086c9bb528989d61b9c38294e1112e225441d8843241e04fc291528786ea0b8c49d526985c628726ffc6ed06d24a346ff87309c131964704525f8abe4bb2926c4ed269a14ec919c1112b0d48b6203922b8cb250fa752c6591d494876631828e900720fc40151f18a4a052c3d2884aa3d34ef49f451dbac8621ec8b35043a20245941a3493992723872714d0431f56050c71451d588d61c7433586690da21cd42a651ad8182469e2c7869728fd46563488270a31719ac3328e6b85661a7a732ce651cd639a28bdc0e90375458617983dca2bb082415d8242a2a704dc190514d84c2077288bd0231ef2050c7015101856a085a870c1371f393a5674a8744a1ab47c418e50d186fe3a54a8550b386ea2a4a858c74f06a2507284cc2e31115425e24e84d0a0f301041f990d5011d419e24186d10c29418683a92068ecf019c3b3500f86d249e27e7d05f20f20c5c7b44fc185b20f127dec66f17353e3e3378b989f1719bc6594f6582561454a874f3785721cfc79b8f650e7e0ae4260859902ba0e327b2c1892486458279bc55b0ac25032793c65923153c663a983592b791a6e37d858d0d361d02752c4070bf93a563a783bf077a4f9c3a14e65811639ac7b282731f15398e04582691419398618391fc884b12a428f84249cbf038c89c4e5d9e6e1d1272dc4af08e539661509678894b129490e4e57a8a612749cd4051831201440c34e5580ae014c0c5475f8ebe23ea52fc56f14bd394e2d0945d0a712d265a78b4129e22d22728c66b051a12ec9ab4ca797ca329a727c15d1b864ab49214e4d8d861ae2725c02f04c60acc9fb47679dfe12ac3b34e498082031c8a681529c8f096c1aa828c93d704a44f54e09ac76537c71f90692a793816a5891e9290536b61af8ae5061935be38e849699c319bc6484ae38e0e051c3d1889e8663442486e8331201d27ae10182d691372bcc57184c91561221e044806d056e52b2441c0890972030243ec4df232d217e7d28f1f0282388a42ecc070cea3212416c56b18ed2096338866f1809208eacb8c76903f315c2b98c7c900b31fcabf8c908f6319bc63647998eaa0d747e7476185364cd239bd2190a211a3636f96388c570d847c7462788e21992311c0d3244d18869c1926b04a2) (q (ReplayFast.packedGroup 6 0x26047af92471fa9260611d844f1f2d25960358069029637843d0823521320b5c4b2473d918201bc036806b00d2017c0a2813f035206946ec8dcf0416083439e89fc92d72b8c2b8495195c6295a47bc57115c627f409b863511ee06b4173895109be57ba4a8c9d70c6a23dc0d682e713fa13ac37881a30d6a15c405e80bb00d6007c009896b107245bc42185230ad2434c531874d14da1a7c2bd867d2be64a8c50c8eeb12ca0d94097830112a125ae90789fc91ef23dc173852f13ae27f409b898091ef166c2b881a7065214c2449c6d50a2d1ad6036806f0ae2224c32986310cf6376c31a80bb15c627f435a8a6d065a0e2c1b79483115e1fbc4238a1d266a0b8c50c896506a656ba461c1f70c55224e32988930c6a1ad4036806f0c6219ec8b88a009127194c4c3806d00de194c318867b0c6a23dc534899322e218d48b6889f0f461b9c05e80b100de01b403588c3026e0db44b589dd0a520b9c0dd8597035a052c7a78f571eba224ca43496b8ae21bfc196863506ce25ac1a9813722da2254421889710761b9c27585230ad214f44c28a1f02224fa416b81ff0bce2932534c06f0c6a45b4450880f112a210c3f586e70bfe02ec0358069071604dc50e8dd706363eb435f8523095226e41c948f78ca601b403786310cf6376c31a80bb07163754af18a690ce60d9c47b8e3b12d5375605d838b00d604dc7da4db983fe1d8a50ac2df2979278e1b3961f22cd26a631f8a38932f278c53149938da21b34037806d2719263e1b18f3492f70dbc5144977880e4daa1cbd3e5072d25163a69554922b236433b89e6919b07dc12048b784fa0b6a2b8c8b70c6a01bc0358069003e004c2b888cd0a0e04bc6df8db90b5a245449789fd023a3b7c78d851f1e41245603580690026007c283812f1b7e16d42de81a322d6225c3f0958b122204dc68e8edf23e649244a248cd8ae218d4037806d00d601a400f8013119a2454486812f117236fc0d1924710be26f48b6889711421f84407839523ca04dc1b681191f4237547bc849d1cb124562b888c6919b15c445b89d7118f14a40d34571916e18d405d806b00d225dc48a8571118e27741c588cc918f1b7c9d393a513fe14c22b8c98f122a01a40358571079e25ec4bb93a7022222dc29886e90b161c1491189df112a13ac09b88c6931f2454034806b12f625dc9d393a5022218d405d898f071624e24c7c36f130b0d943748367244625ac50f82e92b5d15c631a897b12ee24549d3811100d601a445b85690a62263c4c990d327961ba449c9223132e261450f83670ae126164bd806b00d224544bb93a7116e14c42b489930dd21c1444b883b0222434c9e58939241e26124cbc6e90e0a225c41d89a9274d264e48a8977116e14c49d393a50dbe16ca4c7c977122a4e9c45b85310ac24e9436f92ec92f722dc4bd898f03fe291a4c7c66f14c525ee48a88b70c6a02ec035806923420e144b283671271245645b897b13fa22dc4bb897b13ae24540888137034626060a3958f0f4125ee05881bb0ac20d8436f92ed122a058c0d1863501760e2ca088981026e2804940894a922b02c41b081bb0346586418585ad0b7a1b3c72e8635116e02ec1c2897b00d2260448a813706de29124c0c06b23e63e741b7896a92f701ac4fe896514da0da48704977816225dc29481ba92ef04b49d34973862e492a493c12d06c24d7c36a830a919b0dbc49c48b78cb618d405d80b100da01ac03491b7071614bc17381bb035a445c49c83171ea118d64c78977131e18d405d80b100da01a445b824905b607ecb4248b78c6a01b403482468e5b0d94036806b288918d64c78635132e2b8c4c9892712f61b9c381889f10ce225442188b70e5a26042c58e3709f6155c173941f034e25cc20288cc930325ec37395c51301262e205936a92ef1964b4249278c7e262c37d8926916f1cb44bb8993116e25ea4bbc52f063122de39686e722da225442188b705ce14a44bb84eb238922de37f872d0b364ee42cd88b7034e04b450a4e3785ce264c4bd86e70e06227c433941f12e6225c41d8977236646ec1f384c3237d1cb6396899315c70ca4508c52f034d1cb6396898b0ca6284235ac06f00da1ad2508c72d131618d44cb898780da4972493c06f00da18e43209377130d24069d586d121b123360968516916f166c298472d92f61b9431f8703112e20ec2b4872d05ce04dc45b852912ed22de31a89970e9a158445b89732946261c9b886db12020d8497648b78ac2137c2e0938b0346240408e8ae28e5b15a4338856b12e6260486c846b0da213ec335897723660f9c83886730cde23344c3827f0bf517262e492cc8c6b263c31a897b05ce1bb42b9831913261ddc35191ba8c6b25ec4c7852f13261b8c382889522de1cb44c7852f13261b8c382889522de22dc2b4857b130238dc4c5863514221cba31ac729017a02ec037806d0ca6249c19986cd06ea18d271bc57d0afe1ca405e80bb00da01ac03485ff0cfa18fca3c869f1c6e147c7ed8f891bc6112422782a11f7e5a1c7eb4e3780de01b403490bf22ae38dc1508449089e452c8a89687807659e2396d4690e5a19ec493898aad0b19bc4c35683880a4faaaf8c1b32be15a0636a8fa32cfb09841a6523d84b6418c1a586c90da61c9c8638f00868b1b5c1a2923ca1a30d441bf952321a159d657486791829) (ReplayFast.packedGroup 6 0x12a470340018c6a01bc036806b00023dfc07a81ad05ce017c254849d1f0a16a47c1405f80da01ac03480011b9e15c431a80f50352007c0d682e70a52051476d8e611ec600e40398783106e1de440d811b00be1b943828897107604543e28f82822b14a4037806d00d63dfc22784431f0e3df431f8f15241e274a07ac11b00be1b94382889f0f4601b403580690002373c0378f7f01623d3c0a381bb248e00dc2cd83eb1f05017e036806b00d200046e7806f1efe1ad4058805f08fe03d40908f4f112e227c0dd92470b5a20ec3d185291f063e140a389ef139a034424e8519006e04543b29121078e142207ac6b500da01ac03480011b9e01bc7bf8635023615c400f81ad035206940a282e71db614a473089ef139a3d8c8b686e709d600e444a922300e61fac42187790636148c42b836f2645000631a811b0d6a000407a81c7035a0b9c29489ef139a45b437384eb112a210ca0384a90a45071e35a80010c6a046c37f85710242227c3d18147022247cc196895905ae07dc0ff88e70cee28e2090c6b50242046a07ac0f50002046c058806f00d6071c0f281bb1eae26e48b592990c69079600080f5038e1ad431a811b0a5227bc4e6916d0dce225442194071372521a0e3c63502361ad40d481a50f220a8414a89ef0eda45b207ac0010c6a046c35a806f00d601a46ec81c7035a0b9c29489ef139a45b437384eb114222543d288430292148c08884a901e9071e08d86b502961e944508121a2da27ba07ac06b00d201bc6ec80010c6a02ec0588021034606b40d481a505ce3f243b082a1052a37446eb8dd3067a22dc12940018c6a046c35a8571017a02ec037806b00d21b94382889f0f4603d40d181ad05ce00046ec81490c2218240888de31bc2113c11d88b50d3e0e443a68dd7085e434a000c63501ea06b41738529034a06a40d1857102361b94382889710da01bc035801f028a00041728121007200ec0e38ee11cc23daa0e3c06b0c1e182424e841d057a17bc0e388d903f6279a090c2e70a52046c03580730ef61e0c3c3879d106e07ac97f812107d20794254841d145e28044ef858b2c56113c7ec41e58ae201bc035801f00263b84730812f1ed60bd40f243e985ce02c4037806b00260994051847509be0af47e1867309ad0b963728705112a210c91189bd083a15e429341eb823615c4037806b003e004c31e86091dc204bc17a8e611ed606fc0f542bd883a19cc4fb412180de01ac7398609093a39e42278e7680030b9c2948571023618d437287051142203c37f806f00d6007c0098001024201cc3bd87830f0e1e7441b82bd05ca0fa40048e73025e182417a8e792096113c33984d51ced0fa603d92b3124a0a841c942e580de01ac7b58e670c1202340e3867309a90af62b88529024201cc3bd87870c6a01ac00f8e61001208b403d808d1dba0af449241218ae201ac00f8039006a00247308e6680030b9c294811b0c6a1b9438288a1101e225c41d886d0242183c30483e9000200e401d85ef05ca046c37f857100d6017c3ca832d2ca2271c275850c87d30b9c29481210c22046c31a86e50e0a225442180730ef2215c1f48925117222ec85b84eb22e2160c29143e9823618d437287051142203c172c2a1052a0e4a0e3cf6f089e3dca090c571017602c4037806b003e3b84730816b1ed63d1401c807d124a0a5414d8f93116e3e3207ac11b0dca1c1444f87a3016201bc0358147029600dc07a8f570376491c2d6859b1f863f14068849f07d103d62b8811b0c6a1b94382889f0f46051c0a580371142203c058806f00d601a401180130c22183c304812105ca06ec92393d90b3603d47ea845701a21274a2993630ef61e0c23a8787106e105c26a93b127c2023473c40f5816215c408d86e50e0a227c3d1814b028e00dc30886090c1e048417281bb0b5a491c44a889700d6017c224841b1fa63eec25483c704763e5c14a8283019e1de440d92f51e2a3d2428c8165038e222c73b80f500f61d6220dc0b102361b94382889f0f46052c0a380370c221824307812105ca06ec2cd83eb81a212741f4d45326c61e0c41b95a685cb046c37f86b5017a02ec03580231ec23d7c22784491eb63d5424e85310b364d8c23a84771eb21a7cb158472824300dc088811b0e0a2254058806b0a0e14a446381bb05ea3d7c22784491eb64d7ca2984e90ef61da43cf80f50241046e35a85710c6a02c4037806d00d625444b5811b0a52231c2b2812d05ce06ec4fe83612a2606b40a7813729e23d3c7ab8a190c1213ecb258f5e823715c435a895112d618d405d80b100de01b403488f713ae044408e811b022a24bc39e82e503760fa40a08def1bd2182418b84f51bda08d416b838487d32304037806d00d601a402f8f4f1b9a3d5c10586091ebe08ec32c844f089240d45238f5507d64482172c6350ae21ad44a8896b11ee275c08d81150e7a1bcc460806f00da01ac034805f13fa13ac09b83e91efe3d3c6e7841b248e3e0c06891210b960b9450443e98ae21ad44a8896b13ae23dc4fe813709d6166c31a811b022a1cf437988c100de01ac02f820b12ca3d5c8f88525248e16b44228fc31f8a20ec068849f26c644841f491b292cb15c435a895112d6275c47b811d125e082c09b84eb0c6a046c08a873d0de60444460806b00be106c30786090eba1dec4b294530506))) (q (ReplayFast.packedGroup 6 0xa9c06f82da849f093c1a1861485cf13042cb424f88d6120c33485d5085d069e1ab9384824300047d18e150061046e2aa858b0da21b2c2a6865d00d902f636b80bb80021f3a058c1ff1c7901be34889c480db162c888406b87061a643a14069aa161b0c1a889fe807f1a4486b4023a3064362010c09713b5007e8fd85a4802700fc13681c1011a4a0c127400b800204a48b940018002002c19580130016284400581211dce2452009c0130a5a002a009c00b1422000400587530db202ec1ac8013063215a400f8f19078a04dc010891d071a156c9aa8e4f285100869d381110016004c18c82e7236e113c32a833726fa1e842ce8146803f002c17383190ae604dc9bf800b06320004a7b80bd0176297432d8ee707d6524434f8a4d074e18ec3968a24802714bc005c00b063614c2005c06f00260c6c0118021082e007c005841b025d008600080130636007c005812f064a01b403481ff0cb2091a005c06f0636069c0118013004208b40058763082d002e010800b0002069c2b383ac80434e9c037831b0002069c011801307720084871938b082d008600081b7034e01b41d983b9001601bc1ae80bd00d2008c17d80210cb2101c9bc82470be21c9c2ad8473231600040db82e7034e0ee41d381a300de0f9c18d87450ad216844318865107622648b5811a804300040d3806f0636008c00984170ace0ec2005c06f034e0004169806d00d2004c01086df0db6081c00583b31155002e0d3800105a6008403787210d8a0d740589327031a002c03590e70cd501ae034806b067a071c18b8d36867b01b403484ee80df0c6c00081a700da01a400f8013067a0c9411d83b3025e01bca948567075a01ac26b831709df34c40a18cc889af00040d3833d07660e84009831b003e0c940978069047601bca948567075a34dc681814519a101ae03580691a2633dc0a28cc080df01a403781a7067a08ec22b80130636007c0008325025e0b4c05884df0146582a19ec31b0a620cf4000837b8ac2573a19ec37b0cb2069c118863900020b4c26b8ea30dd21c0444b87e1123e0c6c0d3800105a60b7c19e44d780d601b400081a700260c6c00f812f274e0e9c7e7437b80260c6c00f812f034e0004169806d00d200841238207274e0ee40db837a86370c6c26b8927118d135e0008325118d0c6e2b286dd0002069c1d68405118e069c00082d3002602c4051856506ba02f4037806d00d601a4096830f1dea0634b0582311bb60e9c17392f310be289c0d3823100da01ac18d9444883b0f1c494433790761f049078520863707fc19b831b13520cde31e864114a10c6e0ff8a40862b3d3412341a7834e0cdc034806d048a077c18d892f118e275c08e948b0fce20fc9b889fc834f0cdc034806d048a0c6c0d3831500020c6c0ef835d0b661b6c93d891e866f113c18a431b862a113c1f54315866e0c6c00083250629106e000855f2b9d0cde18d833708920fae000806d00d20c9412443378a62000418d8325124d0c6e18d83370dd21c1444a8843118e14c400087550dd2231c486891109d604dcadd8522867b0cf4ac489c6866f0c6c19b88c7299a1f021f4c7e12b150cf6a59866f11d90cde18d806d00d2196440e431b932e01bc03680690cb2115c122840703f626d433c88f0862b1d541ae925285cb224c18642bd825a18ac36a935e841b407c840859d20fd079e3778375142507962b7924c838f050c09f8cbe82671b744744121800201b403482d31199046e4eb91b313f90456096935e81eb155c828405f83be1d8a000c11b0d6a02ec00081150a52158409088970fc220ec07a81a3027e050c9e881c7137a4d344ef81e506c2017c17492572b5d017e08a86b5038e27bc02f85710a52046c31a8121112e1f8407a81a3000204fc41d89bd269a277c0f2820b041a0c5418b813305ea050c0d281a91142203c3fb80bb00d2007c4a5838522ce0cdc6e0839302a639843d587af1bfa1ef43ed89e326c219bc0f341e5803e004c488812f2356370c4a541c7826e0002090c70522da1b944f7411585ce18d40d680f580be000408d89730c69017e000811b0dfe18d4058806d00d2017c17381bb035a37a40a08eef0a6204b40d3405f8002046c35a806f00da017c22792470b5203d40a19025038e40aa07ac06f00da01a47038e0f1c1a147c28e89ee80bf000402f85290b36046c35a863500de01b403480f5027e06940a18e07022a147c4f789bd13ee200c090411580d201b400080f5028614a409f8dbb274a4f442b082bd1c1903d6000805f0ac214a40368115038e07940a080f51dde40ac69893a5057b16ac39340f58b3602f403680230b5a4324786816302ea3fcc750819701f200d49ab93630ef211d423c87a701ea430a0f5c53308e5079603680691bd216b470641c78002017c2b085290b36046c35a857100da01a40cf851f13de26f43728705112e20ec0908141023a37a4664891127b24832090d34d0b0221649278f15083e13bc28641158b3602f4037806d00d2008c85d8e07204a05042d68f07217a058c0ba819f1fde3a7407c803526ae0f449b18779217211d43d380f5a23e11ca02fc06f00da01a402f80f5093a127c70390bd028616b481240f580de01b40348e0b2176050c25490290b5a432202fc06f00da491c2d4805f02864094254902a80bf01bc03680691c1a) (q (ReplayFast.packedGroup 6 0xca4a7c4b7796e615ac5bb4fdb880a03d2135d16704d60e4a28cc83b0a313f66a4186a52b953f3e9a68b469f8b4d349f481110a413f0e3378bca8adb15b4a154fc183be50b248ec81d123a00c27dfc4f129852eceae38bb291db07cc47645398ad614e254cca990ce62f02460c12b024a230248ec159123924be092891e822b24bc08a4ac9959219cc637479d8cb21e72783ca3d1e0d27ae51d89ea93bb0dfc4ee4fbb86b657c27d7c0d720b53bd651e8ef486330d5418c4e0f8556413a2e8c5d11c1d3a1603e8e849f5b13f49b648f18a2623c2728ce510ccd3e8e14c945e9f27192c956475f80761d7a731c2bb1cc5292e069959884ab065412a47d981a61f621e8c19b07a123de52588f6916b548c45a4f8d86aa53627c4c09928693e1e02c84169f0b10247c1c09d00b93dfe1b096068edb07f402c830e87070e0c3b64bb3acca2eca4f9c65313e6115a6eac1b70ac2582c07f924291872e7431e8b968a430f9c29042bda69a38e4955931c824f230c15e812705d610346ea4f7d826e56ca7b9c71f050d3dae658863d196d3d960c5935b12d51e7636982eb05da1e74aa64f63826e58427b0c28121c93d7e5ea863d17b53d76634863d18dd0fde171833a8023004440c83f69c9f18f472744dd89ba139444996630d353d6625984b528fd3d56205922a9e9f2d8459f85a316093d2614a8f749e8b18f45504f35a93637f278dd41704be030278ac159123d2dae42d864295432a845b54f0d886e0f9240fc81f0ade518a783c3251deb04b41b08927061610341fd87ce97632ec41b38b7c9de33bbc0fe81ef1dd53bbe1b0932b061e04a43e74eeb86c2002c3e7830a94830d44520442b88561642201c41108053b86644856b18d93b7e371872e9dbb4fa45a34edb8fbe1fac8da4eb9a85a2e5a311d16b1142203c8b884ad2926572c0ca86229d4716340604e9dacee1b043a04e9583960f0c34b84729cf3014c02b818c9a132c145b08d09162939de31c919a8807159431c93d70bfa04942014e738ce62a0a733c679164939662b087552385393ea668c469c7f08040f880309c6f47f461385f89c2b02cc05f84e69baf4bcc8ec84e6880718e420186db02ae17d436886cb1bad383e20085f48f3f17f4200879e9c1b15ac6504e0ba642165a704cabb0cf22fb2188c4eb0621381e00b80a29bfb539463d4df180a2028c9214def8a9a1c8436b4ded9076528a6f4d33708ad378e7d281431c453786371856f2375375e4a585169bab0fec0184dd38af6485a6e6d16d112e20ec6e64dd18cee2bba6e7c573251137362f391b29b93077ca734dbb8b1211bc2a644678982119a6d6c125130134261b48c5a9903481c450880f18b62d0e354839295cb15cc3bb4ae38ce62bb2536c673157529a63398a7c94c7325c3398adc94bb49748be943a94af0d54b204a518daa4132526c1b91f81291e088935e94831f4445a45798ace15e251cc6af0d4253fa000c051000127ae17489eb20c605642f7451989da1462497ca3d125d28be1b18a278142159c0c4493b826e24ea2aec55d0d7128963aa81b70845287e1ba82e30dc645c48b59497112e22544508ee3032a1fdc3f5880f095a4e0c18e928d01a61d82290c5670a4128663498695018128463499359096e09c2504c1ad292d28062648fa493fb04dc7d449f789e2576a172c35f0a2e0b9427f84fd040607cc01849ef859a0b5406049298e9e0e9c49449e793ce27bc23c84771d7127be88584811d75279e75e911b08fa44324efc293212927766f2889293af45d40c549d3a2ea490a4e6c3810f81271e235933e937b04b4b0c49b9a96247940ef89b58222265a4d4c367035a4da493449979b9652ec4c7450586c614124c9c1812a25261e12195f7048d261671888bb85b222ea034c58b00d10006000968093030004b34497380024f224b5c001168525960008e9492b30004a2e495580023e8a4a8c00121a1252e0009204925f0004ab249298002561a48fc00128ad02e600080b8923b0004aea491580024c7a488c0012629243600091ac91ef000497048f180023d92476c0011b59220e000888291d30004a00400f8002003a473c001247d071600081c491b3000488e48cd80023722084c0010211231e0009090859f000416744678002119a460c0011c7d22ee00092ca9173000493b48b780024cb245ac0012a6522ae000963e91270004b16486d800258c242cc00127cd215e0008e08903b00047784803800232023e8c0012bd51f3e0008ae48f8b0004ada47c1800249d23dec00129111ebe00095a48f570004a8e479f800243023cec00120d11e56000928e8f23000489c476d800249923b2c0011a111d660008fae8e7b00043e844d38002134a262c00109891cb600092dc8d6b000496740c18002030234dc00122ed00c600080308c6b00048b4462ba79a4dc22f7c0bb1e011786ab788650dce37c22e5c58b21b11606813806c8af300040508dcb271e57f44aa818a8ae30e4c12682bb20d5149e00086fb0d3649da292c5ed0bce51b2290c363014257f40c5845929f5123e1ae8567091d147612686668a3342642f093e88a1b1634a0c450581420a3227ac24d288113be0008e952c7e4b0a26bce450cc9106e015850487d727ec1d6d18d23290cf636683e12cd64ac219bc697296d0c6e1aa923c8633096ca71848485f7) (ReplayFast.packedGroup 6 0x1a6cb0c816b13362634330919915550c0e13d80b71336194c1818ef11292055c1c3910926663fb433a8942860710a42eb865306062634995899b03de0c2c10e86310d2a098c80643278e022d9c44b430b8052194c181898d016e0c2c0da85bb21a2286422b917d07aa0c9a185c0b7103e0c0c185812d0bae194c4cd8111131a4cac526827b0b6645f480645b3a1c623a2181c3031e8e3bc2181c4290606194c05b830f1bb608744a982b700520bb409c86930eb236fa181c429016e194c4a98ddb0606249c1118e3d0b66112c3b686612cc22aaa493c3030ca6092c13d82ed1bb604b405b881f12a60adc01486930eb2044449382d52101249e09c92b911d3115c1f3838721ca24e240fc7511fdd16ce00d80290dbe0d6423485b3186114060ae855b0a0211c42a9416f817e0e2a05bc0b7234207fc51d82e91de226340b78681a7ee2aaa0b7c0b714760ba44c69619234207fc13d86df0d02439c98483491e3605bc0b584b51e0d1a06340865b0cf602dc51d8ef105d226342ed9619253a04448d081fd03fe07bc4de86df0d263fbc37c84290e3a256497b86d7268618cc274821d08ae2aac24a84e102ea3c6c1b28593194e207c3398acf079d207e2c9881f0a1620e48b786ef0e5d207e61283ce8d0302dcb0c82e904f61b7c3ab930902df05bc1a440b784f602dc77895170ace23a205bc0b727ee1a02402d35b25d51e1661f8c450cfa3102340c0b70d020c241ef86648edb1b548144681816e176c33280b70bb61db45d58e4b146e11c42c983d51e4e249c00d802d04f60e1c09c8451155626340fb8eb505ba04448279165048609f43c28681191a44fc8a39089216a1a9c7a28fcc8f0b3fb45b28aa1148a171427586f11a7a483a340c593229244ec8a091351d8e45147da8067095601ec06589b1103e20140cf87850d0221a251bc3d5005e115c15481f7146d392e32d876c97571944a324b6790763fb45b28675269a2eac5ba8369181528de2ed802f1d2d1db61ea89270a6102de13d80b706121db42b395171de20f4c20b476d8eda3bc4474ca670f951db605b83df061212fc824430981120f6c77840b7861202dc2b3827b0dbe1c9c20b83f92215105e2b396292bfa3bc41ecc5db07af392c7754309816e02242348ef0816f43247738b671dea02dc3b68417005e0f5c1ec830903ee28dc0fb86df0df259c2184d0c90cb63b9c77a8b67016e1db420b83d907ae00a401786df06121b3c22582a9049659c41f2c2d5143102de32d827b22224cac18581ef03fa048c05b83e50d9a26344748633146f462c05f90be91d345f433540b78d9602dc38c895d11d10f9636f83e50dae28dc778511184f61b5436786d30e320f94885c95d1de1439e05980b50d3d02de05d865f016d43965b78b650a2220fc44f916a96cf43940fb80890cc212ec1468287012a0b340604a4596ce2912872d0e511b64caa872c0890f3a2aaa7c5c6ef0e5e4b5c4574b6786ea0dbc5b34ca19f1632ea40fc81f1941438e31892b90491382670486750cee2a8a30dc61b0495430e3378675183d109e1f28427209310a48c54c17982e19c46575031983232c25e1d4a518992d965e1836f16c90aa612582a9048d3d162c985eb191a44ca472c087016f02dc86147cb91ca1f2a6fec66b20b61992656c75721c916d62de85b50d1929369838138944732b4b0b4a058cde32623e7cdfd0ce219bc60b450d9fda3d145b7435985d21f3c72590e2864b40c482486ab208d09ee13d8359064a28145118a4d0f320e04449869b0a1941a634b9068944709ec9bf8531144607dc1ac827b0e9e07fc872d63b1555438e3698eeb0f9d3dae214865312a532b67b5863f0c8232b2870d293191132366468804a1a32864318500d9dd62aaa74bce15217d0dee0cf900c84f70dec192827b06b20c2c3678e9721933bd429850c38bb6413c8cf869e9dd711a433543278bb619b213dc325025a09ec1ac86df0a621d4c1938eeb077943062258449049141beb09854e9e0f41bc5554ee18ce619bc5734dfd983e19d465748db83fe2aaa2c2c4510896125a13dc12304f604e45118f07046208bc0ff83250dbe14c4a7b8f910d9a16148ce8dfd11b6329c64683ce9bfb288c118822f064a1b7c46d8e26955f190431f8c3f2446320a13dc32514463c1c29881fd03de0b44091827b29ee4142555caaf0ce619c43378aaa955f59d433a8677155d32366fe881f0c76526c770481f903e32342b58c729bfb328431d8dfc9943207c6504ca7900a0f3a649c10911ce199263cd6270ce619dc6574be597ca329c649856b18f1288e783832514461b3c74b8530a17f098c0aa50bd896a4bca777c0bb02a93bae0bc88bc84073bbc0f982031dd5168e5cb8cb10b4631a230dc61b0481308e5ff8c230af6302285dc563092942e6b3c8925018a3af2848d0910c0e182488c5091a14a1814857508194320854138846d018105560aa8666a0d311b4332505b8566098a828d04f231e05542ed919ea09f199c334808901750c9e1ac83270ea60f12312c62507b9256636f8a3b05d22562825c24922020ef281acc6b190e15ec659502b98ea323c2bd8cba949b1d54526482d8a3e4462402c82d100940a636983e4900b3184652857b100920b6abf882d1009409e05f838ca04b03ac273501fa6ea552a7f9d119215e18248964fef8df2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fba08acdb902290d4e34c8746861b24fc77e430b8e72135a184c0bb07ae00c217fd04f010e02ec313803085db194c31742eb957619cc62042d785ae19bc33b8a9085af2a3c3398b9683fb502446141ef8df61a443298324822b011408a8aab0e9a4e2a08ac27b0dfe04540f7813503fa19cc5cb8a09192d07f65478a0915b907be13d86ff022a04d433783270cee06b4a4b8a90822b1b7c0228353022a497c555411585d60b5c29881fd03de28ec13d811507f6200a175c12d0a6104d609a867305d904d654f866f153904a633a86771551007e0d6801e808b36e402241278ce62bc2022c27b016e0ca436f8135008a31e41af85290eae427c3e74045826a0114091c1f706be299c0934045808a048c13d82eb05fe04a4184836f0b4618f43f988a90cee1a1c47588ef0c450c2654f82ed8cee2f52175c27b008a048c09486e905fe18fc381889522de2e84a23412982523b846e841358246011413d80b706520bac0fb82ed060232845b7835f0dd609941848caf14c229945f08c4d1746171417190c306161fb440488ad2c860c7c1ca839329060a8c09a80d30d0a489a185c7f721324e0c6de84ed049a053c8338c8e8613511c45688b30fee203ca9a942d1f1d0c06aa18cb485db0bac1af81f7016e0ca4091804504f61ba41768a230e06225c45087f7101e0c045d2942d17c50c061808fbd0e06228440788970fee50b2180c66f17b10bb602286e905d60d7c0fb812304f60bb41af81f704f60c04184830d0c7a0c2c382430d86de1c0c44b88a10fee203c1af81f7285a1fcc34388a904ca25844af86228617228440788970fee3ae2184cf5f16da2ee45ea870326a60dd417185c5112a19ec4548769293e15a4276890117950c065ce8a1f17b50bb6176863f0cfa1fcc3378fec85db2a8417686e90e06225c45087f7101e0c04337942d17290c063378bd285d702dc1948c79016e0ca4091804504f60bac17fc1dd15c632c2176c2ed1ebe287c46142ed8c8232045e942eb85fe0bb42868aab243e0bac62d42ff8dd20c2418082ff025218fc5cb94eb1ebd0c263748703112a45bc44b8ba10fe60c24337867715ae2af428c8a9086131ba40948785288e2e5c5ea8c85060b53ac91142ff8cde19dc31e8aee85db2aac5d088a90fe60bae2b4867b1201048e05b832905da0d4c51d827b0dbe048c1ea412995ce19cc654412385da0ba41a98a3b04f602dc19486df060e04a409180bb05d60bfc0054301955e2f0c9118c8b0c7a321217fc3090eae4d5455542ed85d209ec0fb825b27e60b347c642eba29a098410894d884a7060479c41dd8cee19bc57a4045816e07741b08f47008a07dc18682530d2a1b3c3298a110652049c29885610b6a415c060425385da0bac36781f70baa194c3178f6b044200c404d85d6808b0d8405b832904f601142948cac808b2aac05b83290dbe0c2c0f782ff03ba0d847a385310ac2166c116823307ca1754329827b08ea0f5c6fe84df0e4e1ebc23585bd0b56094c0c39179012e12240a786d714321b84333824d17420e1c180804508520c14647902b174656dc91744298e0a225c3fb8339060a2a4433b8b9686170f940ee85d515560d8418682ed05d6159c1eb951b061600c403a8f8287cb1b7c13d80b7065207741b08a3b07ab0b5c0f781fd15564d5448e83d50ead0c962ea866722fa18ba022d1371c5e451c8a180452c090c1619281451c310c066e08f291e563c9401d93d283bb02dc183830103ba3d1c2d9800b060a08842eb809521010c1605b8329060204a418381dd0b6604b429885611e8e048c34685ab0242002c21483e50ca618c434a86930f81077655580b7060a0c0418385d50ca60ca413d86df0ace1c9c7a3875709be0f54005821303ba453412e85b30d02189421f90d08d03159c04b91cb092611aca4646258baa084c0ee825d2aed175e1af828e86170bb417586d306c2546c6fe846b061516ce2ea82132a7911b62368aea8b1339940a08dae87cb28ec2ea81f727e60f94780446d8ce632ba185c361061601544eb441780320aa21acca63064f19dc3378ae0861f112c15441ff8bba07fa16dc2a705b502de1b080b686070dd41b78b6283ff239405d40b7860646840ff80b705d2263451d85b2860702dc8af830f131a0c0c05b83271de225243e543278dfa4cac0ff898d0dbe4bdc9a1841715550c3e36993d51de2006c18781f706b2236a187c0b722be1b4c9ea879d06061b4c9ea8ef100360bb417580b70ac2162405b83030da64f54778832707aa3dfc13d830f02220bb455587cf00364f542eb867b0cca413c236916504ae261a2ebc6250a1a316c511432786061b4c9ea8ef100360bb417580b70ac20c9c2c4c12108e216248c5432788aa1b4c9ea8ef10bae02dc1ea86391efe0c3c08882ed04f61f3c09c801b27aa0e1c37483270c4a19ec332904f08da095c3ac89388c4b1ba4ae9832718b6225c44a882310761fac9078b8525e22eea2ebc0b70da64f542d9c3091de10c2e176835922ea54fa184c3d515550c0e181827b05d258648d08653061616cc18495df0c62087494e95a1127116ce185865306060ba451d8ef12c3202dc13d86df0c4a4a7434986950eb2568449c807714310f561fc846909be3d02184c30904e10c2e18182e914763bc44cd898d0d020c0c51d82e906ca0d241a3825f016e) (ReplayFast.packedGroup 6 0xf541ae85df01621b4c2ee85d52086159c362800f073a46041d2835d0da6433c2ee88ed0482090c226807708a611943e848eda862318a02cc24104861134229400f86ba1b4c86785dd0bb6003c40e849500b24fb2229c453091912562ee85db0da6159cb1b800f0cc612523b6c46b2bc102c61ae83d50ace570c0f280b10166025c8e493ed02b2309c3b640b181621c1c44b883b07aa0794167867711da2b6c5419547158123b61ae83d50ace570c05881e50bda286433b867b0e0e22541678c1f244a1a0697289f68bdb199c332825f0d010b3e9d582e7278907961ea81e512b21ba43828897059e1ba42ef867705ae307c41d85ec859f1b44235861502ca41c422185b883cb02c41ea856706ba0b3c81389590da21b1436585d523f21ba43d987030cd2225c23581e4873711ac9d58a1923150b3e1ea82cf132a256405886e90e06225c1ea856706ba0794368861502b60e6c04e80ba83cb1ba460f884f107619dc0f285eda0ea19bc2f688ec92b319dc4ac4a37946619ac6fe866504ba12d450c869e8737159c1cd855fa48603fc613907122e90b3e2b3835d0e4e0f041df823b0472350466e8143028a349c686824f830203f4ab441e595162a3454a81e5151102c61ea824f0b96028472682cf0162157c4a245cb836e1d542b3835d0e4e460c36185cb059e16345738a2513ba4e2404b8944859f39f4a0c92df09b622e2127c3d50ace28dc12740b1836e159c05092431cfa0b3c2a4906b144a0ac40584a4d8ace28de0508985836e249e1ae8c6328a1093e0db875507aa159c1ae91830e0e225c41d884f0cee28dc4c28569124e0d9412788a91582493456d49859cfa506496f84db0fa21e644c28a24946f19dc3aa918112b3177c33782d70a3a2bd2493c75506ba159c3938799144a08e411d8cdd036e350429ec13d0286349a1eac53d0d7614f44ac82d313a619d43838897107619bc92c81df0bda0f541ae892712191af68d592330d7914f6526927f112e0d744ac82d30fee177c4e9925903be4fcc51b8286800305742ad80010a7934f656b933515951ae635c881c995b060409c82f109e5329e94e8181030d25662ef8aaa92a7254c4ac917499430fecb2a4383a04e231c3c88666813f14a45e9409986aa096c723809f01322b3c04187ab116a0e0c1fd84650cd13206126943a97cf19bc5a34adf9c8e2e8404f87aa95a3096ca6c46b984c222d2215c6910baa10aa2afc55f12921ae436486c517cd27de56f8ac513ee2b4260fc66f17d719dc53f4613a73e184c836431988d6121418c86d1049d2f9e12d8e3b1c36440c3e84bd388d61014705902e977713ec9d590d90cf6580a28ed27f112e1fdc9a993830cf6147251bc24d146d2ee60ef9258974b11648364ba19c7648449f94b958a664632022c06f00892dde3f687e10bd252c25bac20b24812bbe31e864116a252fc5774b67a97e2bd226ec9d316cd0eb64fd84dd07592d9e5a98b638ce22c8251bca3714992c7e8e28b3e95cf0b641688e0101812b8e08e862a8af30d8c2bc4add8bb641a2567c5db1dd526161d0898489df0d6c27748f1824a23c2557c00b27812a8606a919082431544090424f849e4f12548c0bf1c85299e37692fa817302d405c4a63831e3922486c55b276e469499c86c31219298636695fa949b19d43378c20948b53345f64a3d9cfa15846dd80c09477121470d84728abb1b742ae4a378cde4e0ca624a238632295c25d88aa943f0d9433d8a5693a719d4a0e49bd85720f02179c2f32685154604280890aa1266e0a08f568c2719ec309498d8ce22f9a4c3cc4f0ce22fca460c6d111824d7a4afc565002e04ac4eb49599c0e25124a9c1b70ac20d746f84945836e15846ea89d2928719e43388af4881f103c1fe881c9007098440143d587aa301a493c257050d23b655e93e915ad23a676e8b3291b7236c7338a7e91cb19c43398aa891b719c43398a72918719c458f48239f9e2cca40fc37f06a21d3c2e7951527be0f023e5c35504b6394214dc29b20651ebe603867915ad1e7631c8e3c8f0b072c8428263017e46ba311c623150e19c4548477d812a52023b6c7bd092d1a7646583fa8d1b12d425987468d03119406046279caa54fa1fdc6990d2e0302172ca3d025a0b9420683fb11da00c213dc6f504f5014e0298f6088571bec86b842b0c5918963128bef0cf22af2312c6730ce22a8a311c6790ce62dea2ebc74f07021a72293c6710cde2eb226ec8d309ba162cb1581b90a4d16d625c91948b6711ac2ac86150aa21b4439a93aa8b5719d45f74361987a19c45f5427b8efa552a0fbc123156219c45794115a6624a1205bc4df1cb50116348944f128a095c1c2400b80164dfc02240b18f8a4662005c04501620d8408a86df24be02dc13d856706c2545c0fb8f8900150d7e2188437092d02de6dc8c78816302c405b81151b720d7a28cd00119651436635920f1885135e25d8740891319ac332869925090d7e9bf87ce86534e4c9d140b1816207dc1af8329022a38f43e740b1865204547d980b106bf0ca408a87cf0aea0d7a214c263238202fc34c85990e910f9620680f486bf0ca408a86591f65048e33c8673183d002e050898f0a0a0b3412c8123001611a41fc95fc8247159c7b293ec822b045402286df06be27fc37f81230a610f5e5bb8b748247048c08a43d5a7d2)) (q (ReplayFast.packedGroup 6 0x1d5c213938e83df2ab45ac41e58bbe0ea400583270c822bbc2ea81e508d64eac8ca867b059e2f4c1c18d0883cb0ea42ef86ff00160c9c57785d5065a19040ab863901621014374809f0e0a0b6c44b87e10856077c0f2800b03de52c45828b47162a2d3481b8b60885710142ea8567155e092c1098075130210fc09288f106db11a401840b1801602c2193c3a9064e0d8ca9086ff065a159c44e90fb080a1d5cafe938f08d20edc229836d084f10dc4fd43b783da07e46d6891e86db02842b3850504b2114c2c282a886d74a5c9ab432781620c9c9a583b717a50c9e1d487071142203c44f88670bbe19bc33b8135064e23ac4778ad7035a47d41cc85a50b420dac1b6856c87ab0eb416740b18cde19dc0588c1e859f1db436882ce876f1b7427d89c708d6413430a90d902b602ec9d587392ce10eb62b38357075a52bc3b643ad82ba16ca1d4c00b001d0e6e2ad95ed0241027e270921a801f0ea41cd800f0c82027c1698a2506ca15842ae8985012a0eb4374835d0eaa516c0db81570c720edc50887d11e9e1c1444b87e10fee1af45c184b117110eb600785df0752027c3208639075a14a47ae8b59096252921d4c00f0736027c1d486410dd21c1444a916f0cea303c6108bfd29322b949de83650cf6295c5bd43b78c7a19042ef8c1a8753055c31c86bb076e0ea45ac43b78e9e1bec2eb842b24ba469c486821b09dd0ea63208e4e8737027caad800e813f0d7404f87552c7629341ae800f013e1d54b1d86410dd2137ca0c856907362ccc59f870509d622544218b1e8737027c00785df09be50642b4835d0eaa19042e5856728b6460431c8aef16ce487c3bb83650cf61e6451282210c5d027e0078157013e0284169945120d6095c05284052bfa15e4234892e814b0284a28856706ba249c631409f801e190405286e90e0a2254421839b013e0ea45a68b3f2a962d1a1d4c6e90e0a22544218b670cee34f21cdc64117d60e0e32094bf0163512c08e8abc814b003c2b3815706ba1d3ca2d80a5016206cc1d183fb0e8502c61ae85670e9e516c8c086bb0c82055c2ef855f0e861d14348856916b252949b98f5c814b0d742b3874f28b61aec0528951125206cc058835d23020e0c1de40b18ace0d743a7918128b632844b240a5aa2a0294058425d88ca12d47a040b186ba1d3c4ca83be801f0f540588405001d016625a8664801f01640d983d50ace003cafe938f2c5212bc47388ab03bb095c835405987aa02c420280b107aa003c6e5812506ba147452a95fd08d200c412c88ec801f003c05886dd07aa159c1ae85df03ba4d5445e83b71c62016436885db209a1ae202cc6dd0ace22f471883b103660d742f681e500b21984234963714a222d20eec0b107aa101405283d5001e06dc29e8707112a06cc058856706ba097428b8fdb0da213fc4eb809d130228dc2468465018217640ee86770a25097605283d5001e06dc29e81b30162159c092812b02ea02ec18490bb20e2125c47381dd04ba413c33d8466801f02c400786dd1cb1003e1ae83d50162147452a853d07360ea400786b909fa0ffc23484268a3b04acac64467a44a19dc972851d15190ea61ea80b1080a0d741ea83a908ce02c2289c5df05ae307c3408ee2875302c428a83d507b202c452a812b024a00c41d485d90a7a2f4c2b391750f7a597439e43a987aa0f640588a550256049401880bb0dba0d742b387270a7a144c37f86fd0e0e2254b38930d08d6413c0ee867b244a2cec33b8680873702c452a853d07aa159c1b286b50736027c2ea81e523920ea40a786670cf61fcc5a482df265219dca65439b8d6a0d9429e80b114aa0f542b3835d204e22143d9891107361c1c44b87e10fee07744548b3b0cee1af49728a8c8f67101423346b58162295429e83d50ace0d7437f86fd0d6a0df43d9958d030e37140ac8eee8f671b74092812b01760554130833f0c6a02f235ac6ff0a7a1bf40588a550dba0f542b3835d204e1ecc35a8dc523f2144c0c346b58dba199c36886d3209a02f4092968288cf159c23381868a7b1aec05844d79106135a233d3a927d502c61ea80b10a7a25642b3933906ba1d3ca2d91a50d92119c8c091890142372c92180ff14461ad41e04a23a2ea4eac39f90d888cf1d3c1ae837f2a22542c23387428a7b0d741ea85670a7a570c0d980b10e9e4604a2d83fb194227743a149f7897a12fc3a3437b93ee0dec7a149f7832e066c7d349a581fe309a29ec3d5016214f41bf8de50e9e26568c0855f86fe157c04b8ca113b9157e2b3835d0abe4fb2443cc2720e114f6058853d07a91ad6a2d87450e860ab435a91750a92124a29ec35d0e9e0f041df8567047608e43938d410a7a3372058c3d50162221c4acc35d0ace570c493c1b305a641ac12b80c108ca136461848ed85a641aa443c3d5016202842b38926892b288ca1144538892113c9c743a5a7ee199c130803083cb28642f640b187aa159c1ae85df03ca02c4ae183a50d8a176c2ee88bd103a102424a43a586ba159cae181b30bda28641d283a31c1e596c02c43a586ba159cae181b30bda114c44383b9117604244d284650749221e65681b31432159c02c846908ca221c3308a41013a1024a22844f092d01662b3866b04c222dc8b28f411dd20162229c56706ba0edc39386c9268e13cc45b8661074b05944ed40b183ca) (q (ReplayFast.packedGroup 6 0x42a424f80c308664fbc7d790ad215e198484a9579102a493c2c14815878e186622490a28b07039c85480df21363ebc857849f0186133c23a80dd2046065406d8e03016a107c440851f0bfe3de433090e7212a1ca49d688150b0614cc239802d027110ce06e80db00ce039c854849f018620bc6108c9e80ef42ac03b8433214e186474c8c2181be308230cd0ab00ee10cc85386191c060394610d09b05320a4c61090ae8c3310cc85380e72152127c30c909b01d2408c09d81451e09186630c8833086b49849ab413b80e204ea219c0e72152127c2198833106249843c38434827704ec88b443581ce42a44478e991362428c9ab84351c05223e06d80dd173d10ce07390a90186133c23c84771d32428c06f8cab213501de07390a92156127c03b8e9901b6037c06e8e03213632d49f78619215a429c219888f214532d6701806101ce42a424f80c3105e327e97a911703023faa30cc0e721523ebc9f790af215a18647e8407781ce42a4855849f018601ec03b8f7900c6067c4348c9e80ef039c85490ab093e030c05a80b3015e01dc81180e32ce6380c84d803500e64d8c3c18481106e428c655d3ef086642b2650ce03006a039c854849f2ae101de03d80e7215242ac24f8ca100ee0952650c0e72152030c64fc82f099e30c62408431214501de03080771c05309e0318f789843198484a4c1d8cc2429a073c0e701d62e7a5adcb5b20452f767f581811ef100f601e8f04973f408c7018b5ba22e051494e8f0495e334343934a5b8db21d2c9aa4a278de60dbc33e9390878711ac1e149b58db645fa46cc7530caa4c12180c0a120e2140c23593ab2c9a19a436886d30d8a1b2c12b861506022364147479f83160934719431b82ba0c6a396c00b165d0cee8d587df24b60b841b18505131e093415d833b28c2053c0d18a268a07056c28186148bb307b41cd441386c60a3c143809b082517460ef879c8b33077c1608f948a9b174471f879e86fb1e444b985988603159c618872d0a99049e0938b9f196a19cc578866f0c9a32aa093c12706022f741b3800b06fa2d6a2b8c71d06c60254ad490568393072408891ab0fbe1f8492d88090ae2422a0e4c56701420d8c6e5818b034607221beccb506fa19bc338824d1956307484587f90fee473440481fb136a46aa1bec127196a19bc3388cab2bce3072180cc2706fa32d41808b9f024e296c3378cab0b9e512471d825b159e1eaa1bec301173e049c1be837f184217646554c718f7a30c22ecc25b0bb10c0665a8c7119720c045738ca098e30c046568c9f06ea0b8c49d8c70995b1b6c72c4ca18ce23072093c1271969309e60e8671196930863378cb493d72b4471d82b913d520b6895882d1f552dbe5b780b11fd92f6e7a38a1896b30adc8b281548b1315cc95a92c48a931524722447d879211f4252959d011d043e36886d3021d155e28a8c2683af08440eb94d8891b12345aa430d8b12155c18642db8c7a0ea45ac8bdb05be1ba416d90d498371bfc1d4832c97d7501479b4bd3898a020c79b4b678d4e13425a4c0cd01a23d6a58fc5330b25250e4a18ab30ce63082249c0ed092518d6095863495df42148c6946e95cf0d7436d874f22fd2b960ef915c8a8319ec395908508b21502560d1e723552abe278857b26311cf637c873c952b1bbc18e960123ed2a4616f836f2af52a361ba893a951706b48ff4a8383be38f252ac11d24121ee2528c5731bfd2936254894894831b5c0e9810b119928de033808109464942511c18d031203fc83e492f925e3cd463649f1839e002c10349a586fe1252340c3ad08d657f4340476da0c61b4c24245a78346583a167c35708d61db49e286c70da2169c16743c387862a449424995880e173c749918b04ba42124c9c57309d64b14adf88ad116220ec4338df5241d2616059838492bf225c44a884f22de184a4acc0c92af12526067829523bd223e24d8477111d24fe06b9227211e099423a804a86830d04897441b8836074a313c2850c4d24be79a90e0924f439c0dd43dd87ba3a72488c257051924368bd818c91e34d0c23948ed9dee37cc0a08f5a91cf051481f48bd896a1a7a442c44b130118de26086368f8700ac00b82068f67414c3ccd29105151cf632587188dfb0d8c90e46bd8ade47bc9a646b59c7247b49a646898db21d2c8c34237846e17ea340c5cf278611ac24445ed950219cc5af45d98b9e05522ebc3d9006238fc20a93c28b97173c9d545b38ce62a6a2c2c5730af3167c4f894688adb15a4af68b3a8abf0474620455d854e41422abc009127e09cc787453da53a264a28ec5db02b202ec48f809b1c8d144e2328f4089df060483744b18812027483843e582560f92246cb5f0c762d6a233c55709f641ba229c58f018110ae02b8206884f413c33584bb118d104e12c839a881b026c4af43e1a89e19ac34983e080bb026c0fc8075081a04ac02e43ff86ae104c1ff86b887f311a41fc8f4087ff0ffc2348f4087071f843fb86bc83cb02841b185671b9626940c441dd8ace0274a2640b183ca14a40f280b112920774005838283bb16ec61884650eb227bc0ee438381420d8c2b38dcb031203fc613887c864f081c0e787c28163079429480b085b70a9434442cfa3321994335809712e507be36880bb02b618520f2c1e50dfe0ea400583270c7207bc44e90fb080a) (ReplayFast.packedGroup 6 0x42aa006d0ad1d3212041f380cb21361acc0068feb01de039c26840ef8986127424d849f214a429c85583db1ef61522006c6b302ae1204065803d01ce354445184d1214e42bc24c849f118e42ac85088830566003484a40e790621e1c4d840118866380c09e8f79027e3c1421f844b009a114485290a321520f1c24e84550016035485680ef1fd603e40088e990902036c4d880e714c604142ce878f1b6a426c41b8d50802304f47bc813f1e0a10cc701804d0896428c22890a9087e42941e3800b01aa03bc7f580f900fa115424e819100c6004408081058866380c22590a308a242a421f90a5078e035422a90ad093a08bc82f93fb102e20cc35684d0802342b401e847501460994082822f254a004482f909507da0fbc0e081e8820b42b484d82430d6624fc13f89de802308bc952905f212a011c2f581c10021040603e90ad2136090c359893f09a20a5c1498831214242543d481cf04fe4bf48e040ef81fe04bc0b585071d32039e240907881bb114485440af801604ba03bc78326ad00f601e888f1d3100f605790ab007a408c0738077215100f606e8f0501c6380c01e81410209037605790ab02c63fac0cd803d01ba074405980b50eca3a6403d80e31c0600d4074909b01ce42a405790ab093e4d5c85c877b052e0a641498787214242bc84a833f04c61984132952d214d037605980b50eca3a6403d80e31c0600d4074909b01ce42a405790ab093e417c9ab90b904e61dec14c82930f0e42bc84a952d183901de24f803d018616740838f7901b6428c09f807681b71204acf89b0815f040485180af2046039c85480ef1fd6037407280db21363a6402084811362486c3c78837114642bc5f590a107760e4414b89710f7e127409dc43f214903be06e8101214600f4057902302761b4c36780e72152030c6ad80e501b6426c74c8041090226c4077878b0f1a1e3c3db87db106e228c8578beb21420e4414b81b1058e131cb048c270ed50406080844b1c0504ee0c88105820e3de2080c07101bb02bc01e86d30d9e356cb049116815f00f436986cf016a356c0718e03015e428cb048f7902824bac2d68f050a2a14c422491b6815f02cc05a87651d32038c70180af0f2a426c01e86d30d9e1b546ad96091ef205042d68f052a3e040406e826504e609a482f909503a2252c280826281bb039c854848101b903be01e86d30d9e1b540598d5b04ca09a41a2909480ef3c1400581010aad00f607390a9018600f4852888f1d3203bc072909b020a428c240804108aa42b4359909710621e1c03b4105889603be4478e9901ce42a401e90a5093a02d405980af1c0603bc811879521360414128861901ce42a424e80c3078e4d5c01a877b0f061eec41b83f50cde1342082c88f1d32039c8548481214602bc05a80b301de408c3ca90c081df10cc70140778186023a02ac67309a100f621e803d1d32036c06f8248807b356c05a8055087a42b421890a301ce42a4061848100ee426c07480e51c0600f408290af01de55b439c918e820b12845b340efa146039c8548481011601540618d5b1b1e03bc853849b099e166c3489562807b408c4188787027600f2077c5452cd6465ca8f407780aa10c485180e7215212040458d5b016a10f485682bb0d6610fc70180ef04a216b42c8822b0942429c8578fd10a8a363a02ac0e7215202d405990ab093e01542ce902301c61d940748e031d32426c03b90a5020a10f4128c0e72152030c85693570d6644f2082c05500ee429405980b501ce42a4855859d20461d946188e9880ef02cc05a80e7215242ac2ce90230eca3a640718e03006a03a484d8077214e09442648105215e0a647ba90a90902428c84d826504e609a482f909500b617ca128c077214e02cc05a80e72152167481187651d3201ec0718e0300c203a484d849f04a209a484a8661215e0a643558fa3114615dc345883484a302cc05a80e72152167481187651d32038c70180dd86d621fa03bc0e72152167481180b3016a1d9474c80e31c06127c1e680e7215211e422e8435105501568558077214a015474c82552046038c06e8ca1214d03760718e03006a037407390a9093e4d8c082c0e92136038c701807b00ce039c854849f0186120433090a3212a0a4c082925525424a6c9a7819b17b90416134829300ce094487f81bd20be233421a89590336067c7f581051ef1095603d806701ce42a424f80c308b62a8412a882f0866133c701848101ca428c84d86b3089a42b222dc0dd01ce42a424f84331c06039484d82970526428484a8583106620c492788290cc2429c1e6847911f6129422d851f1fd614cc7bc834302c1160e07390a90186133c23c8c1c886701c40d18b5a81bb42bc06e909b01ca03a45cf40dd80f6019c07390a9093e030c14c8faf105e21a497a819f17b9015603b90a500ce42ac07390a901be037484d90230866429c0408055215e0a643558aa080ab429c06d8e0301ce42a4855858300aa428a2c1c49f0076575a02ad0a70102037481180df2136019c07390a900aa42541498aa10d661124856405580aa429c06e902301be426c06d8e0301ce42a42c1881504fe17ce2f989f0902b380ca6a905e8b070f34040806701ce42a424f8d5b0ef2206c52592b7083e42842ff851f21ce3de439d865f2c1110ce06e9023032a037c84d806701ce)))) (q (q (ReplayFast.packedGroup 6 0x30443388ca281b7036c5c885cf0ec654240fd84070c4503b6a55876281b719bc5c9406d99760da45f040698a5e01b4076962b11a601a415b869a80d303b4b15844f001601a4196806d01da58ac06d88d30212046ca9280c082371a6403640db8b16155425784b50b0101b62c5806902361d3403687470d9a3e6487786668197032c06d40ed81da06d42c5874d0e8e234c1fd40ed836a01a4469858b01da231c15c84bb28060e12076c06d0d9a3e640b3874d104201b2034c8d30b161d3403480ed10da06e41a980c081db58ac2c5874d03d22894a058747055a03b40e841e980d258ac1a284e513b901a61a2858b00d21d3405f80b5036e58ac26d868d096a07a21a2c58b11a650641a283810d350d163a68a250d1a22aa19fd01f2add0c6e1fd85ee860b196447b42dbaaa2552a163c05f20e9095683884fb01ea05ac30a4251828a266a115c7d12c6d081639386c9068d07d61d384f283df28644e241e9a8fe254c0e8c6cd147906be0d7899f0b49003e37481d103de2c54582800f166607a41828b4683df094416381ef15ce236a0f7cf4f03a30744326825083a309441ab81ef03a226d446d41d183a2236a0f7c35704a21b6c5b081f50ac21c9c2e7800f166607a45a3892d240e225c46d883b109e23a441183e702224f0c0f785bd06ae39e40c3814f02b2379c1d28bdb08b209748c541f584a2173c0f48b47001e2ccc5a6822b240d057e2e7848503ea08140af8471006107a6128825503d21d8a163c57504a1095612886db001e2ccc2ac85cf08d6095416d81d1234a1a048ad8b3f09120b1a16dc46b132a094212ac25516290b1e1f3879d2769095612885cf090609342e5867b22e236cc5b083ad160909465a9867501622c92115c4ed12bd07a60fd88da801f003c46d81e90aea2d4a0f4c9d3001f003c0e890fb04560702007c22b16a6003c5b081e904562d4c37f875721f6307a0f4c92d0dfe1b7472c81e904a22d1c93f889522de2c5459f8dd30af6137c58288a906ca0ffa128c4fb0a062eec82680ba845709445a684111cee24b4383889522de08ac5b08255168e13ec86f4255882239dc383889522de225c42788c10a1e48b43098de10ade4e7c27484c3115219ec9f583650cce04941ff81cf0bad09461158b61082239dc3748701112a45bc44b884f125a2304287922d167e158c6568b1504a20d5c4e38b4709e215eca8188a90cf60d942a093f70d72053c72a425196c22c141e18dd3168d08ae2088e770dd21c0444a87eb167e07445738461162a4bc458241ef89c6486a0e8c1d1135e07bc5a38b33109e20ec47483e702fa29fc33b936b16a507be3a78b1522d60eb48ea889709ea2c120e8c74d169a074459f41e996be100c0588b5283a31d3c58a81ad125a17845a384fb209a436439a81ef2755070660f8b5282ff17342fa84311f2505f62768fc4827702643378673001629f426e8b2f02760c643748b4522d6488c27688970222074209dc66f0132002c59784dd0ce629f409d8111014205f45a286e9244505f62818886827719bc04c800b09ba248c3398a7d1b96068c09d80a5162104ee337800b292e2c0a04cc66f02fe07040f4813b013205f20f4c1c10cde05fc0f4817d2896044411594cd188908ae830920703be225c3fb819a83d3070412d866f02fe533462286e30a0a372433789cb02fe070412d8acf06aa159c05085051e2a062a0e8c83b109e148428440999e9a026209dd44b022205fc0e0866f1e9a372c0d1856705ea0d8cae1819b131e1fe43fb82bb113220241cc870502761b8449441c18cde19cca668aba8337159c1b180a10f3e14120bfc6710cde29120bed4cd170104ee58894cd176d006e017801b040d04165a8848c8203026c14540f398760d84079922d157103ce3398c3c81df156c18d40e7801a27047f940dd81660ab496040af9112292c3e94091893a120402a404daa9e1e1201ec4c10181009607e804d015d004616f8edb23c900360089023001a42a42dd80251d3200f47018035018a110c851844f086e4d5c8568249214a1de43bd83c710361e1c87e808f215e11d485e40258022408c0ba8f05004a00f606e800d801a004481181751e0a00940068011204605ec0be8d5b088200f4008902303760034008902302fa02446ad8455076242b4811838f0016429424e80672136035c35980e7215e4244318967f0fa61f7443b88270c860b6c32340e7a13605947f5807d02f605f40ba86390d66039c1d590a103320a5c49f40e78486426c06b8f051fd603cc6ad83bd0c4e501423a90ab03360402048c43f001a0044811802502ea3c12012ce03028204f47bc400d801a428c012813d1ef200448118d5b0896380c0a08f05012205fc8bd4091804a004481183b9027a3de46ad800d2146112c70181411e0a3c7415583a724ce0e2caec917a80ef03f42ab4055819637ec0474025801a4304851400d9d32120402083e709860034048807700aa0224853849107920fcc0058507004a0054485812f023a3c1202ace030902032c008902301ce161c3bd87830f0e20dc02a887e80ef00347018e99103201da048c00d1c06426c74c843509021e24415883310fe228c13490af212a1984a0a90a6801b1154856800d1d3208bc82f84810122205c9fd83c702750246240804101961e2413c809081cf128424f90af10b2) (q (ReplayFast.packedGroup 6 0x43b2283c02d08e245d222dc0950142116cb26846f17b6463a280c16502e6026c1b186d904b209f4331803122f2042c36b87090df21c346ef44f98e2238f227ac1730db246121dcd63d0771137e4f4866f13f1104e7508ed90c223b321dcc2db00160ee21ebc8e30ce6290a1dcc52b22be0d5c1eb83b9121d0f5e1eb834d869a23121ebc11d09c623243398960877325e44df8947284a1fe43f792f085b70b6c29782db195a0ee216dc41307ae0b6c50d807900fa020403d807f001624c422989d909be068c35d8a6f20ee15bc42a88530ffa22c4a12896714ca19c43399469136e23cc23f80a1138a096c24a8f371d59137e1eb841305b6286c005893108a6276420983d705b6286c26f86bb14dd137e03e808120ee213c4318e3885b7002c26f84f5010214b416d89be89eb114c04082db1225137e26f89e089c722fca1244df923228544e187530995104e1eb8a3114162794278807d0102002c29f81b910aa1ff4a1280db08261bdca85856929dd104e51a841313c9114e08e90b6882701f42bd94ee87af24d41c5c38b077329243378a64871729941c5922d0ce226da1c5c8f30ce629921a6c67312550b9636884ff09f613f42468a3b077200c2037c3a900de02c4a824129aaba137c8b140ad816219d45d4406f816201bc0948413069a06041eb815900de0ea4056838b06ae02c437f825b05ca0cb40dc8675180613c409b94cf24f6170c2f281df1ca23e7a209c06f016216ba1a6c67500de0f5c1ab80b10cee2aa45fb825b20c60d2c16e8f7c80df0ea405683d7016219dc33a806f08a645b444b88950fc21fac421834d04b6104a229c357154a096c1a581ad2b9101be33a80ad07ae02c433b815900de2a941728b1b22d606b455688a12926203c27c8c0080df0f5c0ac814f0cea0ea4056838b016219dc2ef86ff22da557444b889511422a9c3f0916f101e0b94a768b1d1816479403780d509e9104e1c583570aca104ca9f8111025a552c8f28a78882715940959526869b0d5c1a5834d06ca0b7450e438b86ae4ecc1c543d78cea02c420983d717ee2dcc1b392e887af02c433783d6882702c43208bfd07af2dec4d48c0e815b02c405686410cea2ff405886411b9a2fba056c675015906be2098257012a114a056c00b016219dc3838897112a227c45087eb10ce203c05684e307ae06e43748afb035e36cc6408b2287af02c43838897112a1fac44f88671142203c271850106c620ec3fb87e105be52c40ef942d16e20f5c5b94501816219dc5548a870dd236cc0d7887b2c85138e00580ad01621c1c450880f112e20ec33b84f9154629cc2718aa489f302c42ef84dd09eb2ee41ab93f31c8e2e8499d80df01361396178831a815b02c43838897107602b45f98b291802138e16f83d78a4a46ca056c0b10e0e225c450880f0cee22548b784e3015a0f5c0dc94ed16350f5e38388a1101e49640ef93f30576572a056c3630dd21fdc3f080b107521394181866f0fe622a47dc83930cf615a40d180d30576593426d83d7167657d4056947c89cb2ca45be8fc12961138e5598aa929da2a9226fc14f08b21db20d7c7f706ce590c8b3866f035e2dd41c944db86c6156c2098e790735133e17489ea87cb02c4555438b87ca14040ae838b0f560d32263c00b15f112966858cff0d56343a194c32911d91106095812502d61104248d29f051d1236017845b8bba116a22ec0870899116e12c844c86db02241b6444d8cce53843354441aa4200c221ac74f05b24eea206cd010e4d0c563e88348854319cc53b42518cde2cf206ac1110016041408e811301aa10cc093800b020a094465785c50a52052e2b28c7505be328c0a5851701ea13a413d8c8e84a3049c219863b18d6094464c814b01ea0cfc6434251881a1f3a0a5c4050f9d044e06a800b020a047421993650232044c2b2800b020a0b7c08c86e90c721c1444a889f0fd61e8c190814b041201c418a93e306590466128864102310946128813718cd094631f8119826e3d72089c1110016041408e8433027a159437480d50232044c16f84350a521c1499488950fd60c8415082510a2e11042748603299d0946218844304a23d6c5a4849d23bd10d6374814b0f4a49b206ac00b020a047421981190226044409f81450a5210d40d1813d0dd2002c08280d501ea110431e863f192e3d7464287052b36552a220c0f5027a15940ab847f088236fc7cf8075087e11444428fa11f4a06f403383c7093a13e2220c00b065a306c1ae8c9518ce320caff818681ab10c4221844b1bb2377424e80d50e0a0b7c44a93290fd6064c190860905423f2221ac1a318f2372c3e74433978653f4624440d8a522f0c62480b10c7e30fa201c9a917050ffe3378bc687eb1be457743f38016288a1f7c159159e4d5405d88b5218e199a196c00b06590fb631c873287b71ba48e688992962174438143d58b3238f21e6c5611f010f260ef8ae2878720fc3b743bba64a4792115c905045504061b1810087730d8c20642e58aca0b921d8c3630ef9065e0cb926e859f0b3c1ea43ab801e2d7a1c5c08710050c2e365830a86c302fc7ac41ff8baa07fa048c04101210d4e49d86bf2b550d1637b941a82fb20ec427817c83d30d5456841b9969a07a4461922d037107a63378b4a837306e453d417f8e2e05fa0e8c3e723d106e63398b4c8237) (ReplayFast.packedGroup 6 0x1a44804847f0e961bdc36c807d01020f7438b90150c1240620adc12100f61d2c00586d900fa020403f91dd02b63ff4808905b0cbe073c44882fb1fce3f848028391119e240c0f189890cae51ea0adc12100f61d2c36c815182e205cc393407b8dee1b64040807b00fe3aac742815b292a47740a8865f2ce1056e03d808100fe3aac8778e8482431b64040807b00fe0714090815b03fe09f47558e8502c25254a5b917506820434a86416185ce071413e807b010201fc755815b02c23b0ca50879082c3020413e807b038a058476b812102b607fc1078ed282c3071403d808104fa056c74294c71d860b9c09081611cea07fc769818d0a3e3b2c17f807b010201fc7358eaa85ff01ec0408629062e3a7a173c12102b6071413e81ff00f202fc19b8c7100f6020405f8e8502c239d476983891d860b9c25f839b1d950b9e040807b1da63b5c842872b149e19d44dd427d83fe056c09081c50db201ec17f80bf2a5e12ec25b838906960c040b0912f27fa198c36b86f904fa11fc8b282e708250bfe0ff815b0242071436c82ff23720d2c1f086f70d1252541a088f087c301ec03f8079298e3a9c1f089ef20d50f8603f807b237205847348ead231a3aa41cdc51f03190d2e0e281ff02b60d8ca5b879900f6071403f8eb103fe52dc756815b0242083c75342ff83fe056c09081c500f61984a5b834b0df20e1c23f8fd122ca0c04209816105fd0d2e0ff815b02421984a5b86d920a60c0489793fd27e90c060ff94b702b6071403e807b1d0e3a24741872b13320d9c4b642ff84fa0b9e0c6807b041e3b3c28f8e7a84fb01ec7628ec11cde147c4f28a030ade2782107c72b031a28d42b58a2083ff04840ad81c503fe12e42c841ffa33a1b64742912f02a21b5c2c8807b0102130425e85d51dae3b2c23f820f0c0a3a7c76a82291d7507ce486898e82b707140ad807904b6386c28e91b882b701e44f79422824303bc2ad81c506c601e40908689245a07cc23184fb08ce41340ad803109220aec4868111025a07fc13e89610cde255a13ec4e30372240c528891283ff25b4271893683e7002c09081c506c601e4040807b00fe11ac838830113b63aac45b81e482430d8c36c81210e964e12090c1c500fa01ec03f81f3024239fc8298e8303fe19c428041ff94d60da44b041f387c22642090c15b03fe156c0e280790242558c0f986d10bb657ec331827c83e70484ab180b50ab6056c0ff81c500f207ccafd847104fa0964173816305aa136a173c47100f2156c36c9185123e15c213ec363051a0a2c101890c83e70d8c0e287b30db2156c8c2808100f6152c7618ed30cca462c0c6853d010201ec73a851f1d9618a438a92e6831b25f45018369129904860e28079010201ec03f81210da2151c2a58eab1da6245433282571d962f6c45e8ed1030206ec73a8e8d0a3e4a9a090c15b03fe156c0e2836309de06ec0c683f304fa47f473c81f302420b9c17f427d80f2020403d8911018211bc73a8e8d028636da101d1fd060e080a0ffc55b038a0d8c03c84fb04fa119c0ad834b2bf611c423781ff037655cc1cd41ff89f60d2cafd86d90ab646141b1846702b602cc0ff935f121a15c424888cc83ff13ecafd84710ab60d8c36c812b024207fc12c828d02aa1be44a5439b86c606ec060818d025611040ff82a686970d8c233815b0ab6558c2cb84c1037659340c6812b05fd09f636c93dc838b0d8c36c827d0e964e140e2827d0e96002c050834b21f6109c1cd867513450e6e03e80810736379a213c67513390e6e1cd867512110e6e42a87fd284a19d44a0434b838a09f43a5800b00fa0204a098957141e2484a1287fb21f6214c6f389c885e31394831427d814209f41cd84df038a0d2c03e808100fe19c427c8974838b0d8c0e2809501360bc21a5c671134d0bc603c906304b61b4c178842706950e6e03e8081145a2644535895b142d09f60e2839b0ab613d413e8a6b132201f403f80ef12c23adc3fe88b3201e27e213ec0a100fa01fc07783e104fa143c7ff90532025143e03e807f099226ec4a08eb70ffa22cc80789a084fb028413e84c90a0326ec1b4894084fb0d8c36c807d010201fc80b8fff04fa19849c29007203a1aa48058713203513d6519961c88b7002c48143e18ce225d21cdc0a108b5071627a874b038a0f840ad8095013607fc332866b04b225cc1cd43e189ea1d2c050807d010201fc1f0845b0a0219c44ba89bb09f3250427c89a28a0301f4040807f132229ac4b08a1709f3475c75b445b934e19c451643e1838a13d43a5809b02b207fc24241c588b613d43a593f90136176427c84f50e96116c13f909d014207141f084df94d619c44dd43e180fa0f844c48957141e27a41b4959087c3463413f8a330db2137c23f86f90baa0f84a278a410d261a543a587110666087422b44df8dd601f403f84df0cea15cc4ba928b12810716050848d02d605cc04d807902b207144c08501131219d44ba45018a0229ac3378a4e8a031404283c6750cde26ca280c07d139249f450744f989ea1d2c22d827f213a0284606445b89ea1d2c050807909f211cc22d8c0c88e7025404d80a101de056412d93f303de12340ff855c88b701e427a84f90e964fe451981650136028403f85070a023dcc22d839b231a11cc22680bf0976175432d847f042e4334646902d0b3a))) (q (ReplayFast.packedGroup 6 0x19bc5a241298cb61bdc297874b001604a459c81b913522c04a8381b9123654048cd8b1d081e13241b2801e82531bdc297874b28360a7415981290e961bdc52a934518a50ace06d8a5516fd0a76a80867117ea28545f44289851233842ba8c88851332443398ada84fb09f4256849f22a109f68a784a122a909b613e826d04e635aa13ecd4704d2352212eca0d1cc609b483942118e361c8c1e08ec883ff398418387ac831b1d4c4e7818d04220b4c0ff8df7051107fe7c886cb281a0b4c3a98e13027a08440ff8fe3236e1b6410e84510a5e10fc006966f23464e742ad81691cbe164c646849906f643cc981911484231d4c10841ff831a07647f18753071e112c8878e1305a6084475f804103fd084636c889083ff43d41328ebf03fe44040ea821d051107fe0068295114d07663a989ce831b3f8c3a9835b05a62e9c8258211049105ce5ff867118e905c62c7964f0e8d057e3a390850a861c9a099d1290c124452094cbb50a5e0d9c0058b2d05c203cc0d687e3072a077c40487f7211609341378ab70a0a2fa43388c36824319bc61940f581e62fa42648c36810312cc060407f86fe1d1c084938880fb0dfc1ae874f02e501ee33983aa80f301e444b807a80f301e403dd16b00f501e6005807d00f20d3203ec07d00f201fc44a916f109e04841c7807b001602040dc80ef122604a448c408186aa096c090807b0dfe04cc48983ab126e1b9c1b782b280fb002c03c87f7024201f4a1088fc80f3020403c82f500fe1fdc07a81df02be0b6c20893c282bf01e43fb94250cde2582040c0790fee509417a89410cf2232433a857505b501e603c815f02e21d8c04086770cea23420b8c1df01eb1f84a58408191c619e44d6407980fe101403f87e102e2077c17e81111f5a0bdc35f80790ac6057c28b80f509fe38fc040415188ca09743324081909e01f404081510cee14fc46e417185be057c03f87e105f204448d4807b01620f5a0afc1211142203c3f0807904b6057c5678adf0242077c17e82f702220b7471d8365072a068c6e5415f82420e3c077812100fe228440787e102be077c5d086d505ba1b4c17c87cb148d057e3f0864d109e0bdc35f850702a301f4040853f141d01fe03f815f02a226740b8922d139105c60a8807f031a26720a8c07f02be0544040807d109e379c3fb8121071e05c44d180ef12825094005890882e3020403e884f1bce05c4507818d816201ea0b8c7f700f60c6400580b105b505460af87f7245a002c2ef8909284a05420afc1710ec606340af8673136607c4100808100fa213c6f385cf00f2285c23589552bc237f20c6c8d50ce627520b8c3d703b20f5c33b815f91a20634040807d109e379c46e87f7284a0b3c464407f8cea01fc0af87630cf2238a0afc7e103be19e400581fe80ff020403e884f04fa379c3fb815f03be01fa0afc121071e1d8c50780ef00160b6a03fc4750fc2002ca58884f0fee048403c807f124205c48b3815f11f909f63fb89c90cf22354005890f284a19344a341d98cee2352090c07b02421c14374807a824304840ec827d05390b6ea178920853b01ec1d48a4284fb002c44b87e101da24aa0b8c07d010205c20ecc8970fee048403d83a903b20a7400582db0c9a1fdc03e807f04fa0fdc47e42db8e9e002c1ad8079124250944ab837f02e7269412d8df902e6081214ec89703b201ec1d4889522de1fdc03c829d149e1ba4822895704b60acc1b28495014219c44d642b38e5e511c33d944f08fd0a760ec800b053a48b43388908853b225c13ec7e101d9076603d83a90ce6238c3b18897109e1f8403e808103be076446e8de711aa19c4468827d0e9e1d5447c907711c109f62b1905503ff52c446241d983b219c446841d98b9e172c24182b3059e4a120b8c90f1bce2462090c45b1322048433988ce82430bd40b8898900fa01fc326893d02421d8a0b8c07b0dd2264403e80810c821c0c44b87f7109e05c407789830a7e13c44be418d801623120b8c903284a24f20a8c9410c9a26b2090c1df28a901ee1c582db077201ec0b881510016063437b874b0242282c48c846114aa270a090c07b031a296c005812103b201ec0c6874b0242296c230845303fd0636005815102e209f414e812102e20544005818d04fb282c48c8a2104fa0b7c49d89e085630b04513418d94a6063214ec07d010228d414e89e484fb0dbc510420f823a2a420ffc8d50cf226720ecc8c50cf224220e2c11d01e5054603d8121059e0544468867111dd05463398679136501ee03d812100fa002c0b88151119223140ec965e82e304840b841518242054403d81ff101207144b082c12a8107fe03e807f0fee19cc75b8960838b0da40e241d991c206b446741c580fa01fc19c87f7101206b4b07407b80f604840c6c8f90ce629aa0b0cfd101cd056e2438f1082a323843398a2c80f701e403d952f02a25254a5b8985118d05460a8807b02421d2c36c815b02c2477403f807d1ff246e432e889105f63f747fa839102e3233c339899082c301ec090815102b61cfc03f807d2006199c03e807f0baa11fc7e88ffb0c2218147f48bdf04523fda0add52f0dee1b6433091dd23f215142c8415180f61a3ca4a9439070901ee3a581210db201ec0a8815b024201f4040807f1ffa0ac40ed808100fa01fc7fe812102b647040ec917d1fe2) (q (ReplayFast.packedGroup 6 0x8c09b81a3024e06dc1d1874f036625bc1fd87430d861d1c2b48029027a0ebc1d9800b009e0c8c2ad858f02be108c0609025052201ac7cb8fb11fae01f4354867f1faa08fc11a8ddd1ede00e47f283e106e600f4549407d994632bc5799387296501ae09b81a3113601ac6578a150b8a52cc62687e702961e8cac0404f802a06dc1d181b312de0fec027406b89922812014c02300160eac3388b26802b00a4035865b002901ae01187ce809f1d3c167403d9732078c58340298cb200568db80150b9e50f471e8029045e42c4026898b00d214c2014d1b700460054a6f93f1024e092416c869d02c2421200ac023236e049c3a7801506b60b4c9a08e1307022e9c071889307f6593410b80e71fa201fa00ac023236e002c1c78029002a42c487a803d00d60924025804f1d7e081c4f880c9037a43744b187c880d707348be943112c6589a01ed0f50496090c841804b22fa3afc86290dc802b00a48db80230e9e002c16c82d1074e005484188f512521b34367806b22ca085cb1c8019005600f405183311bd62a4a035c13d28890056005801b043201ac0138015040d01ae1d382d9004646dc093874f08c20fec07340298052055c1d382d105b246dc01181270e9e01ac8b2807d01ce27dc3ca407d82ae0fea035c15712521b2c1d3874f07f61d1c441866c807b25ac8ba816902e100a601191b72b7a42c4014824b0486012c8be8a0d04ba59b47594029a36e03540058023216204140ef82fd0fbe1fac0148b9905c2008c3a7835d077a0d9450e8c6a805346dc01186772b790026a18842b0011008e03e857500fa173ca9d802900fa1b6c011874f00161d8c01e85cf09120cf417981d308523a5201ec07d00521d3c1bf8e312a161d0c035881f036600f2014c07d022a00a40168856822b045403e84930ec6008c25c8e9500fa124c3b180230e9e4a140e7905b07020d8225cc74f06a20dfca954115836e0452249cae700f90f8e0268762846f08dc8cd41cb8d9654ea08ac49300fa2b9c3b1835d0d96008c3a78489022a3a540e583e30e7608c4a2c449380fa1d3c36d835d0e4e1b3c8d88169103d0cde37483370e09124606d926918b910d65a2954b16790d861858746859f1d0c3a3955915ba0c2a03ec07d0dfe1d3c265853080ff12f4b3d407d86ba008c3a78e7d036e01f403f94190b1a22ac9c489cd078101fe03e81b71cfa008c3a785a900fe0b3c21a874506c222e221ac74f0ac20dc61ae945a80fb2aac0db80230e9e01f421a87470b1a0dc221ace7d07020dfc3e289452832025c751407d8e9e06dc1ae807d1cfa1f14a0c858d0e7e10d40604337912e4efc229407d855a26f2011c55b06ba008c2c7807d066e108e3a7933928b60fec4498742866f008c19b84b915550dc61ae8423077e0dc445d43418d1e061c08891e5164219c4007407d80461d3c0d9800b05b2108c39f855b06ba01f403484cb11fe1b1433286670d1e3eecac191c0866f156c1ae858f00d21d3c19b846b0e4e1a641a0947501824eec04b849280471d3c01184b90982137c55581b31ce20d7445580950922136a26fc4c11ce21d3c44983fb0e8d13062378a61234d0d3e93d84dc80fb01f41a884b90e9e0d3c19b8aaa869f0dfc1a7874f0d2e22ec9dd83fa80fb0dfc1a7807c8973262c034889c896f047ca254499a6b643aa188c6f10621121e56484870aea319a1ebd483286612b41b782df101e1fa43ba8393072a52c48da80d3032a0f5a243c66f18dd120e62f89ed18ae01a4639943306de4174a4184ad0726034c0ca8299081d11fe1ab86b888e320042e786590aea1ccc31244678dea04dc77c41a78ad6555a094c72510ca211caa581a70251118e4f194b088c327dc216445b81e606e406d811d0e6d114e60f8a7d0ce6003a057c671163501e603c80ae888f01e4409444180f224fa213c0790b91104e03c8766882301e4223440f80f2564a205c07915410fde03c923087c301e449243dd80f243a21ebc07927010ee603c92ee873701e4847438b80f21d721c4c0790f350df603c879686f701e494d435580f221a21a6c07911490d2e03c922686831304987433986c6158403489ff28b60b3c36287410cce16341be43379e12478a183cc750ce62b32180d66717c507c63948121851204840f88c8f0a5e1bdca0d8c7f0e961bdc0058b47179614b452a8c3685ff00d47a442c780be49620f8c1f1180e217433c876303f62b5a0f8c30103e2002c5a38b8f1d26101c6458e770dca0b1a0f8c2ff03e248b40f883018162321217fc2fb12ee07c60f887ae85f72b5c33b8c8483e3193442e412183e215d414481f1024204a2167c0b3016a1f02090c121059e19bc5e382fb18aa45b444b88a10fc2203c4dc42fb8ce23012090c2cf0aea533435d812082530a2409481f10aea0bea0cdc19b0fea265a0f8c28903e204a417a41f18ce60a24167866f15a607c431f8e7715aa101c37d869115dd07c63b1820103e2077c3748703112e1f8417e811111be047455b840b0aca260217dc66f190d0bd63398ad8809b07c432c85cf26d61224399804c85cf19bc16dc67315a50b3e005866f056719c45a2936b080e2c72094c52d0dee002ca0d812917662c3c5de8bb529a60b7c9b988390ad21fac9689494825314bc094829d056603cc50a8c5285671bdc094829d0e962954090429d8016) (ReplayFast.packedGroup 6 0x1ac8f2811120ae038a0a5c029008a01bc026855b026a025c011800b0dd21c1444b87e1113e219c2b48c0d0b42068c04389850166052c3a1824d0e3e01ac1a0927b23ca076c05ec1df022215c2043c135008a013404b8c0d0b1e156c043814b12d20fea043c087017a03020a5c045001601bc09a804d0dd21c1444f8867112e1f842b480970ab616840d18aab06c60d0433440e3826a038a05ec2571555025e026802908d6140c0a5809702be199433486d10da61b1404384b10179057e2c78699018225cc0429066812f11ac04b414b88d6156c2a8890107f6025e04b84e10b7104d602688cb022a140c42b41158aea1d8c0ef805f801649ec46d404d822a15d408a804500de008c02f8471009a26ba02fc9af022a0114011800b00be202c44c916a80bf01bc09a805e809b2f54026817d0a4d04d63fb87e106c604d44dc817d168904d61a781df285a52b202fc7e100de11c4597805f13722fb208ac3e301c7002c011845305ae04d403f94eb0d6d01fe03f8abd0cee310203fc66f14d901f605081f280f70d8c14381af051d017e33a8671188101361ff8bca808b002c026836300be01143a68561230a008c37f832d027a362c68e807b1a6a11540a18cce80f71d342b091850d8a06d41fd8f01067101163a68561230a008c0228f810dfe0cb4034c13d0232347202fc5612b85013603d806901c6017c08a807f00fa013437481d1278501f603f800b001e008c1f28b9715d22f5403e925880ff008c005800f0c7229740a581fd07ca2ba403f8bd4829701a4026879c822b008c005800f08e22e0c08a8abd06ce0f6c3fc880b04d5017e37480230016038c37f814b08e204543398a8914ea0d9c1ed880b07261abc02f414b827619c433985cf029618e439988d6829704ec2e786db0dd2002c071806900521c0444b883b27d20f9c9e1848908360bcc214953b0899038e071811b822a002ca668452822b0bac0588e0881c71b6caec407b80d207c201ec2db05f500a6014803d00f6002c2ba84dc80f700a4005803d11b501ae5888db3160500f6014803d0dee002ca3b86f7001648b42f6403d80521bdc00581cb02760eaa014c07b03961b0c014807b0e9a461c361802900f601ac011874d016200f45638bbf26aa2e1c03fd27b00fb09bc6d9403d80d600f4361802900f61b843a680b100fa45b4450880f112a1fac44b87f724f612dc9aa82d71b66278c14d964280fb008c54e867317a901ee014874d0d8600fc555811b00d701ac3b186f700f601ac0fd81f680f7072c035c03d142a1bdca1b403d8dee00f4626806b0ce62afa01ec06b007a189202fc07b0e06228440788970fee177c02f8abd13c62e0a02fc703112a1fac44b87e10ce629d454491e51b66590c021829a807b00f437b86cb07da002c035805f00f7496403d8a7480d715d401ec06b0dee1bec01e8127005201a461c8c2d00162cd462185c51f7e1f7ca5a406b80521d34361803e807b00f4014874d0d86382401fc561230900f601180b100162cbc23886e10e0a49ec44b88a10fee203c01f8b81007a0baa01fc36713c6072455d40298dc200a4037803f01e61c1444a884300fa30a403f806b2a9630ca03fc029007e01bc03e8c4100de19c45f6407d805201fc01486f7007e1b843828897109e03cc03786fb00162cac5978b31075618fc3388b1900d62cb48b191bd08b2130c2b39310807f00a4037800b007e01f40718b63005201bc071807d007e19c401186e10df61c1444a87eb112e1f8460989ab17f22eb425b91e509d61dcca588117029630141918b791b66045484c414b884e3efa071c02900fa00fc071867100161b2c58d87730ce60f9ca218a7281c700a403fc76303be1b84938407d805201bc03f807d01c6046e7a6876281c713ac634407f8016003a03ec02900de00fc03e80e300fe00a43708705112a1fac44b87e10d6e047c037803f00fa1bec6348c8519520c8ca588b971b660c4408ac5e32c8501fe01486e10e0a225c365807e81c726bc011883b0a120f9c5ea80230dc21d8c73b8bcb03be41d41918b6c80fb1bdc37086cb001613b403e83ab0e0a01fc44b407d89da1b8438288971076213c2848c9718d2305423d9162807f00a403786e1007e01f427681cb0e0a225c44f883b109e219c28483e7192e14e4634407d80d61bdc365800b00fa0eacae889af00ff1f8441d850928e252c203ec06b190900fe01481cb027500a6014806b0dee00fc3e7403d8d961b3c01e403f807e1bdc36581f7089250f201fc6f70d96510c0fb40298dee01f40b986f700fa430c03e86f700521ca4090807d0dee305c37b803f00fe15ac16f807d29ae1bec09386e10cb24daca6f83e707fa4fc474791d10616183c30090ca80ff1bdc08d807d8d9654ec03e86f729ae00fc37d8127194631d46578c8f05be171413d407d8dee1b2c03e953b2c6901f637b807d0cde31ac37b922d060d01f637b807d039631e203ec6f70cde01f49168c9880fb1ca40909467007f1bdc00583ab007e543a035c6cb0d9a4eac39c90d8807f1b2c01f804f8cb250f201fc6f7001617b201ece3b0e763c02014cc4d0ce22fc200ac0150df61d3c348874307460e7c0d986fb0e9e1a444bf803f0b6a259200ac023002a0cac0b980150656008c1d1874f036625bc1fd87470ad200a401e937309962fc201ec0150656))))) (q (q (q (ReplayFast.packedGroup 6 0x32e000824481031b149ea84b30ad2023400080cb0136113c6ca8cdd1afa35546c880cf052e020407585b109ce11d403987790ef6498440d88110f0e0ed467a8a331b4610dc6cd8a370ebe474c7a9819d03321bc4aca40818002113c6be8cdd011a355406780cb0136350403987810fb6091403fc0011afa36441c88297281e01fc6b88cf5055e038404040d1832600046be8297019e366c03983e10f0212ac25187db1b56368ca0786611ae1026e04d8cd3008e331a065c445011a000466e8d7d1aaa033c01c814b09a616c470a807308ea122c3bd8cf50f0e0ed2046c443011902d66b08efa811b02d404684370c72077c36286c30db2032c66a821b0c66034466440cb8196364c31c81df0d8a1b0c36c821b0c66357c068c0d10c12049a065c63903be1c8436d86d90dba1b7c76480dd0436035408280d1024e037c73081ff01fe09941d880ca81bf341c3048cfc81a31b7c36d86d9020a035474040cb871e055c00086c90e461b640938d61096a0c540658d770c123562065c6db0db2033c21d87810fb60b2c161863b052e0a4c5608b98811b10dc05a80010e421c8c38d80cb01a235f46ca8d9b00760f1c0468af10282349c10d80df0ef60a0a06fc0011afa033c6cd8d671c2e36ac06f8d7121ee4f6a06fc8b7028a3502046c0011afa033c36d86dd043607fc6b38e6104ca0a0c078877b27b61e1c6b8808d04fe33d206ec6c50d865522068c2350169032e05a823519b902d605a84431b0102d605a80011ae6333c6c680cb1b1610ec3bc881b1dfe10dc6c140cb999e02d410f800d087200046b980cf1b1a385c6c140b5800202d42278248816b12d415b80b5010602de07080c0816b0adc0e6821f086e000405a86611ae6333c6c58ced1ada09a414986af169d02d610b85ff000235cc6678d831b0a00ec997409b807600e46a64001813602d40748001047a02dc11d82250462333c0068d4b037600e421e844f089216b40718d831b0e36046c4851f01a20f1c68e90f707b902de36c86dd02bd02d6000823b047a0322034cd350e421c8c38d80b5081a039403440b59a6a1c843918111030e0604034c1431a39000605a80690472037411087210e361b6436e86df0002331406f81811982071c07f816b0a62155c65e887d0b3602dc669845719b21704065933d0936335a06fc069047208840008cc9016a037439086c50d861c8c38d86d90dba1b7c9938189291e039406f8cc10a6202dc2e081170c5e18dc15680c0822f1b0466a8609026e121a05bccc90db61b1436186d9086e04d466a4001816a01a411080011a6202dc07281171a2504d631986090232049a08bc6d9062e34dc1d0832c816f1c843918cf9030e05040c08d12800302d43908723028605140008187030233da000c0b500d2050c066823901ba08b439186d90dba1b7ca4780e51a2a14c401c85b70b361dec3bf87870f6e045c07f816b0aae04bc6718d1f003202342f589b125b609947b38d251a4634642d480b70002586a08bc0cd0db234440c781b1022b0e3c19640e58e421c8c36e86df049d037639087230e361b7436f8d4119ba045c0a28d27049e2bc2034c6d91b1602d406e80c901ca088c0068069024e04d408a40699b16037436d806881bb02d406480dd0d8a1b0c11195a32bed032669a87210e461c6c66780c9028a4a7420641358c12181c6c184bf1b19045608a80c0816b1b1415386d90dbe05846c580e90e421b6c36187230e361b740608a11027602d409a80d51b12361c206817502c64a74a478ced1a56347407c811907a2361423284d718463e1c2408d8082c31b641d9832c82bf06dc298414b8e421c8c38d86df19ba35040a2814315e201dc69340b5816a02fc3628c9282771b14b2241358d8a1b0c36486c708de37ba094c6db0db2047e5f2806f125d03260648d1c822f050c11c8cdc81bb1b1436180bf01b9045636282a681c7113c224843d1b06361c72b8d808193333c0a18d34817b4aec039409b8d8a4f5204bc1110335021670286a51f2901fe06482730585013602680450a5e310a026c0f3008a310c3a586d9005230a4a0d804d08e24d544d48b80809b2fb4079804518861d2c36c80290e52506c23881ad13522e040948c40808b0114394806f009a01ac04283ad024201fc348827108b2025c374870506b204ec44b8c4118d2213c2b59300812f01fc2ea953b010901fe0058045009a021423a83ad0e5204844bb807f00de1ba437f843316a245ac1dd927b05be13b444b8895023e045c44587eb038648847cd83cb088d01fe04289770dd2002c026806b075a1ca4090870308a6225c41d954700fd021e177967c810b04540268aab00d7096c1ab8087051a508c16a81f900d61db404482f080d7096c1ab8087051a07e4a1182d5010a01aa043c083012a026c178806b82b20c6a026c0e306c61ba402680870ab6154404b804500de008c005813500521c1444b87e100d602f40a5834f03be0a3404a83fa829757b43a4904f257a040205ec66104ae0e143a4406b8ab61544011800b2bf61b4472e86650cd60fec126806b24f602f48f24087812e0114037800b026a01342ad85690dd21c1444b889f0fc2219c60685a10346038c1b1834102961cd4026855b030a0114037804d0ab604d404b802300161ba438288970fc2227c4338569181a16840d18087049a) (ReplayFast.packedGroup 6 0x5d403c8cc4812b006466c808119920194044829500b6334c0478093197e1b7436f805519b6333c00087210db61b6421e82450a6207fc2cd85ad04ca1bf404a8cc50fb22f4c668409b999e023c044808119920a5400c8cd901ae134441a87db05920e3c7644055893e102c6628175197a1204020805481271b6436f808f075602240408cc9052a019400c8cd901ae1b74b2c80450136024c24f80b718b606841cd8679069502de667805b01021b6c36286c30db219ec17680b681271b7404786d90dbe0eacb2c80450136333c02d80810db6024c3bb80b781aa337421e823501b9026e08e8c4e81271b740479659008a020400086db0d8a1b0c36f86530c5e092433d8777183632c2047c08900321ac466c405b80323364044805b0d6602dc66e405b8112023c02d809b197a03240408cc9052a006466c80d70db61b7416287d50f0e024c0f680cb08ea11e483288cd19ad032e39180010136006466c808901ae023c65e805b019202046648295058a1f543c387dd106e024c14589171146126c66f866119ad024e36f86db0dba2a5c23a809281931b6c132826913e2332a04dc08f2c42026c00c8cd91c22335c24d808f01120204664829501ae1b6c36e86b3122e0b1423a87d71d36493c1e98cd50c12474a05bd60d011d026e708808f00b61b6c36f8265064d023e04080012b61022600c80011af23334b238088811b028463c408981121dec3c38001011a33fc0a0813d1a35023600086db0dba1b7ca47808d19d600d44d8808f1aea11d47c3408d8dba1b7c000956702ea03f469981431a35022600086db0dba1b7c2c38d750b6e4d5c0398d4919d600dc67f8d7303fe523c0508f868103022404082650db61b6403f8c78810302248b2809b045200040448723011a0a1c05b8d7d1ae202049698d54816f1b6c36c807f2b79026e0468001010202248b28d731a964b4c6b6408d81121b148b28f710ccd0206040821b199d0206044808119ba01fc36c86db0002333400c8cd90d6632bc36f8723198e045cae04089811a022432980010032032404d808d0bfe1c8c6d280e11b5618a46cd84571b16086c05b40c98136023400c80c9019618743148da51b5603860708d550436362a070c0390d560a6413a8f74819700640648213013602342ff86db0dbe194c6cd94c908ae3ba46aa803905061de440d91d31b4619849698d708193023404440b7851e355470880390506368c96392b68137023400086531af9023604d8001011a086c6b9409b813600040468ccd003235e431c85ff1a9253543c0824b10b6038204dc001011a00643568d78811b17fc00c808d01361aa43598da70c52006431c8d9708ae0004b2380b7007216dc3da877b1b3e1e1c70892e319e5026e04685ff0032026c14c80c90436038400096470bfe21c443b881b0f0601cc2db8007016e355c44086291a9d032604d82990bfe023400c82151b0e03246c6887110ee18a440d87831b06514c0038880813717fc04680190db2084c10a86df07560004b2386390db6026c05b80cb0496032443a88770fae1e0c162945326ae099401b80088193055c31c85ff0d86190c323806f14221d6406440cb8002591c36c80cb01c3191c32186df1835032e43a87d7022a0b2205bcd530436361a04dc03905063dd43c081e316d5023636c86df0032336435983ab01ae17fc10486db0dba023402286e90136190c65888750e0a1f5c44a88a122de1fac1eb9539052e0b2204dc3a91d92333a046c01919b21acc00086db0e461b6436f8647195e21c440d8ccf0436331c04d95c108620a3c66a8e1123a6335a03fc6c50dba01145ac8e1c803301fc0ab808d00021c8c06580eb096a0adc00c80b7051d03462f58d2e8137331c2f58cd2803310dc06580e501d600642ff808d0886026c03f86390d8a1b0c36486c701a24dbc4fd8def01c204a406580eb056e01fc0ab869a81c3000466d8d991af64cbc6d040d1819603ac15b84b50cf601fc0ab808d01a204d405b80e0826b01fc39086db0e461c6c09a814b18b604ec1b2820482972bb43208af482771b6c62d8a8507520dd454741358db2082436487230dbe2bdc54082df1f160d941a390b281c300041368ceb19ca099c6744019856e01fc04680010db61b1439186d90dba22f40229165042e0a1c33580192b7a056c1368ceb01c2339208bd165050d03ae03f8437019618e436186c50c5a3872072c5a901c71b6436e853081a31b6436e86db008a31e2065c07f0c720234065407f889e33740468443013600046be82830ef2206c03f86d90dba03442d4853081a310dc2278d9b088636541e387210e461c6c36c86dd1b5212a4210841f0a3e349c94e8af101a20ae4a42869b0a6103462ff86c30d921c6c05a8741056a06048b293fe80ff01fc2278cdc81133374040c229199d01fe04085ff00021b1436180d1086e110c22786331b3653246ca8d7d056e0f1c06785b70ef21e0440d87db0842474c2548da31b520224269807f1a810346046844f1aa902060468081089e33746aa80391b2216ec6a0843701a1020638d86c301021d1404680e31c2a22f4227800119ba35f46aa8d911b5236ac0678039052e068425683e081c71b1438d86c301021d1426c918b146611d40468001089e33746be8d5519ea0dac1da40e1997a4b4c67440dd99a63354663841d1991)) (q (ReplayFast.packedGroup 6 0x562c08e87df0fc200448b78809290650cc1c983950546065425680d3081d00de3388c02806701a40198055190a02c442e40338cde00dc02a800b007a2f1c5a2803300f22e341738091104901e6144806b05b500ce02a800b168a00f45e3808900d249fc44a88a122de0b9c0198079171900ce1b4803328f9022603480550c8200f45e38a39024100de02a800b007a01a40ef80890c822f1c01b81208113077c044925900d1022602a829c806f01a43718641168a0dbc01b94b080f30d8c01e8bc700d60a2426793cf07ae2d1201ec06900460a2402a803d00f22e340448c7b00d20dd4a4c8c54811306dc2b08055007a01e45c6800b168a01a401182890dc60d741ba8383242501e61d48068807b00f4169805500d20ea412d906b00f100f602a8069075200f202ac05501110256137938280ab01a402a82c700d102260058088812713642894091812e0cea047c895114245bc407949d1dbd02265a386730ce229e49168b1c8103002c5f34079980a19c442e4069aa6e323c17a922d181219c4647406381a60d2a00cc01924fd015e3378c7e805300a44a840559e9a1e72021c32b027a3e9a01dc00b16ad00de3ef87e122de20245a1872e80671b8c3f992152bea536c341804304ce40ca012c0d3032a0d2a00cc6e30c7e1abc35093911dbe2c445b488ad05be1fdc7c5887b0669000602a8037003200941198000804b00cc00c843f29921c8436d87230e361b6436e8d8b01aa00942064001803210fc2258033000200ec6d540018066006421f94c90896114400086db0db21b7406a8227004a02d42528cfb25b2341201dc0191b3636546aa8227083a359a01bc0370066006401d80552992114422580e30b3616b4031807901021aa402b80691a71020600086db0db2346c6bb81190c0a049a02bc0790032015c68e8d211a4a089c3ff8d1680af1b6436d811900ae049c3028d9280c700cc0008dab1a4e35f46d28d9b1a82018c0c882991f5e035c24e8837071101fe040814c80f300cc00c80011afe369c6948d8d1a86367406b849d0322089c9818d6880d3006469f8d3b1a6a12741e38605046603449ae405780c61aa414c80190e421c8c36e80d30322104c6cb84a108820fca01dc43f003100de01b80190076115401980010032112c21f8d931b3635dc6ce8d211b32365c13e86a90532018c0cf80d7073612042208cf080771b6436e85310032112c02a871b0e42170401d84190066532400c86d9044e02d409384870dd21c1444f87a300f2349c28f8da8807700cc0008d8d1a3a36246c38d8b1b0235cc14c819f01ae104a019c019007608cc00c84550002114403486db0db200ec362844b0d8610fc4f980d51afa015c019965880d3015401d807f0dbe006436e907d01fe0094113800108a210fc22580691b2a35f46aa8da51ace349c6968d9b008e035c14a81bf078e12749a840698dba1b6429886c500761b0c00c8451089610fc4f986df0db61b64082936500d201e4040c3e90f4101a638d806921a501fe00c803b044e015c39086c50d861c8c38d86d915e2114421f844b13e6037c09340578076015c0d1807f0dba011400c80710db61b7c60d8c4516ae04740a687a524e501fe01d867b0eee316c03f81a1003208cc000823f044e35f46aa8d670896114421f829700ca06fc6ca8da51b36011c06b849f078e0dec1c5831701e204e4693407f8076481c44f87a300ae01e600c844b0032068c03886db0d8a1b0c36c8451087e27cc06a814c80af015c034c03b003200045f5821080af015c071405b8cde2f3202bc0190e421c6c22885c080771b6436e803b0a61015622a80188077006401d84551b1500ee0008d73006e361c06b859b00321b6c36c86b3087e112c6c18d81093a1ffc26a800d106608749278d4b0f9a17ac2ff807f195d00de228801880671ac46d24019806e00cc00c805501121ac439087231a7e329c0a18d24806f00dc36c86dd0a621b640db832c806f006404480330d62361a019c05500ae01a402b86d90dbe0eac000801900aa591c04480810db61c8c38d86dd00660a54764838f07820b241b287d705be498493185b700e6001401b803b2c46522c37987df0fd60c7c0a18d2f19f234e4a4781ff03ca3a6a019c0012c8e358c7648d3100021c8c38d838f0782594c01980730f021e0c3ed8837059243e444680ab1ad2359426a84c50e7e166cab140338db61b7436f8033006e00ec01a803919fa357c6738d45025e05ac0ff8a2f20c9015e000801900aa591c044808100ae016c1c783a3012209940478d5d052e0b243eb926126ae01cc01b8078811f1b6c36f829505921f5c93085b726ae01cc01b808f19f6340c3e18317027233da048c0012c8e0b2c3eb926126ae01cc01b8079011e340c18b813d19ed023e94e817519c60c5c677407999ce05d467e405b9d92015e000805501120204120800d0db21b7c1d587210db61c8c38d86dd00ae103401b8f490cee157a02bc6db0dba1b7c02b812f0f8605d413282ff19d901560498cbf011e016c66980890102332414a80650032336406b86dd0dbe523c02a8cdb00f2337c250809b08ea11dc2408cd7197a39142a4956702ea14cc66180f101fa4ebc91a4079812a006466c808119920194044829500b6334c0478093197e015466d8ccf0d8a1b0c66a89f3093a02442178cbd19a2) (q (ReplayFast.packedGroup 6 0x2c2022c023001e00ec2b286ff015601ac3ab403b801e009c01d8aaa8047008c01dc98b001d008e007802300aa009c01d805f206100ee02286e90e0a225c3f082d30076002c37f815704b64fccaf281df03de0414089948a80bf011404e82d300760d4401186ff268202e408f8777143e22a201dc0990076003c3b181df004e017a04cc03b008b035c007403b8046003c02a8575004e1ba404e85a30e0a225444f916f0fd6219c01d80452b2e4ef460c404580aa2e1c5cd857301c900ee02a8e350921003e01d8575001e5334022408f912e22841c1880f0b4d011600780550132310201dc11b0ec6077c93d800e803315d4739400f801e15d400588db12ee003e022800b00aa1cb401d800f0372373c59e400f808a015401d800b001e02ec58180bf16220da4339808f003102fe005809d08a502ee022800b00aa1cb401d80bb036e2cf48b684eb112e225441d88430a164cd408880de8177002c02a892308a602ec26e4087817e021a075c1dd07f211fa072c055283e2de2058c8950fd6225c3fb80551736476c5ec406f89f613f4368845d05c9015602a852900dd015602a80b1001653344e9405581620152071c56b171503861ae856700f9027e04f803281af009c55540d586062ec2068c0d501c231e40058b5518d6035c5eb82df01c60274019825b01a232cc3768c9901ca19ec33484591e02170c55740e589e24b1492288ad029e213c5d2876c81af035c06a40898112062c2df8d6f291e10243d5906281af03440728cb318d640d437680d715d603ac39888b3101e0e4c1608cae81d703441b78cb281af0344659836f01a232cc63586ed01ca40d439888ad11661f8440783930576035ca5593f281af2e64068838f0a32035c63c40d181d603445cc40eb80162d5419780e081cb002c5aa80e101c731e418c87ce81c31f3c5cc80e123561f9c41f87cf004e1432070c11d004e310a06fcdc30065037628e8484817305742ad825b01de37e4af280b90fa1035e0e487ce81ab002c5aa40d180d611b2065cb6118ee285462740c986c6318a05dc0a104b6391ca118acf03f20b343d581e8807f00fc2ba8a98807f00fc5df40ad815a2efc0058b0d0dd21d8c0ef898b29a211c201fc66f17810006000803e816f0004b0440b580024582055c0012309027e00088fe813b0004af4409b800227fa04bc0010739024e000918681230004081408d80024d52044c0011f950206000828480fb0004393406980021b5a013c52d004d00be37a9152804f14a41828563080a009c28b84e900fa01a4019802f0102008c03786e90e0a225c44a889f109e1fac43380830a722efc5048b868107036c5e692f118b902062b18405004e145c27f807d00d202041b18c78810302344eb402f8ac61014013851709fe13a403e80690066164c08f802f06ba275c0508c7900de45ac44b8895113e213c42188670102317499a8c9a810314eca7a85a0805f0e1c04440278102009c01784050ac6020c12c83b70a09020e041812d02220c1419b4083860a31e2040c12b024a101404080a100fa04ac0928083061102261968b6f220d01f6294807d0002101404f85632c524d5428b8fad0da213fc044809308fe0e943e890c68113158c20285170daa027c1ab81dd013a563426c818b12d606ec043c25f045501f62b184052c520494095807d0c6a00c423483f901763c32040c36d217501f6000812b080a027c2b1962906ae00bc049847f04c2021c3e883ee80d3101412a40558cde16aa021c13717f500f60008e58806f174c9f840338066010c090852d007a2364297803718b219c45fa403780aa00dc4c980f50b1100de01b8c7e80af13ac1e1937080ab00cc33d805518fe19f41fa8c7c80ab1bb4019857300aa21144248847107622c443287310b42167c1b281a301ea3c649b88b47283e2c7202ac57300aa015c33e8c372ba2471a02bd1e11869015633d83f5006500f601980430a5a048401e8bbd08e201545e28993006600f45e581210cf619f45e48e9307e901562978032808700cc297800b0002015409087290066015c3a9852d00862ce40dc8b3b165a1bbc943813709d62c042919355108a37b458e40438066015c29680550242010c33b8ac30656196c0c640438dde0b7c021857f0afa309409b9371023a13ac7bb88390f421fb43b481470292287419085c70b8a03341bb834c80871ca42c98033026e010a02bc055007a3f0a02ac12100663154297852d18f630cc0059531168900f6005803d168e00f41598081007b048402a859b007a14b4019405580fa0154090803300ae14ac63e82b118fd015e090805500fa015c019806918f6192c1ea8c7e80fb01f4048805700aa04841b78089023a562c3f0880928e60e4c1608c58811300cc3a88c3302fe1cf203ec055024201f461b82b1186901f608e81212b161f7c3f0916f101251cca4184830cfa316202bc67700ab015c0d6812100aa077c03cc2df06de1f8a02ac07900ae02442b2808906c60154090838f012e3154548811100f9025e02b81ad12f6048202bc05500f2015c63d407d8cea01f45fa4091807a048203cc079000200cc3a8803e80ab00cc02a8751079a022602a807980d22adc08e9473158501a6295803280ab00cc090852d007b00f41b78a9123ea0474403916f2906007c3518c36807b0dbc50380f3142a) (ReplayFast.packedGroup 6 0x52f4630407f80fe027a052c001015a0b7c04b875301c202e49a489868147196c00040538002196c02940598cae0002029c0011f221b2c7f18e1d00021d4c006809f00023f8c0258029036e02b458f805300b2036c2b780e280b302b404b82e100b201fc2b7809da69230ba03fc0ad0016025c050921901e5016604b80ad0ad64d140794053a252448c89586a70c0e32dc16f8c9d173a2a34243404b8002113c7c886cb0096159c1ae8029036e1d4c6eb84af00b1012e000844f00fd00a600080b106ba1d4c1e294f70176196c014804b00a6105c0514029800200a40c180bb01620d743a992c92126045c09e83c5077e027400082ab29ee029410b800d0a5e196c8db8b1f28361b2c00580bf018200f406b82a91c4e10ac30485f50862387a06bc4c3089608bc748820d20f63da4240956a818353a41e740bf800246dc58f80bf0182039c01e83cf08a2448a060c43f086e4dea05fc8bd2cb601b204ec0010ea60d741df83c5055653dc0148183014a085c006852f0cb646dc05d80b12592424c08b8b1f28361b2c09e80ad0016025c0ef82a90bee10fc228844b20fa03c404e912322264494304803c813b000400691b7163e02fcb2d80e7090e00f441691290d4e027205fc001236e2c7c4f38e6d008604cc05f859d29ca078c55440bf9d163f7c1e8903a817707640004045808a239c712402980021d4c1ae83bf01760d0c04b802929ee0f14155800102aa1b2ca0d40bb80021d4c1ae83bf078a0aac000865b236e0e3205cc0010ea6027a056c0010016025c058852f037202e405d8b19015a2ca44c980bf29ee2c8c33e8b24817f000400580bb016214bc0dc8097163202e40568b29132615cc27589070e2e04dc9439557238e480457d84a1108a212c423837706f220ec42787a510ca59241aa837d105e48e426882bd241e168495586a7023204f47a540bb80020d1400080b9001614bc0dc809701762cdc59984c90b0a561459840bb800214bc00580b903721d4c05d865523360f9c04f91b31072210caa540bb800202e4275852f001606e405d84c90182561405f40c18002002c29781b9099202e42c294a8817f2d742b995568177000405c84eb001614bc0dc8b6116a615cc8e740b98002002c59f9585090e0004005852f037202c458d84c90ea6196c19591b7168215e4059c56f013d02c62478000815b0d1400040a58016025caba40a1838a06e204ec60726ce36c403740978a5a000203fc75306e21c6203dc0010dea04dc16f8753023a3ddc3d087ed028e296418f405b8002002c079807b00e20fa4404811d0cb6025c8db809d00fe016c79190410732523c9ad8179057619bc1b192eb2b86092c894820303f65394011409d8b6601ec03883e910120e649f082bb158a0f24125409780f601c41f4880917a231841cc8ae30576595a03fc3e9101258cc02dc57500b501ee08e807e80d72cfc58a812516c1017e6208c6917aa2d4c5458cb080bb31743378c6080ab194400040459e424a741e74021a416220a00bcb1f22450006000898b0245003e08d87bd00420302000c0170002002c4bb80ad01ae0292000c977015a003c000804500aa0172007c0e5017219bc4bb800e80ab14c400b874d0126025a01ec4870af6383201dc10704a500b608c803280570b7c37790d4802f02c42ba80b88003000401e803a800301ac02a800101760a7c02f802b002e00b4081405f8b9e0d5c2a6807b0c9e11a4200805e813712ec0f5407b8b9e38fc2fd841500621eac05982612a31017e0a8918a8003000402f807b012f25dc056405f800219c402f408989e2069a041c75b006501ae1ab809b007700ec2984055800202b201dc001004e02e2000c06b01060274044815900aa00ec000801d2b9a431c04b4055810614a471d8083011204640a7809d003a028442888af01ba295c22c867b1bce0154a4184708143473404182e9017e0b74044809d294e00742398e468113020c2948083013a00742b0835701ea0284517800b011103d632680b08107193404180b0812f04042f7408384b602842b3808d20d61d5c04b80f480db049c88d40458e520114036800b010607241d540a3a592028a094cfa5027e40f2093d1230a6e402a092c57306de0d4a091c0270161048629985948067153c019411f8aa600ca08dc46b006504660ae8032822f156c0194115a2b21262059c1d503ad021e05980868227173c11b4105809a3112081c35712390106020847c81eb38c424a40ef8c12026205fc0bf075603963378575001d03462b781e6801f003c068406d801e01b206bc00f129d02fe00785ec8177003c09140b9801e07da058c00f0f9d02b60078c788133003c322408f801e1922041c00f17c101ee0078ab080df003c323405f801e2bca02ec00f197501560078c50808b003c5d1403b8686414a011d5ed0065003e00785290046002c007803b1eaa0d8c9d980270aca1bfc037805d065a1ba409e8705112e1f84022834f09ba077c8f2807b022245ec28b844b1b7d0116011800f00763d5402a86e90e0a01141b1856500160e1c7f68f9d026e2cf40568b87011e31b202ec023001e00ec1b193b3004e123401980551eaa01bc005804500ba09942b286ff065a1ba409e8705112e225444f87e10fd6210c4338083086a49ec8f281df0222592c4428dbf0552068c2ff83eb1c72)))) (q (q (ReplayFast.packedGroup 6 0x86c01985eb1e05006e01a80051e623f4431c800b0412181c1228f3f2cee02d41ef8485003500e62f38098806f000400a80351e2e371c0678061000a3cc400185ff0df210c4796843b0ef21e0491b885b013201bc2f586a91e063cfc10d861f1e1602dc14a923b1dca3c4c18b8f2926163cec0cf92d50cc23cca002c0351e2e106400280351e2e000c11382331e163c0c14a860925521f1c43b80990bd6112c7964035800214bc09e800304720ca40748028800b000400a865b1e7a3cc46e380051e1629344a48f3b095604f479f8ee526160c5c79440058002196c79e8f31000a000c10d8f030bd200ce000865b1e7a1abc04740218002000c38b80211e2e177c79e8dc700663cc4002809901de17fc01b8f0a800b033c001887110ee48dc3c18073000a00e498d8f0304363c2a019c43126d50086001822d0ec5007600a80010042002c00e80090dde00cc01f85730b1213ac2cf867b10ca211c757852308320c4c43c85c30c162eac589403386de007609e8033003a00847948fb1002a166c0a0813f1c5a40e48234033802a00cc394838706ae00ea019c021006600541b28729070e00d408c4033802a0074010859b0e5200f401981172a260d5c1c340338b361ca42b78121006500f600a816e8067005479d8fd3027e050482c90391c81007600a801d022200842cd8729000600f41c395dd02de045c08c8357005201443c893a0803b002c0888021007a045c00e8013027a3ec4019816302da05ac8238a23028638b2019c0010016007400980030042044401e81170e2e450453386ef272e15a401180330aae398436891310bf2421c2f58b3c803b00540058021022200f408b9575291e166c3948357003a207408c84f300a21b540198041802a201201ec6bd001200d637792be805300540dd40218016005e02581b8802700541b79426801b0d5c08c8082801300541b78470800f558c1ab802080070054000800b0012388c32d852f236e44940ab8003001a4d6c2cb8007224604f47d2885f033e058c0ba900b1d7a14b421880f9006a523c88692af085a01043bc86f922361e9c38c81531ade2e52006c0091c4601c481e40038002196c00580091c46115c001903d028a378c03b8f1e8007005400091130cb644940018605224e17fc29791b7124d001e00a80091c46030c06280cd1d7a40f408a817510bd000e00080150a5e002432d911308ae44940ab8e23001a177c203809910e221dc40d87830006108400392af00e63af406180cd262640f442b804f022a05d40b2810e8007000432d91250a5e002400685df013221dc3c188730f52115c2039113236e388c05480a70952128c03991232236000c58f922902a6402a006c00d027a3e92006c0010012196c296800b1c4604c40a1885f207a05d4a478de91d7a11d4062803501790026000800b00ea40f403d8fa50252064478f865b0a5e112c296843f236e4494886907d291e55d488983c701e203fc805803d00263af401490f101a6011c10e800d0c120a5400b84130bbe449c004808104fe1c2c86d80910ec21974ad640478002402c1e3865b224a46dc297907f048617ac00b85ff0c0a449c15b869f211a12ec0368022802f026443988710f52206c0cb8425002d00a600083c70cb64494117822320fe00342f580470c120ee443880988027000400a800b0cb614bc03a807b02523c7c296948f087e444c83e80ff007a402caba91b7207a022c0638a2300520d5c98b822f070e436c83f8013220900f60009125236e1c7408b85670e322c7c37c912300da00f404d8605224d00a60008075001614b432d844b092e1bf4014407b80020054005807b1e3e04c403a903d0302402c0c780970cb614bc225843f236e4494050910d222606b40d58471007e047458b92010b120a94209407b800203f4296907c80eb00042978015207101c603881451bc64a7478f40538a560002025c52f0001010e00a84712abe03ca00ac00106560052014d19b1555005600080290086123c00a404380f6000403a80870086014c0148753011a012c04b835d015a30bc600811d099219d478f8c6d02f2408203dc001010e010c029813d00ea1d4c046804b06ba02b404b807b026e28045f94087808600a40db835d015a025c079807b18c9010e03a8053008619c40008029036e025c0798753011a0d74056807b17ed01fe2b4856f005b045c0164043800253dc03a80530ea600a40db808d009606cc1ae86ef016604f40d185a1142621841b2916f28d200848918fa70992010a010c021163e045c08c83490daa047a03ac001012e00a40db81a3015a01d40798c4f05be53dc09e8c2b188e15cc09b85a11f4e21949cd920b211a1fbc7d08fab0c2200ba03ac029036e068c03a8c61017231da03ac00101460634000805329ee028c7c886cf005206dc1ae808700ea2e9c1d38349013e214441e807e80eb0004014805301463e4436781b7089601d4089807f1072213404f81f50002014c7c886cf010e0d743a983bd27fe27c46fb409f829e046494a91eb0af6329203fc4eb29a602b2029c0530ce202940588029036e068c0008753013e01fc06d409f8172000404b875316e2034404f40b9800202b43a9811d0d6a027a029c0ad05be025c01481b700a602e40794053800200a4029867b014a068c3a980a31f221b8452f809e8173) (q (ReplayFast.packedGroup 6 0x146c07d813f028647d420784ed09ee0fc402483f680b70dbc02d406386de0b7c8da805b8fda1fbc3f0880b2981003e02b82df0cfa003c8da805b172d003e1b782df00c61fe43fb91cd0fde202400740638dd61a1c342805700ca1834031867d012a2e5a031c2df05ee01e4515957d1f2a1f7c0ca82bf24b61da428d81ad081e14d49358b8680b71fb43f787e10fee202c23140578cfa015c03085750069015e33e805b00ad00ae1ca802b0725016e16f86850cfa1a1c375805a80bb24cc015939480b70dbc02e857511d6016a02ec36f147e016e0128a1c80af2b2c2ba8c6880ab0b7c01f836f0d0a19f434386eb0cee0154303831d13ea009202ac03f06de19dc16f867d00aa0e4c40487e105f22b2c08e8c2b000643ea02ac03f0dd61a1c33e868506de19dc0108065004a584410585c505be0aec0158395126601e4404819f03be1f843fb888b05f203dc56593f317125854310402b8322018a012c7750fde22cc4058731072a00941c940218b8a0b7c1b786eb00560c7454a81950fe21fbc437880b0c2e0e4c0338062802b0b7c45688af11661f843f7880f001f0be43b8961080070084001400580aa012c043805d012e003c0bc8567022e02ec02b8c0d0016005400284dd023a0224b1740579c5602a2018ca1518c1003e00180210156003a008c0030042024a007c003004204f404b80870182017403d81a300d202341ec806d016a00442ea93d500fa0c94007817702f60d7c1998031044e086c7c24031800601ec19285d527aa002c02d833304c600c46fe8207044e015c22c8e53061a5372036c00300d200840468a5c80d30174555401180160044022405d817a000a02bc56f0ad615b416f809c80a325ec10782a10159004600881b900a22b844728e9306b101463398ca52b163db482e403b807601c2022c04b012e03ca01dc4c9009d00de9b880ce802300cc3398036800704f4005801100b2011402881df03f6025c001871d00761b2ca9d862515c6236a001c01100b2466c025801100a2025c2f883fd008a015c22584430006101c1f381df00b2022c005805d02220244040945b06ae05dc036893908b6031c058862b099201aa02ec1fb0402016402e80812c4a516c0b38dbe80bb00ec034871f2a7d015e02c800b1c7e38dc05b40518022388402c94df061e17f2022c03f00ae00440228e2103be01642e685f50096002c74984430862000c04c867b00ba014459f405d810a55840dc40578022011422f805901163a4c4a14045890e004402c808b0096002c0228b4118ca31dc04b8c2f07d2202443195410d623bb2028c2df06de53fc7028ae51f150116025809700a201140798c6107d222b49e74045812e015c0228c2a80af083c028c00b009606e459f8045944e0dbc358801e8023012c04b80450e520044005805d007e01cc09b8051250e54c42b99201017e3e9c1b2800680a306e403a80510b8a015a02ec00b0096025c04f81b901e6285402e409f808a025c092962f00161ca4107806b024a0322022c0450096002c051808b013e06e45a08b57026e3ea431d806a813f028c04580a7012e028c0458045026e28540668fa8808b004400580a3012e121c0458c4b142a2d72008c00b00aa022c04b809f002200f4020c03f142a01ca008c09f008a004402a808b014e06b4025808b026e3ea47a88157018201040438fa70ad6003a04fc00b012e004402a808b013e0494b1780ad0193002c1078250815b083c035409f812e004402a808b001600fc03985731326027c04b807309d603543539556813f00fca98806a808b0154045800b0096004404b8015000610dc04f80bb0f26114403d803b01a2032c056893901920112068c0550116002c0258011012e00540018437013e02ec3c9845100f600ec49c8045015a3064064cdbf00161cac2b78e29004604248fe861a802b0054264805f01922fcc50a8c008193032401f953100e50326092959680bf2c6c594812500e1005606580150cea017a00ac06f024a2ff2008c04b012e03cc02a800b0372022c00a8209094e0284068866f002200ca00ac04b06b2012c02a80150492430422880c8802b012c03d805500761c7400a824708a2112c064d38f1819005604b800b03720a0406481a30029035602a89fd007d034e275939924050346a398c5c819f06b403940cd989e18ec08240a78f6231da014c0a7005101a6086810b00d1004e009943f0079016e03d80552a89005600a805a80d70054035405f802a017a063c01501a900062338000818b56e400040c3802a0c02060c01522b102fe00a84c6817b05fc00040bb802a554a05cc015124d02de00a95f8816b00548c940b3802a3972058c01516c902b600a895c81534f1c00040a7802a5772052d15f0001027e00a95a081370054a894099a8d60002047d4950001022e8db8000810f00549ad40838e960002040c70b000101ee37c800080ef1bdc0004075802a2f3a01fc015007d01ce00a847080e30054585406f802a2eba036c015070d018600a8bd480a300545e6404f802a2c52023c015162100f600a8b1680771c640004039802a29c201bc015153500d600a8a9e806700545e840218e2a000200dc01515f100160008003000a1c5c79e4005800a3cc421f8001006e00d478b8dc7000a3cc4001870f004210c4796843b0f02216c01c801b1e16) (ReplayFast.packedGroup 5 0x8c08c83572ad100ae005804b037206b401588411076203c43192030ad23cbc047402b812e002c041804b00562cac28883e7009248ac128402b812e06e40d68137028e1e843d287a3107621ac406920f00864f8453a80931631009604b8b33167e52e4027401f812e009c025800b02220284016801f167e013c0158024803f025c016804b001602840888027012e020c00581170056007c01f8073017e13ac1718001107200bc0498f8100e2528c023402f801600ca00fc0970016020c03b801f15fa2bfc06985690165007e005808313520d9c00f84c90092024c58d402d812e0474039804b001602840888027005a30ac0158402805b025c08e80730096002c050808300ee1ee43f094b1004e19c404b81df0106045c3378673009a02ac7528aa28057045c025811906ae026a013c0270106012c0058077005600bc01681ad067e00d452a8049245a0942024c00b054100d604b866f12ee0132016c097005900be04b804b001600fc03984f1006a00bc0dc4039800220e201ac00b012e15ac039954b26e621140be80338ce600e2015c0970096002c0154027812e012c0058027005700ac01f8073009e519c019402b812e012c005802b01e600c40dc402b812e002c0418077035a0cfc6158a55167d009e015803f0096002c01a8027037100d604b84f100e600bea69883905be0002015c0970096002c015802d81e606e405083ba805706b419f80970016020c03b80af14aa2632013c03f00760222012c9a9160900860d683971dd9003e007800b0cfa1ca40358016801f0084016867d0e5219ec0178021001e0b7c3f68024801f0084007867d004e1dd4459802b00e6014c01f9279006500ae16f86eb0b8a0124445402780420b7c012ca1d007d00860108065005a003c2e282df0d0a19f434386eb06de0094b08805d00562024445851b00a90086016800f05be1a1433e8687004e46d45bb8020804f003c2e282df0cfa1bac01a831d0fda222c0138073009313ac01f4035805a19f4394867b005f0d9401a8a570185009e013867500dd00b633b800f8cfa003c0308059001e19ec07687df0fd6421416f803f0bfe04dc0178fd10c0e184409e8fc6801f003c02c802d05be1f7c8e687eb009246d2016ca832961003e02b82df0d0a19f434386eb001e018c032860d0416016cb088049239a21e48f28067027e0dbc1c9880d272a067c2b494b103c203ec27491e5028201fc01684f707ee0e2c33c827901b220c4266406780ae018c02491cd29e5012637586870d0a015c032860d0416016cb08836f05be202c4578395072650cc0ca82bf0822205c33c827504ee0bdc3f287df0ed2))) (q (ReplayFast.packedGroup 4 0x4a001c04b004e04f40028011000206e401480b900d6008c00180171f6a04dc5a0800f090d000e04b800300d604f47db8673028204dc53b8e2f1682024c22880210039009e0088001009606e404b806b0222008c0d6802516822cac0288dcb0ce2017a012c1ad024a26a419f80df1611008e04b8073007a00fc900813f14510086264803b1de62c6a006c1170019006e04b8009166d005e35486a70041004600d800b002e15d426e8011002d007e04b8073024a30a200cc097185e26a45c240178036006400580170381006600b800b003619bc53440178016006c00f8033003e006c15080190036049400b40198036000400c801f8016012c000801b00d606e200dc0970082025c8f287e110121f7c8b780010036007c011948306de0e4c3528c2a8047025c000801b185e007e04b91e50fce20fc3d187df0fd604dc9789611028e2e1401b8357014a03ca00dd1e50fce20fc3f0880910ce1f7c8b793710002012c00d9541041e3bb43588c76803731947ec80308003025c03b80830096007c000801b23ca1f9c3f0883f0f7203cc01893710ce219bc3398bf718ba48b4562401b812e0b7c01f807326e213ac01c4001812e002c02581b9003e009c012802b007e01cc09b920f09d620e4420800110861e9417191c7028e006c2b481a3022e) (q (ReplayFast.packedGroup 3 0xc08e8001000a30bc16f807325e228745c28365018a001e04b80a1035a0cfc003800c800b025c0018011023a01cc0048013000a3d8c6154005812e0044001811d00e60054a41800f188e00141eb884b23ee12b416f89d102221fb43f787e10fee202c17b8395072606940d48299069630ac4f1933501be2e0a009c0970012000c008811d00e6012c050867323ea06b440392f90cde45bc93c801f090e117c55a4009812e000c008811d0011000e00180110002005c1b281110026006c00e8b4106de00fa00ec0b7037213ac00e803d0ae6555c26180eb007500760dc81ad004a0cfc04385970019005e0018001018a) (ReplayFast.packedGroup 1 0x51800b00060044000800500121fbc40580070b36004408e8044800f025c08e8c2f00e6028400c91f506ca001a004c0970022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37849 : (runProg 6 (evenMask 217) (s37849,get4 s37849 0) p37849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h27 h28 h30 h46 h54 h64 h76 h78 h79 h84 h91 h100 h107 h108 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37849 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3609,Z7341,(R u1 Z4 1)⟩,⟨(R u84 Z906 84),(R Z4618 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1744,(R Z5724 u107 107),Z1744,Z1744⟩,⟨Z2616,Z6806,Z2616,Z2616⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3824,(R Z7528 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,Z5206,Z1114,Z1114⟩,⟨Z1937,Z5821,Z1937,Z1937⟩,⟨Z2832,Z6921,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z421 65),Z4262,(R Z7734 u28 28),(R u65 Z421 65)⟩,⟨Z1317,Z5332,Z1317,Z1317⟩,⟨(R u121 Z2126 121),(R Z6130 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7089,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z696 78),Z4438,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1588,Z5545,Z1588,Z1588⟩,⟨Z2423,(R Z6538 u28 28),Z2423,Z2423⟩,⟨Z3357,Z7221,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,Z7405,(R u65 Z26 65)⟩,⟨(R u84 Z1001 84),Z4647,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1788 u36 36),(R Z5751 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2652,(R Z6842 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u78 Z293 78),Z3864,(R Z7588 u28 28),(R u78 Z293 78)⟩,⟨(R u7 Z1146 7),Z5246,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),Z5846,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u54 Z2879 54),Z6968,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R Z465 u14 14),Z4291,(R Z7758 u28 28),(R Z465 u14 14)⟩,⟨(R (R u27 Z1365 27) u28 28),Z5367,(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨(R Z2210 u44 44),Z6206,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3205 126),(R Z7134 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4519 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1637,Z5580,Z1637,Z1637⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6662,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3433,(R Z7250 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R Z7451 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z1017 84),(R Z4682 u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u100 Z1854 100),(R Z5776 u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2677,Z6875,Z2677,Z2677⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3967,Z7618,(R (R u71 Z333 71) u79 79)⟩,⟨Z1197,Z5276,Z1197,Z1197⟩,⟨(R u71 Z2023 71),Z5962,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7002,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z548 12),Z4379,Z7789,(R u12 Z548 12)⟩,⟨Z1485,(R Z5389 u107 107),Z1485,Z1485⟩,⟨(R Z2321 u61 61),Z6342,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R Z3258 u125 125),Z7176,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u1 Z817 1),Z4558,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1656,(R (R Z5622 u107 107) u120 120),Z1656,Z1656⟩,⟨Z2504,Z6739,Z2504,Z2504⟩,⟨Z3500,Z7272,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3758,Z7492,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1067 117),(R Z4721 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1897 u53 53),(R (R Z5799 u107 107) u120 120),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2761 117),Z6898,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z364 71),Z4227,Z7661,(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R Z5295 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2069 100),Z6030,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3018,Z7046,Z3018,Z3018⟩⟩,⟨⟨(R Z651 u79 79),(R Z4411 u120 120),Z7852,(R Z651 u79 79)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5416 u120 120),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6422,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3322,Z7201,Z3322,Z3322⟩⟩,⟨⟨Z881,(R Z4591 u107 107),Z881,Z881⟩,⟨(R u65 Z1703 65),(R Z5650 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u54 Z2566 54),Z6762,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3564,Z7301,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3615,(R Z7356 u28 28),(R u1 Z13 1)⟩,⟨Z917,Z4622,Z917,Z917⟩,⟨(R u100 Z1751 100),Z5730,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2623,Z6812,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3833,Z7536,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1125 u118 118),Z5225,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1957,Z5827,Z1957,Z1957⟩,⟨(R Z2848 u53 53),Z6931,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4271,(R Z7739 u28 28),(R u65 Z428 65)⟩,⟨Z1336,Z5339,Z1336,Z1336⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6146,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3102,Z7101,Z3102,Z3102⟩⟩,⟨⟨(R u78 Z702 78),Z4447,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1603 u79 79),(R (R Z5556 u107 107) u120 120),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2429,(R Z6558 u28 28),Z2429,Z2429⟩,⟨Z3375,Z7226,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,Z7418,(R u65 Z30 65)⟩,⟨(R u84 Z1005 84),Z4655,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u100 Z1794 100),(R Z5755 u107 107),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2658,(R Z6847 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z315 7),Z3880,(R Z7592 u28 28),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),Z5261,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),(R Z5854 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2885,Z6975,Z2885,Z2885⟩⟩,⟨⟨(R u78 Z483 78),(R Z4302 u120 120),(R Z7766 u28 28),(R u78 Z483 78)⟩,⟨(R u84 Z1435 84),Z5372,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6230,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3211,Z7140,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z775 12),Z4528,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1641,(R Z5599 u107 107),Z1641,Z1641⟩,⟨(R u108 Z2485 108),Z6702,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3443,(R Z7255 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z61,Z3722,Z7460,Z61⟩,⟨(R u84 Z1021 84),Z4687,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5781,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6885,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z337 7),Z4199,Z7624,(R u7 Z337 7)⟩,⟨(R Z1207 u20 20),(R Z5280 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2044,Z5978,Z2044,Z2044⟩,⟨(R u121 Z2953 121),Z7010,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z4384,Z7796,(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R Z1496 u125 125),Z5396,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2336,Z6358,Z2336,Z2336⟩,⟨(R Z3263 u125 125),Z7183,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u1 Z827 1),Z4567,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1666 1),Z5627,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2521 57),Z6745,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3517,Z7277,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,Z7503,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R Z4726 u120 120),Z1079,Z1079⟩,⟨(R u117 Z1903 117),(R (R Z5804 u107 107) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6905,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4235,Z7676,(R u71 Z368 71)⟩,⟨(R u121 Z1268 121),(R Z5300 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z6054,Z2083,Z2083⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7051,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4416,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1557,Z5515,Z1557,Z1557⟩,⟨Z2401,Z6446,Z2401,Z2401⟩,⟨Z3327,(R Z7205 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z887 u20 20),(R Z4599 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1717,Z5709,Z1717,Z1717⟩,⟨(R u54 Z2573 54),Z6780,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3570,Z7320,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7364,(R u1 Z18 1)⟩,⟨(R u84 Z944 84),Z4630,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1755,Z5736,Z1755,Z1755⟩,⟨Z2632,Z6817,Z2632,Z2632⟩⟩,⟨⟨Z270,Z3841,Z7556,Z270⟩,⟨Z1129,(R Z5232 u120 120),Z1129,Z1129⟩,⟨(R Z1973 u118 118),(R Z5836 u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u117 Z2862 117),(R Z6949 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z440,(R Z4278 u107 107),(R Z7748 u28 28),Z440⟩,⟨(R u27 Z1352 27),Z5346,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6170,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u108 Z3114 108),Z7112,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4459 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,Z5566,Z1614,Z1614⟩,⟨(R (R Z2449 u79 79) u107 107),Z6594,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3382,Z7235,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,Z7435,(R u65 Z34 65)⟩,⟨(R u84 Z1009 84),Z4667,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5761,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2662,Z6857,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z319 71),Z3885,Z7598,(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),Z5266,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2010 71),(R Z5861 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u54 Z2894 54),Z6981,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z493,Z4307,Z7771,Z493⟩,⟨Z1461,Z5377,Z1461,Z1461⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z6298,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7153,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z782 u14 14),Z4535,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1646,Z5607,Z1646,Z1646⟩,⟨Z2489,Z6718,Z2489,Z2489⟩,⟨Z3449,Z7260,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,Z7474,(R u65 Z66 65)⟩,⟨(R Z1046 u53 53),(R Z4698 u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5788,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u84 Z2701 84),Z6889,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z341 7),Z4211,Z7634,(R u7 Z341 7)⟩,⟨(R u84 Z1213 84),Z5285,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2053 u36 36),Z5994,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2961 121),Z7022,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4390,Z7826,(R Z620 u14 14)⟩,⟨(R u126 Z1530 126),Z5403,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2345 u125 125),Z6378,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3302 126),(R Z7192 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4577 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1675 1),(R Z5635 u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2541 121),Z6752,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3524,Z7282,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3793,Z7511,Z141⟩,⟨(R u54 Z1086 54),Z5195,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u117 Z1914 117),(R Z5809 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6909,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z387,Z4246,(R Z7692 u28 28),Z387⟩,⟨(R u121 Z1280 121),Z5305,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z6074,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),(R Z7072 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4425,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u27 Z1564 27),Z5532,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2406,Z6486,Z2406,Z2406⟩,⟨Z3335,Z7212,Z3335,Z3335⟩⟩,⟨⟨(R u84 Z894 84),(R Z4603 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1733 u36 36),Z5715,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2596,Z6787,Z2596,Z2596⟩,⟨Z3577,Z7326,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,Z7386,(R u65 Z22 65)⟩,⟨(R u84 Z997 84),Z4642,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1765,Z5742,Z1765,Z1765⟩,⟨Z2645,Z6834,Z2645,Z2645⟩⟩,⟨⟨Z289,Z3860,Z7572,Z289⟩,⟨(R u7 Z1139 7),(R Z5238 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,Z5841,Z1977,Z1977⟩,⟨(R u117 Z2866 117),(R Z6961 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u12 Z454 12),Z4283,(R Z7753 u28 28),(R u12 Z454 12)⟩,⟨(R u27 Z1361 27),Z5363,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2200,Z6186,Z2200,Z2200⟩,⟨Z3119,(R Z7128 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z719 7),Z4467,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5575,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2453 u79 79) u107 107),Z6642,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3388,Z7245,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,(R Z7446 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z1013 84),Z4674,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u100 Z1850 100),Z5766,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2666,Z6869,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z326 71),Z3935,Z7612,(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z5270,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2018 71),Z5868,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),(R Z6993 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),Z4312,Z7776,(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5382 u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6318,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3254,Z7162,Z3254,Z3254⟩⟩,⟨⟨Z804,Z4550,Z804,Z804⟩,⟨Z1652,(R Z5614 u120 120),Z1652,Z1652⟩,⟨(R u108 Z2497 108),Z6731,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3488,Z7266,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3753,Z7480,(R u65 Z70 65)⟩,⟨(R u117 Z1056 117),Z4703,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1871,(R (R Z5793 u107 107) u120 120),Z1871,Z1871⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6893,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨Z360,(R Z4218 u107 107),(R Z7646 u28 28),Z360⟩,⟨(R u84 Z1225 84),Z5290,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u100 Z2057 100),Z6010,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7035,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z631 78),Z4402,Z7835,(R u78 Z631 78)⟩,⟨(R u126 Z1539 126),(R Z5409 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2382 126),Z6406,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3317,Z7196,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z854 65),Z4583,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),Z5642,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z6757,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3548,Z7290,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z194,Z3800,(R Z7522 u28 28),Z194⟩,⟨(R u54 Z1095 54),Z5200,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1928,(R Z5816 u107 107),Z1928,Z1928⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6915,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4251,Z7712,(R u1 Z398 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5327,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2102 57),Z6110,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3046 121),Z7079,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4431,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u27 Z1572 27),Z5536,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2412,Z6514,Z2412,Z2412⟩,⟨Z3351,(R Z7217 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z4611 u107 107) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1739 100),(R Z5719 u107 107),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2610,Z6794,Z2610,Z2610⟩,⟨Z3593,Z7334,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,Z7342,(R u1 Z5 1)⟩,⟨Z907,(R Z4619 u107 107),Z907,Z907⟩,⟨Z1746,Z5725,Z1746,Z1746⟩,⟨Z2617,(R Z6808 u28 28),Z2617,Z2617⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3825,(R Z7529 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1116,Z5207,Z1116,Z1116⟩,⟨Z1951,Z5823,Z1951,Z1951⟩,⟨Z2834,Z6923,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z422 65),Z4263,(R Z7735 u28 28),(R u65 Z422 65)⟩,⟨Z1322,Z5334,Z1322,Z1322⟩,⟨(R u121 Z2128 121),Z6134,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7090,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z699 78),Z4439,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1594,(R Z5548 u120 120),Z1594,Z1594⟩,⟨Z2425,(R Z6542 u28 28),Z2425,Z2425⟩,⟨Z3359,Z7222,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,(R Z7413 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z1002 84),Z4648,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1790 u36 36),Z5752,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2655,(R Z6843 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z296,Z3866,(R Z7589 u28 28),Z296⟩,⟨(R u7 Z1148 7),Z5258,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),(R Z5850 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u54 Z2881 54),Z6971,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u78 Z472 78),Z4292,(R Z7760 u28 28),(R u78 Z472 78)⟩,⟨(R (R u27 Z1366 27) u28 28),Z5368,(R (R u27 Z1366 27) u28 28),(R (R u27 Z1366 27) u28 28)⟩,⟨(R Z2212 u44 44),Z6210,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3206 126),(R Z7135 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z758,Z4523,Z758,Z758⟩,⟨Z1638,(R Z5584 u120 120),Z1638,Z1638⟩,⟨(R (R Z2479 u44 44) u64 64),Z6666,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3437,(R Z7251 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R Z7452 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z1018 84),(R Z4683 u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5777,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6876,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z334,Z3971,Z7620,Z334⟩,⟨(R Z1203 u20 20),(R Z5277 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2030,Z5966,Z2030,Z2030⟩,⟨(R u121 Z2949 121),Z7003,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 Z551 12),Z4380,Z7790,(R u12 Z551 12)⟩,⟨Z1487,Z5390,Z1487,Z1487⟩,⟨Z2323,Z6346,Z2323,Z2323⟩,⟨(R Z3259 u125 125),(R Z7178 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u1 Z821 1),Z4559,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1657,(R Z5624 u107 107),Z1657,Z1657⟩,⟨Z2507,Z6741,Z2507,Z2507⟩,⟨Z3501,Z7273,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,Z7495,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,(R Z4722 u120 120),Z1070,Z1070⟩,⟨Z1899,(R Z5800 u107 107),Z1899,Z1899⟩,⟨(R u117 Z2764 117),Z6899,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z365 71),Z4231,Z7667,(R u71 Z365 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5296,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2071,Z6034,Z2071,Z2071⟩,⟨(R u57 Z3019 57),Z7047,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4412 u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5510,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u126 Z2391 126),Z6430,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3323,Z7202,Z3323,Z3323⟩⟩,⟨⟨Z882,(R Z4594 u107 107),Z882,Z882⟩,⟨(R u65 Z1704 65),(R Z5651 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2567 54),Z6763,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3566,Z7308,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3616,(R Z7357 u28 28),(R u1 Z14 1)⟩,⟨(R u27 Z932 27),Z4623,(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R u100 Z1752 100),Z5731,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2625,Z6813,Z2625,Z2625⟩⟩,⟨⟨Z247,Z3835,Z7546,Z247⟩,⟨(R Z1126 u118 118),Z5227,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1963,(R Z5829 u120 120),Z1963,Z1963⟩,⟨(R Z2849 u53 53),(R Z6936 u28 28),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4272,(R Z7742 u28 28),(R u65 Z430 65)⟩,⟨Z1337,Z5341,Z1337,Z1337⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6150,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u108 Z3103 108),Z7102,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u78 Z703 78),Z4450,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1604 u79 79) u91 91),(R Z5558 u107 107),(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨Z2430,(R Z6562 u28 28),Z2430,Z2430⟩,⟨Z3376,Z7227,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,Z7420,(R u65 Z31 65)⟩,⟨(R u84 Z1006 84),(R Z4662 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u100 Z1797 100),(R (R Z5758 u107 107) u120 120),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2659,Z6850,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z316 7),Z3881,(R Z7594 u28 28),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),Z5262,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),Z5855,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2888,Z6976,Z2888,Z2888⟩⟩,⟨⟨(R u78 Z484 78),(R Z4303 u120 120),(R Z7767 u28 28),(R u78 Z484 78)⟩,⟨(R u84 Z1438 84),(R Z5373 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 Z2280 108),(R Z6254 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3231,Z7144,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z776 12),Z4529,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1642,Z5600,Z1642,Z1642⟩,⟨(R u108 Z2486 108),Z6710,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3445,(R Z7256 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3724,Z7462,(R u65 Z62 65)⟩,⟨(R u84 Z1022 84),Z4688,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5782,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2694,Z6886,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z338 7),Z4200,Z7630,(R u7 Z338 7)⟩,⟨(R Z1208 u20 20),(R (R Z5282 u107 107) u120 120),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2050,Z5982,Z2050,Z2050⟩,⟨(R u121 Z2955 121),Z7016,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),(R Z4386 u107 107),Z7802,(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R Z1497 u125 125),Z5397,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2339,(R Z6362 u28 28),Z2339,Z2339⟩,⟨(R u126 Z3291 126),Z7186,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u1 Z830 1),Z4568,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u1 Z1669 1),(R Z5629 u120 120),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2522 57),Z6746,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3519,Z7278,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3764,Z7505,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u54 Z1080 54),(R Z4727 u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u117 Z1905 117),(R Z5805 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6906,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4241 u120 120),Z7677,(R u71 Z369 71)⟩,⟨(R u121 Z1270 121),Z5301,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),Z6058,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3029 57),Z7052,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4418,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u27 Z1558 27),Z5516,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2402,Z6450,Z2402,Z2402⟩,⟨Z3328,Z7208,Z3328,Z3328⟩⟩,⟨⟨(R Z888 u20 20),(R Z4600 u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1720,Z5710,Z1720,Z1720⟩,⟨Z2576,(R Z6783 u28 28),Z2576,Z2576⟩,⟨Z3572,(R Z7322 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,Z7365,(R u65 Z19 65)⟩,⟨(R u84 Z947 84),Z4631,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1756,Z5738,Z1756,Z1756⟩,⟨Z2634,Z6818,Z2634,Z2634⟩⟩,⟨⟨(R Z271 u14 14),Z3854,Z7567,(R Z271 u14 14)⟩,⟨(R u7 Z1132 7),Z5233,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1974 u118 118),Z5837,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u117 Z2863 117),Z6950,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4279 u107 107),(R Z7749 u28 28),(R u12 Z443 12)⟩,⟨(R u27 Z1353 27),Z5347,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u108 Z2166 108),Z6174,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3115,Z7113,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z713 7),Z4462,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5569 u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2450 u79 79) u107 107),Z6602,(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3384,Z7241,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3691,Z7438,Z35⟩,⟨(R u84 Z1010 84),Z4670,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u100 Z1847 100),Z5762,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2663,Z6863,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z321 71),Z3886,Z7599,(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z5267,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2012 71),Z5862,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2897,(R Z6982 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u27 (R u12 Z496 12) 27),Z4308,Z7773,(R u27 (R u12 Z496 12) 27)⟩,⟨Z1464,(R Z5379 u120 120),Z1464,Z1464⟩,⟨Z2295,Z6306,Z2295,Z2295⟩,⟨Z3243,Z7158,Z3243,Z3243⟩⟩,⟨⟨(R u78 Z798 78),(R Z4543 u120 120),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1649,(R Z5608 u107 107),Z1649,Z1649⟩,⟨(R u108 Z2491 108),Z6719,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3469,Z7262,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,Z7476,(R u65 Z67 65)⟩,⟨(R Z1047 u53 53),(R Z4699 u120 120),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u100 Z1863 100),(R Z5789 u107 107),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6890,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u7 Z342 7),Z4212,Z7636,(R u7 Z342 7)⟩,⟨(R u84 Z1219 84),Z5286,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2054,Z5998,Z2054,Z2054⟩,⟨(R u121 Z2962 121),Z7024,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4392,Z7830,(R Z621 u14 14)⟩,⟨(R u126 Z1533 126),(R Z5405 u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2346 u125 125),Z6382,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 Z3303 126),Z7193,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4578 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),Z5638,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z6753,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,Z7284,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3794,(R Z7512 u28 28),(R (R Z164 u20 20) u36 36)⟩,⟨Z1088,Z5197,Z1088,Z1088⟩,⟨Z1919,(R Z5810 u107 107),Z1919,Z1919⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6910,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4247,(R Z7694 u28 28),(R u1 Z392 1)⟩,⟨(R Z1282 u91 91),(R Z5310 u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2097 57),Z6082,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7075,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4426,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u27 Z1565 27),(R Z5533 u107 107),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2407,(R Z6494 u28 28),Z2407,Z2407⟩,⟨Z3337,Z7213,Z3337,Z3337⟩⟩,⟨⟨Z895,(R Z4604 u107 107),Z895,Z895⟩,⟨(R Z1734 u36 36),Z5716,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2602,Z6788,Z2602,Z2602⟩,⟨Z3579,Z7329,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,Z7390,(R u65 Z23 65)⟩,⟨(R u84 Z998 84),Z4643,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1779,(R Z5744 u120 120),Z1779,Z1779⟩,⟨Z2646,Z6837,Z2646,Z2646⟩⟩,⟨⟨(R u78 Z290 78),Z3861,(R Z7578 u28 28),(R u78 Z290 78)⟩,⟨(R u7 Z1141 7),Z5240,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),Z5842,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2868,Z6962,Z2868,Z2868⟩⟩,⟨⟨(R u12 Z455 12),Z4284,(R Z7754 u28 28),(R u12 Z455 12)⟩,⟨(R (R u27 Z1362 27) u28 28),(R Z5364 u107 107),(R (R u27 Z1362 27) u28 28),(R (R u27 Z1362 27) u28 28)⟩,⟨Z2202,Z6190,Z2202,Z2202⟩,⟨(R u126 Z3200 126),(R Z7130 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4468,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1633,Z5576,Z1633,Z1633⟩,⟨Z2454,Z6646,Z2454,Z2454⟩,⟨Z3390,Z7247,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R Z7447 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z1014 84),Z4675,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u100 Z1851 100),Z5768,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2667,Z6871,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z328 71),(R Z3939 u107 107),Z7613,(R u71 Z328 71)⟩,⟨Z1182,Z5271,Z1182,Z1182⟩,⟨(R u71 Z2019 71),(R Z5872 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),(R Z6995 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4370,Z7780,(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5383 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6322,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3255,Z7164,Z3255,Z3255⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4551,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1653,Z5616,Z1653,Z1653⟩,⟨(R u108 Z2498 108),Z6735,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3489,Z7267,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3754,Z7488,(R u65 Z71 65)⟩,⟨(R u117 Z1058 117),Z4704,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1893,(R Z5794 u107 107),Z1893,Z1893⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6894,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4220 u107 107),(R Z7647 u28 28),(R u71 Z361 71)⟩,⟨(R Z1232 u120 120),Z5291,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2058,Z6018,Z2058,Z2058⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7040,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4403,Z7836,(R u78 Z632 78)⟩,⟨(R u126 Z1541 126),Z5410,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6410 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3318,Z7197,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z856 65),Z4584,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),(R Z5644 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6758,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3550,Z7292,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3818,(R Z7523 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,Z5201,Z1103,Z1103⟩,⟨(R u54 Z1930 54),Z5817,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2825,Z6916,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z402 1),Z4258,Z7718,(R u1 Z402 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5329,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2115 121),Z6114,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3055 121),Z7080,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4434 u107 107),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1577,(R Z5539 u120 120),Z1577,Z1577⟩,⟨Z2413,Z6522,Z2413,Z2413⟩,⟨Z3352,Z7218,Z3352,Z3352⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z4612 u107 107) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1740 100),(R Z5720 u107 107),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2611 u118 118),Z6795,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3595,Z7336,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,Z7347,(R u1 Z6 1)⟩,⟨Z909,(R Z4620 u107 107),Z909,Z909⟩,⟨(R u100 Z1749 100),Z5726,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2619,Z6809,Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3829,Z7533,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1119,Z5222,Z1119,Z1119⟩,⟨Z1952,(R Z5825 u120 120),Z1952,Z1952⟩,⟨Z2842,Z6926,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z424 65),Z4264,(R Z7736 u28 28),(R u65 Z424 65)⟩,⟨Z1326,(R Z5337 u120 120),Z1326,Z1326⟩,⟨(R Z2131 u107 107),Z6138,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7097 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z700 78),Z4442,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R Z1600 u79 79) u91 91),Z5550,(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨Z2426,(R Z6546 u28 28),Z2426,Z2426⟩,⟨Z3372,Z7224,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,Z7416,(R u65 Z28 65)⟩,⟨(R u84 Z1003 84),Z4650,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1791,(R Z5753 u107 107),Z1791,Z1791⟩,⟨Z2656,(R Z6845 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z304 7),Z3868,(R Z7590 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R Z5259 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),(R Z5851 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u54 Z2882 54),(R Z6972 u28 28),(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u78 Z473 78),Z4294,(R Z7761 u28 28),(R u78 Z473 78)⟩,⟨(R u84 Z1431 84),(R Z5370 u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2213 u44 44),Z6214,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3209 126),Z7137,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u12 Z764 12),Z4524,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1639,(R Z5585 u120 120),Z1639,Z1639⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6682,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3439,(R Z7252 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,Z7455,(R u1 Z44 1)⟩,⟨(R u84 Z1019 84),(R Z4684 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u100 Z1856 100),Z5778,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6882,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z335 7),Z4191,Z7621,(R u7 Z335 7)⟩,⟨(R Z1205 u20 20),(R Z5278 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2033,Z5970,Z2033,Z2033⟩,⟨(R u121 Z2951 121),Z7006,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 Z557 12),Z4382,Z7794,(R u12 Z557 12)⟩,⟨Z1490,Z5391,Z1490,Z1490⟩,⟨Z2332,Z6350,Z2332,Z2332⟩,⟨(R Z3260 u125 125),Z7181,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u1 Z823 1),Z4562,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1658,Z5625,Z1658,Z1658⟩,⟨(R u57 Z2509 57),Z6742,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,Z7275,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,Z7501,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R Z4723 u120 120),Z1076,Z1076⟩,⟨(R u117 Z1900 117),(R Z5801 u107 107),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6900,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4232,Z7673,(R u71 Z366 71)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5297,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u100 Z2074 100),Z6046,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z3020 57),Z7048,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4414,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1553,Z5511,Z1553,Z1553⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6438,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3325,Z7203,Z3325,Z3325⟩⟩,⟨⟨(R Z885 u20 20),(R Z4595 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1706,Z5652,Z1706,Z1706⟩,⟨Z2570,Z6766,Z2570,Z2570⟩,⟨Z3568,Z7309,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,(R Z7359 u28 28),(R u1 Z15 1)⟩,⟨(R u27 Z935 27),Z4624,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u100 Z1753 100),Z5732,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2626,Z6815,Z2626,Z2626⟩⟩,⟨⟨(R Z268 u14 14),Z3837,Z7552,(R Z268 u14 14)⟩,⟨(R Z1127 u118 118),Z5228,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1971 u118 118),Z5831,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2850,Z6940,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z431 65),Z4274,(R Z7743 u28 28),(R u65 Z431 65)⟩,⟨Z1339,(R Z5343 u107 107),Z1339,Z1339⟩,⟨(R (R Z2160 u44 44) u58 58),Z6162,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3104,Z7104,Z3104,Z3104⟩⟩,⟨⟨(R u78 Z704 78),Z4451,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5560,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2435,(R Z6566 u28 28),Z2435,Z2435⟩,⟨Z3378,Z7231,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,Z7421,(R u65 Z32 65)⟩,⟨(R u84 Z1007 84),(R Z4663 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1817 u107 107),(R Z5759 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2660,Z6851,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z317 7),Z3882,(R Z7595 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),Z5263,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),Z5856,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u54 Z2890 54),Z6979,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4304 u120 120),(R Z7768 u28 28),(R u78 Z485 78)⟩,⟨(R (R Z1443 u76 76) u91 91),Z5374,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6286,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7147,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z777 12),Z4531,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1643,Z5602,Z1643,Z1643⟩,⟨(R u108 Z2487 108),Z6713,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3446,Z7258,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,Z7468,(R u65 Z63 65)⟩,⟨Z1023,Z4690,Z1023,Z1023⟩,⟨(R u100 Z1860 100),(R Z5786 u120 120),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2695 100),Z6887,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z339 7),Z4202,Z7631,(R u7 Z339 7)⟩,⟨(R u84 Z1209 84),(R Z5283 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2051 u36 36),Z5986,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u121 Z2956 121),Z7019,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z4387 u107 107),Z7818,(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R Z1498 u125 125),(R Z5400 u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2342 u125 125),Z6370,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3293 126),Z7187,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4570,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),Z5632,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),Z6749,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3521,Z7280,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3776,Z7506,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,Z4730,Z1082,Z1082⟩,⟨(R u117 Z1909 117),(R Z5806 u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6907 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4242 u120 120),Z7680,(R u71 Z370 71)⟩,⟨(R u121 Z1271 121),Z5302,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),(R Z6062 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3030 57),Z7062,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4419,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u27 Z1559 27),(R Z5518 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2403,(R Z6454 u28 28),Z2403,Z2403⟩,⟨Z3333,Z7209,Z3333,Z3333⟩⟩,⟨⟨(R u84 Z891 84),(R Z4601 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1729,Z5711,Z1729,Z1729⟩,⟨(R u54 Z2579 54),Z6784,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3574,Z7323,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z7377,(R u65 Z20 65)⟩,⟨(R u84 Z950 84),(R Z4638 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1757,(R Z5740 u120 120),Z1757,Z1757⟩,⟨Z2635,Z6823,Z2635,Z2635⟩⟩,⟨⟨(R u78 Z287 78),Z3858,(R Z7568 u28 28),(R u78 Z287 78)⟩,⟨(R u7 Z1135 7),Z5234,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1975 u118 118),Z5838,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u117 Z2864 117),Z6953,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4280 u107 107),(R Z7751 u28 28),(R u12 Z444 12)⟩,⟨(R u27 Z1355 27),(R Z5349 u120 120),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u108 Z2177 108),Z6178,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3116 108),Z7122,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 Z714 7),Z4464,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5572,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u79 79),Z6622,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3385,Z7242,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3694,Z7439,(R u1 Z36 1)⟩,⟨(R u84 Z1011 84),Z4671,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u100 Z1848 100),Z5763,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2664,Z6866,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z322 71),Z3911,Z7602,(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R Z5268 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2013 71),(R Z5866 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2903 u64 64),Z6983,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u27 (R u12 Z499 12) 27),Z4310,Z7774,(R u27 (R u12 Z499 12) 27)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5380,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2308,(R Z6310 u28 28),Z2308,Z2308⟩,⟨Z3245,Z7160,Z3245,Z3245⟩⟩,⟨⟨(R u78 Z799 78),Z4546,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1650,Z5609,Z1650,Z1650⟩,⟨(R u108 Z2493 108),Z6720,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3470,Z7263,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,Z7477,(R u65 Z68 65)⟩,⟨(R Z1049 u53 53),(R Z4700 u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5790 u107 107),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u100 Z2706 100),(R Z6891 u28 28),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u7 Z343 7),Z4215,Z7637,(R u7 Z343 7)⟩,⟨(R u84 Z1220 84),Z5287,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2055 u36 36),Z6002,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2963 121),Z7025,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z623 u14 14),Z4394,Z7831,(R Z623 u14 14)⟩,⟨(R u126 Z1535 126),Z5406,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2377 126),Z6394,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3306 126),Z7194,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4579 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R Z5640 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6754 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3546,Z7285,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3795,Z7513,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u54 Z1089 54),Z5198,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1924,(R (R Z5814 u107 107) u120 120),Z1924,Z1924⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6911,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u1 Z395 1),Z4248,(R Z7695 u28 28),(R u1 Z395 1)⟩,⟨Z1288,(R Z5311 u120 120),Z1288,Z1288⟩,⟨(R u57 Z2099 57),Z6094,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7076,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4427,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u27 Z1566 27),Z5534,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2408,Z6502,Z2408,Z2408⟩,⟨Z3339,Z7214,Z3339,Z3339⟩⟩,⟨⟨Z897,(R (R Z4609 u107 107) u120 120),Z897,Z897⟩,⟨(R Z1735 u36 36),(R Z5717 u107 107),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2607 u118 118),Z6790,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3589,Z7332,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,Z7391,(R u65 Z24 65)⟩,⟨(R u84 Z999 84),Z4644,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1782,Z5745,Z1782,Z1782⟩,⟨Z2649,(R Z6839 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u78 Z291 78),Z3862,Z7581,(R u78 Z291 78)⟩,⟨(R u7 Z1143 7),Z5241,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1984 7),(R Z5844 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2869,Z6964,Z2869,Z2869⟩⟩,⟨⟨(R u12 Z456 12),Z4286,(R Z7756 u28 28),(R u12 Z456 12)⟩,⟨(R (R u27 Z1363 27) u28 28),Z5365,(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨Z2204,(R Z6194 u28 28),Z2204,Z2204⟩,⟨(R u126 Z3202 126),(R Z7131 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4515,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1634,(R Z5578 u120 120),Z1634,Z1634⟩,⟨Z2463,Z6650,Z2463,Z2463⟩,⟨Z3397,(R Z7248 u28 28),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R Z7448 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z1015 84),Z4676,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5771 u120 120),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2668,Z6872,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z329 71),Z3947,Z7615,(R u71 Z329 71)⟩,⟨Z1184,(R Z5274 u120 120),Z1184,Z1184⟩,⟨(R u71 Z2021 71),Z5954,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),(R Z6996 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),Z4371,Z7785,(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107)⟩,⟨Z1475,(R Z5384 u107 107),Z1475,Z1475⟩,⟨(R (R Z2319 u46 46) u61 61),Z6326,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3256,Z7165,Z3256,Z3256⟩⟩,⟨⟨Z811,(R Z4554 u107 107),Z811,Z811⟩,⟨Z1654,(R Z5617 u107 107),Z1654,Z1654⟩,⟨(R u108 Z2499 108),Z6737,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3491,Z7269,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z87,Z3756,Z7489,Z87⟩,⟨(R u117 Z1062 117),Z4706,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1894 u53 53),(R Z5796 u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2757 117),Z6895,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z362 71),Z4223,(R Z7650 u28 28),(R u71 Z362 71)⟩,⟨Z1235,Z5292,Z1235,Z1235⟩,⟨(R u100 Z2061 100),Z6022,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7042,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z635 78),Z4404,Z7840,(R u78 Z635 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5411,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u126 Z2386 126),Z6414,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3319,Z7199,Z3319,Z3319⟩⟩,⟨⟨Z859,Z4586,Z859,Z859⟩,⟨(R u65 Z1700 65),Z5645,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6759,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3551,Z7295,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3821,(R Z7525 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,Z5202,Z1105,Z1105⟩,⟨Z1931,Z5818,Z1931,Z1931⟩,⟨Z2830,Z6918,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z415 65),Z4259,Z7721,(R u65 Z415 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5330,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z6118,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7083,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4435 u107 107),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1581,Z5541,Z1581,Z1581⟩,⟨Z2418,Z6526,Z2418,Z2418⟩,⟨Z3353,Z7219,Z3353,Z3353⟩⟩,⟨⟨(R u84 Z904 84),(R Z4614 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1741 100),(R (R Z5722 u107 107) u120 120),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2612 u118 118),Z6797,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3596,Z7337,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,Z7348,(R u1 Z7 1)⟩,⟨Z915,Z4621,Z915,Z915⟩,⟨(R u100 Z1750 100),(R Z5729 u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2620,Z6811,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3830,Z7534,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u118 118),Z5224,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1954,Z5826,Z1954,Z1954⟩,⟨Z2843,Z6929,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z427 65),Z4269,(R Z7738 u28 28),(R u65 Z427 65)⟩,⟨Z1328,Z5338,Z1328,Z1328⟩,⟨Z2136,Z6142,Z2136,Z2136⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7100,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z701 78),Z4446,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R Z1602 u79 79) u91 91),(R Z5553 u107 107),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨Z2427,(R Z6550 u28 28),Z2427,Z2427⟩,⟨Z3373,Z7225,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,Z7417,(R u65 Z29 65)⟩,⟨(R u84 Z1004 84),Z4654,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u100 Z1792 100),(R Z5754 u107 107),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2657,(R Z6846 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z306 7),Z3875,(R Z7591 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),Z5260,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),Z5852,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2884,Z6973,Z2884,Z2884⟩⟩,⟨⟨Z476,Z4295,(R Z7762 u28 28),Z476⟩,⟨Z1433,Z5371,Z1433,Z1433⟩,⟨(R Z2214 u44 44),Z6226,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7139,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u12 Z765 12),Z4527,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1640,Z5586,Z1640,Z1640⟩,⟨Z2482,Z6686,Z2482,Z2482⟩,⟨Z3441,(R Z7254 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,Z7456,(R u1 Z45 1)⟩,⟨(R u84 Z1020 84),Z4686,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u100 Z1857 100),(R Z5780 u120 120),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6884,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z336 7),Z4192,Z7622,(R u7 Z336 7)⟩,⟨Z1206,(R Z5279 u107 107),Z1206,Z1206⟩,⟨Z2038,Z5974,Z2038,Z2038⟩,⟨(R u121 Z2952 121),Z7007,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z4383,Z7795,(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R Z1495 u125 125),(R Z5394 u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2334,Z6354,Z2334,Z2334⟩,⟨(R Z3261 u125 125),Z7182,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u1 Z825 1),Z4566,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1663 1),Z5626,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2516 57),Z6743,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3506,Z7276,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,(R Z7502 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R Z4724 u120 120),Z1077,Z1077⟩,⟨Z1902,(R Z5802 u107 107),Z1902,Z1902⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6903,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4234,Z7675,(R u71 Z367 71)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z5298,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R Z2080 u120 120),Z6050,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3021 57),Z7050,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4415,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u27 Z1554 27),(R Z5512 u107 107),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6442,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3326,Z7204,Z3326,Z3326⟩⟩,⟨⟨(R Z886 u20 20),(R Z4598 u107 107),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1712,(R Z5708 u107 107),Z1712,Z1712⟩,⟨(R u54 Z2572 54),Z6773,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3569,Z7314,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3619,(R Z7360 u28 28),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),Z4627,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1754 100),(R Z5735 u120 120),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2629,Z6816,Z2629,Z2629⟩⟩,⟨⟨(R Z269 u14 14),Z3840,Z7555,(R Z269 u14 14)⟩,⟨(R Z1128 u118 118),Z5229,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1972,(R Z5835 u120 120),Z1972,Z1972⟩,⟨(R Z2851 u53 53),Z6947,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z436,Z4275,(R Z7746 u28 28),Z436⟩,⟨Z1340,Z5344,Z1340,Z1340⟩,⟨(R (R Z2161 u46 46) u58 58),Z6166,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u108 Z3107 108),Z7107,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4458 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,(R Z5563 u120 120),Z1606,Z1606⟩,⟨Z2441,Z6578,Z2441,Z2441⟩,⟨Z3380,Z7232,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3689,Z7428,(R u65 Z33 65)⟩,⟨(R u84 Z1008 84),Z4666,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u100 Z1845 100),(R Z5760 u107 107),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2661,Z6855,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z318 71),Z3883,(R Z7596 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R Z5265 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2007 71),(R Z5860 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u54 Z2891 54),Z6980,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R Z490 u76 76),Z4306,Z7770,(R Z490 u76 76)⟩,⟨Z1447,Z5376,Z1447,Z1447⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6294,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7152,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z778,Z4532,Z778,Z778⟩,⟨Z1644,(R Z5605 u120 120),Z1644,Z1644⟩,⟨Z2488,Z6717,Z2488,Z2488⟩,⟨Z3447,Z7259,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,Z7472,(R u65 Z64 65)⟩,⟨Z1044,Z4691,Z1044,Z1044⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5787 u120 120),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u84 Z2696 84),Z6888,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z340 7),Z4203,(R Z7633 u28 28),(R u7 Z340 7)⟩,⟨Z1210,(R Z5284 u107 107),Z1210,Z1210⟩,⟨(R Z2052 u36 36),(R Z5990 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2957 121),Z7021,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z599,(R Z4388 u107 107),Z7824,Z599⟩,⟨(R Z1499 u125 125),Z5402,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2344 u125 125),Z6374,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3294 126),Z7189,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4571,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1674 1),Z5633,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6751,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3522,Z7281,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3789,Z7510,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u54 Z1083 54),Z4731,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u117 Z1911 117),(R (R Z5808 u107 107) u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6908,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z386,(R Z4243 u120 120),(R Z7691 u28 28),Z386⟩,⟨(R u121 Z1279 121),(R Z5304 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2091 57),Z6066,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z7069,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4420,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u27 Z1560 27),Z5519,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2404,Z6470,Z2404,Z2404⟩,⟨Z3334,Z7210,Z3334,Z3334⟩⟩,⟨⟨(R u84 Z892 84),(R Z4602 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1730,(R Z5714 u120 120),Z1730,Z1730⟩,⟨(R Z2584 u58 58),Z6786,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3575,Z7325,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,Z7383,(R u65 Z21 65)⟩,⟨(R Z969 u91 91),(R Z4639 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1763,Z5741,Z1763,Z1763⟩,⟨Z2637,Z6833,Z2637,Z2637⟩⟩,⟨⟨(R u78 Z288 78),Z3859,Z7569,(R u78 Z288 78)⟩,⟨(R u7 Z1137 7),Z5236,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1976 u118 118),(R Z5840 u120 120),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u117 Z2865 117),Z6959,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z450,Z4282,(R Z7752 u28 28),Z450⟩,⟨(R u27 Z1358 27),Z5351,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2187,Z6182,Z2187,Z2187⟩,⟨(R u108 Z3117 108),Z7123,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u7 Z716 7),Z4466,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5574 u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2452 u79 79) u107 107),Z6634,(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,⟨Z3386,Z7243,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3696,(R Z7444 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z1012 84),Z4672,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5765 u120 120),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2665,Z6868,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z325 71),Z3923,Z7606,(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z5269,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),(R Z5867 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),Z6986,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u27 (R u12 Z503 12) 27),Z4311,Z7775,(R u27 (R u12 Z503 12) 27)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5381,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2310,Z6314,Z2310,Z2310⟩,⟨Z3246,Z7161,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z800 78),Z4547,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1651,Z5611,Z1651,Z1651⟩,⟨Z2495,Z6725,Z2495,Z2495⟩,⟨Z3472,Z7264,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3750,Z7478,(R u65 Z69 65)⟩,⟨(R u117 Z1053 117),Z4702,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u100 Z1867 100),(R Z5791 u107 107),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u84 Z2707 84),Z6892,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z344 7),Z4216,Z7642,(R u7 Z344 7)⟩,⟨Z1222,(R Z5289 u120 120),Z1222,Z1222⟩,⟨(R Z2056 u36 36),Z6006,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7026,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z625,Z4399,Z7832,Z625⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5407,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u126 Z2380 126),Z6398,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R Z3315 u120 120),Z7195,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u65 Z851 65),Z4582,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),Z5641,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z6755,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3547,Z7286,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3799,Z7516,(R u100 (R u84 Z186 84) 100)⟩,⟨(R u54 Z1092 54),(R Z5199 u107 107),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1925,(R (R Z5815 u107 107) u120 120),Z1925,Z1925⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6912,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u1 Z396 1),Z4250,Z7699,(R u1 Z396 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5312,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2100 57),Z6102,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3045 121),Z7077,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4430,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u27 Z1571 27),Z5535,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2411,Z6506,Z2411,Z2411⟩,⟨Z3341,Z7216,Z3341,Z3341⟩⟩,⟨⟨(R u84 Z901 84),(R (R Z4610 u107 107) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1736 u36 36),(R Z5718 u107 107),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2608 u118 118),Z6791,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3591,(R Z7333 u28 28),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R Z7401 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z1000 84),Z4646,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1787 u36 36),(R Z5750 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2651,(R Z6841 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z292,Z3863,Z7582,Z292⟩,⟨(R u7 Z1145 7),(R Z5244 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1986 7),Z5845,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2876 u120 120),Z6965,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z460,Z4290,(R Z7757 u28 28),Z460⟩,⟨(R (R u27 Z1364 27) u28 28),Z5366,(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨Z2207,Z6202,Z2207,Z2207⟩,⟨(R u126 Z3203 126),(R Z7132 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4518 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1635,Z5579,Z1635,Z1635⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6654,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3413,(R Z7249 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R Z7450 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z1016 84),(R Z4681 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5774,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2671,Z6873,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z332 71),Z3955,Z7617,(R u71 Z332 71)⟩,⟨Z1196,Z5275,Z1196,Z1196⟩,⟨(R u71 Z2022 71),Z5958,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),(R Z6999 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z547 12),Z4372,Z7788,(R u12 Z547 12)⟩,⟨Z1484,(R (R Z5387 u107 107) u120 120),Z1484,Z1484⟩,⟨(R (R Z2320 u46 46) u61 61),Z6330,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3257,Z7166,Z3257,Z3257⟩⟩,⟨⟨(R u1 Z814 1),(R Z4555 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1655,(R Z5619 u107 107),Z1655,Z1655⟩,⟨Z2500,(R Z6738 u28 28),Z2500,Z2500⟩,⟨Z3498,Z7271,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3757,(R Z7491 u28 28),Z88⟩,⟨(R u117 Z1064 117),Z4707,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1895 u53 53),(R Z5797 u107 107),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2758 117),Z6896,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4224,Z7654,(R u71 Z363 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5293,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u100 Z2067 100),Z6026,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z644,(R Z4409 u120 120),Z7842,Z644⟩,⟨(R u126 Z1544 126),(R Z5415 u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2388 126),Z6418,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3321,Z7200,Z3321,Z3321⟩⟩,⟨⟨Z864,(R Z4590 u107 107),Z864,Z864⟩,⟨(R u65 Z1701 65),Z5646,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z6761,Z2560,Z2560⟩,⟨Z3563,(R Z7297 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,(R Z7526 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R Z5205 u120 120),Z1108,Z1108⟩,⟨(R u54 Z1936 54),(R Z5820 u120 120),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2831,Z6920,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z418 65),Z4260,Z7722,(R u65 Z418 65)⟩,⟨Z1316,(R Z5331 u107 107),Z1316,Z1316⟩,⟨(R u121 Z2119 121),Z6126,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,Z7084,Z3071,Z3071⟩⟩,⟨⟨(R u78 Z695 78),(R Z4436 u107 107),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1583,Z5543,Z1583,Z1583⟩,⟨Z2420,Z6530,Z2420,Z2420⟩,⟨Z3355,Z7220,Z3355,Z3355⟩⟩,⟨⟨(R u84 Z905 84),(R Z4616 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1743,(R Z5723 u107 107),Z1743,Z1743⟩,⟨Z2613,Z6800,Z2613,Z2613⟩,⟨Z3608,Z7338,Z3608,Z3608⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37849 ok37849)
