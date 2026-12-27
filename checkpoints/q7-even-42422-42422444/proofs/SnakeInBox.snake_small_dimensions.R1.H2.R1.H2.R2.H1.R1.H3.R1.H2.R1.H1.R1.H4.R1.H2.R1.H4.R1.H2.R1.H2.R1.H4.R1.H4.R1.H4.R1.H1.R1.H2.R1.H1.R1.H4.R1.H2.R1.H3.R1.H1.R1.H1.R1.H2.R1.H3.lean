import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s10990 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 15772459235) (lf 7896017203845363302440) (lf 9518817198302440767492)) (node (lf 6375612447) (lf 3162383) (lf 1053941276905127988) (lf 6375612447)) (node (lf 99517816152213) (lf 3391869) (lf 882780299124572168) (lf 99517816152213)) (node (lf 1495239061920104516) (lf 6198808653873847435288) (lf 1071984265803972646) (lf 1495239061920104516))) (node (node (lf 2214731785) (lf 128108541542568) (lf 92367030583336) (lf 2214731785)) (node (lf 125906229469349) (lf 3547567) (lf 116554675683400) (lf 125906229469349)) (node (lf 8120606761) (lf 10469572636) (lf 104457765601292) (lf 8120606761)) (node (lf 14698586323) (lf 810731503863889944) (lf 127557845958726) (lf 14698586323))) (node (node (lf 14362542231) (lf 909415) (lf 954857687056285740) (lf 14362542231)) (node (lf 92919941079177) (lf 3408225) (lf 8053850188) (lf 92919941079177)) (node (lf 516155) (lf 116559775957036) (lf 82468741136406) (lf 516155)) (node (lf 119311441764505) (lf 981868288093667352) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 972861642219094152) (lf 1728691) (lf 954862082686812212) (lf 972861642219094152)) (node (lf 3288719399) (lf 3457393) (lf 882780298318807048) (lf 3288719399)) (node (lf 56630687899719) (lf 14227767368) (lf 1071961172301299738) (lf 56630687899719)) (node (lf 6510338135) (lf 8412526031313100505116) (lf 6510338135) (lf 6510338135)))) (node (node (node (lf 1409392645) (lf 1603345245797105700) (lf 92364077596712) (lf 1409392645)) (node (lf 53328528744465) (lf 3195173) (lf 1026922976333332538) (lf 53328528744465)) (node (lf 12148048020) (lf 3506557) (lf 1044943974328483848) (lf 12148048020)) (node (lf 7449747535) (lf 756688305114120216) (lf 127557845778480) (lf 7449747535))) (node (node (lf 1220629) (lf 1925227) (lf 810742497369554988) (lf 1220629)) (node (lf 6912548903) (lf 3391821) (lf 1053959967663112264) (lf 6912548903)) (node (lf 11584834534455804051498) (lf 10469965852) (lf 14495858700) (lf 11584834534455804051498)) (node (lf 12544308434414017740820) (lf 954846689523990552) (lf 127558248759390) (lf 12544308434414017740820))) (node (node (lf 2214797335) (lf 1958122) (lf 1026915281094344748) (lf 2214797335)) (node (lf 58827831877675) (lf 3391845) (lf 963886876543598676) (lf 58827831877675)) (node (lf 1450145) (lf 125355869110316) (lf 82468741398550) (lf 1450145)) (node (lf 14564360344) (lf 6346436651858344083484) (lf 14564360344) (lf 14564360344))) (node (node (lf 10404224882845128286226) (lf 958549) (lf 8043735278220454035508) (lf 10404224882845128286226)) (node (lf 11215841098488869093392) (lf 3391859) (lf 1044916486537379848) (lf 11215841098488869093392)) (node (lf 15436792007) (lf 983112) (lf 882793493264105504) (lf 15436792007)) (node (lf 1827034) (lf 8633913981795782049820) (lf 1827034) (lf 1827034)))) (node (node (node (lf 1245321) (lf 127558718603428) (lf 92367030386728) (lf 1245321)) (node (lf 2885984291) (lf 3244337) (lf 102262635233338) (lf 2885984291)) (node (lf 4228177943) (lf 3441023) (lf 127552476282888) (lf 4228177943)) (node (lf 5436448841) (lf 756688308335345688) (lf 972886384317087812) (lf 5436448841))) (node (node (lf 99516339658901) (lf 1630363545429098538) (lf 837764095133827116) (lf 99516339658901)) (node (lf 1384489) (lf 3391829) (lf 125351037239368) (lf 1384489)) (node (lf 1532082) (lf 11274911784) (lf 972859992816402452) (lf 1532082)) (node (lf 972894631594852500) (lf 83569326784536) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 2214797321) (lf 202317522141232) (lf 837768493180338228) (lf 2214797321)) (node (lf 26941055131661) (lf 3359083) (lf 1053958869091172436) (lf 26941055131661)) (node (lf 46734412161093) (lf 119858847760436) (lf 855771894291628058) (lf 46734412161093)) (node (lf 1558295504352788506) (lf 774704902915325980) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 15944730714125) (lf 25502318652) (lf 8634040095779488186420) (lf 15944730714125)) (node (lf 434227) (lf 3408249) (lf 972865489569316872) (lf 434227)) (node (lf 44535120437257) (lf 128657491050586) (lf 972874287541518372) (lf 44535120437257)) (node (lf 193520556703776) (lf 1053928081825792028) (lf 193520556703776) (lf 193520556703776)))) (node (node (node (lf 9961593105864873607174) (lf 135805726941383) (lf 92367030419496) (lf 9961593105864873607174)) (node (lf 55528894341157) (lf 3277113) (lf 126450682921032) (lf 55528894341157)) (node (lf 991285) (lf 128653061865496) (lf 82465117093900) (lf 991285)) (node (lf 5839167571) (lf 810731500642664472) (lf 127556502814788) (lf 5839167571))) (node (node (lf 116558702772373) (lf 1925346) (lf 94564443029548) (lf 116558702772373)) (node (lf 26940786647049) (lf 3490135) (lf 128650914381896) (lf 26940786647049)) (node (lf 4094074925) (lf 11275272232) (lf 972881983049285652) (lf 4094074925)) (node (lf 119311441748167) (lf 8043744270026546003992) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 119307817394327) (lf 1666395640378834994) (lf 1026919677798449204) (lf 119307817394327)) (node (lf 1441965) (lf 3285391) (lf 1053962167626055770) (lf 1441965)) (node (lf 1736901) (lf 12483035194) (lf 882809985133166618) (lf 1736901)) (node (lf 1794258) (lf 774704905868115996) (lf 1794258) (lf 1794258))) (node (node (lf 1286292) (lf 3260675) (lf 981883682867068980) (lf 1286292)) (node (lf 12483723443) (lf 3506553) (lf 127552475971592) (lf 12483723443)) (node (lf 44535388921925) (lf 983136) (lf 1044939578295173158) (lf 44535388921925)) (node (lf 7181492323) (lf 6641602578033813061672) (lf 7181492323) (lf 7181492323))))) (node (node (node (node (lf 872488965) (lf 15772475619) (lf 810740298346299432) (lf 872488965)) (node (lf 6375596059) (lf 3277083) (lf 102259682246714) (lf 6375596059)) (node (lf 12148162724) (lf 3416479) (lf 972885280778911752) (lf 12148162724)) (node (lf 1495237412451287052) (lf 702645109585575960) (lf 118759067353130) (lf 1495237412451287052))) (node (node (lf 3288473609) (lf 128108541542568) (lf 1026913082071089192) (lf 3288473609)) (node (lf 125906229502117) (lf 3211591) (lf 1026937269984591944) (lf 125906229502117)) (node (lf 1405189057927249944) (lf 119857237147676) (lf 14495727628) (lf 1405189057927249944)) (node (lf 14698602707) (lf 837753098406936600) (lf 122052099571786) (lf 14698602707))) (node (node (lf 1753239) (lf 909391) (lf 963864886311043116) (lf 1753239)) (node (lf 97318121824393) (lf 3440993) (lf 125352379449420) (lf 97318121824393)) (node (lf 1564858) (lf 117659287601196) (lf 882787995303313430) (lf 1564858)) (node (lf 14564376788) (lf 8634103130781108699160) (lf 14564376788) (lf 14564376788))) (node (node (lf 972865490711134344) (lf 135255098540210) (lf 981883680853688372) (lf 972865490711134344)) (node (lf 4228259887) (lf 3482023) (lf 74771756843016) (lf 4228259887)) (node (lf 98531217821735768159698950) (lf 14630469704) (lf 15571025946) (lf 98531217821735768159698950)) (node (lf 6510338127) (lf 810733702887145500) (lf 6510338127) (lf 6510338127)))) (node (node (node (lf 73735) (lf 13134604253569890156580) (lf 954855485617012776) (lf 73735)) (node (lf 10625473221738958618640) (lf 3162411) (lf 102262635036730) (lf 10625473221738958618640)) (node (lf 516147) (lf 3359103) (lf 74772160004104) (lf 516147)) (node (lf 5302214727) (lf 7822176175558769311768) (lf 999917877283504190) (lf 5302214727))) (node (node (lf 46732801122323) (lf 61030076604459) (lf 8412526040109193527340) (lf 46732801122323)) (node (lf 1376423) (lf 3457357) (lf 117655797940296) (lf 1376423)) (node (lf 11584834534455804051482) (lf 94569274638376) (lf 118759067353100) (lf 11584834534455804051482)) (node (lf 1531287650685190164) (lf 1026904284635660312) (lf 1531287650685190164) (lf 1531287650685190164))) (node (node (lf 1677910025) (lf 1958118) (lf 1053936878858616876) (lf 1677910025)) (node (lf 10994736874783114616866) (lf 3424613) (lf 981901275053113428) (lf 10994736874783114616866)) (node (lf 12752126112) (lf 11543707692) (lf 127553415806998) (lf 12752126112)) (node (lf 50033349713947) (lf 6641584557038233780252) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1286173) (lf 958517) (lf 954862083492184116) (lf 1286173)) (node (lf 11879686313) (lf 3424627) (lf 972859992011096072) (lf 11879686313)) (node (lf 44535120453701) (lf 983116) (lf 127557845647392) (lf 44535120453701)) (node (lf 1827030) (lf 837755300651417628) (lf 1827030) (lf 1827030)))) (node (node (node (lf 1376393) (lf 1044961022799544484) (lf 954855485617045544) (lf 1376393)) (node (lf 1351717) (lf 3424565) (lf 1026922977675739194) (lf 1351717)) (node (lf 1396149972701069334) (lf 3506559) (lf 127557845450760) (lf 1396149972701069334)) (node (lf 6510223437) (lf 6862963498122637312024) (lf 1044943978355015748) (lf 6510223437))) (node (node (lf 117108525703317) (lf 15973834978) (lf 8633913990591875072044) (lf 117108525703317)) (node (lf 2751782949) (lf 3424597) (lf 8053850184) (lf 2751782949)) (node (lf 4094124085) (lf 125355600674856) (lf 855765297221812244) (lf 4094124085)) (node (lf 117112082825364) (lf 8412670144302153367576) (lf 117112082825364) (lf 117112082825364))) (node (node (lf 88520954929301) (lf 24696717360) (lf 837768494790950964) (lf 88520954929301)) (node (lf 24741897609229) (lf 3391851) (lf 117655798022230) (lf 24741897609229)) (node (lf 55530505183301) (lf 125356405981236) (lf 118757993480218) (lf 55530505183301)) (node (lf 14899962066) (lf 7822194192156302082076) (lf 14899962066) (lf 14899962066))) (node (node (lf 18143888187405) (lf 25636487262) (lf 963869284357554228) (lf 18143888187405)) (node (lf 3959857203) (lf 3424633) (lf 1044923083607244808) (lf 3959857203)) (node (lf 1477224663142154308) (lf 14630715482) (lf 127557845680164) (lf 1477224663142154308)) (node (lf 1859683) (lf 85769960620060) (lf 1859683) (lf 1859683)))) (node (node (node (lf 1140957193) (lf 9076843046387410583718) (lf 8412670153098246389800) (lf 1140957193)) (node (lf 88253503491431971867082756) (lf 3359035) (lf 128649974612040) (lf 88253503491431971867082756)) (node (lf 335897) (lf 10201530392) (lf 882787994900283404) (lf 335897)) (node (lf 6107603027) (lf 810731500911099928) (lf 127557845942340) (lf 6107603027))) (node (node (lf 1237015) (lf 1957999) (lf 1026915279751938092) (lf 1237015)) (node (lf 2751766537) (lf 3359067) (lf 116556286296140) (lf 2751766537)) (node (lf 4094074909) (lf 810742494416699399) (lf 127557845549076) (lf 4094074909)) (node (lf 122610110881991) (lf 963853889584152600) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 119307817394325) (lf 2023603) (lf 1035926877187407924) (lf 119307817394325)) (node (lf 1417380) (lf 3375473) (lf 128650914381920) (lf 1417380)) (node (lf 1867973) (lf 128655343566906) (lf 891817184522125338) (lf 1867973)) (node (lf 1826911) (lf 810733699665920028) (lf 1826911) (lf 1826911))) (node (node (lf 10738704532) (lf 3482023) (lf 1026919677798645812) (lf 10738704532)) (node (lf 1482805) (lf 3187075) (lf 1044931879700398088) (lf 1482805)) (node (lf 44535388921869) (lf 15301804132) (lf 127554489499686) (lf 44535388921869)) (node (lf 7181459523) (lf 774711502937882664) (lf 7181459523) (lf 7181459523))))) (node (node (node (node (lf 1409359877) (lf 1876069) (lf 810740299956912168) (lf 1409359877)) (node (lf 6375858207) (lf 3178785) (lf 954865381221662778) (lf 6375858207)) (node (lf 12148162708) (lf 3441021) (lf 1044942874816839688) (lf 12148162708)) (node (lf 1495239061920055308) (lf 8412417942723020161048) (lf 15571025962) (lf 1495239061920055308))) (node (node (lf 3288604689) (lf 15638249640) (lf 810742495758942252) (lf 3288604689)) (node (lf 125355869667493) (lf 3457353) (lf 1053958868151468104) (lf 125355869667493)) (node (lf 1531963) (lf 10469769244) (lf 855771894291628044) (lf 1531963)) (node (lf 1531287650685304900) (lf 8412553050711841521688) (lf 1071978764487606346) (lf 1531287650685304900))) (node (node (lf 1253401) (lf 7449960551) (lf 981879284820557868) (lf 1253401)) (node (lf 97318121808009) (lf 3490145) (lf 126451891093580) (lf 97318121808009)) (node (lf 12819243169) (lf 119858310889516) (lf 882787995705966614) (lf 12819243169)) (node (lf 119311374647448) (lf 1026904285978066968) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 50031738724379) (lf 991349) (lf 98962489573428) (lf 50031738724379)) (node (lf 7449485359) (lf 3506545) (lf 74772159496200) (lf 7449485359)) (node (lf 1753287) (lf 15301640264) (lf 1071978764487606298) (lf 1753287)) (node (lf 6376087639) (lf 837755297430192156) (lf 6376087639) (lf 6376087639)))) (node (node (node (lf 581639) (lf 1603345245796859940) (lf 1026913080728682536) (lf 581639)) (node (lf 10805813401) (lf 3178801) (lf 954865383637680186) (lf 10805813401)) (node (lf 516119) (lf 3383707) (lf 127552476233736) (lf 516119)) (node (lf 7449862223) (lf 7895963151853741735960) (lf 127557845893182) (lf 7449862223))) (node (node (lf 46731190542357) (lf 58830516477995) (lf 810742498980167724) (lf 46731190542357)) (node (lf 15436415143) (lf 3490125) (lf 1026940568519524424) (lf 15436415143)) (node (lf 12752216242) (lf 810740295393411079) (lf 118760006991884) (lf 12752216242)) (node (lf 118761551708356) (lf 1053925882802536472) (lf 118761551708356) (lf 118761551708356))) (node (node (lf 18143619751945) (lf 24696963152) (lf 837768491569725492) (lf 18143619751945)) (node (lf 1417261) (lf 3457381) (lf 116556286394452) (lf 1417261)) (node (lf 5033746499) (lf 12080185396) (lf 127557845565462) (lf 5033746499)) (node (lf 1558297154224275530) (lf 756690507358601244) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 18143888236565) (lf 16577781975) (lf 8634031088580233429044) (lf 18143888236565)) (node (lf 11879678120) (lf 3252619) (lf 1044917586049024008) (lf 11879678120)) (node (lf 40136939708425) (lf 14228062292) (lf 1044926384021225508) (lf 40136939708425)) (node (lf 53332689952801) (lf 954848888547246108) (lf 53332689952801) (lf 53332689952801)))) (node (node (node (lf 11275534473) (lf 125909249589412) (lf 92365419806760) (lf 11275534473)) (node (lf 55528894275619) (lf 3424567) (lf 1053944575440011322) (lf 55528894275619)) (node (lf 434217) (lf 92369177608216) (lf 1071984263790706696) (lf 434217)) (node (lf 6510223433) (lf 774702703623634968) (lf 107757508837444) (lf 6510223433))) (node (node (lf 117110136316053) (lf 15973834978) (lf 837764096744439852) (lf 117110136316053)) (node (lf 3288670247) (lf 3473749) (lf 125352379449416) (lf 3288670247)) (node (lf 4094124077) (lf 126455112319016) (lf 118757188124692) (lf 4094124077)) (node (lf 118761551593620) (lf 8634031073187070640152) (lf 118761551593620) (lf 118761551593620))) (node (node (lf 84122774184073) (lf 811091) (lf 98961147363380) (lf 84122774184073)) (node (lf 26941055082509) (lf 3441003) (lf 1053959968602800214) (lf 26941055082509)) (node (lf 55531042054213) (lf 12080578612) (lf 127554489204762) (lf 55531042054213)) (node (lf 14899962066) (lf 8412490002516081475612) (lf 14899962066) (lf 14899962066))) (node (node (lf 10738704532) (lf 25636487230) (lf 981883681256456244) (lf 10738704532)) (node (lf 483379) (lf 3449251) (lf 1044925282630533128) (lf 483379)) (node (lf 58829979623499) (lf 15704342624) (lf 127554489237542) (lf 58829979623499)) (node (lf 6913040483) (lf 963856090218020892) (lf 6913040483) (lf 6913040483)))) (node (node (node (lf 2214731789) (lf 128108608659625) (lf 954855488033030184) (lf 2214731789)) (node (lf 99517413531813) (lf 3440955) (lf 8053686344) (lf 99517413531813)) (node (lf 991273) (lf 774704900767711239) (lf 82468338319372) (lf 991273)) (node (lf 6107619411) (lf 810731502253277208) (lf 118760544010310) (lf 6107619411))) (node (node (lf 1245335) (lf 7449960551) (lf 94566053642284) (lf 1245335)) (node (lf 3288670217) (lf 3490139) (lf 117655797940300) (lf 3288670217)) (node (lf 4094009373) (lf 98967589650476) (lf 972865490508840982) (lf 4094009373)) (node (lf 135804250415303) (lf 8412679151501408124952) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 119307280490633) (lf 1859795) (lf 1053941275965325364) (lf 119307280490633)) (node (lf 11812577444) (lf 3408241) (lf 7852392460) (lf 11812577444)) (node (lf 15302557893) (lf 12483231802) (lf 104458973855770) (lf 15302557893)) (node (lf 53332690034775) (lf 810733699934355484) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 2214846491) (lf 3227913) (lf 1053941275965521972) (lf 2214846491)) (node (lf 33538661720085) (lf 3219847) (lf 972881982243979272) (lf 33538661720085)) (node (lf 42336231399437) (lf 15436021862) (lf 127554489548838) (lf 42336231399437)) (node (lf 7181459491) (lf 810740296735686696) (lf 7181459491) (lf 7181459491))))) (node (node (node (node (lf 2483101701) (lf 1603345245797105732) (lf 837761897721184296) (lf 2483101701)) (node (lf 1318945) (lf 3244321) (lf 963872580610621498) (lf 1318945)) (node (lf 99517749035156) (lf 3473789) (lf 972886380290555912) (lf 99517749035156)) (node (lf 6376005711) (lf 6641584554839210524696) (lf 1071978764487606314) (lf 6376005711))) (node (node (lf 5436219409) (lf 15638233256) (lf 810742496027377708) (lf 5436219409)) (node (lf 125356406538405) (lf 3195211) (lf 116556286296136) (lf 125356406538405)) (node (lf 34638576050203) (lf 128653330300956) (lf 118758261948428) (lf 34638576050203)) (node (lf 1531287650685304852) (lf 837753101628162072) (lf 15571026000) (lf 1531287650685304852))) (node (node (lf 1677910037) (lf 16040935654) (lf 94566053838892) (lf 1677910037)) (node (lf 128104447385737) (lf 3514795) (lf 128650914381900) (lf 128104447385737)) (node (lf 1564833) (lf 11543511084) (lf 1044942875756363798) (lf 1564833)) (node (lf 14564376728) (lf 1053925883742339096) (lf 14564376728) (lf 14564376728))) (node (node (lf 50031738740763) (lf 958565) (lf 98964100186164) (lf 50031738740763)) (node (lf 1450033) (lf 3359091) (lf 972858892499451912) (lf 1450033)) (node (lf 1884359) (lf 15704342600) (lf 972881983854592032) (lf 1884359)) (node (lf 14967062742) (lf 7822257242551085383708) (lf 14967062742) (lf 14967062742)))) (node (node (node (lf 79790579942186610048679940) (lf 128108474179749) (lf 1053934678895558696) (lf 79790579942186610048679940)) (node (lf 10805805208) (lf 3211569) (lf 963872582892437562) (lf 10805805208)) (node (lf 319511) (lf 3408255) (lf 118756383260680) (lf 319511)) (node (lf 53331750395977) (lf 756688306724732952) (lf 8781650082664010203198) (lf 53331750395977))) (node (node (lf 46732801187861) (lf 1630363545429098570) (lf 7822257251347178405932) (lf 46732801187861)) (node (lf 15436415143) (lf 3375445) (lf 119854821228616) (lf 15436415143)) (node (lf 1556667) (lf 98967321215016) (lf 15571025932) (lf 1556667)) (node (lf 118761551708308) (lf 83570937364504) (lf 118761551708308) (lf 118761551708308))) (node (node (lf 1677893641) (lf 24696963120) (lf 837768491838160948) (lf 1677893641)) (node (lf 26941055131685) (lf 3506533) (lf 1026937271326900308) (lf 26941055131685)) (node (lf 1613893) (lf 12080218164) (lf 1071984264730230806) (lf 1613893)) (node (lf 1558297154224275482) (lf 774704902646890524) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 18143888236557) (lf 25233924212) (lf 954862085102796852) (lf 18143888236557)) (node (lf 1466419) (lf 3375481) (lf 855758700152045576) (lf 1466419)) (node (lf 44535120453641) (lf 14630518874) (lf 118758261997604) (lf 44535120453641)) (node (lf 193520556818512) (lf 1026906483658915868) (lf 193520556818512) (lf 193520556818512)))) (node (node (node (lf 42334217805837) (lf 131407143526599) (lf 1026913080728715304) (lf 42334217805837)) (node (lf 29140078370853) (lf 3227961) (lf 119852807848008) (lf 29140078370853)) (node (lf 434201) (lf 94568200896536) (lf 855765297221763084) (lf 434201)) (node (lf 1728595) (lf 774702706844860440) (lf 118760409792580) (lf 1728595))) (node (node (lf 117110136348821) (lf 1949931) (lf 954857684640268332) (lf 117110136348821)) (node (lf 2751782921) (lf 3490133) (lf 126451891093576) (lf 2751782921)) (node (lf 4094124061) (lf 128654135607336) (lf 7010483405318030360596) (lf 4094124061)) (node (lf 1540282755446358038) (lf 954846691940007960) (lf 1540282755446358038) (lf 1540282755446358038))) (node (node (lf 119307280507029) (lf 679987) (lf 98962489540660) (lf 119307280507029)) (node (lf 11812577444) (lf 3457387) (lf 119854821277786) (lf 11812577444)) (node (lf 55531042086981) (lf 119859250413626) (lf 104457765732378) (lf 55531042086981)) (node (lf 1818843) (lf 8633850931400998748188) (lf 1818843) (lf 1818843))) (node (node (lf 1310877) (lf 25636356158) (lf 8634058110177997701172) (lf 1310877)) (node (lf 12550840499) (lf 3473785) (lf 1044926382142177288) (lf 12550840499)) (node (lf 12175328519692063694914) (lf 8053850119) (lf 1044931881713664038) (lf 12175328519692063694914)) (node (lf 7181475939) (lf 85769960816668) (lf 7181475939) (lf 7181475939)))) (node (node (node (lf 3288473613) (lf 15638249700) (lf 963862687287787560) (lf 3288473613)) (node (lf 125905692598437) (lf 3522875) (lf 981901273039798344) (lf 125905692598437)) (node (lf 991257) (lf 94568469331996) (lf 82468740972556) (lf 991257)) (node (lf 14430150867) (lf 8412526029114077249560) (lf 127556637032518) (lf 14430150867))) (node (node (lf 14362542231) (lf 909419) (lf 94566053675052) (lf 14362542231)) (node (lf 97318121824421) (lf 3539291) (lf 119854821228620) (lf 97318121824421)) (node (lf 1564735) (lf 11543314476) (lf 1044923084546768918) (lf 1564735)) (node (lf 119311441649815) (lf 963853891194765336) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 720660063086346376) (lf 1859763) (lf 98964100153396) (lf 720660063086346376)) (node (lf 3288719403) (lf 3441009) (lf 15570214992) (lf 3288719403)) (node (lf 15302557893) (lf 622664) (lf 118760006991898) (lf 15302557893)) (node (lf 6510338139) (lf 810733701276532764) (lf 6510338139) (lf 6510338139))) (node (node (lf 4228128799) (lf 3260681) (lf 98964100350004) (lf 4228128799)) (node (lf 93091568025196665124454420) (lf 3375485) (lf 882780298721918984) (lf 93091568025196665124454420)) (node (lf 44535388872717) (lf 15704457322) (lf 127557845696550) (lf 44535388872717)) (node (lf 15504023779) (lf 810740297004122152) (lf 15504023779) (lf 15504023779))))))
set_option maxRecDepth 524288 in
private def p10990 : Prog := (q (q (ReplayFast.packedGroup 6 0x7ce0ef81f304aa08bc169827283e7077c2f481cc830b04f400b8279055606120e6c1df0399050e01981430442016402b80f50671050e05580330016050c08e823d03d608e419980d901b608dc0f980e7012608ec1278295041108f619a8337048e08f42a7810f0b010a5615482de828702ac085837d067202a42ba8555024e050c2bc419780620c2a07ac11506a901be07580d880b3028c06d403382160164037801d06e60d2c07a832900f200cc01b831b022e0d5207ac36b0016005c0328519021a050c290406f80b20d2c09a80f500160db41348197052a0dfc1bc806f032a0da214ac23903e60a120cbc197033607641b9428b84d2073a037c0f5019201bc0868540850f0a1c28f81790a350a1e0bd817d0a89092611b82390406092a118c5af04e908b615b81a4839f03d4095c14100dd016602c81350609019e12f810280b3019c1a08119023a0cf419580590256072e014818b834e051e15b81468257016418083490256051e17c826e82570adc0d28155067d019e033811f062d019e033831f022700cc03c4067803a0d140328067057e0d1c00e8345039e0d0c08c819f03820cf401a81ae80cf00741a28065026e0a7c1704059832e066c0ec8344807b07dc104403b82ea0732010c19b034d00760d081d88017042c0e58021028e050c00e40038006002a00ec03d008a00ec194813701ea062c2ab852102560a742e2829500b200a4145805502961544277801d0006044c05b8339001603ac13f834b0532034c07f812280b300f403380590abd062e0218065050e0dca0a3c141021504a613c807384f60932038c2d1046101be09a812880db027406d406780da01ca02bc119023a0cba010c057007a008402181bf0382072c085814300ce092411b826500de16d4190406f82b204dc032806f06c20d7c1b3819b03be16da037c1410aba15640b5855a80af00f4010804300b2015c14381cb02160c8c1b783630282050c03681950ab9008602182870396042c010806f0646050c0a0855f0a7201c4296406d80da14dc038852480e7062c2a8406f8396042c037807301ea019409b814102560bfc14e4073864a051c0f4807280df00840e5810b028607a4037832500e705040ef858a80df019429a855300e6148a010c1430041019e1928065049208dc0a08375047e1582010c03d00aa0a2c02181cb02160a1c01081410646157c2b3806f0a59008602281410abe019c2b3852d09fa04740104077811a01da0e5c077051601e2085c35d04ca050c0f4824906b2075c11b835706b6077c11f85870b1e15942d28273045a042c0e582bb0621096617e808a831714cc039852080db01b4037851682ef106c209815308150536153830f04e904a60648128801b062c0a6800d04b205da05ac0b509f602dc2bb40b5816a02f427b416383ee058a2f7c24f0bdb09ec17b45eb858a09c2096c13f025917a615e83130bcf08fc13945b18b6209da2f2c5af04e5178e0c985c28bc307d410445df8332069a2edc1990bb5177616283128bb70b9c0d382b30621176601881048baf068c0ea45d5847e09d20d6c1a10359174e18681aa8ba309e413d82528b7f097c10a430d856e09c2184c0f702610c1e15882c9040e09540d2410781ee041a182c26f05e20c0e13282a68363067c0d8430181420422119c20104650bfe179826e85830b040f742fd8566069a168c2d105450bee17d826e85eb03dc09642ed840608ca10cc2170432098a174c19f03590a4e14980fe85c7077418782768493092c12482cb840608e2010c00300de0082094c2cb02510b66079812885970a6c151407d80fa01b40028020858f013c005420b84e2032e16281ee801f037c065400b8016003a0b1c26704150036006816281ff09ac07f41ab84d206aa0d4c2690351069e13481a6834b09a40d2420d84ce0832103c267040d0826133820885770bd415d429585ea0a52154c2f505950a9e18182a685430c0c154429785da0a5a14fc2a1053d0b1616382c4857b0b1c15e42b9858e0ae215bc2c7056d0ab616382ac85af0b8c16b42ab85c60aaa152c2e305490b3617182cc85a30c34168429985b20a62144c2fd051109c61848270854f0c0413842a385fe09c213cc30704e1022e1828270800309e400040218042002c045800e8517014c01e41eb840208e2065c28b019507a60f481eb050f068c0ec425985460bf415341dd86060ba412c408b850e022a0e7c19d03ba073a2dac1df05850c2e046807485f709c4178830306010bce17a82f285630c0c158428b851616fc07442e783c209da170c0f5028204aa143c28704fb0bb413e429b861a0a6a142c25904e216d4173428384ee09c42da830a85030b641414019804a022c00c828105090b4e187830305a50a360748019051a0a0617d828084f709ec17045cf84ea17362d8826e8587065416145cb8062172607b81048b73067c0e08033035d0a4e13885b90525171e07b82eb806a041215dc2eb04b10ace17a82b2855f0abc18682ba8b8b0bd414945c384e60934185830d05b50b0e13781ef05e60bd416145c184d206640d245bf85f60a322dec0f7020516ee13882cb0b730bd418240c5818a004a2dbc175039a09c415d85b5861a0bfa2d9c2f105930c0c16441d182ea07422d8c2ef0b5f0c3418545ad8156086a137c26504dd16ae0c881950981) (q (ReplayFast.packedGroup 6 0x4b200dc19304a5000e00d800284ef050413b42c382660a9a140c11900d1095e09982fa81a307040b2401f803e03420b5c1190501027e0b5809f0b2101a622e848108fa01a423881e1058501a6240806904ae175c23b425784ae11f2189c14106410bfe0f082fb82820a0a16fc241030501a60ed806908f909661348258842b04f4045409f842a167203fc0eb013d01ce040807f00e50b5e13382690945060e0c1824c84c709a42e9417b8a0205ec27f4177850e150a05dc0bb082e05dc05d8151081902ee16b8176816702ec05b80b309e908560b581710a0d06f61ca811f087906360c682de819303242c241a5826a11420b7c19902ae06920b6c201042905ae0b5850302de165a0b5c16b02da143a0dcc1bd0372098a16fc4f1009614f205dc56d017613da15fc141057d0b6e0b7816b0a090b3e0cf82ce851300dc03c4273832607c211ec2670479037e184806d006501be037803281af027406b409b847e026a067c46f02ae119a05cc3f7005e133204dc141026e0532048c0e705b5001e01180df0122001c06780b901d20a2404d403b833a00ea093c127025e12320c6c04900a213aa068c0d101be03a20c4c18d031207ba121c1ff05bd078e12181e304e5061e0aa808586ae0832013c187010a009a16fc21d04210b6e0fb82cd0582082216cc16d0b3106ae01781aa85a704f418242d18332062a160c09301ad0afe0f785dd04ed0af613382a68577027408142b5813a16f20d4c1df04ed03560cd81a881a703542c1852b01a615c206ac2b5019e035429442b58a4e03442b7404f85a2013c02384ea855f04e40998430855b04cc16c42ab84d60c5a146c49103c2123a033c06704210a162c2858d024e158a0a3c147078207941dd4281822a08c608b8390845f07dc110421383ee08ba103c23f0bde09ba0fec15702aa12720fdc15702aa125a0e8c119068d07360e6826e81c7047c1cc402781c6009c14641cd86860bc201ec26f0b6600f20c1c23105b5051e0ef81e1077104b62dd8206815302a42be412582ea0602000c3090001020e11f82de805704fc17a401d825a1752000c02b000200740eb81db00d2179c18982c500eb142c0f7406989ca1172015c463003b00040eb81db0232131c135844709b604e417f400983fe084a000c001003a01a4004846708be11bc23c802b09010026000801d00d201d400482d308ed0026041800900fa1172004c19b02a2063c00482bf02ea0ac427e82c0810716d422a407580020aba034c46508ae11fc235847502a2051c15f400982a2063c0d2818105560ad2000c01d08c20004004813902321114225843f087a00ae0cd817502a20732004c26b05f609c415b83d5095e12fc0a8818f035601d415d4001803a1184035800102720e02000c26b024a09c415682b7057a046426084b306ee0cd426b84db03a203c40a885b7050a05d40c1832f010607f40fd8009005601a4140800088c3106c24d83d50272046422043d584d60f52157c01d08c211a42368175055d0746260833509ae074426d433589ae066c266432f83521332039c5b104dd007619a801d00e60cba285c193032a115227ec1df08ed0e7608f839c89f708fc2e144e585861202231c4e508fd0cd607b803702090cbe19784e5066a0b4e11f826f05a60bdc0ef827b08c613be0c9824c89cb119423e8457047e0a76137819105391366073814a865f120423c846702ea0cba039c01d00e5131e26384e509b1131e13584c689cb08fc2f144d984d610fc24e81390b56082a263c4c70896064c09c820a86db07842f340cb84e2078406542c7847e065416f407d82ea01f2039c11906da01cc09c844480e70db408c82c709b208fc13584bf04f2064c039436d82320b1c272813906da01f40ba843e89cf08fc12644e583be09ac15185af0bce09ac13882c503be0c44263433783c20cdc13942ff854616bc2f342df849a0bfc16f42c7858e0464272826b054616bc1a585d489cb04e422344cb8482093224dc1190995106e08c84cc882703fc067824e87ab077c1a582828703046422340758052021c03a437585ee09ba17dc26b05f50dbe151824103c217921b6c13908950d9e072828c86c704e41eb435f82720f621aec1e503be134a1adc13b02720f521acc18f03dd0d5e2d9826e869704fc09742cf84da098a116c155047208b41674349827209c21a3c11f073d0d160ab815509350d0e0ab8306868303bc098433d867a0b3a19fc1e104e5069e0d380fe852703c4149409f813e035a19ec2b7035508f60fb823c867304dc1ed43378bba07ba19ac25708ed0cce07580dc865f0cbc23f42af88d20abc23643218482173a12bc1df0641069e12b81a6865f01f423c432b832a0aea191c24104e50abe03e846a839b073415781a480c7010c03143218586117218fc23f0b9d0c5e132826908dd0b1e08c84da83e704741c04005800a0b1a03ec23f03e50136026807c8623064c0f742e5855a0b9205fc0bf0155058e0ab816285fb04ec09e842c853f05bc14f428f8a260a3c2d042d782ae055420442d38b9a09ca168c4e7009614c215fc19b03490aee2f581f0853f164c0b8859e853b17b4126428f82de169a144c289051d05f6285817d09c90a5617882b10355091e05180538b7e040a01fc053007d08f613c82d7045d08e60aa820783ee081a110c153040d) (ReplayFast.packedGroup 6 0x89c0028062802b028c11340038046071400180150082020406080c7003d005601180150007008c0408023007a000c02d80a3038a09bc17882f30562026c18f802b0059026e0b2828e80cf166c28981710b4d00f60118081007a03dc0118039020900f6049805b0006008c0e280410702012c01e83b301360ef202dc02300aa062c02d402d84ca022c16d817f07ca121c01683a280b7000c02a802301ca0c2404781c5008206340f98305027a04dc1c94023804600fe06f80128047037c07d80230212019c003c0d700b600fc2a685130ae602842c480070b0902860a280ab0b1a04442bf4067800601540118109005216f4103832100a6053c182826f052a05fa011c0230146017618480328047015406b80df000b070c2898149014a162401180bd019a02ac2bf80e101d20a4413e80050a76043c01f854c80ab037c11340038006042401c80030412019c001810903aa16f4009805d00aa008410480d30186007e2a6810f0afd000e1048003038a010400f832f01420c2400a8381072e03241d3401f80060044001801f008207141048380803f07ec1d740038006028400981c300060284104832f00c6021c0a4801f015602d200fc41d079a10441fd842104d204f41954003808a03ec09380b102460a6413f8297052208240e1801f038602c40228002803f03142978585003e16220eac1c3008a03ec09380b102460a6413f82090007144c001852e824f08240ea80130386144c0938589017a107420f841105d6108a093c14505ea16342c28563050a049c245848f05d6124a0eac01301af070c03140d3821200a406b80d303a9082606f820883f707ec1db41d5888207542244209802608240848039044e08242de8207064200ca104c21d0612089c02080a30411087611381c30146083c10e80438086018210ec02902ca027c25583f3094e10f40cc813d04b108260e28039009e0edc1d3828b072d081e0e181af8292018a05bc207016e06bc2c0822b0af5081e28684f9045614520c1c23f030507ee1df82eb0789026e0cc8269045a0e1404d83a483ab055419e8238831300d412c84d081cb028c040c039021100660c984ef04e60c44129818901ca020400c41c183820ba20e5c1ff059d009e11f8207063e179c013824c837b09941434127827e049a0c5c039060105fe0bf8137044105fe1f3813507a505f60be813d026a0fa20bec433026e0f5a004c21d001105ee128813f09b1019609b806482f304ec09c83c882df046408f838681c70ddc1e7813907b5024609d802f04b1012e04880e3009601dc14f837706090246010804b02fa024413785c9005216f4049826505e20bcc164820904aa05bc01a81bd042a05e20b7c17b02de062c1f6417b831610da048c26f0042172c2e48037012216f4049817d05e20b24104825503961722048c11f0751012e0be80210122008418482290096099413c827b0232115422b819309de132c0bf404b82fa0084025809182f60a04048837482f70ad42de8093007a0474207404b82fa00840258309053e04ec1a6404b8596012c0bd81d504dd012e15a85cb0095075617b827b05e20b2412085e10582093a0e6c23f09dd06a60c9818482fb008408c811d023e116420683ab01ee0aec2ec843b05a60fba0b7c13d057900860108368813b077c141406580ca0272010c30502de008419c844d02760f92010c16f004200d40be813702f105f60108035023e0e8a0b7c16f02fa04cc0a083130b9e0c7c0bfc45b04760bb4034417d868e05be1448021804207ec245845f0266050416b816f095e0b5c1538283061e076c13a85d503aa08ec25c825d046905be099817c80430b5c010817f035212d424584a702820a0c13881db056e175c255816f093906a6182817f85c205fc245813707e505fe170817f026e0fb41f781410626073418f85cf07e208ec0d44091847e0242170c1fb032e07241ad41fb82fe0d941b081410b9e08ec13782f1060e0734189831f068a06a6176849882ff122424281cd09050276151829b05c1008616b8021013a122c257817d82820a0c0ef84b2813b0c14010c021091612bc0a081a903f60c3a010c11d04de0bc417785af02fa02741a1817f00410d0e2058343081106a60d484b283f7129c25a81fd060d05fe0a0809d890a0d0c2414021826a008424f81fb060d008601081a9094100861588021005202740d4843882fb12242568141035212c20bdc11908b505e608f83828097047c08e8388808f012c02384e882ef05dc025817b02fa05e40bf84e28703144c025854c86ef04ec09e842486b7057c1abc49d03fa12cc0c9859681c70464071433982660ce2048c27b0122093a0fec4a703fa12d21a3c119089905ee0bd84e080a313b4028853e866b05240c6404980960124279405f8292017a197c0a300cd0c8605180dc85d7066411642d9806e06ca0dac03703690a7e08c83da84c30d6c215813d07c1096e14f851105b2167a0d7c575016e13e2068c25f04b616b201ac03505d6096c12f85c701be00cc06880ab02860164113821a806b00d41758261035d0b6e09a8137079d02160a98084853f0a7c16d8508805b00b42ef40c18182004a143c26704d2133a0bbc28702ee14740bf85488583039c1604317826e04cc1f1409d813a042217dc10f0af9088609e842e83eb07d4110412d84ce))) (q (ReplayFast.packedGroup 6 0x7fc0378018811301bc0a1408581f20b3a040c19500b101ee0ca80ca804f009c03f81d0801b0464001800c80ef050413a40538006014c1fe402d805a01dc23d807b00fe100a03dc11d08fd01de002847e807717a401d402d88fe00b4002847a805b01dc182802d004200041ef407788ca08cc11d829d08ad01c613583488093000c228811909210036024839f001a0e82024c3a107320e6c0c8829d010608ec0244027804e01c2039c37d083e05842084045822a0f32013c0450006009a028c00306a9009e08d802700a10026049800880e3009c0b583a080db0fd40b083f280d7000c20d846a80cf077c27d406582820272031c26b0585018620c8467012e10fa02fc115023a11ca02ec41f0232100202dc323098900f601e842c807f00fc17e83e280b3016408c836880b3000c1a64055836e043417340538232104408a845e80a308c4202404f84d604ec13c404d83be082a025c1f900e101261198068808f137c094404383de17741914041847e093c07380d8807f0bf41af403d888200bc1ec40238392002c0af802280730c5c229813b07d500d601a842d026a114a01ac139026610d2019c2410251008e0038596803708fc0344019814e036a002c003000a003600c820504de0bc417b82f905920a8415282c50232006c006804a8037047c1cd400580ee08140018119069e0014049808500950016001811d000a0c1408c83cb027a036c1fc401982320e72002c01900060014182833304c100661828023027604e4192833304de0be416282ef0b5e0bdc13d80b1063a0f440f1801904e6006c277808900e60d9a011c305000600cc06d802280670c14199826f05f20b1417b82a505e20a841648003002200340714027823a05ba010c2af004d00460168324801b07d41ac818f02a608bc0ef81e1030200340b94005800604640088005023a047c035826f05ee0be413d82c500fe100c1ff832d0031001600280030022000408c830504de0bdc13d8032800b000c08c811d04de0014010403380d2009c0e6803280430ffc0108402800b090c10080048013053c0044033884e04d42274027834a10a2010c2f704f60082008c0270066000c08c811d04de0ff400f82f704f600441294033804e00cc0908179060900ce0138003006604741fc4033804e000c08e82d30795009e1998026806304fc156402380460f72016c13d005900ae034813b0061009e0f58003004e09bc01582f100460c0a013c0b1000609bc17b827b004e0c9418281cd00630d8c034402785e20c0c17785af05ee09ec09e813b0676009a016c13b0851009e0138068805704641ee4023827a04ec213402189de005611d8232802713340ab84c08023039c06e400b83fa002c267815102aa130a005c15302aa12ea003c5ab0029000e01f805d00b2001c00180df06120a24113802102ba065c020400781be012400580070022059c057803302be00c2008c2250206004c12f82110021002e003804900461724082802b005a034401a800b00c100d600181bf00bd00b60848033044d008e0248023005a00ce05180ec805b001c011815900a5008e0038049044e057c0088013017e0404011802d06120082016c003037a00f40dc80390376085c184810b016e175c193806506e1008e113825b00960da2009c0ab0165001e00382250092004c19780ec8027001c0b38043000f012401a80ab0006008c082804d01a2001c02c80ec800f1724010815b036206fc003804700260bea011c0350156000c0cf83090066040401681cb0016056c1138021011e096c0118219063202dc18a4033806a02ac01982270166056c18a8331001605da019c059006500ae0e4802b01ca0172008c15f0176004400f8598809b0424001819f044e083c0d9404981b20172021c0ad02b600c2020c0410392019a015c227005501060cf82d8807b05640334007800e13b201cc26d040606e410d402b82be00aa018c22304b6012c0088015015212da016c203059d007e0ca8191082900460258410800700b400f800300f60234008402d803e000c0188010803f00b400f81c2805b000c016828902b100b6016824700b900b602a8003036a00ae033804b06ad005624e81930965001e2a581710a8d000e00180350022001a009c19503220ec2003c0df000e01740158015000600d40208035003e06b41c081470025005600a805c800f001c2de8032800f036c00380d8803f00d40e340078146007c003402b8146056a003c003006a071c0208335038e026c003401f814601b4113401383ce16a2003c04b075d000e06f8013000e000c0404007800603ec084802b000d001612582348007000c0f5801f0056001200fc1c301ae01040c6802b0a2615ac00f814b0b1204fc05e8563071e0e341c5804d0bb5007e05f801e8057000c0f58226800700fc001402380920142001c0df0006008c04040038006008c0e1802d0072028c184817d007a00aa01cc1c3005a024c0018023007200f6020838080730f1c1d683b5030e0f0a016c003044e028c01181c300820c240be8039009e00ae18283c68047008c01580030b7a05f40848029060a13542688199031100ae0e180030056026c207811d097100ae0e180430386089c10780030052059404f84a9094a0b4425c4023838603ec01181090056089c003402b835e0c82011c1c30146) (q (ReplayFast.packedGroup 6 0x411f8014800f001c002806f02d2002c00480df00060034075811300210036002806f000e00240b4800b01be000c006808d001e087c03f8011807e005c019400f800e037c002806f0b3e016403680c702760904023400d800e037c0a5813f05bd002e06f800500de071c003859d00b2032402181db01ba015a004c00500de05a40348225000a01bc039801f0b3d0016002800301b100160058011001a0014057800901f600e404d8018801700340078005801604ec00d800480170924042826b054e0b7402080058022002413580fb007e0014186800a8023004404e8011001a03ec02e80cd0026004407d800500a1004e0cc8011001202440224011819a004c002801d012602640718071056e04e413580210046090c0084023801205b40a781ab0b82027a010c26b00d603441b780e4803b004c0668005027209ac00e806b00f6034200ec009019a004c002801d013e066405d813904d601c415382b9061e078402a401d827209ac0178071042a0adc2e281a6802704e40098019801a002403e803680270034024826b027203ec03c80930102090c00e400f81f60172006c13304d60504015400b801203ec05a803d0bbe029a004c0090026042c1358009001a04cc03f80e305460a6c07580b1019a008c01d800b02be001c2e8808d012a04b42b48025001e00c40a5400d8012004c13580fb00d202dc054813300c60bfc187805100ca0082004c001001209ac07d804d010a01a402e80f10256028a004c26b00960134042800d0012073c05a400d809a021402580f304d604ac00c400984d6000407d8035003a009c006800900520c2a026c04b04d603ec0008035054e0c3c03b404b84d603ec000803504e20b140568049010207bc02681db012e038201dc0e304d609e4166800b04190086073802104ed00ae015803b029900ae0a6823b047e02e2010c1db0055006e00980d6802b036c06b805b00ce09ec027400580020012008c0850042037a002c01100d2001400a804b010a08fc00d404b81f600fc135803701260264071816d0096053c05e80b703520182025c26b012602640718243000e007601980de802301a4002801501f600fc03780b501460044120800901bd004605980fb007e0072002c01501f600fc03a808500de00141358011009501d600a806f000a03ec01f823f003b09ac025401b802a09ac07d803f054e0c3c00d801d01be005413580fb007e022c2e2806901fe024c04c80e3002a03ec01f826b048602dc025c0810251007600a826b01f600fc04585c5054e0c3c16e804b0826006e077801c802b000c044806f014200fc05282ab04e20b140168075055609e413d82a30b5e021c0f6801b002a0614061401b82f609d200ac2ab0036033c061801501c5022601f802d00de0aac13882c5010207c2037c06f0382056c037819f0382053c0f580db010a03a404480ec80ef004403b407d815600bc056406789de034a026c2690099016e18480d88077090406f4021848a0d2c0a64019810202ca000c01304920002009c05f0042038c1248085047e016c05f81750076084c11e80c905aa006415482b3002601ac0b180d5012600a407e810701b1016e042802101c607dc133807d00b6030400c80c50336077c0978131027e03bc171405b80fa067402d830f06820772010c02100bf07a40474021804207ac042823f00bd00860f580850042006400380dd00ce05d42d14067800e03d2010c1eb02b2001c04280f500ce05d4010859480cf019c03540f580ce02fa02fc1db000e170a004c00900bd03b609282e509cd015e02b802a80b3058402c408f83ae023a074c1d9011d039e0d1808e8077079401d40e58486037a00bc26b002e137202dc1e1067e0db402d823b01730bb4042409d80d20272002c0050171038e002837a810700140414079800a01e200bc005002d0176002805c81c300141464045800a011201ec005007901ce002807280db001403640df800a0df202dc00500b501860028060806b001401a403f800a00fa01cc0050071008e0028022819f00140674013800a004a003c005000d002e002800a81bb00141ae40db800a0daa06cc00506a9035e002832881a700141bc40d1800a1322065c005091d032600284d2818f001423940c5800a12ea061c00508cd030600284bc817f001426040bd800a0f3205dc00507ed02de0028420816b001422040b3800a111a057c005086902b6002848c815700141f540a9800a101a053c00508850296002842c814700141fd40a1800a0f8a04fc00507e90276002841c8137024c1994085800a0dfa03dc07b00b10026135808b056617141318009034d017e002837b010a098a02bc1a1011d00ae0e9808e8043054402c4011847608da002c09b000a015c0018059060a01fc00880010041004601582c70021008601081950232017a04dc1eb0009015e0018056800b046400240978bae023a002c00500060d4a047c373000604641a8408983220162042c15500b1020e11f849480a7142c016401f803e014a03cc4930132114a037c027001901a6001811d01e9017e0418068801b003418d405d88a60454203405180be017201bc26b052500560c980150251005e23383e3002e10b2013c117023e014200cc079049200640138007025e04fc0c1837e804f00dc2dc8005004d006601b8089010a) (ReplayFast.packedGroup 1 0x4002806f00be0374001800704d6095a003c02d00a60afa000c00500de000400380490196020419b823b05da020a000c249010a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10990 : (runProg 5 (evenMask 217) (s10990,get4 s10990 0) p10990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h32 h44 h46 h52 h54 h56 h63 h64 h66 h69 h91 h94 h96 h100 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u92 := (R u28 Z1394 28)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u104 := (R (R (R (R (R Z2081 u72 72) u100 100) u103 103) u112 112) u120 120)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u102 := (R (R (R (R (R Z1974 u70 70) u101 101) u104 104) u110 110) u118 118)
  have good : Claims4 f s10990 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z2538 121),Z5079,(R (R u1 Z18 1) u5 5)⟩,⟨(R u7 Z714 7),Z3382,(R Z5413 u124 124),(R u7 Z714 7)⟩,⟨Z1322,Z3874,(R Z6858 u104 104),Z1322⟩,⟨(R (R Z1945 u46 46) u54 54),Z4733,(R Z7632 u52 52),(R (R Z1945 u46 46) u54 54)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z2714 u120 120) u124 124),(R (R Z5176 u112 112) u124 124),(R u7 Z339 7)⟩,⟨Z905,Z3620,(R (R Z5665 u100 100) u112 112),Z905⟩,⟨(R u28 Z1409 28),(R (R u69 Z4076 69) u100 100),(R (R Z6923 u70 70) u77 77),(R u28 Z1409 28)⟩,⟨(R u121 Z2115 121),(R Z4797 u124 124),(R (R Z7828 u44 44) u52 52),(R u121 Z2115 121)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u73 73) u91 91),(R u63 (R u56 Z2830 56) 63),(R Z5275 u124 124),(R (R (R Z543 u67 67) u73 73) u91 91)⟩,⟨Z999,Z3759,(R (R (R Z5736 u102 102) u112 112) u124 124),Z999⟩,⟨(R u63 (R u27 Z1566 27) 63),(R u69 Z4216 69),(R (R Z7233 u85 85) u104 104),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2272,(R Z4876 u112 112),Z2272,Z2272⟩⟩,⟨⟨(R Z596 u92 92),(R u121 Z2963 121),(R Z5363 u102 102),(R Z596 u92 92)⟩,⟨(R u7 Z1135 7),Z3829,(R Z6723 u70 70),(R u7 Z1135 7)⟩,⟨Z1773,(R (R u69 Z4476 69) u100 100),(R Z7369 u77 77),Z1773⟩,⟨(R u63 Z2407 63),Z4946,(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z2582 u52 52) u54 54),(R (R Z5127 u100 100) u102 102),(R u1 Z40 1)⟩,⟨Z776,Z3489,(R Z5526 u100 100),Z776⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z3878,(R Z6867 u52 52),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u7 Z1987 7),(R Z4756 u100 100),(R (R Z7728 u44 44) u52 52),(R u7 Z1987 7)⟩⟩,⟨⟨Z440,Z2719,(R Z5201 u112 112),Z440⟩,⟨(R u27 Z926 27),Z3672,(R Z5676 u100 100),(R u27 Z926 27)⟩,⟨(R Z1469 u61 61),(R (R u69 Z4116 69) u124 124),(R (R (R Z6978 u44 44) u70 70) u85 85),(R Z1469 u61 61)⟩,⟨(R Z2161 u46 46),(R Z4839 u100 100),(R (R Z7849 u44 44) u52 52),(R Z2161 u46 46)⟩⟩,⟨⟨(R u28 Z552 28),(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),(R Z5301 u124 124),(R u28 Z552 28)⟩,⟨Z1032,Z3776,(R Z5759 u124 124),Z1032⟩,⟨(R u128 (R u96 Z1652 96) 128),(R u69 Z4232 69),(R (R Z7278 u101 101) u104 104),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z4904,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩⟩,⟨⟨(R Z620 u5 5),(R u62 (R u57 Z2971 57) 62),Z5374,(R Z620 u5 5)⟩,⟨(R Z1203 u32 32),Z3835,(R Z6746 u52 52),(R Z1203 u32 32)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R u69 Z4508 69) u100 100) u124 124),(R Z7463 u104 104),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),Z4975,(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R Z2608 u118 118) u122 122),(R (R Z5136 u100 100) u124 124),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u1 Z817 1),Z3547,(R (R Z5570 u112 112) u124 124),(R u1 Z817 1)⟩,⟨(R u27 Z1358 27),Z3883,(R (R Z6876 u52 52) u104 104),(R u27 Z1358 27)⟩,⟨(R u56 Z2042 56),(R Z4766 u124 124),(R Z7799 u44 44),(R u56 Z2042 56)⟩⟩,⟨⟨Z478,(R (R Z2741 u54 54) u61 61),(R Z5228 u112 112),Z478⟩,⟨Z970,Z3708,(R (R Z5687 u100 100) u112 112),Z970⟩,⟨(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R (R u69 Z4148 69) u102 102),(R Z7049 u44 44),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125)⟩,⟨(R Z2186 u122 122),(R (R Z4852 u102 102) u112 112),(R Z2186 u122 122),(R Z2186 u122 122)⟩⟩,⟨⟨(R u28 Z563 28),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z5333 u112 112),(R u28 Z563 28)⟩,⟨Z1079,Z3801,(R Z5784 u124 124),Z1079⟩,⟨Z1723,(R u69 Z4284 69),(R Z7298 u77 77),Z1723⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z4926 u102 102),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z657,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z5386,Z657⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3859,(R Z6789 u44 44),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z1831,(R u69 Z4636 69),(R Z7518 u44 44),Z1831⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z4998 u100 100),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z2656,(R (R Z5146 u102 102) u124 124),(R u7 (R Z317 u5 5) 7)⟩,⟨Z882,Z3585,(R (R Z5658 u100 100) u102 102),Z882⟩,⟨(R u28 (R u27 Z1398 27) 28),(R u69 Z4036 69),(R (R Z6901 u70 70) u77 77),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R u57 Z2086 57),(R Z4787 u100 100),(R (R Z7810 u52 52) u104 104),(R u57 Z2086 57)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125),(R (R Z5251 u100 100) u112 112),(R (R Z488 u66 66) u73 73)⟩,⟨Z982,Z3722,(R (R Z5703 u100 100) u124 124),Z982⟩,⟨(R u62 Z1518 62),(R (R u69 Z4184 69) u124 124),(R Z7141 u44 44),(R u62 Z1518 62)⟩,⟨Z2217,Z4868,Z2217,Z2217⟩⟩,⟨⟨Z579,(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z5357 u100 100),Z579⟩,⟨(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118),Z3823,(R Z5833 u124 124),(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118)⟩,⟨(R (R (R (R Z1760 u66 66) u97 97) u100 100) u102 102),(R (R u69 Z4396 69) u112 112),(R Z7362 u77 77),(R (R (R (R Z1760 u66 66) u97 97) u100 100) u102 102)⟩,⟨(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),(R Z4935 u124 124),(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125)⟩⟩,⟨⟨(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),Z3323,(R Z5395 u124 124),(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u91 91),Z3863,(R (R Z6827 u52 52) u85 85),(R (R (R Z1282 u73 73) u81 81) u91 91)⟩,⟨Z1925,(R (R (R u69 Z4668 69) u112 112) u124 124),(R Z7603 u52 52),Z1925⟩,⟨(R u57 Z2518 57),Z5057,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u121 Z2544 121),(R Z5081 u112 112),(R u1 Z36 1)⟩,⟨(R u7 Z720 7),Z3446,(R (R Z5521 u100 100) u102 102),(R u7 Z720 7)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z3875,(R Z6859 u44 44),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z4739 u100 100),(R (R Z7639 u44 44) u85 85),(R (R Z1949 u46 46) u54 54)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z2716 u100 100) u124 124),(R Z5181 u124 124),(R u7 Z340 7)⟩,⟨Z908,Z3644,(R Z5666 u100 100),Z908⟩,⟨(R (R u28 Z1420 28) u32 32),(R u69 Z4092 69),(R (R (R Z6928 u44 44) u70 70) u77 77),(R (R u28 Z1420 28) u32 32)⟩,⟨(R u121 Z2121 121),(R Z4814 u100 100),(R (R Z7834 u101 101) u104 104),(R u121 Z2121 121)⟩⟩,⟨⟨(R (R (R (R Z545 u67 67) u73 73) u79 79) u91 91),(R u63 (R u56 Z2833 56) 63),(R Z5283 u124 124),(R (R (R (R Z545 u67 67) u73 73) u79 79) u91 91)⟩,⟨Z1002,Z3760,(R (R Z5741 u102 102) u124 124),Z1002⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R u69 Z4220 69),(R Z7266 u101 101),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z4890,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩⟩,⟨⟨(R Z597 u92 92),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5365 u102 102),(R Z597 u92 92)⟩,⟨(R u7 Z1137 7),Z3830,(R (R Z6725 u70 70) u101 101),(R u7 Z1137 7)⟩,⟨Z1791,(R (R u69 Z4484 69) u100 100),(R (R (R Z7393 u44 44) u52 52) u77 77),Z1791⟩,⟨(R u63 Z2409 63),(R Z4950 u124 124),(R u63 Z2409 63),(R u63 Z2409 63)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2585 u54 54),(R Z5128 u100 100),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z779 u32 32),Z3517,(R (R Z5530 u100 100) u124 124),(R Z779 u32 32)⟩,⟨(R u28 (R u27 Z1342 27) 28),Z3880,(R (R Z6869 u101 101) u104 104),(R u28 (R u27 Z1342 27) 28)⟩,⟨(R u7 Z1990 7),Z4758,(R Z7791 u44 44),(R u7 Z1990 7)⟩⟩,⟨⟨Z450,Z2735,Z5202,Z450⟩,⟨(R (R (R (R Z964 u67 67) u81 81) u87 87) u91 91),Z3675,(R (R Z5678 u100 100) u124 124),(R (R (R (R Z964 u67 67) u81 81) u87 87) u91 91)⟩,⟨(R Z1470 u61 61),(R u69 Z4124 69),(R (R Z6988 u44 44) u70 70),(R Z1470 u61 61)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z4843 u100 100),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩⟩,⟨⟨(R u28 Z554 28),(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),(R Z5308 u124 124),(R u28 Z554 28)⟩,⟨(R Z1046 u5 5),Z3778,(R Z5766 u124 124),(R Z1046 u5 5)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R (R u69 Z4248 69) u124 124),(R (R Z7285 u52 52) u104 104),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2313,Z4905,Z2313,Z2313⟩⟩,⟨⟨Z652,(R u62 (R u57 Z2972 57) 62),(R Z5375 u112 112),Z652⟩,⟨(R u96 Z1219 96),Z3837,(R Z6760 u44 44),(R u96 Z1219 96)⟩,⟨Z1819,(R (R (R u69 Z4548 69) u102 102) u124 124),(R (R Z7484 u44 44) u52 52),Z1819⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R Z4977 u124 124),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R Z2610 u122 122),(R Z5138 u102 102),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z864,Z3566,(R Z5575 u124 124),Z864⟩,⟨(R (R u27 Z1367 27) u59 59),Z3885,(R (R Z6879 u44 44) u52 52),(R (R u27 Z1367 27) u59 59)⟩,⟨(R u56 Z2044 56),Z4770,(R Z7801 u52 52),(R u56 Z2044 56)⟩⟩,⟨⟨Z479,(R (R (R Z2766 u101 101) u118 118) u125 125),Z5231,Z479⟩,⟨(R u28 Z972 28),Z3710,(R (R (R Z5691 u100 100) u112 112) u124 124),(R u28 Z972 28)⟩,⟨(R u62 Z1507 62),(R u69 Z4168 69),(R Z7059 u77 77),(R u62 Z1507 62)⟩,⟨(R (R Z2187 u110 110) u122 122),Z4862,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩⟩,⟨⟨Z573,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z5338 u124 124),Z573⟩,⟨Z1082,Z3803,(R (R Z5800 u112 112) u124 124),Z1082⟩,⟨Z1724,(R u69 Z4292 69),(R (R Z7303 u44 44) u77 77),Z1724⟩,⟨(R (R (R Z2342 u101 101) u110 110) u125 125),Z4927,(R (R (R Z2342 u101 101) u110 110) u125 125),(R (R (R Z2342 u101 101) u110 110) u125 125)⟩⟩,⟨⟨Z663,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z5388 u124 124),Z663⟩,⟨(R u57 Z1242 57),Z3860,(R Z6791 u52 52),(R u57 Z1242 57)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R u69 Z4644 69) u124 124),(R (R Z7562 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2507,(R (R Z5000 u100 100) u124 124),Z2507,Z2507⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),Z2663,Z5151,(R u7 Z335 7)⟩,⟨Z885,Z3589,(R (R Z5659 u100 100) u102 102),Z885⟩,⟨(R u28 (R u27 Z1402 27) 28),(R (R u69 Z4044 69) u124 124),(R Z6909 u70 70),(R u28 (R u27 Z1402 27) 28)⟩,⟨(R u57 Z2089 57),(R Z4788 u102 102),(R (R Z7813 u44 44) u52 52),(R u57 Z2089 57)⟩⟩,⟨⟨Z493,Z2825,(R Z5252 u100 100),Z493⟩,⟨(R u28 Z984 28),Z3733,(R (R Z5715 u102 102) u124 124),(R u28 Z984 28)⟩,⟨(R u62 Z1519 62),Z4189,(R (R Z7168 u44 44) u52 52),(R u62 Z1519 62)⟩,⟨Z2220,(R Z4869 u112 112),Z2220,Z2220⟩⟩,⟨⟨Z585,(R u121 Z2957 121),(R Z5358 u100 100),Z585⟩,⟨(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118),Z3826,(R (R Z5848 u112 112) u124 124),(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118)⟩,⟨(R (R (R (R Z1761 u66 66) u97 97) u100 100) u102 102),(R u69 Z4408 69),(R Z7363 u77 77),(R (R (R (R Z1761 u66 66) u97 97) u100 100) u102 102)⟩,⟨Z2401,(R Z4940 u100 100),Z2401,Z2401⟩⟩,⟨⟨(R (R (R Z704 u70 70) u94 94) u110 110),Z3335,(R Z5397 u112 112),(R (R (R Z704 u70 70) u94 94) u110 110)⟩,⟨Z1288,Z3866,(R Z6837 u52 52),Z1288⟩,⟨Z1928,(R (R u69 Z4688 69) u124 124),(R (R Z7621 u52 52) u101 101),Z1928⟩,⟨(R u57 Z2524 57),(R Z5071 u124 124),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2560,(R Z5086 u124 124),(R u1 Z37 1)⟩,⟨(R u7 Z725 7),Z3469,(R Z5522 u100 100),(R u7 Z725 7)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z3876,(R Z6861 u52 52),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R Z1950 u46 46) u54 54),Z4745,(R (R (R Z7683 u44 44) u52 52) u85 85),(R (R Z1950 u46 46) u54 54)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z2717 u100 100) u120 120) u124 124),(R Z5196 u100 100),(R u7 Z342 7)⟩,⟨(R (R Z913 u66 66) u81 81),Z3656,(R Z5668 u100 100),(R (R Z913 u66 66) u81 81)⟩,⟨Z1447,(R (R u69 Z4096 69) u112 112),(R Z6937 u70 70),Z1447⟩,⟨(R (R Z2157 u44 44) u46 46),Z4820,(R Z7841 u101 101),(R (R Z2157 u44 44) u46 46)⟩⟩,⟨⟨Z546,(R u63 Z2836 63),(R Z5290 u124 124),Z546⟩,⟨Z1008,Z3762,(R (R Z5745 u102 102) u124 124),Z1008⟩,⟨(R u96 Z1640 96),(R u69 Z4224 69),(R Z7267 u104 104),(R u96 Z1640 96)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z4892 u124 124),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩⟩,⟨⟨Z609,(R u62 (R u57 Z2966 57) 62),(R (R Z5366 u102 102) u112 112),Z609⟩,⟨(R u7 Z1139 7),Z3831,(R (R Z6726 u70 70) u104 104),(R u7 Z1139 7)⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R u69 Z4492 69) u100 100),(R Z7396 u77 77),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩,⟨(R u63 Z2413 63),(R Z4967 u100 100),(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z2586 u52 52) u54 54),(R Z5132 u100 100),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u96 Z796 96),Z3545,(R Z5549 u124 124),(R u96 Z796 96)⟩,⟨(R u28 (R u27 Z1347 27) 28),Z3881,(R (R Z6872 u52 52) u101 101),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R u7 Z1997 7),Z4759,(R (R Z7792 u44 44) u52 52),(R u7 Z1997 7)⟩⟩,⟨⟨Z453,Z2738,(R Z5206 u124 124),Z453⟩,⟨(R (R (R Z967 u67 67) u81 81) u91 91),Z3677,(R Z5681 u100 100),(R (R (R Z967 u67 67) u81 81) u91 91)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),Z4125,(R (R Z7005 u44 44) u70 70),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z4845 u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩⟩,⟨⟨Z557,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z5328 u100 100),Z557⟩,⟨Z1076,Z3780,(R (R Z5772 u112 112) u124 124),Z1076⟩,⟨(R u1 Z1672 1),(R (R u69 Z4268 69) u100 100),(R (R Z7288 u44 44) u52 52),(R u1 Z1672 1)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z4919 u124 124),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨Z653,(R u121 Z3058 121),Z5378,Z653⟩,⟨(R (R (R Z1231 u72 72) u87 87) u120 120),Z3854,(R Z6762 u52 52),(R (R (R Z1231 u72 72) u87 87) u120 120)⟩,⟨Z1822,(R (R u69 Z4584 69) u124 124),(R Z7499 u52 52),Z1822⟩,⟨Z2463,(R Z4992 u100 100),Z2463,Z2463⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R (R Z2611 u118 118) u122 122),(R (R Z5141 u102 102) u112 112),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z873,Z3575,(R Z5582 u124 124),Z873⟩,⟨(R u28 (R u27 Z1396 27) 28),(R u69 Z3980 69),(R Z6883 u52 52),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R u56 Z2047 56),(R Z4772 u100 100),(R (R Z7803 u101 101) u104 104),(R u56 Z2047 56)⟩⟩,⟨⟨Z482,(R (R (R Z2767 u85 85) u118 118) u125 125),(R Z5233 u124 124),Z482⟩,⟨(R u28 Z975 28),Z3712,(R (R Z5696 u100 100) u124 124),(R u28 Z975 28)⟩,⟨(R u62 Z1509 62),(R u69 Z4172 69),(R (R Z7064 u44 44) u77 77),(R u62 Z1509 62)⟩,⟨(R (R Z2188 u110 110) u122 122),Z4864,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩⟩,⟨⟨Z574,(R u57 Z2945 57),(R (R Z5352 u100 100) u102 102),Z574⟩,⟨Z1088,Z3805,(R Z5812 u124 124),Z1088⟩,⟨Z1726,(R (R u69 Z4308 69) u124 124),(R (R Z7330 u52 52) u77 77),Z1726⟩,⟨(R (R (R Z2344 u77 77) u110 110) u125 125),Z4931,(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R (R Z2344 u77 77) u110 110) u125 125)⟩⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z5390 u112 112),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3861,(R Z6804 u52 52),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z1879,(R (R u69 Z4660 69) u112 112),(R (R Z7576 u52 52) u85 85),Z1879⟩,⟨(R u57 Z2509 57),(R Z5027 u124 124),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),Z2696,(R Z5155 u124 124),(R u7 Z336 7)⟩,⟨Z901,Z3593,(R (R (R Z5661 u100 100) u102 102) u124 124),Z901⟩,⟨(R u28 (R u27 Z1403 27) 28),Z4053,(R (R Z6911 u70 70) u101 101),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R u57 Z2095 57),(R Z4792 u112 112),(R (R Z7823 u44 44) u104 104),(R u57 Z2095 57)⟩⟩,⟨⟨(R (R (R (R Z540 u67 67) u73 73) u79 79) u91 91),(R u56 Z2826 56),(R (R Z5256 u100 100) u124 124),(R (R (R (R Z540 u67 67) u73 73) u79 79) u91 91)⟩,⟨(R u28 Z987 28),Z3739,(R (R Z5723 u102 102) u124 124),(R u28 Z987 28)⟩,⟨(R u62 Z1520 62),(R u69 Z4192 69),(R Z7198 u44 44),(R u62 Z1520 62)⟩,⟨Z2223,Z4870,Z2223,Z2223⟩⟩,⟨⟨Z587,(R u121 Z2961 121),(R Z5359 u100 100),Z587⟩,⟨(R (R (R Z1128 u70 70) u94 94) u118 118),Z3827,(R (R Z6081 u70 70) u104 104),(R (R (R Z1128 u70 70) u94 94) u118 118)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R u69 Z4416 69) u124 124),(R (R Z7365 u77 77) u104 104),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,⟨Z2402,(R Z4941 u102 102),Z2402,Z2402⟩⟩,⟨⟨(R u7 Z707 7),Z3353,(R Z5399 u112 112),(R u7 Z707 7)⟩,⟨Z1305,Z3868,(R Z6852 u44 44),Z1305⟩,⟨Z1931,(R (R u69 Z4704 69) u124 124),(R (R Z7625 u52 52) u104 104),Z1931⟩,⟨(R u57 Z2525 57),(R Z5076 u100 100),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z2581 u52 52) u54 54),(R Z5113 u124 124),(R u1 Z38 1)⟩,⟨Z758,Z3471,(R Z5523 u100 100),Z758⟩,⟨(R (R Z1339 u94 94) u122 122),Z3877,(R Z6865 u44 44),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u7 Z1986 7),Z4752,(R Z7686 u85 85),(R u7 Z1986 7)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z2718 u100 100) u120 120) u124 124),(R Z5197 u102 102),(R u7 Z344 7)⟩,⟨(R (R Z914 u66 66) u81 81),Z3663,(R (R Z5670 u100 100) u124 124),(R (R Z914 u66 66) u81 81)⟩,⟨Z1461,(R u69 Z4108 69),(R (R Z6955 u44 44) u70 70),Z1461⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z4824 u124 124),(R (R (R Z7844 u44 44) u52 52) u104 104),(R (R Z2159 u44 44) u46 46)⟩⟩,⟨⟨(R u28 Z549 28),(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R Z5296 u112 112) u124 124),(R u28 Z549 28)⟩,⟨Z1012,Z3763,(R (R Z5748 u102 102) u124 124),Z1012⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R u69 Z4228 69) u112 112),(R Z7270 u52 52),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z4899 u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩⟩,⟨⟨Z615,(R u62 (R u57 Z2970 57) 62),(R (R Z5371 u102 102) u124 124),Z615⟩,⟨Z1182,Z3833,(R Z6744 u44 44),Z1182⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R u69 Z4500 69) u100 100),(R Z7457 u44 44),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z4969,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨Z162,Z2602,(R Z5134 u100 100),Z162⟩,⟨(R (R (R Z806 u72 72) u79 79) u112 112),Z3546,(R Z5557 u124 124),(R (R (R Z806 u72 72) u79 79) u112 112)⟩,⟨(R u28 (R u27 Z1349 27) 28),Z3882,(R (R Z6874 u44 44) u104 104),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2041,(R Z4761 u112 112),Z7795,Z2041⟩⟩,⟨⟨Z459,(R (R Z2740 u54 54) u61 61),Z5225,Z459⟩,⟨(R (R (R Z968 u67 67) u87 87) u91 91),Z3707,(R (R Z5685 u100 100) u124 124),(R (R (R Z968 u67 67) u87 87) u91 91)⟩,⟨(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R u69 Z4128 69),(R (R (R Z7032 u44 44) u52 52) u70 70),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z4847 u100 100) u124 124),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩⟩,⟨⟨(R u28 Z560 28),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z5329 u102 102),(R u28 Z560 28)⟩,⟨Z1077,Z3782,(R Z5777 u124 124),Z1077⟩,⟨Z1712,(R (R u69 Z4272 69) u102 102),(R Z7292 u52 52),Z1712⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z4925 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨Z654,(R (R (R (R Z3092 u44 44) u52 52) u59 59) u64 64),(R Z5380 u124 124),Z654⟩,⟨Z1235,Z3858,(R Z6770 u77 77),Z1235⟩,⟨Z1825,(R (R u69 Z4624 69) u112 112),(R (R Z7508 u44 44) u85 85),Z1825⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z4996 u100 100),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨Z267,Z2651,(R Z5142 u102 102),Z267⟩,⟨Z875,Z3583,(R (R Z5655 u100 100) u102 102),Z875⟩,⟨(R u28 (R u27 Z1397 27) 28),(R u69 Z3984 69),(R Z6892 u70 70),(R u28 (R u27 Z1397 27) 28)⟩,⟨Z2083,(R Z4782 u124 124),(R (R Z7808 u44 44) u104 104),Z2083⟩⟩,⟨⟨Z485,(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125),(R Z5248 u100 100),Z485⟩,⟨(R u28 Z978 28),Z3713,(R (R Z5700 u100 100) u124 124),(R u28 Z978 28)⟩,⟨(R u62 Z1510 62),(R u69 Z4176 69),Z7073,(R u62 Z1510 62)⟩,⟨(R (R Z2212 u44 44) u59 59),(R Z4866 u124 124),(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩⟩,⟨⟨Z576,(R u57 Z2947 57),(R (R Z5356 u100 100) u112 112),Z576⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),Z3806,(R (R Z5821 u112 112) u124 124),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,⟨Z1729,(R u69 Z4392 69),(R (R Z7334 u77 77) u85 85),Z1729⟩,⟨(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),Z4933,(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125)⟩⟩,⟨⟨(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z5393,(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110)⟩,⟨(R u121 Z1268 121),Z3862,(R Z6816 u52 52),(R u121 Z1268 121)⟩,⟨(R Z1897 u5 5),(R (R Z4665 u112 112) u124 124),(R Z7586 u52 52),(R Z1897 u5 5)⟩,⟨(R u57 Z2512 57),(R (R Z5040 u112 112) u124 124),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z5163 u124 124),(R u7 Z337 7)⟩,⟨Z903,Z3596,(R Z5664 u100 100),Z903⟩,⟨(R u28 (R u27 Z1404 27) 28),(R u69 Z4056 69),(R (R Z6912 u70 70) u104 104),(R u28 (R u27 Z1404 27) 28)⟩,⟨(R u121 Z2112 121),Z4793,(R (R Z7825 u52 52) u104 104),(R u121 Z2112 121)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),(R u63 (R u56 Z2827 56) 63),(R (R Z5266 u102 102) u124 124),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨Z997,Z3741,(R (R Z5730 u102 102) u124 124),Z997⟩,⟨Z1553,(R (R u69 Z4208 69) u100 100),(R Z7200 u52 52),Z1553⟩,⟨Z2224,(R Z4874 u124 124),Z2224,Z2224⟩⟩,⟨⟨(R Z593 u92 92),(R u121 Z2962 121),(R (R Z5361 u100 100) u124 124),(R Z593 u92 92)⟩,⟨(R u7 Z1132 7),Z3828,(R (R Z6681 u52 52) u104 104),(R u7 Z1132 7)⟩,⟨(R (R (R Z1764 u66 66) u100 100) u102 102),(R (R (R u69 Z4472 69) u100 100) u102 102),(R (R Z7366 u44 44) u77 77),(R (R (R Z1764 u66 66) u100 100) u102 102)⟩,⟨(R u63 Z2404 63),(R Z4945 u112 112),(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩,⟨⟨(R u7 Z713 7),Z3355,(R (R Z5401 u112 112) u124 124),(R u7 Z713 7)⟩,⟨Z1313,Z3873,(R Z6857 u101 101),Z1313⟩,⟨Z1937,(R (R u69 Z4716 69) u124 124),(R (R Z7628 u44 44) u52 52),Z1937⟩,⟨(R u121 Z2535 121),(R Z5077 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10990 ok10990)
