import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s43826 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457325) (lf 8191327257303536304202) (lf 90117)) (node (lf 88521223348365) (lf 981868288764755992) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 1035940071595622476) (lf 15235342531) (lf 15235342531)) (node (lf 6510338135) (lf 7231799291609604079624) (lf 6510338135) (lf 6510338135))) (node (node (lf 42334217707533) (lf 3440993) (lf 42334217707533) (lf 42334217707533)) (node (lf 12013887651) (lf 9150611967044938924060) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 1130488177992351752) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9003074083391570215076) (lf 6124985642184786214924) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10134659219) (lf 83571944275992) (lf 10134659219) (lf 10134659219)) (node (lf 26941055131661) (lf 123157382692916) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322190992) (lf 1130522263792844822) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023603) (lf 8191246162823429537812) (lf 2023603) (lf 2023603))) (node (node (lf 5972893719) (lf 7526974227183351070744) (lf 5972893719) (lf 5972893719)) (node (lf 33538661720085) (lf 119860995244116) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777753) (lf 1130525564072607792) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 7674611234566125731872) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 6375596055) (lf 7822194192156302082076) (lf 6375596055) (lf 6375596055)) (node (lf 15369609413) (lf 1008922871877861460) (lf 15369609413) (lf 15369609413)) (node (lf 1008928926440472734) (lf 7674539163777948139528) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 385041) (lf 3391851) (lf 385041) (lf 385041)) (node (lf 15369347237) (lf 116559775957036) (lf 15369347237) (lf 15369347237)) (node (lf 1495239061920104516) (lf 137997836943368) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1108016365720846534) (lf 7969669056758351577100) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 46732801187861) (lf 918833285130780683) (lf 46732801187861) (lf 46732801187861)) (node (lf 792728653582860428) (lf 8265060178308352278580) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 1130525562596212762) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 1071941383776059414) (lf 2023543) (lf 2023543))) (node (node (lf 88520954912905) (lf 774702705905336344) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576050203) (lf 136354072559706) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762043093) (lf 1130517868967493702) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195149) (lf 8191327234213792120864) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 4630814725) (lf 4630814725)) (node (lf 87046200935750735069642768) (lf 8486313007608072929308) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217821735768159698950) (lf 9150593984532266614870) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709622460577) (lf 1071947979906400264) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1433759) (lf 3424633) (lf 1433759) (lf 1433759)) (node (lf 15503581351) (lf 8043699245025388494892) (lf 15503581351) (lf 15503581351)) (node (lf 8117504253868195217548) (lf 1130512367516958732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 909804097522712588) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525670533) (lf 14630469643) (lf 117108525670533) (lf 117108525670533)) (node (lf 11745452199) (lf 9150548929844295155764) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834291348) (lf 1130500274499485732) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1153058410315284696) (lf 1071953478404145174) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85232590957989897477251082) (lf 123155503644696) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4094124061) (lf 8412670162993851039802) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 134704133898320) (lf 16711884953) (lf 16711884953)) (node (lf 3227927) (lf 999890383721447462) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1630343) (lf 3473749) (lf 1630343) (lf 1630343)) (node (lf 15100813465) (lf 9150422815860589019164) (lf 15100813465) (lf 15100813465)) (node (lf 14027366537) (lf 8486529217773582450784) (lf 14027366537) (lf 14027366537)) (node (lf 15504007363) (lf 1071965572092706824) (lf 15504007363) (lf 15504007363))) (node (node (lf 10805715085) (lf 3441023) (lf 10805715085) (lf 10805715085)) (node (lf 32438747488291) (lf 8265123224305089069100) (lf 32438747488291) (lf 32438747488291)) (node (lf 13893198023) (lf 1130511268542185492) (lf 13893198023) (lf 13893198023)) (node (lf 958563) (lf 1071939184618553364) (lf 958563) (lf 958563))) (node (node (lf 118207768879251) (lf 1117009264881107028) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466419) (lf 117660227125306) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 1130500274902138922) (lf 135804250415303) (lf 135804250415303)) (node (lf 1941725) (lf 7305631313796454940698) (lf 1941725) (lf 1941725))) (node (node (lf 981886983952621714) (lf 918817893981454360) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12752126112) (lf 8486457149184428113996) (lf 12752126112) (lf 12752126112)) (node (lf 9224371956933029609626) (lf 7969624018563054534664) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277089) (lf 1071978768916791344) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548871) (lf 3244337) (lf 1071975472529342544) (lf 548871)) (node (lf 990879889489084556) (lf 1008889886529028120) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 8265105231896812109908) (lf 1613893) (lf 1613893)) (node (lf 6376087631) (lf 7969669054559328321544) (lf 6376087631) (lf 6376087631))) (node (node (lf 81000834017446539126980612) (lf 3391845) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 55528894341157) (lf 98967589650476) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 1130496974085505032) (lf 120410282221763) (lf 120410282221763)) (node (lf 57731273252903) (lf 7231790286609372577804) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403111059) (lf 918820090991050759) (lf 10403111059) (lf 10403111059)) (node (lf 33538393350181) (lf 136351522422836) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107619411) (lf 1130491477735243802) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 7969930269934786052116) (lf 1859795) (lf 1859795))) (node (node (lf 48929945329673) (lf 8486204919017992585240) (lf 48929945329673) (lf 48929945329673)) (node (lf 134152566751380) (lf 14227947604) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526963769431) (lf 1130517868430622782) (lf 66526963769431) (lf 66526963769431)) (node (lf 3350935) (lf 7674701306558673305632) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3277117) (lf 1597587) (lf 1597587)) (node (lf 12819112095) (lf 8412490002516081475612) (lf 12819112095) (lf 12819112095)) (node (lf 15369543813) (lf 9150611997831264501844) (lf 15369543813) (lf 15369543813)) (node (lf 53332690018337) (lf 6125039683181291503624) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 253959) (lf 3285391) (lf 253959) (lf 253959)) (node (lf 99517413499013) (lf 125355869110316) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724082885) (lf 1130484879725854732) (lf 114912724082885) (lf 114912724082885)) (node (lf 1108016365720617126) (lf 8191075021639542636556) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 99516071190675) (lf 1035926879402246196) (lf 99516071190675) (lf 99516071190675)) (node (lf 1062946280693858444) (lf 9150503893848021368884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308436063486623764) (lf 1130494776672829472) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974951) (lf 7453205264187376533526) (lf 974951) (lf 974951))) (node (node (lf 972865490711134356) (lf 7822230218754297856024) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11584834534455803985946) (lf 136354475212896) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123709622509721) (lf 138004682817606) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326221) (lf 7969759141945038684196) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074117765) (lf 3195211) (lf 11074117765) (lf 11074117765)) (node (lf 88521357631641) (lf 116558702215196) (lf 88521357631641) (lf 88521357631641)) (node (lf 14430101703) (lf 9150621006130030886998) (lf 14430101703) (lf 14430101703)) (node (lf 9445746397716005191840) (lf 1071950178929688584) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 11879637129) (lf 9150503889449974857772) (lf 11879637129) (lf 11879637129)) (node (lf 8707854109071898083468) (lf 1103503963892465676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040902862) (lf 972854492306014220) (lf 16040902862) (lf 16040902862))) (node (node (lf 7822122132367603810436) (lf 15301640203) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 981883681927544884) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 1103503965503078436) (lf 48934106488855) (lf 48934106488855)) (node (lf 140754200461528) (lf 7674728322658879438870) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 120407194837147) (lf 136349643374616) (lf 120407194837147) (lf 120407194837147)) (node (lf 11658617006051033448476) (lf 9150548933142830039098) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 52232909840411) (lf 1130525566756962392) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522841) (lf 792726999885283370) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1188959098322862084) (lf 3424599) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 2617548835) (lf 8265096193911231774748) (lf 2617548835) (lf 2617548835)) (node (lf 972891882010476680) (lf 9150621011627589025888) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 57731139264581) (lf 936823496263729160) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 11879456905) (lf 702645113813434392) (lf 11879456905) (lf 11879456905)) (node (lf 90068884532267569981440010) (lf 1008900881645305900) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 1130525562193559572) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 8191075026037589147668) (lf 811091) (lf 811091))) (node (node (lf 963853893275631750) (lf 1035945571099918422) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12148170915) (lf 126456320278586) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631447) (lf 1130514568553513002) (lf 122609976631447) (lf 122609976631447)) (node (lf 25636552766) (lf 1071944682579427354) (lf 25636552766) (lf 25636552766))) (node (node (lf 33537319477275) (lf 8412670144302153367576) (lf 33537319477275) (lf 33537319477275)) (node (lf 17181311136) (lf 8265105227498765598796) (lf 17181311136) (lf 17181311136)) (node (lf 14832853205) (lf 5903624711100845686792) (lf 14832853205) (lf 14832853205)) (node (lf 3162407) (lf 1071978769856315454) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 999917871512141912) (lf 286739)) (node (lf 2214846491) (lf 9150611964845915668504) (lf 2214846491) (lf 2214846491)) (node (lf 11953940565911115702276) (lf 9150548947436481200212) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 123710025162959) (lf 5903651732698609958920) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 112711552835717) (lf 3539301) (lf 112711552835717) (lf 112711552835717)) (node (lf 11611185315) (lf 7896017206044386557996) (lf 11611185315) (lf 11611185315)) (node (lf 119860593524939) (lf 1130512367248523272) (lf 119860593524939) (lf 119860593524939)) (node (lf 13208400238713586335782) (lf 7969660049559096819724) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 14161240211) (lf 810742499986800684) (lf 14161240211) (lf 14161240211)) (node (lf 11068316684945203691532) (lf 8043618184630142189620) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14295916739) (lf 1130500273828397082) (lf 14295916739) (lf 14295916739)) (node (lf 991349) (lf 1071975468502810644) (lf 991349) (lf 991349))) (node (node (lf 5972959257) (lf 94568200896536) (lf 5972959257) (lf 5972959257)) (node (lf 20938391576) (lf 125358687682646) (lf 20938391576) (lf 20938391576)) (node (lf 53332287332377) (lf 138004682752062) (lf 53332287332377) (lf 53332287332377)) (node (lf 3383707) (lf 8191237162221244547104) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 14966579355) (lf 98966515908636) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 8265123247394833252438) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457315872) (lf 7969714090555602108424) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 81605370723245044590002182) (lf 3457393) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8412526040113556504708) (lf 7822257251347178405932) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886871693) (lf 1130491476795719692) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121032807) (lf 738667311682322444) (lf 8121032807) (lf 8121032807))) (node (node (lf 117110136283283) (lf 13691314252) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 8412670159695316156468) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530389) (lf 1130512368859136032) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130775) (lf 720658410730946582) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 8486313005409049673752) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 15435907174) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272277) (lf 1130522267282505802) (lf 15101272277) (lf 15101272277)) (node (lf 3260687) (lf 1071964474460110884) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 13221798021) (lf 13221798021)) (node (lf 88521223381137) (lf 125354795368476) (lf 88521223381137) (lf 88521223381137)) (node (lf 8486466157489704943750) (lf 1008926170412744794) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859683) (lf 1071961174046130184) (lf 1859683) (lf 1859683))) (node (node (lf 5435957261) (lf 3416479) (lf 5435957261) (lf 5435957261)) (node (lf 96768164659336) (lf 8486457131592242069548) (lf 96768164659336) (lf 96768164659336)) (node (lf 6376005711) (lf 1130485979774369812) (lf 6376005711) (lf 6376005711)) (node (lf 131407076245678) (lf 130851279798284) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7822230220957885309060) (lf 16643981319) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288702993) (lf 1008905279691817012) (lf 3288702993) (lf 3288702993)) (node (lf 103367511432038939215151126) (lf 1130500274633703462) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105595) (lf 1071971070590451734) (lf 2105595) (lf 2105595))) (node (node (lf 102815008776339) (lf 8043618169236979400728) (lf 102815008776339) (lf 102815008776339)) (node (lf 1432179320012783646) (lf 8412724206189379584058) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1558297154224209946) (lf 134706148130910) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277083) (lf 972870984980430890) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1187977) (lf 3359067) (lf 1187977) (lf 1187977)) (node (lf 6644097059) (lf 8265105201110486532124) (lf 6644097059) (lf 6644097059)) (node (lf 118761216049288) (lf 1117019159479009382) (lf 118761216049288) (lf 118761216049288)) (node (lf 13134604255219359170596) (lf 1071975467697504264) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 14027202705) (lf 10200743947) (lf 14027202705) (lf 14027202705)) (node (lf 837765199746654370) (lf 1035922479409578028) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6510223437) (lf 1130493676490096662) (lf 6510223437) (lf 6510223437)) (node (lf 2023669) (lf 8191102047635353419796) (lf 2023669) (lf 2023669))) (node (node (lf 18143619768341) (lf 1117015861950873696) (lf 18143619768341) (lf 18143619768341)) (node (lf 837768498751226002) (lf 117661435084876) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804653068439) (lf 138004682588202) (lf 135804653068439) (lf 135804653068439)) (node (lf 17249018081) (lf 8191327230915257237530) (lf 17249018081) (lf 17249018081))) (node (node (lf 10478020867438799962132) (lf 8043744270026546003992) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 5570601027) (lf 8486484170782192386124) (lf 5570601027) (lf 5570601027)) (node (lf 15101305037) (lf 7969660047360073564168) (lf 15101305037) (lf 15101305037)) (node (lf 3309863) (lf 1071978770258968644) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3178809) (lf 1106053) (lf 1106053)) (node (lf 2080595991) (lf 6641602571436743295004) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 981901274113589332) (lf 117111747289283) (lf 117111747289283)) (node (lf 1008928926708973774) (lf 7010456377123196321800) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 918828891648401540) (lf 3178857) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 125905692565667) (lf 8486313016404165951532) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921925) (lf 1130522262853320712) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805726941383) (lf 7010438364923710062604) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 29139004497941) (lf 94567060553772) (lf 29139004497941) (lf 29139004497941)) (node (lf 95119232770189) (lf 9150422829054728552500) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 1130514567479771162) (lf 14430134419) (lf 14430134419)) (node (lf 2040053) (lf 6272586621870053474326) (lf 2040053) (lf 2040053))) (node (node (lf 84122774184073) (lf 8043555118842196099096) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638710399019) (lf 123159932829786) (lf 34638710399019) (lf 34638710399019)) (node (lf 12691900407449987498008) (lf 1130525565414785092) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3260681) (lf 7969903254934091546656) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140627843104918) (lf 7896017197248293535772) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027664488512300269574) (lf 9150566962934502342742) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 123710025179297) (lf 7674584199774221926408) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1695889) (lf 3506547) (lf 1695889) (lf 1695889)) (node (lf 1324114368157466630) (lf 837764095804915756) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130306155323533) (lf 1103478675124649996) (lf 130306155323533) (lf 130306155323533)) (node (lf 199018786078794) (lf 7969786150348663422988) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 99516071190661) (lf 14362001415) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879702699) (lf 8043744285419708792884) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406084) (lf 1103503965234642976) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147497) (lf 7674611229068567592982) (lf 8121147497) (lf 8121147497))) (node (node (lf 50031738740763) (lf 112160387203096) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004372998013082) (lf 8043699252721969889338) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564368537) (lf 138002266128458) (lf 14564368537) (lf 14564368537)) (node (lf 3195157) (lf 130852890411044) (lf 3195157) (lf 3195157)))) (node (node (node (lf 581639) (lf 3342673) (lf 581639) (lf 581639)) (node (lf 123705863938193) (lf 7822257242551085383708) (lf 123705863938193) (lf 123705863938193)) (node (lf 14564335815) (lf 9150612001129799385178) (lf 14564335815) (lf 14564335815)) (node (lf 7181459491) (lf 7674737322161552801800) (lf 7181459491) (lf 7181459491))) (node (node (lf 3288604689) (lf 3539325) (lf 3288604689) (lf 3288604689)) (node (lf 1400875) (lf 8265105209906579554348) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 1130494775867523092) (lf 14027448523) (lf 14027448523)) (node (lf 24696913968) (lf 7674521155976508391444) (lf 24696913968) (lf 24696913968))) (node (node (lf 84023517438318590189256710) (lf 1008922873824018516) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450159) (lf 1035926877456089140) (lf 1450159) (lf 1450159)) (node (lf 119311441748119) (lf 1130517866820010022) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105581) (lf 1071978767171960854) (lf 2105581) (lf 2105581))) (node (node (lf 837756402579759250) (lf 7896125281440327368728) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819243169) (lf 1035930175990972474) (lf 12819243169) (lf 12819243169)) (node (lf 122610245066907) (lf 5460866824533992112136) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522845) (lf 130853293064234) (lf 3522845) (lf 3522845)))) (node (node (node (lf 352267) (lf 3490139) (lf 352267) (lf 352267)) (node (lf 15235063971) (lf 9150566931048665137180) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 16846274677) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307497435301) (lf 5534689831825006821388) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1812111379) (lf 1008889888475185176) (lf 1812111379) (lf 1812111379)) (node (lf 102266259726498) (lf 112162266251316) (lf 102266259726498) (lf 102266259726498)) (node (lf 15101206735) (lf 1130507970141470742) (lf 15101206735) (lf 15101206735)) (node (lf 2007219) (lf 7453367392674450538516) (lf 2007219) (lf 2007219))) (node (node (lf 2214797335) (lf 136348502524010) (lf 2214797335) (lf 2214797335)) (node (lf 3557187605) (lf 126457528238156) (lf 3557187605) (lf 3557187605)) (node (lf 9076798002144061571222) (lf 1103492971191943216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3187075) (lf 6272640670563140157472) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397525) (lf 963853890255241240) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161584323) (lf 9150593979034708475980) (lf 14161584323) (lf 14161584323)) (node (lf 14832738461) (lf 6051207670890045292552) (lf 14832738461) (lf 14832738461)) (node (lf 3244331) (lf 1071975471858253894) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3522861) (lf 1071975472126689354) (lf 155653)) (node (lf 121506840682645) (lf 9150566928849641881624) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161633475) (lf 9150621000632472748108) (lf 14161633475) (lf 14161633475)) (node (lf 6510338127) (lf 7305586267904576503816) (lf 6510338127) (lf 6510338127))) (node (node (lf 42334217805837) (lf 3490145) (lf 42334217805837) (lf 42334217805837)) (node (lf 15235113123) (lf 1035913683316555804) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 1130491476527284232) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1099008066820014244) (lf 6272559594774731063308) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 10403094675) (lf 1116976279532273688) (lf 10403094675) (lf 10403094675)) (node (lf 33538124898341) (lf 125356405981236) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728595) (lf 1130525562327777302) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 891794097059708948) (lf 2056419) (lf 2056419))) (node (node (lf 18143619751945) (lf 7895909108658213191704) (lf 18143619751945) (lf 18143619751945)) (node (lf 93091568025196665124454420) (lf 123159530176596) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348821) (lf 138004682637360) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260675) (lf 765699904562872352) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 6375858207) (lf 7895981168451274506268) (lf 6375858207) (lf 6375858207)) (node (lf 13758931077) (lf 9150593983432754987092) (lf 13758931077) (lf 13758931077)) (node (lf 1004422578034032798) (lf 7969687068957837836296) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 647185) (lf 3441003) (lf 647185) (lf 647185)) (node (lf 12148056197) (lf 117659287601196) (lf 12148056197) (lf 12148056197)) (node (lf 1495239061920104460) (lf 138004682309640) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1108016365720846502) (lf 1071939184081682444) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 83417800140907063963435012) (lf 954862086109429812) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1062946280693907620) (lf 8412634130898297126964) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 46734814781461) (lf 137999044902938) (lf 46734814781461) (lf 46734814781461)) (node (lf 991351) (lf 6125039690877872898070) (lf 991351) (lf 991351))) (node (node (lf 119307817394325) (lf 9150359763266782461976) (lf 119307817394325) (lf 119307817394325)) (node (lf 32439015923739) (lf 125359358771296) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311441764505) (lf 1103503967784779846) (lf 119311441764505) (lf 119311441764505)) (node (lf 3244301) (lf 972865487422292000) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 9463472261) (lf 9463472261)) (node (lf 10625756950164884652048) (lf 9150395794262824747036) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13893165251) (lf 1026938369899003990) (lf 13893165251) (lf 13893165251)) (node (lf 141302345375905) (lf 7305676339897124077576) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1695903) (lf 3449251) (lf 1695903) (lf 1695903)) (node (lf 1035923583015338118) (lf 8265060173910305767468) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707800064226900869260) (lf 1130514566540247052) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 7969930265536739541004) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136348821) (lf 15033491552) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 8265123228703135580212) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 1130507971080994852) (lf 1761367) (lf 1761367)) (node (lf 140754200477940) (lf 7453340372176197894166) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 85232590957988797898440714) (lf 125354526933016) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4094074925) (lf 9150539925943575281722) (lf 4094074925) (lf 4094074925)) (node (lf 9150593986187843240088) (lf 138002668781648) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3277079) (lf 1071978768245702694) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122313) (lf 3490133) (lf 1122313) (lf 1122313)) (node (lf 15100813457) (lf 918820093004709916) (lf 15100813457) (lf 15100813457)) (node (lf 14564237449) (lf 1026943867457142880) (lf 14564237449) (lf 14564237449)) (node (lf 15504007331) (lf 7674755336560062316552) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879456909) (lf 3473791) (lf 11879456909) (lf 11879456909)) (node (lf 58827831894059) (lf 8486484153190006341676) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972619) (lf 1130512368053829652) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 7969687075554907602964) (lf 974947) (lf 974947))) (node (node (lf 118208171548823) (lf 981902375571374166) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959857203) (lf 119859250413626) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 1130507971483648042) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058959936815324) (lf 7674566195271317061658) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 1286173) (lf 9150503878454858579992) (lf 1286173) (lf 1286173)) (node (lf 17181425840) (lf 954875278302806092) (lf 17181425840) (lf 17181425840)) (node (lf 9224362949183415074970) (lf 630578721601978376) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178789) (lf 8191327250706466537534) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155659) (lf 3260721) (lf 999913473465630800) (lf 155659)) (node (lf 990878240020267148) (lf 9150593950447406153752) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042086981) (lf 8412679184486756958292) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025195735) (lf 8191029983444245594120) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 95118293082253) (lf 3424613) (lf 95118293082253) (lf 95118293082253)) (node (lf 10773132750418740527108) (lf 6862999537914772619308) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 120410416439491) (lf 1103478674856214536) (lf 120410416439491) (lf 120410416439491)) (node (lf 56631493189671) (lf 7305577262904345001996) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 12013723795) (lf 918820090991050763) (lf 12013723795) (lf 12013723795)) (node (lf 26941055082509) (lf 7527109350565335220276) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586579) (lf 1130493676758532122) (lf 6107586579) (lf 6107586579)) (node (lf 1859763) (lf 8191291198819703324692) (lf 1859763) (lf 1859763))) (node (node (lf 5972893717) (lf 702645111867277336) (lf 5972893717) (lf 5972893717)) (node (lf 1098977826827436180) (lf 136353669906516) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287348761) (lf 1130522266477199422) (lf 53332287348761) (lf 53332287348761)) (node (lf 3449251) (lf 1071961175656742944) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597603) (lf 3244351) (lf 1597603) (lf 1597603)) (node (lf 14966595743) (lf 8486276978811053899804) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 1035944469642133588) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332689952801) (lf 6272613635771236352008) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 385055) (lf 3375473) (lf 385055) (lf 385055)) (node (lf 125906229502117) (lf 126455380754476) (lf 125906229502117) (lf 125906229502117)) (node (lf 121510062301387) (lf 1130485979237498892) (lf 121510062301387) (lf 121510062301387)) (node (lf 9076870067985174806694) (lf 1071944681639903244) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117108257235091) (lf 1116991672695062580) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 7896161325630509187124) (lf 1433647) (lf 1433647)) (node (lf 12544308434414017740820) (lf 1130496975696117792) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974935) (lf 7674566193072293806102) (lf 974935) (lf 974935))) (node (node (lf 972861642219094152) (lf 7896017195049270280216) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11584825526706189451290) (lf 126459138850916) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 16711885015) (lf 1103496271471706186) (lf 16711885015) (lf 16711885015)) (node (lf 3162383) (lf 765702103586127908) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221601413) (lf 3260747) (lf 13221601413) (lf 13221601413)) (node (lf 10805829789) (lf 117658213859356) (lf 10805829789) (lf 10805829789)) (node (lf 15503843527) (lf 1117010363385987158) (lf 15503843527) (lf 15503843527)) (node (lf 9445746397716005126304) (lf 7305766411889671651336) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1140957193) (lf 3219847) (lf 1140957193) (lf 1140957193)) (node (lf 11879620745) (lf 7896161321232462676012) (lf 11879620745) (lf 11879620745)) (node (lf 1695823) (lf 1130525561656688652) (lf 1695823) (lf 1695823)) (node (lf 16040902830) (lf 1071975467965939724) (lf 16040902830) (lf 16040902830))) (node (node (lf 7822230220957885309074) (lf 15436144742) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040583343) (lf 9150566944242804670516) (lf 16040583343) (lf 16040583343)) (node (lf 52232641470535) (lf 1130525563267301412) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056411) (lf 882787997316579350) (lf 2056411) (lf 2056411))) (node (node (lf 102814874558611) (lf 7527109335172172431384) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 8265123232001670463546) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 138004682965080) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162395) (lf 1071961176327831594) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1188963496369373188) (lf 3490135) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 2885984291) (lf 8412670146501176623132) (lf 2885984291) (lf 2885984291)) (node (lf 114362498449544) (lf 1117015860944126048) (lf 114362498449544) (lf 114362498449544)) (node (lf 55531981545509) (lf 1071971069650927624) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 14026940553) (lf 810731504870522904) (lf 14026940553) (lf 14026940553)) (node (lf 102816082665643) (lf 9150593961442522431532) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040845519) (lf 138004682407956) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 6125057704176870785044) (lf 811059) (lf 811059))) (node (node (lf 963857191877664902) (lf 1117010364392734806) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12148170899) (lf 12483117114) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 1130517867088445482) (lf 118211661586583) (lf 118211661586583)) (node (lf 210014640521278) (lf 7674593216869081333786) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 15944730714125) (lf 8486457120597125791768) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 963882477557563468) (lf 1597507) (lf 1597507)) (node (lf 14832853197) (lf 6124985639985762959368) (lf 14832853197) (lf 14832853197)) (node (lf 3211559) (lf 8191291225207982391364) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 1071978771601145944) (lf 548883)) (node (lf 2214846487) (lf 1035911484293300248) (lf 2214846487) (lf 2214846487)) (node (lf 13758931139) (lf 8265123246295321624660) (lf 13758931139) (lf 13758931139)) (node (lf 123710025162911) (lf 6051225685288554807304) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 112711552966797) (lf 3359079) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148056227) (lf 8043591158634331406380) (lf 12148056227) (lf 12148056227)) (node (lf 119860459299010) (lf 1130514566271811592) (lf 119860459299010) (lf 119860459299010)) (node (lf 131407143526599) (lf 8191020978444014092300) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7748434236364146507923) (lf 810742494416699403) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11068316686594672459788) (lf 8264979113515059462196) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14295916691) (lf 1130507970409906202) (lf 14295916691) (lf 14295916691)) (node (lf 958565) (lf 1071978767037743124) (lf 958565) (lf 958565))) (node (node (lf 5972893705) (lf 7527046284777389129752) (lf 5972893705) (lf 5972893705)) (node (lf 20938948632) (lf 126458199326806) (lf 20938948632) (lf 20938948632)) (node (lf 66526426865689) (lf 1130512371275055172) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178761) (lf 882793494874718240) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 12819095703) (lf 6862999529118679597084) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 8412697199984778100822) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457250336) (lf 8191075019440519381000) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1187975) (lf 3482023) (lf 1187975) (lf 1187975)) (node (lf 1368103) (lf 7896044227642150830124) (lf 1368103) (lf 1368103)) (node (lf 121510062301381) (lf 1130493675819008012) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121032805) (lf 7969759128750899150860) (lf 8121032805) (lf 8121032805))) (node (node (lf 86321931657349) (lf 14227767303) (lf 86321931657349) (lf 86321931657349)) (node (lf 3154468903) (lf 8486457135990288580660) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 1130514567882424352) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 1071944682310991894) (lf 16577781975) (lf 16577781975))) (node (node (lf 32437673631771) (lf 810731502924365848) (lf 32437673631771) (lf 32437673631771)) (node (lf 102816351084699) (lf 136354877866086) (lf 102816351084699) (lf 102816351084699)) (node (lf 136904298930389) (lf 1103503968053215306) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293455) (lf 8191291207615796346916) (lf 3293455) (lf 3293455)))) (node (node (node (lf 73735) (lf 3490125) (lf 73735) (lf 73735)) (node (lf 10805813401) (lf 126454307012636) (lf 10805813401) (lf 10805813401)) (node (lf 14027382981) (lf 9150593986731289870426) (lf 14027382981) (lf 14027382981)) (node (lf 6913040483) (lf 7453367386077380771848) (lf 6913040483) (lf 6913040483))) (node (node (lf 2214731785) (lf 3441021) (lf 2214731785) (lf 2214731785)) (node (lf 11141415048) (lf 954857686116761644) (lf 11141415048) (lf 11141415048)) (node (lf 5302214727) (lf 1130488178797658132) (lf 5302214727) (lf 5302214727)) (node (lf 131407076245678) (lf 5682272796012252938260) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1237015) (lf 16644104312) (lf 1237015) (lf 1237015)) (node (lf 1369121227842879504) (lf 9150593965840568942644) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 103367511405016791359471638) (lf 1130507971215212582) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056429) (lf 8191327228716233981974) (lf 2056429) (lf 2056429))) (node (node (lf 120407194820755) (lf 8264979098121896673304) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325103) (lf 8486511182484352008250) (lf 12819325103) (lf 12819325103)) (node (lf 1558295504352788506) (lf 138004683014238) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293467) (lf 1071975469979205674) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1253513) (lf 3391835) (lf 1253513) (lf 1253513)) (node (lf 11208532131) (lf 8412679153700431380508) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 137999045009434) (lf 1663051) (lf 1663051)) (node (lf 13134604253569890156580) (lf 999873891047030792) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 7674638256168252833928) (lf 954846692946640920) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 95669055742114) (lf 9150620983040286703660) (lf 95669055742114) (lf 95669055742114)) (node (lf 12396644407632502292496) (lf 1130494776001740822) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056437) (lf 7969759133148945661972) (lf 2056437) (lf 2056437))) (node (node (lf 13745439023113) (lf 1035953267681312868) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 119860458373196) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1130507971886301232) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105593) (lf 972862188887408666) (lf 2105593) (lf 2105593))) (node (node (lf 10478020867438799962124) (lf 8265105198911463276568) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 5033746499) (lf 981896876067078220) (lf 5033746499) (lf 5033746499)) (node (lf 15101304989) (lf 666607518621007880) (lf 15101304989) (lf 15101304989)) (node (lf 3326247) (lf 130855037894724) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3227961) (lf 1204357) (lf 1204357)) (node (lf 4228112411) (lf 94568469331996) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 9150566961834990714964) (lf 125907840311491) (lf 125907840311491)) (node (lf 8265145767599913156766) (lf 7231817306008113594376) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 918828892453732493) (lf 3228009) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 125906229436579) (lf 9150395803058917769260) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388921869) (lf 1103503963624030216) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805726941351) (lf 7231799293808627335180) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 46731190542357) (lf 12080701492) (lf 46731190542357) (lf 46731190542357)) (node (lf 130303739125925) (lf 7822338320538517733428) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698569923) (lf 1130517866014703642) (lf 14698569923) (lf 14698569923)) (node (lf 2007269) (lf 7010456384819777716246) (lf 2007269) (lf 2007269))) (node (node (lf 119307280507029) (lf 8264916047727113371672) (lf 119307280507029) (lf 119307280507029)) (node (lf 33539064487979) (lf 125358956118106) (lf 33539064487979) (lf 33539064487979)) (node (lf 12691900407449987481624) (lf 138004682801220) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3293449) (lf 8191264183819008819232) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 2483134469) (lf 2483134469)) (node (lf 1318945) (lf 8043591149838238384156) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 8412724221582542372950) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 123710025113761) (lf 1071946880394756104) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1302663) (lf 3252619) (lf 1302663) (lf 1302663)) (node (lf 1324114368627269638) (lf 9150422824656682041388) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 121509793800333) (lf 1130500272888872972) (lf 121509793800333) (lf 121509793800333)) (node (lf 199018786078762) (lf 792710507210866700) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 117108257235077) (lf 14362402902) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702695) (lf 8265105214304626065460) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406036) (lf 1130525562998865952) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147481) (lf 7969759134248457289750) (lf 8121147481) (lf 8121147481))) (node (node (lf 50031738707987) (lf 116558433779736) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126002723126591642) (lf 918836585679126586) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136903762026649) (lf 138004682850378) (lf 136903762026649) (lf 136903762026649)) (node (lf 3227925) (lf 1071967773129261094) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122439) (lf 3375445) (lf 1122439) (lf 1122439)) (node (lf 15100813469) (lf 8412553052910864777244) (lf 15100813469) (lf 15100813469)) (node (lf 14027382921) (lf 1035947768177016922) (lf 14027382921) (lf 14027382921)) (node (lf 15504023779) (lf 7969885227341442498568) (lf 15504023779) (lf 15504023779))) (node (node (lf 5436088337) (lf 3359103) (lf 5436088337) (lf 5436088337)) (node (lf 32438747504683) (lf 8412679162496524402732) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027448519) (lf 1130496974890811412) (lf 14027448519) (lf 14027448519)) (node (lf 24696717360) (lf 7969669061156398088212) (lf 24696717360) (lf 24696717360))) (node (node (lf 10256777027746147745798) (lf 1026937272333533268) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1450157) (lf 1116991671688314932) (lf 1450157) (lf 1450157)) (node (lf 122610110881991) (lf 1130522264866586662) (lf 122610110881991) (lf 122610110881991)) (node (lf 2105565) (lf 130851950886934) (lf 2105565) (lf 2105565))) (node (node (lf 981871590655615122) (lf 8043699234030272217112) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 17248542897) (lf 9150620990736868098106) (lf 17248542897) (lf 17248542897)) (node (lf 122610245001371) (lf 7231754255613330292744) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178785) (lf 8191327243009885143088) (lf 3178785) (lf 3178785)))) (node (node (node (lf 614411) (lf 3318163) (lf 614411) (lf 614411)) (node (lf 11476983971) (lf 1008892085552283676) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 1130480481410842632) (lf 58829979639883) (lf 58829979639883)) (node (lf 1099008066820260036) (lf 5682263784414951669772) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1812127763) (lf 1026904284635267079) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (node (lf 15101206733) (lf 1130512368188047382) (lf 15101206733) (lf 15101206733)) (node (lf 2056439) (lf 7674728321559367811092) (lf 2056439) (lf 2056439))) (node (node (lf 48930482233367) (lf 6346382606463792283672) (lf 48930482233367) (lf 48930482233367)) (node (lf 4094074917) (lf 13691076684) (lf 4094074917) (lf 4094074917)) (node (lf 9076770979996205891734) (lf 1130514568956166192) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195139) (lf 7010510433512864399392) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397517) (lf 9150548914451132366872) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 8486529206778466173004) (lf 15235326147) (lf 15235326147)) (node (lf 1826911) (lf 6124994647185017716744) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 1071978770393186374) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 999910174930747466) (lf 286725)) (node (lf 720662262378037388) (lf 8412724187497681911832) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235375299) (lf 1117004865827848268) (lf 15235375299) (lf 15235375299)) (node (lf 6510338079) (lf 7453160220494521352200) (lf 6510338079) (lf 6510338079))) (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8338730055520019054755) (lf 9150620974244193681436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113813212455107) (lf 1130493675550572552) (lf 113813212455107) (lf 113813212455107)) (node (lf 1892455) (lf 6493920523659648335884) (lf 1892455) (lf 1892455))) (node (node (lf 12013707411) (lf 810733703893778460) (lf 12013707411) (lf 12013707411)) (node (lf 24741897609229) (lf 126455917625396) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 137998776467478) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 7674755343157132083220) (lf 2056403) (lf 2056403))) (node (node (lf 2214797333) (lf 8264843990133075312664) (lf 2214797333) (lf 2214797333)) (node (lf 99517816152213) (lf 125358553464916) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882133) (lf 1130512370872401982) (lf 66526426882133) (lf 66526426882133)) (node (lf 3285391) (lf 7305766425083811184672) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597575) (lf 3473723) (lf 1597575) (lf 1597575)) (node (lf 10805829787) (lf 8043555121041219354652) (lf 10805829787) (lf 10805829787)) (node (lf 15369674949) (lf 8486529211176512684116) (lf 15369674949) (lf 15369674949)) (node (lf 1843297) (lf 693629116385280008) (lf 1843297) (lf 1843297))) (node (node (lf 253963) (lf 3457387) (lf 253963) (lf 253963)) (node (lf 15369412773) (lf 119858310889516) (lf 15369412773) (lf 15369412773)) (node (lf 1495237412451287052) (lf 666609718516678668) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071983720075411622) (lf 7969687071156861091852) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 83418980732527781374738436) (lf 981883683873701940) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1062946280693907596) (lf 8486421107193269551156) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972254741) (lf 138004682457114) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 7010483406417541988374) (lf 8121147495) (lf 8121147495))) (node (node (lf 720660063086346376) (lf 98966247473176) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11584834534455804051498) (lf 126458870415456) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101272279) (lf 1130525565549002822) (lf 15101272279) (lf 15101272279)) (node (lf 3260685) (lf 999887085186564128) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 10000343173) (lf 10000343173)) (node (lf 10625756950164884619280) (lf 102265050841116) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14430036163) (lf 9150611998930776129622) (lf 14430036163) (lf 14430036163)) (node (lf 9445746397716005191888) (lf 7453250292487068925960) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1695919) (lf 3473785) (lf 1695919) (lf 1695919)) (node (lf 11879637157) (lf 8486421102795223040044) (lf 11879637157) (lf 11879637157)) (node (lf 8707854109071898132620) (lf 1103496267310956556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906480301) (lf 1071971069919363084) (lf 15906480301) (lf 15906480301))) (node (node (lf 117110136283269) (lf 15301640199) (lf 117110136283269) (lf 117110136283269)) (node (lf 16040452267) (lf 8412697181293080428596) (lf 16040452267) (lf 16040452267)) (node (lf 52232775721031) (lf 1130512369127571492) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153058410315284696) (lf 7674701301061115166742) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85232590957989897410068490) (lf 126454038577176) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094074909) (lf 8043744288718243676218) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 134706148016208) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 130853024628774) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9739988966106397196292) (lf 3539285) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8264866511433774596240) (lf 9150503880653881835548) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14564335753) (lf 9150612004428334268512) (lf 14564335753) (lf 14564335753)) (node (lf 1035953273856082082) (lf 7969903241739952013320) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 14026940557) (lf 3506559) (lf 14026940557) (lf 14026940557)) (node (lf 90067113590792198824411146) (lf 981879283881033772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 1130514567077117972) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 7674566191972782178324) (lf 974931) (lf 974931))) (node (node (lf 711652314142883974) (lf 1008923973335646294) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959840787) (lf 123157785346106) (lf 3959840787) (lf 3959840787)) (node (lf 135804250415255) (lf 1130511270018580522) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986733119) (lf 7969714100451206758426) (lf 7986733119) (lf 7986733119))) (node (node (lf 18143888236565) (lf 7896161310237346398232) (lf 18143888236565) (lf 18143888236565)) (node (lf 17181425824) (lf 9150539935839179931724) (lf 17181425824) (lf 17181425824)) (node (lf 9224371956382669815962) (lf 5534689829625983565832) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195173) (lf 972881980096708670) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286731) (lf 3309873) (lf 1071978771064275024) (lf 286731)) (node (lf 990879889489035404) (lf 8486529178191163850776) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953868503918561476612) (lf 8486466160781729382484) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025195727) (lf 675614717875765256) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 112710479126669) (lf 3457381) (lf 112710479126669) (lf 112710479126669)) (node (lf 10773348927599370608674) (lf 7527082324569524437036) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 981897982156300482) (lf 1130500272620437512) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 65427854647335) (lf 7453151215494289850380) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 14161207443) (lf 954848891969896476) (lf 14161207443) (lf 14161207443)) (node (lf 33538393350157) (lf 7822257255745224917044) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430150867) (lf 1130494776270176282) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 8191327227616722354196) (lf 1728691) (lf 1728691))) (node (node (lf 2214797321) (lf 9150287705672744402968) (lf 2214797321) (lf 2214797321)) (node (lf 134152566636692) (lf 119861129461846) (lf 134152566636692) (lf 134152566636692)) (node (lf 66526426882073) (lf 1130525565012131902) (lf 66526426882073) (lf 66526426882073)) (node (lf 3482023) (lf 7674728328156437577760) (lf 3482023) (lf 3482023)))) (node (node (node (lf 873787397950718084) (lf 3277119) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10671579287) (lf 774704904928591900) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 9150621005030519259220) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332287299617) (lf 7010483398720960593928) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 647199) (lf 3408241) (lf 647199) (lf 647199)) (node (lf 125905692565637) (lf 11543593004) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082829) (lf 1130488178260787212) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047274597) (lf 7969732107153134878732) (lf 7047274597) (lf 7047274597))) (node (node (lf 99516339626131) (lf 12482723847) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 8043735278220454035508) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486509076) (lf 1130500274231050272) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986798679) (lf 7969714098252183502870) (lf 7986798679) (lf 7986798679))) (node (node (lf 972865490711134344) (lf 8043591147639215128600) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015911276715) (lf 15301689444) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564384921) (lf 1130517869235929162) (lf 14564384921) (lf 14564384921)) (node (lf 3211535) (lf 7969786163542802956324) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 11074183301) (lf 11074183301)) (node (lf 10805829785) (lf 119857237147676) (lf 10805829785) (lf 10805829785)) (node (lf 15503909063) (lf 8412724223781565628506) (lf 15503909063) (lf 15503909063)) (node (lf 9445746397715736690848) (lf 7674701293364533772296) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 2214731789) (lf 3375485) (lf 2214731789) (lf 2214731789)) (node (lf 96768164659336) (lf 8265096202707324796972) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465227) (lf 134699570495500) (lf 5436465227) (lf 5436465227)) (node (lf 131407076245678) (lf 999876090070286348) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7822230218758660702340) (lf 15435874315) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8781505959783715651750) (lf 8412724202890844700724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 47834326425623) (lf 138004682539044) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056379) (lf 7674755344256643710998) (lf 2056379) (lf 2056379))) (node (node (lf 120407060603027) (lf 7822257240352062128152) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228341807) (lf 8486484160886587736122) (lf 4228341807) (lf 4228341807)) (node (lf 1558297154224275530) (lf 138003608305758) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195163) (lf 8191291210914331230250) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1188963496839159814) (lf 3227993) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 2886000675) (lf 954848890023739420) (lf 2886000675) (lf 2886000675)) (node (lf 118760544960648) (lf 9150621013826612281444) (lf 118760544960648) (lf 118760544960648)) (node (lf 57731139018789) (lf 8191327221019652587528) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11879587985) (lf 10200743943) (lf 11879587985) (lf 11879587985)) (node (lf 102815948431523) (lf 1026915280154820652) (lf 102815948431523) (lf 102815948431523)) (node (lf 8781650092566125297862) (lf 1130488178931875862) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 679987) (lf 7969732111551181389844) (lf 679987) (lf 679987))) (node (node (lf 963857191810515078) (lf 1035947770123173978) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550824099) (lf 136351925076026) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068487) (lf 1130522265135022122) (lf 135804653068487) (lf 135804653068487)) (node (lf 25636356158) (lf 8191120065332397817882) (lf 25636356158) (lf 25636356158))) (node (node (lf 18143888187405) (lf 954846691000483864) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 9150548943038434689100) (lf 4765294659) (lf 4765294659)) (node (lf 14832853149) (lf 7305577260705321746440) (lf 14832853149) (lf 14832853149)) (node (lf 3227943) (lf 1071971073677459524) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548899) (lf 3473717) (lf 130856380072024) (lf 548899)) (node (lf 4228128799) (lf 9150620972045170425880) (lf 4228128799) (lf 4228128799)) (node (lf 14295802051) (lf 8412697198885266473044) (lf 14295802051) (lf 14295802051)) (node (lf 122610245099727) (lf 6125012661583527231496) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 774704907479523460) (lf 3424615) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15369281699) (lf 8264952087519248678956) (lf 15369281699) (lf 15369281699)) (node (lf 119860593516738) (lf 1103496267042521096) (lf 119860593516738) (lf 119860593516738)) (node (lf 131407143526567) (lf 666609717644263436) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1220629) (lf 11543830572) (lf 1220629) (lf 1220629)) (node (lf 97318390292645) (lf 8412553066105004310580) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 1130511268944838682) (lf 14698602707) (lf 14698602707)) (node (lf 958549) (lf 130851816669204) (lf 958549) (lf 958549))) (node (node (lf 84628054144109948558278664) (lf 7822194189957278826520) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 171531867422744) (lf 14362165334) (lf 171531867422744) (lf 171531867422744)) (node (lf 66526963769369) (lf 1130514570298343492) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211529) (lf 1071964474191675424) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (node (lf 14966579351) (lf 7527082315773431414812) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 8486484176279750525014) (lf 1630279) (lf 1630279)) (node (lf 1585320401054597152) (lf 720650714149552136) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1302673) (lf 3506545) (lf 1302673) (lf 1302673)) (node (lf 1324083581831888902) (lf 8412553061706957799468) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 130306155323589) (lf 1130494775330652172) (lf 130306155323589) (lf 130306155323589)) (node (lf 1621361843598311524) (lf 765688909446594572) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 99516339658901) (lf 14228185172) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 954862084163272756) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237781) (lf 1130517866417356832) (lf 121510599237781) (lf 121510599237781)) (node (lf 136356019618006) (lf 7674593214670058078230) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 50029725442067) (lf 9150395792063801491480) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126004372998078634) (lf 16643981418) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709622493337) (lf 1130525565817438282) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326223) (lf 972867686445547556) (lf 3326223) (lf 3326223)))) (node (node (node (lf 188423) (lf 3178833) (lf 188423) (lf 188423)) (node (lf 123705863938201) (lf 10469851164) (lf 123705863938201) (lf 123705863938201)) (node (lf 14564253893) (lf 8486529214475047567450) (lf 14564253893) (lf 14564253893)) (node (lf 7181475939) (lf 7674728314962298044424) (lf 7181475939) (lf 7181475939))) (node (node (lf 3288473609) (lf 3473789) (lf 3288473609) (lf 3288473609)) (node (lf 11812520072) (lf 9150539918246993887276) (lf 11812520072) (lf 11812520072)) (node (lf 6375989323) (lf 1130491477332590612) (lf 6375989323) (lf 6375989323)) (node (lf 7047094321) (lf 5903633724897170210836) (lf 7047094321) (lf 7047094321))) (node (node (lf 47830836387863) (lf 16643981323) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702701) (lf 8486529193584326639668) (lf 11879702701) (lf 11879702701)) (node (lf 122610110882003) (lf 1130512369261789222) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056413) (lf 972859989864153110) (lf 2056413) (lf 2056413))) (node (node (lf 120409073901723) (lf 8412553050711841521688) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 8486529196882861523002) (lf 12819325087) (lf 12819325087)) (node (lf 122610379350171) (lf 16443621480) (lf 122610379350171) (lf 122610379350171)) (node (lf 3391773) (lf 999892582744703018) (lf 3391773) (lf 3391773)))) (node (node (node (lf 106507) (lf 3440987) (lf 106507) (lf 106507)) (node (lf 11476967587) (lf 963856089278496796) (lf 11476967587) (lf 11476967587)) (node (lf 50033081294923) (lf 138001997799494) (lf 50033081294923) (lf 50033081294923)) (node (lf 13134604255219358924836) (lf 1071978766232436744) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 1204243) (lf 963853892201398296) (lf 1204243) (lf 1204243)) (node (lf 102266259734699) (lf 1116987273641803820) (lf 102266259734699) (lf 102266259734699)) (node (lf 14027448525) (lf 1130496975025029142) (lf 14027448525) (lf 14027448525)) (node (lf 2007267) (lf 7969786154746709934100) (lf 2007267) (lf 2007267))) (node (node (lf 1677910037) (lf 126452897759334) (lf 1677910037) (lf 1677910037)) (node (lf 4094074931) (lf 123158993305676) (lf 4094074931) (lf 4094074931)) (node (lf 9076798002144061571270) (lf 1103490772168654896) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105569) (lf 999883786651680794) (lf 2105569) (lf 2105569))) (node (node (lf 10478020865789331144716) (lf 8412679151501408124952) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13356277955) (lf 9150566957436944203852) (lf 13356277955) (lf 13356277955)) (node (lf 14832804045) (lf 5682272789415183171592) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 1071967775276744774) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 1335429) (lf 1335429)) (node (lf 6375596059) (lf 6862963500321660567580) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 8412724220483030745172) (lf 125908377182403) (lf 125908377182403)) (node (lf 1008928926708973726) (lf 7305604282303086018568) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 918828892453707908) (lf 3309929) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12148121765) (lf 102266124582956) (lf 12148121765) (lf 12148121765)) (node (lf 42336231399437) (lf 1130525561388253192) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143297191) (lf 7453160222693544607756) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 46730922074117) (lf 918833285130780679) (lf 46730922074117) (lf 46730922074117)) (node (lf 97318390243469) (lf 7896125296833490157620) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 1130522264061280282) (lf 14698569875) (lf 14698569875)) (node (lf 2007253) (lf 7674539171474529533974) (lf 2007253) (lf 2007253))) (node (node (lf 88520954929289) (lf 8412490000317058220056) (lf 88520954929289) (lf 88520954929289)) (node (lf 33539064422427) (lf 126458467762266) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709622509781) (lf 1130514570432561222) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326217) (lf 1071967772726607904) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (node (lf 53328528777241) (lf 8264952078723155656732) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736550504384708614) (lf 8486511197877514797142) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123709890961569) (lf 7674593206973476683784) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1433735) (lf 3375481) (lf 1433735) (lf 1433735)) (node (lf 10847144907794593103878) (lf 7822338316140471222316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886822541) (lf 1130507969470382092) (lf 130305886822541) (lf 130305886822541)) (node (lf 199018785882154) (lf 1071953477733056524) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 117110136316053) (lf 14362001419) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 8412679166894570913844) (lf 12819243183) (lf 12819243183)) (node (lf 9002984002601856041108) (lf 138004682506272) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121032793) (lf 7674638250666331865110) (lf 8121032793) (lf 8121032793))) (node (node (lf 85231410240267290920763402) (lf 117657945423896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094124085) (lf 9150503897146556252218) (lf 4094124085) (lf 4094124085)) (node (lf 16711950553) (lf 1103503968455868496) (lf 16711950553) (lf 16711950553)) (node (lf 3162391) (lf 8191327237512327004198) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 3391829) (lf 1237127) (lf 1237127)) (node (lf 10805780625) (lf 8486340029205837201436) (lf 10805780625) (lf 10805780625)) (node (lf 14564253833) (lf 9150621008329054142554) (lf 14564253833) (lf 14564253833)) (node (lf 15369789635) (lf 8191246156226359771144) (lf 15369789635) (lf 15369789635))) (node (node (lf 5436219409) (lf 3383707) (lf 5436219409) (lf 5436219409)) (node (lf 58827026571307) (lf 963864885371519020) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966989007) (lf 1130500273425743892) (lf 14966989007) (lf 14966989007)) (node (lf 202317119488048) (lf 8191029990041315360788) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 10256777031044749778950) (lf 1035944471588290644) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 11879686289) (lf 112162668904506) (lf 11879686289) (lf 11879686289)) (node (lf 135804653084887) (lf 1130525563401519142) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007277) (lf 6125039693076896153626) (lf 2007277) (lf 2007277))) (node (node (lf 981886983952629915) (lf 8265060162915189489688) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17248542881) (lf 8265096220299510841420) (lf 17248542881) (lf 17248542881)) (node (lf 9224371956933029675210) (lf 7453115184498247565320) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211553) (lf 972874283515314224) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 12013854883) (lf 9150593952646429409308) (lf 12013854883) (lf 12013854883)) (node (lf 58829979607107) (lf 1130484879457419272) (lf 58829979607107) (lf 58829979607107)) (node (lf 1099008066820260004) (lf 5903624713299868942348) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 3422773267) (lf 1026904286984699928) (lf 3422773267) (lf 3422773267)) (node (lf 26941055131685) (lf 117659824472116) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432081) (lf 1130514567211335702) (lf 14027432081) (lf 14027432081)) (node (lf 2023651) (lf 7674737328758622568468) (lf 2023651) (lf 2023651))) (node (node (lf 1677910025) (lf 6641530511643681980440) (lf 1677910025) (lf 1677910025)) (node (lf 4094074901) (lf 136353133035596) (lf 4094074901) (lf 4094074901)) (node (lf 9076798002144061472918) (lf 1103496269726875696) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3219847) (lf 7674593220167616217120) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 8265123213309972791320) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 1026932872340865100) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034775) (lf 6272568599774962565128) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 130855172112454) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 130855440547914) (lf 548869)) (node (lf 990879889489084564) (lf 8486511163792654336024) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8338874188302428700867) (lf 8043744303011894837332) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6376087639) (lf 7674521149379438624776) (lf 6376087639) (lf 6376087639))) (node (node (lf 81000833945388945089052676) (lf 3375461) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351717) (lf 1116978477548781596) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 1130494775062216712) (lf 120410416455883) (lf 120410416455883)) (node (lf 57731273482311) (lf 7010429357724455305228) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 14161191059) (lf 10470088732) (lf 14161191059) (lf 14161191059)) (node (lf 33538124898317) (lf 12080463924) (lf 33538124898317) (lf 33538124898317)) (node (lf 6107603027) (lf 138004682424342) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 8191264177221939052564) (lf 2056371) (lf 2056371))) (node (node (lf 1677893641) (lf 8412417942723020161048) (lf 1677893641) (lf 1677893641)) (node (lf 134152566751396) (lf 126458065109076) (lf 134152566751396) (lf 134152566751396)) (node (lf 48934106603545) (lf 1130514569895690302) (lf 48934106603545) (lf 48934106603545)) (node (lf 3318163) (lf 7453340377673756033056) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 10805829783) (lf 8264916049926136627228) (lf 10805829783) (lf 10805829783)) (node (lf 14295801989) (lf 1026937270387376212) (lf 14295801989) (lf 14295801989)) (node (lf 53332690018385) (lf 6051252706886319079432) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 385035) (lf 3506539) (lf 385035) (lf 385035)) (node (lf 15369281669) (lf 123156845821996) (lf 15369281669) (lf 15369281669)) (node (lf 1495239061920055308) (lf 1103463281961631756) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1108012517094375590) (lf 7969714092754625363980) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 86321931657363) (lf 1008905279020367879) (lf 86321931657363) (lf 86321931657363)) (node (lf 1062944631225090188) (lf 918833287144243252) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486623812) (lf 1130493677161185312) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147479) (lf 7305631311597431685142) (lf 8121147479) (lf 8121147479))) (node (node (lf 7969714099905612644488) (lf 7527082313574408159256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11584834534455804051482) (lf 15033253984) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136904298930391) (lf 134703462809670) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293453) (lf 130852621975584) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 10000375941) (lf 10000375941)) (node (lf 10625756950164750401552) (lf 112160655638556) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15503777987) (lf 1035945569153761366) (lf 15503777987) (lf 15503777987)) (node (lf 8302034753247350751392) (lf 765686710423339016) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 927837191354318982) (lf 3506553) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11208532105) (lf 918828889097732140) (lf 11208532105) (lf 11208532105)) (node (lf 8707854107422429315212) (lf 1130517865075179532) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307430383788) (lf 8191327223218675843084) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 6641530511650192507012) (lf 15301927012) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 8486484157588052852788) (lf 12819226791) (lf 12819226791)) (node (lf 52232775720983) (lf 1130514568150859812) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905708437720) (lf 7453367393773962166294) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 102815008792731) (lf 10201415704) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094009373) (lf 8265105217603160948794) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905995) (lf 138004682899536) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326231) (lf 7969786166841337839658) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9739988966106397196292) (lf 3359063) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1335331) (lf 7896161312436369653788) (lf 1335331) (lf 1335331)) (node (lf 118761216065732) (lf 1035951066711900256) (lf 118761216065732) (lf 118761216065732)) (node (lf 1876069) (lf 1071967771115995144) (lf 1876069) (lf 1876069))) (node (node (lf 10805715081) (lf 3539327) (lf 10805715081) (lf 10805715081)) (node (lf 90068884532267570048622602) (lf 9150566939844758159404) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972615) (lf 1130517865612050452) (lf 14966972615) (lf 14966972615)) (node (lf 974899) (lf 7969714097152671875092) (lf 974899) (lf 974899))) (node (node (lf 7895918115861830975622) (lf 1026938371845161046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550840499) (lf 125356808634426) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631495) (lf 1130512369530224682) (lf 122609976631495) (lf 122609976631495)) (node (lf 25636552798) (lf 720660609754202138) (lf 25636552798) (lf 25636552798))) (node (node (lf 18143888236557) (lf 8265096191712208519192) (lf 18143888236557) (lf 18143888236557)) (node (lf 140750240481440) (lf 8043744298613848326220) (lf 140750240481440) (lf 140750240481440)) (node (lf 15101305051) (lf 5682263782215928414216) (lf 15101305051) (lf 15101305051)) (node (lf 3260709) (lf 1071975471321382974) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548875) (lf 3375413) (lf 130855843201104) (lf 548875)) (node (lf 1302559) (lf 1026904285038542872) (lf 1302559) (lf 1302559)) (node (lf 11953940561512599404548) (lf 963886875604074580) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123710025195679) (lf 1071939183813246984) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 112710479093893) (lf 3506533) (lf 112710479093893) (lf 112710479093893)) (node (lf 10773348923200854310916) (lf 7822230229749414133804) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 113263389532354) (lf 1130507969201946632) (lf 113263389532354) (lf 113263389532354)) (node (lf 13208400238713586335814) (lf 7674512144379207122956) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 12013756563) (lf 810742494416699399) (lf 12013756563) (lf 12013756563)) (node (lf 11068316686594672508964) (lf 7896044232040197341236) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14698586323) (lf 1130496975293464602) (lf 14698586323) (lf 14698586323)) (node (lf 9224480056518695862450) (lf 972858890352525332) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 48930482233353) (lf 6641602569237720039448) (lf 48930482233353) (lf 48930482233353)) (node (lf 8120606745) (lf 123159664394326) (lf 8120606745) (lf 8120606745)) (node (lf 66526963769429) (lf 138001460822078) (lf 66526963769429) (lf 66526963769429)) (node (lf 3514795) (lf 7969876233336327274528) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3309887) (lf 1089541) (lf 1089541)) (node (lf 12819095707) (lf 9150359765465805717532) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 1117009263874359380) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457315920) (lf 7231844327605877866504) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 647215) (lf 3441009) (lf 647215) (lf 647215)) (node (lf 125906229436549) (lf 136350985551916) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713566560397) (lf 720652914045222924) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500755045) (lf 8191093036038052151308) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117108525670547) (lf 12483354682) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 8265096207105371308084) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530437) (lf 1130507970812559392) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130791) (lf 8191075027137100775446) (lf 16712130791) (lf 16712130791))) (node (node (lf 972865490711117960) (lf 8264952076524132401176) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015911276699) (lf 136354743648356) (lf 105015911276699) (lf 105015911276699)) (node (lf 136903762043033) (lf 1103500669518282826) (lf 136903762043033) (lf 136903762043033)) (node (lf 3244303) (lf 792723701350400036) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221666949) (lf 3440973) (lf 13221666949) (lf 13221666949)) (node (lf 15100813471) (lf 123155772080156) (lf 15100813471) (lf 15100813471)) (node (lf 127008023044291) (lf 8486511200076538052698) (lf 127008023044291) (lf 127008023044291)) (node (lf 9445746396616225063072) (lf 855758702970912776) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 3288473613) (lf 3391869) (lf 3288473613) (lf 3288473613)) (node (lf 11812520100) (lf 8412670155297269645356) (lf 11812520100) (lf 11812520100)) (node (lf 5436465223) (lf 138004682342412) (lf 5436465223) (lf 5436465223)) (node (lf 16040706222) (lf 1071978766500872204) (lf 16040706222) (lf 16040706222))) (node (node (lf 7822230220957683957892) (lf 1106026) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450033) (lf 8486511179185817124916) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 1130496976098770982) (lf 52232641372183) (lf 52232641372183)) (node (lf 25502318652) (lf 1071967772055519254) (lf 25502318652) (lf 25502318652))) (node (node (lf 120409073885339) (lf 7896044216647034552344) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341791) (lf 981886980462428218) (lf 4228341791) (lf 4228341791)) (node (lf 1558297154224275482) (lf 130856782831710) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244315) (lf 8191327239711350259754) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1122437) (lf 3342681) (lf 1122437) (lf 1122437)) (node (lf 3422871587) (lf 9150539909450900865052) (lf 3422871587) (lf 3422871587)) (node (lf 118761216065672) (lf 1117018059967381604) (lf 118761216065672) (lf 118761216065672)) (node (lf 13134604255219359170628) (lf 972852293282758664) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 14027071633) (lf 10201653272) (lf 14027071633) (lf 14027071633)) (node (lf 102816082649251) (lf 9150611975841031946284) (lf 102816082649251) (lf 102816082649251)) (node (lf 1712209) (lf 1130491477466808342) (lf 1712209) (lf 1712209)) (node (lf 13651122103079349665842) (lf 7969741118750436147220) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1253401) (lf 1117012563415990362) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 116561923440716) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 1130525563669954602) (lf 122609976533143) (lf 122609976533143)) (node (lf 210014640521278) (lf 882790196339834906) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 33537319477261) (lf 9150539907251877609496) (lf 33537319477261) (lf 33537319477261)) (node (lf 5033730115) (lf 8265123241897275113548) (lf 5033730115) (lf 5033730115)) (node (lf 15101305045) (lf 7674512142180183867400) (lf 15101305045) (lf 15101305045)) (node (lf 3260711) (lf 8191327254005001420868) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 130856782725214) (lf 77978150488493595035746308)) (node (lf 6375612447) (lf 1116976278525526040) (lf 6375612447) (lf 6375612447)) (node (lf 15369543875) (lf 8486484175180238897236) (lf 15369543875) (lf 15369543875)) (node (lf 122610245099679) (lf 6272586614173472079880) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 918820095555379332) (lf 3457383) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 99517413499043) (lf 8412526040109193527340) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679437) (lf 1130517864806744072) (lf 1679437) (lf 1679437)) (node (lf 127008828350631) (lf 1071938084570038284) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 46730922074131) (lf 1026915279751708683) (lf 46730922074131) (lf 46730922074131)) (node (lf 97318390292621) (lf 8486340042399976734772) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 1130512368456482842) (lf 14430134467) (lf 14430134467)) (node (lf 958517) (lf 5903651740395191353366) (lf 958517) (lf 958517))) (node (node (lf 88520954929301) (lf 7895981166252251250712) (lf 88520954929301) (lf 88520954929301)) (node (lf 1531963) (lf 136353804124246) (lf 1531963) (lf 1531963)) (node (lf 12691792317210438565912) (lf 1130517868833275972) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3227913) (lf 7674737335355692335136) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 14966841503) (lf 7822230220953321111580) (lf 14966841503) (lf 14966841503)) (node (lf 56630687883331) (lf 981902373625217110) (lf 56630687883331) (lf 56630687883331)) (node (lf 123710025179345) (lf 1071944681371467784) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1433745) (lf 3359091) (lf 1433745) (lf 1433745)) (node (lf 10847144907794593103878) (lf 8486340038001930223660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724033677) (lf 1130496974353940492) (lf 114912724033677) (lf 114912724033677)) (node (lf 58830516477995) (lf 7674638245168773726220) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 117108525703317) (lf 14227767307) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243495) (lf 9150539922645040398388) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 1130522264463933472) (lf 119311307415701) (lf 119311307415701)) (node (lf 2039929) (lf 747680008495218710) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 102264782405656) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998078618) (lf 7822338323837052616762) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711885013) (lf 134703731245130) (lf 16711885013) (lf 16711885013)) (node (lf 3178773) (lf 1071978768111484964) (lf 3178773) (lf 3178773)))) (node (node (node (lf 319495) (lf 3211601) (lf 319495) (lf 319495)) (node (lf 10805813393) (lf 136349911810076) (lf 10805813393) (lf 10805813393)) (node (lf 13356277897) (lf 1026940568922259546) (lf 13356277897) (lf 13356277897)) (node (lf 7181492323) (lf 882780300735184904) (lf 7181492323) (lf 7181492323))) (node (node (lf 5435957257) (lf 3506557) (lf 5435957257) (lf 5435957257)) (node (lf 11812503688) (lf 8043744281021662281772) (lf 11812503688) (lf 11812503688)) (node (lf 6375989319) (lf 1130493676355878932) (lf 6375989319) (lf 6375989319)) (node (lf 24696914000) (lf 6124994653782087483412) (lf 24696914000) (lf 24696914000))) (node (node (lf 10256524826167014998022) (lf 963886877550231636) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879702701) (lf 9150611980239078457396) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748167) (lf 1130514568285077542) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105589) (lf 999881587628425238) (lf 2105589) (lf 2105589))) (node (node (lf 120409073868947) (lf 8486340027006813945880) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015844126878) (lf 9150611983537613340730) (lf 105015844126878) (lf 105015844126878)) (node (lf 122610245066955) (lf 16846274664) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490077) (lf 1071978768514138154) (lf 3490077) (lf 3490077)))) (node (node (node (lf 221195) (lf 3473755) (lf 221195) (lf 221195)) (node (lf 12013838499) (lf 9150548916650155622428) (lf 12013838499) (lf 12013838499)) (node (lf 58829174317131) (lf 138002668888144) (lf 58829174317131) (lf 58829174317131)) (node (lf 130307497681061) (lf 130851011362824) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1543675923) (lf 981868290710913048) (lf 1543675923) (lf 1543675923)) (node (lf 102266125508770) (lf 102266661453876) (lf 102266125508770) (lf 102266125508770)) (node (lf 123709085573325) (lf 1130500273559961622) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007251) (lf 7305793440084505690132) (lf 2007251) (lf 2007251))) (node (node (lf 18143619768329) (lf 136347495776263) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187621) (lf 125358016593996) (lf 3557187621) (lf 3557187621)) (node (lf 8191327264458147414166) (lf 1130512369932877872) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162371) (lf 1071978767440396314) (lf 3162371) (lf 3162371))) (node (node (lf 10478020867438799912972) (lf 8486466127796380549144) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13624713411) (lf 1008918473831350348) (lf 13624713411) (lf 13624713411)) (node (lf 14832803997) (lf 5903633718300100444168) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 8191327255104513048646) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3309881) (lf 1597573) (lf 1597573)) (node (lf 4228112407) (lf 7527046286976412385308) (lf 4228112407) (lf 4228112407)) (node (lf 14295867589) (lf 8486511196778003169364) (lf 14295867589) (lf 14295867589)) (node (lf 1008928926708908190) (lf 7453178234893030866952) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 253969) (lf 3359083) (lf 253969) (lf 253969)) (node (lf 11611185285) (lf 112161729380396) (lf 11611185285) (lf 11611185285)) (node (lf 44535388872717) (lf 134699302060040) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805189808295) (lf 7674521151578461880332) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 46732801155093) (lf 918833289090400308) (lf 46732801155093) (lf 46732801155093)) (node (lf 130304007577741) (lf 8043699249423435006004) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043744303020015894674) (lf 1103503964831989786) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007221) (lf 7969687076654419230742) (lf 2007221) (lf 2007221))) (node (node (lf 119307817394327) (lf 8486276976612030644248) (lf 119307817394327) (lf 119307817394327)) (node (lf 34638576115755) (lf 14630600794) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564384981) (lf 1103496271203270726) (lf 14564384981) (lf 14564384981)) (node (lf 3178765) (lf 1071971071261540384) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (node (lf 10625473221738958618640) (lf 8412526031313100505116) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12027736550504854511622) (lf 1008923971389489238) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 123709890896033) (lf 8191102041038283653128) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1695879) (lf 3408249) (lf 1695879) (lf 1695879)) (node (lf 15503515811) (lf 7896125292435443646508) (lf 15503515811) (lf 15503515811)) (node (lf 8707854109071898132676) (lf 1130511268005314572) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1630361895557480490) (lf 882782499758440460) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 99516339626117) (lf 14630469639) (lf 99516339626117) (lf 99516339626117)) (node (lf 16040468655) (lf 963869283418030132) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 1130496975964553252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872496543863466164312) (lf 7969786155846221561878) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 85232590831888008332066826) (lf 119856968712216) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094124077) (lf 8265096210403906191418) (lf 4094124077) (lf 4094124077)) (node (lf 15101272217) (lf 1130525566220091472) (lf 15101272217) (lf 15101272217)) (node (lf 3211543) (lf 972868785957175334) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1368199) (lf 3424597) (lf 1368199) (lf 1368199)) (node (lf 123705863905425) (lf 837755299711893532) (lf 123705863905425) (lf 123705863905425)) (node (lf 14564335813) (lf 1117012562409242714) (lf 14564335813) (lf 14564335813)) (node (lf 15369789603) (lf 891787499989942280) (lf 15369789603) (lf 15369789603))) (node (node (lf 9731940489) (lf 3408255) (lf 9731940489) (lf 9731940489)) (node (lf 58827831877675) (lf 9150548925446248644652) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040730831) (lf 1130507970007253012) (lf 16040730831) (lf 16040730831)) (node (lf 974965) (lf 675621314945531924) (lf 974965) (lf 974965))) (node (node (lf 10256777031044682629126) (lf 116557293109332) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1450129) (lf 116560715481146) (lf 1450129) (lf 1450129)) (node (lf 122610110881943) (lf 138004682555430) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007261) (lf 7010483408616565243930) (lf 2007261) (lf 2007261))) (node (node (lf 981886983818403986) (lf 8486421091800106762264) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17248428193) (lf 8412670172889455689804) (lf 17248428193) (lf 17248428193)) (node (lf 9224371956933029675162) (lf 7674476113383164837896) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244321) (lf 1071975470381858864) (lf 3244321) (lf 3244321)))) (node (node (node (lf 24740152582149) (lf 3408225) (lf 24740152582149) (lf 24740152582149)) (node (lf 15235080355) (lf 8486529180390187106332) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 1130485978969063432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1099004218327990436) (lf 6051198665889813790732) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 5570256915) (lf 1035911484024225799) (lf 5570256915) (lf 5570256915)) (node (lf 33538393350187) (lf 119858847760436) (lf 33538393350187) (lf 33538393350187)) (node (lf 15101206673) (lf 1130517865746268182) (lf 15101206673) (lf 15101206673)) (node (lf 2023635) (lf 7969885233938512265236) (lf 2023635) (lf 2023635))) (node (node (lf 48929945346057) (lf 85772107743256) (lf 48929945346057) (lf 48929945346057)) (node (lf 3557072917) (lf 117661971955796) (lf 3557072917) (lf 3557072917)) (node (lf 9076798001593970114710) (lf 1130517867491098672) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227907) (lf 7305676353091263610912) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230805) (lf 8486484142194890063896) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161600707) (lf 9150611993433217990732) (lf 14161600707) (lf 14161600707)) (node (lf 6510338139) (lf 7010438362724686807048) (lf 6510338139) (lf 6510338139)) (node (lf 3375405) (lf 8191291228506517274698) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p43826 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34f48749115016a08dc119822f1ba6341c69290db02f2437c07d82dd019a034c06d8ccf1946371c0218099092e12b425b8dbb1b361724888c3ef037e11fc3e888a910950b7607d805500f21d343a5911101620b6c16e81bd179e1f2c2ff87790fb60902888c0fb00aa444287ec0b121fa1eca88cd0e30fb5445e3a6874b03b944563a8874d22270f5c19e83e8a2231eac3d687af0ef21df43c087db0f9a1f0412081bf0bfa0562887c22f219144360808164a2171e043cb806ca2131f0c883c8a90fdd43ee0ab80650fc71ef4145c8c90f25090e3ee88cb0f7106ce3a58aa521e235c487d81b30e9601e41458dd30f2202dc062832b068e0cf46af8d8300ae090a145c079051643ec0d9874d0fc60f5a882c5c91b751f8e86d874b018a0cac1a3833d21e6357c6c18d2500ae43942e490e1019e1f8c6dd5103895a12423f1c4911b8e12b4667428b8516374c683805521f606cc3a587e3016e0314195833d0686360c6b880790487090c87091019a7a2b168248dc68fc743ec3c8c74d07ad0a2e683805521f606cc562874d0e961c1c37986070f22172469281e121e2006c01380f5020635c4675815f07121ef415887791a9a1f8c135837f007e0a2a87fc7c504da43f615a8ab38f0e1fc23c8c5ff0c0e17ec87d8ac5155231e43aa87510e9a1d2c38286fb1b76420c878857f1ae22b645598add0caa1ae444f8791119a43f469281dd03c200a424a84d904b6192a87ec39d0e9d43ee3aa87510e961c1437d80b5018608dc119822f0452374c6928d3d0c0e17fc2e490df1b76420c248857f14462b6410484ad0c9543e646f88a191a2228287bc0db047d43d63f880b10f0e1eca879c74d0e96439a878c74d06860bd2877d0491ba543a6107874d0e96084410990e883671d3410781b307ad02a605580a921db09b415a41b3841e1d2c0628347067a0d0c8758d5f1b0635c46e9826d0c3e083c05580a5013e1d2c87683531a4a201410887791a7a1fd412d82e5037206cc51250ed8e9a1d2c0ee81e104b6042469e82131a0d43ae3a6874b04420874874cd071a4a439e08481e0a1cb0d4c058880521c723243d550e18e9603741a988050ef21eac05884cd099e4362121c74d0e9603641a9880510161de43c287ab0fc202c486d8dd30c3e189412181e321be077469250df83c607940f38ceb199e43760238094a1b71d2c26b84d521b336a48418dbaa1af1d3405d80bd07ad43563a690d3816a434605b83d6958b2b143a886fb0de61d0a458c6d90f1b1e3445850c78e461da4571d0230e7d2b1686390d31bae1bcc3a987030cf61bec3588ac508aa1a82562c74b15e22b8c210841721a22b12869c7030de61d4c33d874b21a5431e86387530ea21d2c38186fb0de619ec3a090d38842105c57a8ae71592434624984791b75432e3aa87050de6432a867c4ef097d43361529080a197109429c50c98e9a1d2c0f050c79b961cf46eb50c591be1da2861c7290ed2236c3c888bd0d621cfa3a2c71d083e17d429c427f8e3a16843a2427d84fa09fc38750998bf2426212ec25d21830d7c1f4478f8f1e231a85fc07305a942f611e8630a17706dc0f850b18e461daa408c8d1102118ce3a786332162233a85cc279005942de31887150a0a220442f8528a16b04d438c8367071142ce42e90b191a221fa857c251026e081a832c71d0a1a168c2fb81370a75204e3a79065102542b639885ab21571dcc852485f9186217a854c0ef07d1429e42d887191ba21c2852c7190e81428e12d864e90cf237443350a18e9a0edc1dc836d05e5427e4618812a13b009c014866484b317e404682590411426e141834505e5426612b808d04111e2e38186f5208110361a182f087e31d3c46688d30f221e2c43888931116173433786710dca0fc4020869104d2103284bc34105e542562fa86c1085612fa206c5070a16103400b883511921dda849c7670dae424646d88dd1155423e46088c31101423638d867b0ec214e2845c27704ea0eea844c3b7077609d4843c34305e542163ad85f104ca08a41f1457d87fa15f2841c4e107fa1252840c71f070d41fe0cb907d8202051a5fdcbfb0d5a1acc6014bfb97fe1ac45fd47498ee21d2283dc7e9119220121ddc74d077541e605a80b90c3d41de27382350ade186a83ac0b901860992839c84120e322a43e1506f86ce0e1a836c22b0c3d41ae05f802ca0d31c4c33a90678e9e222c832c8c311a509e613b82790e1d418e2718494a0c31cc430c4f0189d6031a76ecf0d1dba1524780505f8ee61d223a3c72f0e8d417601483f907f6053c1c2870ea0b717fc319505981ce089c0ce8264a0af065c82ac1010291414e2f884c8a0a316f43a4504f8e321d22826c43909e620ec46488548c870cfc368457d89c212322bbc57d0dfe15da31fc6430c7e1d8a825cc930b923272822c4530aed18761fb90448c3318740618618a09308ac31d904789ba187a822c4a909b2123214dc2af053600b2821c7050dee41062fc8762a07f11e481ec5cd20771d3c438903991ba233281bc27b05e140d623c86bca06722fc444c8d1111140c63a7880111662352817c7050dee40b636285f10ec540ae3048766a05311e42e950278d3a406a812c4f909fe031a811c8bd2043237446d501f8222076a80ec5110a2600b280dc27b06820b0a80cc5fd0a12173239fc7110e7d) (q (ReplayFast.packedGroup 6 0xb2c6b947b98e961d348ed8d1321e633e48f08d2f044a07848918103197a337c06581730f7147868798cf901a605dc3dc50f3845a43ca3dcd1df00a60bec03287930f2a232446587e90f7243b46a98123197a0c141808d43058a35ca091c74b0e9a477466f812303c607740ef80b5003602528eec74b0e9a47728efc74b0e9a00c40198cbd19be477608181fd03bd476e8eb805323b60f6468480d3031a0e4440f881d10f622a43cd87ef00ca43b401a8d0d058a342a8edc2fb1a220c0417e8cad1a16012437987070ea20fa416e9137012a334c1c48253030e26ca8ecc34b0011475e11791d58e9a00248e9c34b07ad44de0709136a3a305dc0b98cd5224632a246dc8dd11b642c2825d04b1901473e27586cea39b03ec8cd51c1a382472e27486cea3931c0c37d91c78d4e1b4a8e2c4df018d470e196832f1a9d470638186fb237f1a9c36551bd800a01a28ddc4eb0c3d44761a7800906961d443a6911d07d146e61f98016a33b135c26a919ca36f037c88151b5816a43728d9d1b3236a32a40f28caca36b07b40f38cd2a367335468481eb196146c60ab80fb01ee334a8d7c6370af546b63a58d692106359a8d5c3430e9a0bd417d90eea3531d2c2489193092e00c404351a791761fb28d2ccf519b632248d1c17302ad46863ef879791761e5a8c6c0572319467e0bb823ea33b355c8418d54a3370154058913f02bd46663a585430a9e188c6ae519791ba20828cac0c307ad464e3a59083092233042568da0a323036406a8c82a31f05d44e3518d806601928c5c74d2239462646587a0a0731bbc3a79039116d461e8c1876aa30b1c4485891838e9e40e446d5181a042221a8bfc04901291e063d787810fda0aea8bec25b07d145ee02b9160a2ab139c8aa5179a0920fa28bbc21103ce02c404391758f5623243cf513b80960262881c04301291e2626c91028f0f211405887890f691de63f487f10ef21e1c3c98843227545ce3c091718f5e02c28b7c0b10f561ebc3bc87810f2620fc89dd13b00d145b6058843b0f5e45ae45d883e86330c6417a51698fe221ec421516780ae01646aa5165856e458e13382f8a2c309b415b515f87e610ea881c74b220545761f9854f088145563a59154a2b7009c17c515986860be28abd1231a5945562b78622a2a705f48745151a10636928a7c7c102ad453668b90831a31452e02a80d502fa452605887ab0f5e1de43c087930f82451e032800302ad201e4658806a28b13640635143a27e02c289ed13d0161450645d87c0a27f1f0445d87aea27b1ec48388156901b1e1c406513b800e10ea89cc07700f2343a89bc20121b944d602a837f02ea44ce1c8815722632064897c8c90f7944b60f181e5012a011c66b512b80aa00d4069912982ee43a603290e3816241de87187928fa322a43e840098ea61d3400490770efa0d1c874832304f60be2874c35b001141ee1358079096e12b46cd8dbb00820fbc00b477da0ee35346af826900ae002417d877d013e02ac8748d3d07b241ec6c151278f021fb4876477d80121df41ad8d828efb41dc6af800905f61d4c3a6834f06460d0c17c8027221e349403b877d21de036469e911d84520f5a3bec74d06860be4011877d0996436c06382371ba543be197805721c941de88e820f20ee002418c8d7100f20c746c1832d046e374c86d82331a0e01541148d3d01b202c43d58779100a0bec1a9428b85161fa2870c74b21c243946e390db21dd449610c8156a24707ec88b511da0ee002418e8d83223a328c06a8053063235c419682fb0e9a0f5c1a38d5f04da41ea890c7790fd20ad288ed07700120c746c183191ae20cb417d82c71abe09b402b8dd7223e1fa43f887790f0e20144218353014603746e3846108b6366c6d483ed2239447e02b82b4a23b1a2421d511b85f641ee1a9907b0569445646487e8a2231d441f450eb91961f3283bc00906b641363a9874d064a0ca41a18ac48efb00243a9874d016e0d743be832506522b1613a82f88efb00241ae82dd8ea206ce07083e8801343c46b881b305ba0f646c18301199e03848788d7105ba0f646c181b30602333c17e8d4d009202541008ceb03f634943be81e300111df66c1818b030e372c6518465209900260d990f11ae20b741ec8d830602333c17e8d4d009202541008ceb01320cb411480790e9603e488a80091a0e015410c81570f7e1f043be87810f9a1ebc0df80b113a2436c6dd8dd3099a2b12004d115036643c46b882dd07b2360c1808ccf05fa3534024809501320cb411480790e9600244e88dbb0b92374c824904d9b8e1b546eb49d1892e1d2c84184af095a36a46cd8dc700b2133c1f681c31ba6138c30f86230c4a150c8264785919220ea0e1c4cf00b2087405887ab0f5e1de43c08855107e13cc2fe84388013360c1808ccf040233ac07c832d00f21d2c0048dbb210612bc2568da91b8e016426781c31ba608740df8481816209563e688cb0f59070e3a5908309c6187c31c84668013360c1808ccf040233ac07c8497065a01e43a591111b8e133400490eb1ba6095442587850fa2070c16f82531401095603c874d0e96120423f82df07e627446d4825520ed00260df87cd0fa21df43c287ad109602c4004847ea223125c3a59049096e374c6cd90db043a444288ac2dd07b206cc1a88d8285bb06cc8788d7100f2) (ReplayFast.packedGroup 6 0x1eac464879300d1152e2a59038a1eb1ecc11380d31a79438687a82b69a170d3c1f34ac5846a1ece3d980c301821b3c68347b3841e03040298d0b247a496419b925b0f66497c0658ac5045643848b18cb10fda486445d8d2b10564932562c3370796054c917820f0182014c11c8ac51b02332c0be9219241243fc6b74ac581f60cdc06080530e9a49441d09261056a099c13482f9158a34fc65b824b22fd4986107874b0fe221ec3e2815f0c02181c1278b98a4bf0cdc107925d82fa43ea3d9cd0b247a49641a792370f66374c870c3cb0ea208ac1f347b380a60cdc06a923724b601dc917820f01821ecc928874d21c2487c17d82f4a4b748bc06180c10d9e3492928c74b0e9a49445b15259a20e030468580c323161b3c69e5107818603043678d908f67014c07d91071a66135403b8153041e018c8b187f110f61ecc3e280b12412057c06b8d370a9e34d422c8d30a20f083c06180c10e961d3484184951a6200ac2a782f902be34ac3e18333220e43b292bcd8d231634ea92ac26d0742494e17d82e4a4a317ec0a986fb0e9a1c142ff860716ca2d842d285789a17342c91ecd5f246f030c06086cea22308ec888523585f646d2685c17701a648bc107923f246a48f46888d0b242649446875235841e48fc0bb80d300a603ec90491f90f7a1f0c0f388c911521e4c3f79241246a48da920c053248148d60bb80d3041e48d46599213196e494619990faa49f0cdc87d524d87420f42925c7971011492607d8077248a06f2871d0e300d9491e25b8096a48b1d2c3e787cd1176232c3e087dd02b20904921c5430c4a1862920c03500c948f60bb80d3245e083c06180c100a609a48a3887b1a4a1fc491e523f82ee034c19790faa47b0ae491dc6850da548e66b892131a9948de06180c1158a09b419982bd0d0a1b4c6c1523582ee034c10780c30182014c87d8065065e0ccc0028035158a0ae490c86850da635c2919c05300cd48c619a832d1ae548be112822f236148b606180c109a636946e9922b8d3a1b4a8eec031006632d48ee8cd8a453014c01b8066a33b1d2c8ce52278a9e10e28b1c0c10e9a43b415a91631a5543ee029914710f61fc415a8011000a43ea8a3c0530f361f148a351198162446412252258e9a488e19e9132a44303ec10c8079074206f49048d41a2821f3a3fec87b0ff92b163a68d41158a358290fd21f1a49484e13a9212a43f0e846b85217843601dc90b4839917620e290ec2750649486e4188844a4331d3418b82f4a42f0f440de882f242b21ec3e95175a2ea02c212ac3a1016209540de52138e9a0c5417b5211a34208fa69bd1e91a6d463e38186fb231d483e1d081bca41b014c065920c99af00c40198cd7195245fc66e520d810a019c905c7970f45482607d8156a40f0e8417252058a1217f42e7520380f20b920c4c18902fe3342900c7530e9a47fe194832723fb0ce417c51fb8e9a47ba411c8d1104547e602980d3042608fc0ab91f7a2821f7a8fac74b0e9a07743aa90c90206083403e90f323a233440c18ceea3e720fc21d47a990621ea23d3c7fd10f61e9a8bfc0e3063a45fa8f8c3d91a2147be13d834105f147b611d83e4a3d71d3c45f88d1119d41de83b8066a3d347a4677818f18fd47a60bf817b190534de6808d3702ee32628f3c3f308714796226857e8f1f1e3c43151e391be21ce46888729183230c46051e18f6602c28eacd1321e633e28e5c3cb07c921ae435888511c92176468885ca3631d441f2403f807e440c01f91d7223a344201fc03f06b62ab28c7c6a323961a9a01fc03f10431d345b543a985d21fe445d87ed22c20b6e34286c8807f0b6c8eb803f1042237446683bf0751239e39586010ed50ea6639874e85b70ea468990f319f2015417d83cf1ac60b6c8c78d5321da1fc443d87c50e962e7c47390c9041e08c41128d8d1a5e181c0bc815c91cf0ea468990f319f2015417d83cf1ac60b6c8c78d5321da1fc443d87c5007e209c41988e701ea040c66f817502ae056c110872b0ed5463e3a883e30de61c1c3818753058a350c1c3867d160e0a245d643cf8e9a0f3a899c22f07ad1ee619c83e2879f0bdc17a8027018243221d4c3a907960bec3a587510e9a0f3c87983e507c608941ac81e103ba0bd4081825319ea463c66d403f877e00fc1e583a907560d8c1e786f30e961c1c3a8874d160e0f941c48225020607821e7c2fb0e9a343c17a83451a490ea61e582db07520f3c3dc4cd3806e01a23dcc7b90de61bec3a88cd322060b2c1628c811a1a1d0c691805321da2ed41f287f1071e1cf443d89c71a3a1f140cf81a3236233b2881c75107c5334e37986fb0ea21d0c6918b07176a0a943598bac8f730bec37987071a160c1465683870ea22c1c1f2837f226e334a3dbc2c507c50ea61e586f30e961c1c37d87510e9a0f94112874303c207745da810304a60e241b2c9c7071e2c1a01fc3bf074e0ea41b2836305b600fa091d13707d100fe17d87b9007e475c64087b7024632b418283011a160b2c68847b7a3aa083c1198ced00aa44ca091d1d90e9a048c676823307ad048e0ba8cd3226e05e4684403f85f6344c64790f319f2476c65e80df220647740fd8cdf1a5e05c48798cf901be440c0fd8d2f0426477466f805502ae1ef43e188c911521edc3f7812321da00fc6a982c71a85476e18283011a86))) (q (ReplayFast.packedGroup 6 0xcd4660917f2256351286cc0c301821d2c36790db1b4a48b49364d3f87de33c691b8dd30b9233863a590d899ab1d2c6c28d8d210617246c34cb1a35a17246b743efa46e00248839277246e444491787b323f644e41078053250202c43d688cb0f9a1fdc92d8cb1044e32fc1f78cd5037a35c400880f901f60b9466882fb058a44dc6788305195533563d991fb245e487a65fd139243e071407d8d0687df078c91787b323f644e493b820f00a648dc94080b124b60fbc3d688cb0fee44440db8d71197e33541628ccf1a7e0bec6704d3f818602d43aa874b0ea6025404d801f0096125425f4cd583d633aa65fc20f0f6648bc8fd9139222249dc91b928100a602c492d8cb1045635c492383ef0f5a232c3fb80c30eaa1d2c3a982c519aa4a2c9468ce105f646d465f927f0989338691787b323f644e4172826b1a993356018922f0f6647ec89c9277041e014c91b9281247932c63d991fb246e35c4658922f0f6647ec89c9277041e014c91b928101621eb446587f70f9a0e8466a81bc9967125c2484cb1a45e1ecc8fd913924ee083c0299237250202c43d688cb0fee1f3405a81e3196232cc8d98cd70742491c0e2801101f20b9467082fb1a4f012c04a4cd79a56079466d4cb3996248bc3d991fb227249dc1078053246e4a0405887ad11961fdc3e68cb30742071466ac01105ca0bec8964cb383c60fbc91787b323f644e493b820f00a648dc94080b10f56232442a8793222202d46b58d2b03ce32dc8bf8047012e34fc24b803509e608f40334cb183c648bc3d991fb227249dc1078053246e4a0405887ad11961fdc888834f036e49ec9488cb1000a00d466b8d3f196648d41724cb187de48bc3d991fb227249dc1078053246e4a0405887ab11921e4c3aa87511a4e192c11a8cb1225233bc66a928f82e6019a894c1e522523342658c3ef0ea21d54693864b046a18943d991fb245e44e491b928124ee083c02980b10f5a232c3fb81b7222249ec94881e30f56232442a80b525164a5c8948d351962025c24b84f2a25348bc3d991fb227249dc1078053246e4a048944d278f6647ec9179139246e4a0493b820f00a602c43d688cb0fee06dc88887af117649ec94881b503c61f043a5928f046a18642a18d27252a33bc66a929982e6056294ac1e525263342693d22f0f6647ec89c820f252e4a4c6588d2b252a349a94bccf5195633c494ad1b524a709ac929529380a605dc0ac529183ce34ac693826b060a0b92947d111246e49dc91787b323f644e41078053250202c41f781b724f606d40f187ad11961fdc3bd83cb018602ec3aa86f30e961d4c3828239251207940f38ceb02024a2c947928d252214e420c8495005a131413391b5002e0bec1f982e51ad14a4608086f30e0e0e1c0a7528f8de61c1c080819b25160e1c0a3528d818602d43a58491012e330c2e48ccaa5171ecc8fd9237250249dc9179139041e013c0239247197d4a2691b8d3ca4ff0fdc24a527b858a1eca1f7c7b323f648dc6b89237250a48bc3d991fb227249dc1078053250202c43d688cb0fee0e8493d82e505f60fba93dd237245e1ecc8fd913924ee083c029928101621eac464879323790fbe1f79237250a0e84896d22f0f6647ec89c9277041e014c91b928101621eb446587cd0f5623243c99111016a0b140348003006200d40de8d27225a32ca923c05324f50fbe91b927f245e1ecc8fd913924ee083c029928101621ebc45d883f044e08ac92383ef1ba5489e029802f00d10fbe0298d9b1b76341c1f79226a48f089c91b927f250a48bc3d991fb227249dc1078053250202c43d688cb0ef6491c01780511b76341c6a683f301f609ac00b5247845648dc93f9285245e1ecc8fd913924ee083c029928101621eb446587cd248e374a943c3f31b75491e1d084350e961bec3a687050bf6491c113857f1a0e36ec2a785c917894a169178d24a48f083c94281e3248e333c0f38d3ca48f02d49235285874244140e052838f6647ec91b8d70a5030cd46b8527fa46e1ecc8fd80c30e961244254927f1ae149ee93d80b0a4ff49dc91b922f0f6647ec89c820f00a60cd493ec0b11b3649ee3d588c90f26014c669527999a6366293bd237086a1ecc8fd922f041e014c26b84cf24d234946b880091ba6371c3c48d91045608d466783a11a7a341c0f3924982ee492293ac4951ad1444688880c301821b3c6c15273878e40e2938c3350742004c00a81c508fa0ba2888c0c301821b3c888516f80a645ba937c54f09ae1e1c21f5111801236443d991fb00124984888922f0f6647ec89c820f00a634f490f822b1ba6436c416c0b10f6222a441683d0a4db420c6da526b8a9e466a8a7c17701f622ec8a751f982ee47e2934cda909a636ea933c7ab016149963c48d86a4c7014c0365261a4620cc46b1525fa272343c92cc26d21c145363a584d509ae4532928c3a117952b163a584d509ae361c8418d848f67030c06086cf0f6608cc56290f59abe0cdc6c84ac5a1ea1ecc1138233158a48bc10780c100a61d346af8d251a7a36446e990db00ee02c43d588c90f2649446b882f904ea35340c69240a4a348bc6928077041e014c86d80b10f5a232c3fb87cd018602d43a583a104da0b9417d90df037a070400980030b9236ec84184911b52125c8bb8ccf0f12070c6e35151a2a236d291ec0b122c7) (q (ReplayFast.packedGroup 6 0x1724272917685bb0b8491681c3066a32c42e4821d037201dc0298d3f1b5a03ec06b84d101621eac3d688c911961e4c42a87cd0fee06f43678dad01ae02e43bf82dd05c9070e2e4821d00ee1d2c0dd81c309ca009424a4cb185c201740dc81c3066a48b436780770b9236b406b821d00a6134405887af117620fc3d688cb0fee1f343d588c910aa1e4c02e83ef017213a46ce877f05ca0b740de80f50026000c21c8067158b150c0b781668eff014c8de42dd83c61d543a982fb05ba025404d804b097d0b766d684d11986020c2ff84f28387172410e8077037648bc8d690d91a8d06ee6d684d10f6506e60dc81b703760b740e18ac506961dfc6c64ac59a061dfc8fc9256838706dc0dc807700a632c40e184ef23a60cac19f834b068a33c46b18ac51ae6032c018830122ea021291ac025018d46e626b916e838732c403b87550e961d4c8dc84e50922125424b83eb07ee132403e91d306560d2c67881c319a9474e91691b99962172416e81bb036e34fc6c3834b23f2462c6994cb18b921d2c3a683a11962008c01280bd017e0be493a42dd837606e41f7874d05ba1dfc8e98d8c8eff01dc3a683a11ade47ec1a2922f05f235746da826704ea0cdc6a580350efe0b846df477f80a6035c26690e101621a143d686d3119613a43bd91b91b490b8626f86ce85bb017465882dd19aa0d2c91a42dd80ba32c42e481bb036e06e403b83ef00a61d2c21a84d705ba491427784df249233c46c380cb0062124424a849707d6021c3d187a11176232c3bf87ad002e0b8405852498e9a474a922c5c900ba32c43aa874b0ea645dc2728491092a125c1f583f7099201f491a832b0696441c67852358b9245dc916c4e50d9d45de1f7874d23a6361a16ec2dd09be453c6b190ef86961b3a16ec05d07de1d543a5875321de1394248922f092a358c1fb834b0992031c07182dca1df01dc3a68d691b0e36b41a191fb05ea035c6ab82fb21de0d6c6bd4cb18b9206e403b874d074245dc65891fb068a0be4133922f1b3a48b426d86cea45f1d341a282f900561d2c2728494a45b014c6ce8dad1aae13a406b84d1066e1b4c907c68521c145de1d085c9036e06e403b83ef00a61d2c21a84d71a8e436427780ef09be453c6b48bbb0922032c01880c7092e021c1959174a1b3135c2e4807707de1d543a587530f6613942488495092e00ac1f583f7099243640709107018e0d146b547b380a61d346b48dad23f60d1406b87b29a8f135c21a85c900ee014c3a58d4709de137c8a78d691a562eec24880d30062125c8bb916386561b3a8a7c4df0e061bec8fd8345238d351e26b85c900ee0fbc3aa874b0ea61d346a384e50922125424b802b07d60fdc264807d21b2441c5dd9129868a0be2883c0770387035c0e150d98e9a0cac19880c705f2038c6b04d4780a61d346998d6901a647ec1a287b385f2355c13a83371a8e11d6058803522c50fbe06080c307de1b3c94243ef8186030423a822b0d9e374c86c874d0e96441c06080c307de035c3678475044e341c6e387b3178a151c3008dcb0c822f2a3d9c475044e030406183ef01ae1ecc3678dc71b5208ac8945107a506030406186cf08ea08a488351298df61c1422c85788f6711d41158229044e1ecc8fd874b0df61d3438284350afe48dc86c8d711b220e845e291119ba6153c68350d9a46e0fbc06b80cb221643646dd510b999e1e246e350d988ea08ac91b85c91ba533c66c68d89197a17249324bbb9ade32dc6b585c90f1235a223ac3ef01a64a221f7c7b3245e030c06083ef08ea345c915928488eb0fbc91787b323f644e410780c30182014c23a8bbb044e08a4115907b21b202c43d688cb0f9a442c9158d711a0e33c46c8510b99f6359c6c28cf181f60e840e24bbb977633c411a823708ea48bc3d991fb2272083c029910b1a0e364407d83a1038a1f3c8a78d3ca2172eec3d98d45a3f635c25ddc0c101861ecc1f78cf1046e41ec11a91fb2456359c5dd8d8507423512678c3ef0f66030c060923719e2002483d4cf1a46e1ecc1f790d908ea48bc8fd9139041e014c05880090f5a232c3fb87cd2272083c67881c11ae2441e1d08d9099e3083c05a8d711a7a364486f83a105f6071400882e48f6b1ed4058447587de11d41158cf09a7f340c2e48cfc88eb0fbc3d9820f0186030469f8237046a11d48838bbb245636441d08d071a7a014c9244bbb846a08dc1f7922f0f6647ec89c820f00a634c467d8bbb01f605dc9225107a3f6359c9158d70a0f741ec19a8d852456364283dd1fb1ac6359c9159280977733ec6b38d8501f6483a23acd3f046a06dc88380af1a8a34f43d991fb07de35c4888922f227202d402981e7015e06d40db874d19c2437c66784cd08f611d417d831d1b8e2eec1738d4d20f61fe445d877e9a8b0fbc888922f0f6647ec89c80c30182014c9158d3119f6359c0bb8d4522161fe2883cd3f046a08dc3d991fb220e44a48d9d2811b2144a669f8237046a441c91787b323f644e4107805301621eac3d687af1192232c45d87db0fee1f0469e81b5036e078c11a9111245e1ecc8fd9139041e1d2c0f281e7225205dc94985430c3244b63128244a2533344655917f252d35160f18d3103ca079c6718cc122fe46d49298d44a20f078c1f79111245e1ecc8fd9139041e030c060922b1a6233ec6b38d8503ce) (ReplayFast.packedGroup 6 0x45dc2ad80fb02b205fc6e551cd86761b3a8dec74b03720fbc8b286230a860c6419a80770436014c05887af11761f0486c826d22e645dc8dcc6c9235b014c90751779b5245546835173843601dc8e6516f8c4a13ca8b2c4e709d636a28afc053229f001c0344db980920272173c1b91b720b9c6dd910b89d633c26dcc319066a01dc10d805301621ebc45d87ed221643b46ab42e786320cd403b821b00a602c43d788bb107e1eb446587f70f9a1eac46488550f260e840dc83ef0e9649c46dc8bbb0872125c23c849b0a86489c173862305f602e42758099199d448619f91c6a2170c6419a80770436014c05887af117620fc3d688cb0fee1f343d588c910aa0e840dc92711b720fbc029874b177610e423c854305d2188c13684eb1abd36e61f780530e9636e4882c4dd09d6371a5ddc0530e9610e492184f28633086c0dc80770e961d3418c847309c6124424a849700560fdc8829121245e0bdc17d8ce1099e366c8858bbb006e482c04451218e96138c1f7861f092211cc8d684cf09f635aa882c74b09c612541fb83cb00a644148fd922f21ea49f2883c053087144163a584e3092a0fac2398053235a441441f88bb0f5e02c4195922d250144161f780530e9636e286cc3ef00a61d2c6aa915509ce33cc31180fb0a86156c0ac817f1ab536e63118543087136663aa874b0ea2139c311861f018e156c07880ed0c9d334e26e8622863306e466983ef0e961d346dd831924d2133423d91551b8e341c82480fb1a7a2dac0db91f8863335c48fd83cb21ea086c03b83ef00a61d2c05887ab0f5e232445d8793107e0c646d4915509ce341c31180fb0a86466a18cc3f307de014c3a5874d087201a42a18031006a188c6678d4d018a0c626a8c7af11761fb46b891fb1abe0f2c87a8053247209a415a4cd389d6334c678c3490d9d334e3a583ef09d6188c10d8cd31a8a33c46a891550ab6352c6a78d6d19ea36560bf90fa9aa335446ce8d67099a453c6d04d51886a134c2678d69229e36b26a2c331066e3542678c3ef09d6086c03b805301621ebc45d883f0fda33c46ca8d671a8a0d1491d4d958e9613ac3118543043601dc8aa8d4b239a33d26a5c3450d9d3516029874d1aaa359c1a2916499e31d2c1f784eb0c46150c02991e70f6710d46b4914f0f65334e2758cb3867e1b3a16ec0ed018d06e60dc82dd1ba50ea619c921885bb0ea40dc82dd19e2274410e80771a8a0cec6698d45067632ca6a2cd45066a352c6594ccb89fa031a659d0db066a014c05887af117620fc3d588c910aa1e7c3a590831b52360c665874b2216371c18084d919661fe26a5c3ef19aa436c02980b10f5e22ec41f87ab119221543a590831b52332c6e34cf183720b74678874b018a12541f5832b2106436c10e807700a6352c6a280b09a971ebc45d883f21b6014c6d486070871351e66a83d91a6933c60dc8cf113a133563a58cd499e306e416e83a9043a01dc1d08cf11a8b032c06b910a99e3357c13683350e96436c02980b10f561eb43d788c9119622ec3c988550fee20fc1728cf11b062eec18083f7199e12bc2494cf18e96420c6d490db07de332c6e38cd589b203c491a84949997014c3a586070bfe10e427983eb092e124a1d4c1b9075227460048d9087530b741d480c50656274419c8ccb19a7035406b8cbb0f1235fa665c1b90e960b7424a83f721b6087403b805324f92eee0298cd31b3527460dc8d7087530b740dc89d11a8a0ea24e8c3ef0e9a032406a80cb01ae2eec17c8023018e13646bf9219198d0ea60dc83cb21ea0b7486d821d00ee014c05887ab11921e7c1d447f9806202221d4c07707de1d2c3a68d7105ea0be417d802b04ea124c6a6849713a200d40448cce85bb06e488241c380a643b20dcc07700a61d2c0dc81c305ba420c272922f092a36946b783f71b3200dc1d48dbf0f12332c065922d06560cfc1a48d811aba0c0413682e500d21e5c3fc43a980ee014c06b84cf0d9e0cac1a58d8d043648f216ec1c3037201dc0298db505ba137c66a832b067e0d241a583451b0235746c68d6f01aa09b410d8cf11b4a351c23d83a89a8f014c05887ab1192114c3c9927899e3134c87086891b99335617082dc99870354269916e85bb070c6da807700a636fc06b84cd05ba0314195834906960d146ae8d8d1ade09b410d877e85bb0b743674cb1899a014c8af460980a610ea16ec1c31b6a36fc1f7874d05ba0f5c6c642dd838613a46d283f3099a035c03b805304360b746b7833501621ebc45d883f087611d634286ca85bb014c3a691fb05f2357413a833708ea352a0e1c1c309de0b741a28349067e0cac06285c9043a01dc3a58cb121061e2424a83eb198632ec02986c90d0a33543048d5499ab014c26b917319a932ee06a80cb1975335602991f29987172410e807700a62eec8d680cb0062135c91e4cb1868a0d2419f832b00a635a46bd8d5701aa09b46dc8cb11b3a114c6ca803700d244843c94cb181aa135c344916e8c1309b436486850c1243820e1c2dd06960cac06285c90e96070c66a8d871b12124424a849707d6441a0e1c2dd06920cfc19580c50b92087403b874b038632c48418491092a125c1f582db043a01dc6618d7f1b4203548dc4cc3843a01dc02980d709a2441c92c8d549963014c6d68d5701ae1344136877f85b6438216ec6cf05ba)))) (q (q (ReplayFast.packedGroup 6 0x132c05c81b500ee33846a8847f0742125c24c849b0382366c66781e31983012c04b4cbf8f5623243c9915e8f3f086c26580c500ee1d3427284e91b3a355419b80b10f561eb446488cb0f3e1f343fb884910ae11fc00392711ace0ea417a8cc105f6022242bc337017201dc24b84990936364c66083a90096359c92a809885b710d416d831913a210d416d831921ea133c0da807703620fbc029874b043602c43d687af119622ec3e6883f0f52150c42b80ed19ae12540128029018e0ce40b68cbe99af1ebc45d883f099e4a1c3048cb59abe2fbe3448dd690af10d418c87b389de1d443aa864b036a1d2c3a68dd31a7a354431592508f5310e41f583f31a6236ea16dc2db1b1a354c10e89d1099e06d403b805309ca361c1f987a919621a246c747a9907a20fc46588bb10921ebc23f80b109360ccc65e83a91ac50b6e267807707de014c10d87a921ea02c43d587ad1192232c3c987cd10ae150c88882db0f6605bc0cb8067006633aa16dc0bf036a0fbc16d48578f5e22ec41f87ad11961f3410d84cf036a01dc02988458872004c0e283a11aa11ea610d80c5017e133c03b83ef00a61d3442b87a90a8621140588335066e35746a7854f0a8a0be46798d5b004e067c0b348458f52150c42b84e5099e10d427783ef00c61eb43d788cb11761f3441f81b90c120ba43d9819f08dd1ece05f816a8f53139410d80c5099e01dc029874d17de02c419a83370f66353c1f983a905ea10e465a82fb108a126c3d487f897df014c3d687af119622ec3e6883f037210e242bc4e50436133c27781b500ee014c3aa874b0ea21d4c325885701620cd419b87b31aba353c69483a90c56131465a849b17dd215e27280bf099e06d41f780530f5a1ebc46588bb0f9a20fc0dc84390c12150c16d82e985d21a246ae854f19e50ba66e6854f1a090b6e0b6821b018a01dc3a6802701ea040417c81c5037e0e8466b41b9843606d403b801307e607141d087b2836b0fbc0dc81b505b6032406980d501ae4404696833d07b234d426e8bba85b706e417482db068e473c00442db85d20b6c42b81b51b0a474c6c850d981e235da174c857036a274487782e89b171d2c3a8917885d306e40da88570e960fbc311861f21b232cc16d86250a8601dc0318d531b0a36246b991212202420c8aa8d4b2092470c8f482111b0e33e46b18d8b08f603ec13692930f7a1f0c46488a90fb61fec12081b705d1458e2d2857aa1b306d486c89d0a29f02c489f8158a1b3215c8b181b510ae0b6c3a590ef1b0a362c84184cd1b0d362e16d81b90e960fbc42b8623036a01dc0298d8522aa156c67c8d8b043205fc87142db90ae06d486c82daa20f02c43d587af119222ec3c9883f00ce001c21c42db836a0b6c4e851018e96440216dc857086a0b6c8a7910709a606e43a583ef0c3e06d48bb834b1b12361c8c9c4fb092145de21a91c8a29f1c0c37d832b238d44866c486371b15441e16d843503721d2c1f788570c46150c03b8053220e02c43d587af119222ec3c9883f229e10e2883c1b503721d2c10891c9069644066c490491a5d0b6e42b81b505b6436667889d085b71d2c0dc83ef10ae188c2a181b513a2133c02986cf06560d2c1a28d631aa609b415b843907d60fcc6988d86856f210c43d87f105b60ada6d8c74d04220f5c6974d978b4a193a6a3c33d1a8d34ce3a5904907b23622698c74b09292eee86b80c690af06d40dc87a389d62742173c03107e6126c04387a30f4222ec465883f10ae2eea0dac1b907de1d2c0da80c901a6035406b8d2d05ce34cc6bb8d97209234c403091771a79365e6998da100c245dc6e34d3389ba139c6d042e7837206d406980d701aa34b406483ef05ce34cc6bbc05f0676031a699c4350e960c648804d2d8e9634b48248d7e90ab331c1d48d6a87e335c41d48cce86331c0c37d912085cf06d406b9105037106d60dc8319066a0e84173847309c606d41f887f599e233821f8c74b0372138c24a83f72106364c63a83ef07d60094248849708e617ec03b8d5510aa45dc6bb826d006e014c03487930f2a232446587e90fea20dc15b82e905ca103c32b82ff0d5a0fc242ac47319c106d60da81b905ce138c18c84cf10aa33c43a584e3092a0fdc1f7861f092213ec19a80531ab2365c01b80690f2623243f490ec90ab1d2c0dc84e307de187c279c49109f6371a0dac74b03720fbc17384e30c3e18943118543092a0fdc1f58491092e420c18c8335043601dc02980b10f561ebc46488bb0f3e215441f87c1220e364c01b81b521b220846bb84f323260c0404448218e9612541fb802509221d4c19d8cd5018e038c82941b585ce1d2c0dc84e3092a0fdc84183ef0c3e124424b83eb0c46150c18c833500ee086c02980b10f56232442a87af117620fc8838d93006e1eb4465877b0f3e18941368017036a13cc8d442e78632086c0dc83ef0e960b9c26586231a6620846ce91550ab633f46d8817f237a36ec8e9c349245546f667e833521f6355a410c31905ce0e8423d88209a6f1ef482488c91a7a34dc3ed8244a34341241f351778e061bec19f86d31b321a9a699c74b07de132c30f86250436014c26984cf1b5a412431b8d331b62063c03691a104890b9e1738319066a01dc10d805301621ebc45d87c1037245946e58cf12379372e3a583ef22ca188c2a180531b52) (q (ReplayFast.packedGroup 6 0x21543cf91fb1ad6343c0dc911703c2040c6598d7719af038c076820c996703f468790f319ea1d2c3a683ef03c2040c66d8173006600fc02984e509d613a44108d6f0f0e31e623e80678a9e019c21c8bbb8f0a1e4a42bc4df19651e7e19f86cf10aa0cfc07e84e509d613a442b8787104211d419b879e90ab032c06b88548f3f01ec265833f01fa014c05887af117620fc1f88d1b01fe1e7c879915d19fd1e1e07e83ef0e961d3468b87871acd215e07e83ef0e961d3468687871a9d208607e83ef0e961d3468c8d690f0f456c0f04475843e088c68190f31a410fc623a81b580a601ec3c38cb081fb0fbc07e80c901aa035c0da83f11afe00241a584df17750fc60da80fd01ae034c06483ef067a0f6469a90d7018e137c00441b590ae27440da882101fa035442b8d8301fa032c42b83f098ef0d64063485790ae137c6599102979f43ac41e485781fa035c06580d5036a35fc6c4885510430e843d9c74b0e9a2d8a3c8c74b0ea246846e940fd81fa002407e834b07de1e4207ec0fd22051df61d08b628c3b014c87242b5856a01a2171cd810a9e33da16ec77d21e90b6e133911a81fb0fbc16d805f067603f426581b905ba1b3c86d83ef1ba636646ad42dd8372132c19d843509a6135c16e8cd5196649a216ec74b1b7e36b4410861e8373132c3a584cf099a34a4670861f23a620846ce40fd85b60cec1f781b901fa086c6d883d91a6606ea0e0cd8f09be13a46d040fd81fa0b6c1f7833b0f2103f616d833b037203f4367805f07de031c0788dc681fb03f40dc80ff220a374a07fc4eb09be36fa07ec1b905b647ec0da805305ba46cc4e8807700a602c43d688cb0fee1f340dc81b50e961d346a883a1179e491c0e281c10eca366c00880ff01fa31e46e3861d05ca36ec1e386b720710b7603b874b0e9a139426f8dad1b1231dc1718d6a83730b6c19d805f07de06e43d9821b05ba36c2422c62322c6187a3d9c7b305b60cec1e581b910ad1ece0dc82db067601dc029884520f602c43d788bb0f821ecc6788dcb1ba521160dc82db23f601dc02987b319ae46cc05889d10f5e22ec41f87ad11961f340da807707de014c3a58dd30c46150c42247b385b647ec03b80531a5a46cc05889d103720b6c19d805f07de0b742fd87b29a5b06e466bd1cd05b506e616d833b07de1d341eb81b8996f47dc1224c7582be33f2424cc510907180461b41b98372120c41dc21b13a1120e0dc89d105b647ec0dc91b300ee335a0dcc2db23f606d403b80530e961d3427584e509d206ec0dc8d8518ea359c6d28d9d05c70e8419a8bcf01621adc3b287ad11961f343fb81c1038a004407f80fd24e60b920ddc21b043a36320dcc4eb05b647ec03b8053037202c4696807700a606e405884e505b60cec0dd83351b0e1b2c1f981b500ee014c3428cb1107620f446488cb0f261f3442480690906000c17181c483770b6c8fd807700a606e405884e509de0cec6b181bb0d9647ec0298685196220ec464879300da01a40c6817d0326061c0178031006e34dc67a8d6d19b632dc6b282010a6e415a0dcc4e505b60cec23a81b89a6f34bc19a8d2a9a5b363419a8d6e83731ebc45d883f0f5a232c3e68cb10c1206e46c348578d9e274215ac00505691ea61ad82f48f031e0405842db85b61e8e3a6833d07de0f5a279c33321d90b6e2798d2d05b613cc6c484df13a113ce16d83ef0e96086c3d184cb0f52188c30f88570c4a13cc6ad91550ab6018c3a58dc71a6e372a6adc74b09960fbc30f926923263682279c74b09960fbc30f843509e649a23d4c7a921b6374a3d4c4cb19651e8e3d182db220a086c03b805307de215c87a80b10f5e22ec41f87c10e960fbc31185430f511e8e3d18cb31abe086c03b805305b61e8c65990f50162356c21a8d909b2703c45624d91843601dc02980b10f5a232c42487f70f9a06d46e38d5119c203c41d0826d24e211fc0e082e5092e020c0f182fb0136333a6add0f50e061bec3558da90f5a232c3fb87cd043606d403b874b0e9a374c63c8d51074209b40e081c505ca2f343b280ff01fa0f1c34590388f470b6c3d190f51ab5363e6d484db1b8d356e6af821b00ee014c05887ad11961fdc3e681b50e961d346e98c791b8e354426c8dbb074209b45e781c1038a0b9435b876501fe03f493947a384360b6c03b805309ca137c2748dad1ab236841f9833701621ebc45d883f08761e7e3448dc285b71e7c16d87a31a59355641e8d05919621223cfc2db07de1e7c26584cf099a215c670479f84360b6c03b83ef00a61d2c3cf86230a86215c87a80b10f5e22ec41f87c10f531ea46e54ac58672031a3d4c0530f51215e18c833f00c236623cfc2db09d643d46af80770436014c05887ad119621243fb87ab11921e4c27584e709c602fc0da879f1b3a215c8af847e8f3f01dc10d805301621ebc45d883f0f5a232c3e687ab11921e4c0da83ef0f3e0e840e280f50026000c07d843900ce2b14683479f80ee086c0298d5101610b6e16d879f1a523414696ccb313a134a63a584d1099a4542682c79f196643d403b821b19af014c05887ad11961f343d588c90f26086c0da807700a635441d081c5000601a265fc05301621eac464879300d20014870479f85b61e7c6c284e913a11e7e26582db036a01dc029821b0f3e43d40588cbf0f5a232c42487cd0436) (ReplayFast.packedGroup 6 0x70c1e785c785f61872171c07b1b75070e6bd8cf705c601ec8cd41b599ae03fa0c4c74d018a0be43c340a5836a33c40e181b500ce03f41f7874b0e9a171c879911703c2078c08186cf068a1fb4052821f042a11d43bf8cf719a233d467786230ab600cc8918d0119560624180920c8fdb019c0da81c30b8e43cc1f783f10e961d340f081030d9e0d1407a8d4500a6215431185430fda353c6798cd91aae01e40b981590f7a1f0c46488a90f261ec466380b08fdb06d436481b50e960fbc42a86230a86019c0e185c721e60fc43a681e102061b3c1a280f51a8a014c34287ed22c201e413687f1235a21ec3cd87c518ea331e033874b0ea213348d08ce690ab019c0da81c30b8e43cc1f783f10e961d340f081030d9e0d146a2805310aa353c8ee8cf319b2357403c8173233a43a242ac067036a070c2e390f307de0fc43a5874d03c2040c36783451a8a1fb4364885504da01e40298685235a458426a87f11a0633a443d8173228d1fb666d87ed19e9171e6a280fd07de1d2c6888d191a2e343406a85c70c4615bc2ad8ced1a3a087c6ca45c781fa352c687826d00f6344406a84751a4245348dc42b78b8e40e20e1c1b519e206d421a82b721e61dfc03383f10e961d341f781e1020635148bb8345038632ee6ab885599fa33943f6c17321f51dfe07e83ef0e961bec382821f042a11d467786230c3e18e42bd43f187de034c06a91571975070e269807b1a8a1d2c3a683ef03c2040c07a90f300a602c43d587af119222ec3c987c10fda0fc40e18cf319b2466494c43f18e961d341f781e1020643cc66d8cf519aa353a15bc1b501fa346467883f309a6019c07e8d11066234348bb83451a1e09b41f8874b07de188c2a18053056e10e21f8c0fd1a1a45dc1a28d0f04da134c03d833101aa014c23a877e836b019c07e83ef00a61d2c3a680c50996137c27584e910aa11d466390f303c2009c08182f9104206d46ce8cfb19c601ec67041b580ce1d34062874b07de331c0f0802705f2208408190f301fa13ac23a84df017e0fc416186850369208691892611ac106d60da8d6b1b5a35fc03c8cc287e31d34062874b07de019c66381e1004e0be408180f521e603f4275847509be215426580531a8a208403c80b10f5623243c98ce707e2355c67e8cd519c9339e42a8d5919fe339c66ac17323190fc626580671a8a03f4275847509be215406283f0998f03f4275847509be215427484cb018a344468c8d1b1a2e0cc41f8406780ce274403383ef198e34b419d8cd501fd34b603390f5198e0fbc3a5874d01fe43cc0f08cd501ea040c19c82e980a6341c6b88d5f043e43fc1744cd781fa11d43a5874d07de078408180f521e6014c6b88dd305d201e486d87c311521ec469680b099ab1d543a5874d19ad331e6638cd50382031405f806701fe1d2c3a683ef03c2009c16187030df610d43504d3380f2466a695ccf523f234aa66accc7220a019c66380c507de34cc66a8dc69a6703f423a806721ea03141f7874b0e9a03fc87981e1004e03d408182f90f0e34b606980cb03711e1e26580530f0e208626580c500a6018c410807b016244fc8d241b581ae132c0628053036a2084694ccfd19ca348e03c8ce1806605cc8744cc780ce03fc3cfc74d018a1d2c1f781e1004e0be408180f521e61e7c5e2c21f1a0d1e7e94080d70996014c6b8878780f202c43d788bb0f820ba60298d07234633aa0dccd3d2246333a07fc0fd1a49019e07e83ef0eaa1d2c3a6833f10ae215407f8d13222e07840108103198e03f48ea8d130e961d341f781e10206337c0b991df00a6132c27284eb09d2361c6c68d8507e6019a07fc33f0d9e06e442b885501fa0fbc3a586fb0e9a1c1426584e509d613a423a878705d2346c07f8dad21e6078403d8cff0afe03d42a78bc5079a466a3c3c0fd09d611d427484cb10ae215419f80530f0e01e419a80b10f5623243c98ce085d303f4275847509ca132c42b8855067e0fbc3a5874d05d2208468c8db500f20cd43cf42e985d247ec07e84eb08ea132c05f885710aa0cfc1f780530e961d3469190f303c2009c07a810305861a1465881b510820cd44548d6f19ea336c3e1854f2531348e17491fb01fa13ac23a84cb10ae215419f8d0f066a0fc2174c0fd09d611d427284cb10ae215419f83ef0e961d341748d57104234646da833700f21e7a174c0fd09d611d4265833f07de1d2c3a68d2321e6078401382f905d20cd441fc3371a9d0ba61f9807b10ae215402981b501621ebc45d883f05d210e2691c0fd09d611d4265885710aa343419b81b518f31a2469141b990ae215419f80fd07de1d543a5874d0372344c88b81e10042040c66380fd23aa344c3a5874d07de07840818cdf02e6477c01f80530996139427584e91b0e363463c8d8499af445c0f080210206331e66b80c683730cfc42b885503721b3a42ac0fd07de034c06580d71a6a331c8918d1a837303f4275847509d2139426581b9066a01e442b833f07de014c3a5874d01621eac3d788c911761e4c3e08ce110aa346c07f90f303c233fc07a81030a9e4a646734ce181fa0fbc029874b0e9a345c87981e119f6040c6718cb380664a3a42ac0fd07de014c3a5874d07e234646da90f303c233f407a81030a9e4a64672479fa1e6078467e80f524d506e642b833f01fa0fbc3aa874b0e9a))) (q (ReplayFast.packedGroup 6 0x2dac23d85c91a0e11f407d8d5f1ba6459413686230a8645cc0af87c30f8222a445d87830ff61f3c00b82e5037a00bc03f82fb03c6025466743998312274416d81891a4a0e8437d87030d561d345b48d5f17de36a216dc1891ae10ade22b84be831305cc033833f0312344c68c8c811a1e016c07482e919da00fc35b8c730e961bec3a68705056a345c2bf8d210a9e2d845c6876507320e7c15b4189867e05cc3a582db0312018427486d307de113431143ef867e0fbc1f8c0e9018d062637d874b0e0a0ad42bf83ef07e2361c6c28d8d031233e21f8c7050df60ad42bf88570e9a0e843d98d3f07e236746da854f16c10fc638286fb0afe1d543a9874d1a7e17246d28b6b16c211e42a48b5d1b92118c25f43ef80ce1d2c3a68c8f20961df216dc33f00ce32246b4805b01d20b6c174c4e9018d0b6e67a874b0df61c1415a8d670afe35bc0c4c54f0b922e320b9c1731a4a062417180e900ba31da0e0c6fb0e061aac6d48dd30b920ba20c4c17303120b8c0e082db08920b8c16d819d00ba02a41f7861120b2078c0b280f513a20e8490b41c182e644e40c482e30382455426e80a913a2371c1d09167099602e402e8d5f1a7a09b406d80b10f5a232c3e687f705ca0bec86f81bd01ea03e4675819902c907061f7843509b636ec3a887550c96374c2e481c113a21d2c3a683a1179618ac69e43ef89da13bc6dd8dd30df61c0c35585c903822744174c74b0e9a0e8465a8bcc85c7019c651417380ba0cfc8d880ed02e50b76893882a85b706740b5c05d02d5070e0338c8301b6325a0c4cd7100ce3224074805d067e05ce063833f01fb1c0c37d84e9237d02a605483350666354a054c83f1ac5019e03385c700ce0fbc3a5874d015205cc0f08029092a0314271918b01f905ce0c480a98152019c00480670696462c07e80ff89d643ba07ec74b0e9a0fbc0f080f5222e078c87981c301fa47e41108d3a81fb33bc10b8d02815305cc0e1809f0156019c07e80530e9a343468880a921e20d0c16d82f8815303f468c81c300ce03fc687834b01521fc436786cb10f6137c27486851086346c6588d16856b13ac18c41c380ce070c17182dd056a0022171c06707de034c06b82e91a8e0fc216ec1c307de1d2c3a6861d03c200a424a80c50996139416e82e28c3b070c0c4c17300ce03f46868d11065e062400441c380ce070c2e3c3ef0e9a0f3e1a383d68387019c0e182e9244a0fc2174c0d501a6019c07e91f11a11070e03383ef0e9a070c19583d68387019c00481c3099643bc03341c380ce070c8ec82e38e961d341f781e101ea009c88b81e321e6019c029918b05f247d4695807901621eac3d788c911761f6c3e0823f02ae33ba0e1c17301fa344468c8d0d038613542668d211b16346a0e1c0fd1a3201ec0338053016246ac3d791271a1d05ce3d18066814b0cf41eb406781fa0fbc3a5874d014a344c0f0802900ce361c24a84e513a1019e07e80a523aa344c3a5874d07de07840818cdf02e6019c1f891df00f6070c6a991fb1042274417182e70442442c6c642e780a643a2171c4cb09a6474c6c241c380f603f405291d51a261d2c3a683ef03c2040c66f8173222e078c03383f123be46343ca88cb0f42070c11082131b1a34bc8809123197a126c04341c380ce02946b980fd23aa344c3a5874d07de07840818cdf02e60fc48c6879311921ef43d5832f00f603d402980b102b2132c26a85430c463632052c06701fa1d2c0529083038647ec41082b505ce11d427182e30efd0b9e3a583ef0e9a0b9c07f81e107e200a408184950996014c6b88d071a4633aa173c0fd05c743cc69242b589ca33c20e1c067014a35140c4874b07de1d340e181e1005212543cf84d91b8d070e6a280ff03131d2c84180fd07de014c272922f1a6200a41fb90c91a2a344468b8d0d1a1e00dc06a80690f2623243f48c7922c1029605280ff21e62f1405281c323f603fc3a5874d07de0784081806707e243cc940818900a60ad467e8ce51ad200cc0b9807905c602c426587f485c7014c83b42b5814a070c8fd80ff0e961d341f781e10206019c1f890f32502014c3a8807b056a02c426a84cd1ba646846e342b59a0e1eac464879300a632cc67541c3814a03fc8798bc500ce029487a80ff0e961d341f781e102060fc48798cbb014a43d403380ff03860ad426a84cd0f22371a15ac3cf00f61d2c3a683ef03c2040c07a83f121e6014c05887af11761f0415a807b0b8d0ad60298cf7234633720e1c74b0e9a0fbc0f0810301ea43cc17441b981aa06d602982b483130294033818923f603fc87983f1178a03fc3a5874d07de078408190f3250210d49348053036a06e46948d6883731d2c3a683ef03c203d48799281086a014c37d870500f6341c05887af11761f040dc86230c3e150c2bd863923ea05620dcd28100a601ec05887ab11921f6c8798d070e961d341f781e10206445c0f1910505ce474411f81b8836b03fc3a5874d07de078408180f521e610d49348053036a01ec05887af11761f046839111253233aa0dac0531ad233f46728db500f205cc2a7914e831310d405280fd01fe43cc0c484750efe1e7c882418980ce029487a80ff0e961d341f781e1020603d401386fb21e60fc421a870503122114052806721ea03fc87982e30e961d341f781e101ea0fc421a9269036a) (q (ReplayFast.packedGroup 6 0x4142034c05300d101ae029806a8ce71c4c33941bd80ee06f2044c075011106fe03b81be838b01dc0e2443d80b210f221dc0590875021603a80848873016421c444180b2110221fc059087d0ae602b82b88577015c15d415f80aa057a0acc05502b1056e02a815a82bb01540ae415780aa055a23fc07b08fd021e03a8086894313c425043838e2e0e0a296c7150a5914ae38a852a8a531c5429445278e2a149a33ac7130ce919be389866e8ce31c4c33847418e321d02445c8c3112921a64618868910b230c445482b91a220aa426c8d110991f5646887d4910722ec44d486d917621b240dc8bb10351eee45d87ba908f2324933477791921dda419c8c9108d209e4198826902f20cc40b48039066200a3ecc8330fb11f2641987c890f722144414879910a21e2431c88510c5214e44288528faf22143eb486f9166229242cc8b3112d2146459885090af22cc446477b91ba1dea42ac8dd113d211646e8892906320c4437483f9062216241dc87b1139207e43d881e879322a41e4481d915220723f0c8a90fc1005e4658016906f232c41b47e591961f923a7c8d90e9d20be46b874e9057233c3a74829919a1d3a410c8d50e9d201e469874e8ddf22e4377477b916e1bba1e4c8290791005e3bd80168eef1ddc00b480181a6019602980648ff70e8410d833507a113ce02b84f28fef03ec02a91248feb17dc857427f8e6209fa3a4c7190e911d1e38c87468fe31c6482f467d8e3619f21c5c71f07151fb602f90268587017c16143b78e9a0eda29dc71d0a75177e3a585de8bc31d2c2f045e38e96178a2eec74b0bb9059602e816482db01740b6416980ba05a20b3c05d02cd19ee38d867a8d071c6c341467f8e3619fa340c71b0d01150638e85408a7b1c7429e45398e3a14e229fc71d0a7d0e2638f8388871b1c7c1c647438e321d0a1dcc74d07710ed63a683b48bcb1d2c2f240a988e602a23f4c71f20dd1f3602f901a8f97019c64e47c380ce32623e0c06719251ef60338c908f67019c64647b180ce321a3d7c06718fd1eb60338c808f57019c65047a9869647123d1c6c10ec501969088064832f089c02e819722191e8645988008eff038404b80950efe09923cfc05d044e06740b247918d8a0c8a3a0c5ab0e621d023c3c3310f0703641a94781900e1fda3bfc77520591df636284be8ecb086c02b920880db035403646f3845618e4132445180c2114235bd14110551aae30f86210a2a178a30ec87b105d172e06a925c85bb0cdc02b821b05ba49322e3d2150fe111d63ad83e2863305f410f90fa815300fc19e91c1001101fe46487ca807f1d441f1807f21e6019c3a5874d007e0b141648c8f18fe3214054821f044a445c0f081f901ea44d463e40a9807e01fc0338c930152328a16dc0290865070e11881ba8153019c641821500f60cec8fd805f0e961d3415e885703861a1436982c30186009c0f0403f80fe019c379874b0e0e1d348d882252246445c0f081f9004e1874054803f191e32f466f8d630596476c1c48d432402171a01fc6f30ea243cc0d8803f044a448c3a5874d03c2009c30e86fb222e07e42e587430e060b2c3a9867d24021c1c1c480f5004203b41ac80c72382463c18c847509ea35c416d82df1a9a33ac2e3c37f151111d63aa8753098a171a18cc31919fa33940ba84748c3b1d348fe45cb80ce1d543a58753192631fc63e825302ea328c4df885708f213144dc4475843e055c3e188a90fde357c8768d70870f12fc04c431980aa015c679407fa2060c6403f80670592320218cc31900fe440c03382c9191d0c66881807f06320b24171431980fe019c18c82c919250c6603f91b106320b241c343ef844e031a1d4c02b08650e1e1d083a90e0e1bcc162838700ce3214076874b0e9a48dc1ad8d77226e13ac63e904b06fe2c421d4c06710ae325c07687550e961d4c3a68c7b098a126c5dc904b045613ac6bb431980fe47ec03382c919110b96226857a8387019c64481c3192e324419a84cd00b20fcc8b642bd89d2474a15bc5cb2071070602b82bc81631ec4058407fa20601fc0e08d131a4a343419b80571a3201ec10780c301821d3442b86d31a361a1426682b707520be4656826705c90ade68c88571a36133406080c30da61a1418c8d0d00ce320410780bb0e0e1c0c38283ef01a2036c6568d0900860adc113847487df0cdc02b925e838307041f789d088eb08041658113088e0a1401642b78086215c05a87550ea60ada172c0d121c107061f78dbb07de070423a82e50eaa0ea490986fb07de070437987030ea21d4c17184c50d4619f422e87410b8f371c6678dd709362fea172c3ef03820b8c22d82e488f7015c91042e585c635c41d087530eaa0b9223ac45b05c50fbe91b807e856f0adc04b439f80ae1e021ccc5bf0c9d0b9615b82db8e961d345b58b6308f22d720e0c07f01860c644e8807f01860c646dd807f01860c640e0822b0df61c0c35587550e961d346af8da91bae1a245b48b9d243e06dc1d4820914a5070603f80c3063203043a681c10f5235c215ac0f109b6031a0ddc0f103131374063407f80fe1d3419c87a882e745d4044407f80fe05cc41d8d2482e70624689821f08ea05cc6764189843608640dd8cf902e7455415a407fa27205cc0c48d2505b60e644e88dbb015210d417180e907421d2c3a6892d16c6) (ReplayFast.packedGroup 6 0xcdc1119170827304e41c64f8f9f1e189c3168f909f1f3fbc3158f8e9f333e6c800862b1f313e6e313862d1f3547ce0718317013147c611783b103b147b63948768a3d708a406351e981da479e11580c6a3c70ce418a91df84ea0bc246dc8db117946fe02e91be9b1f14546c751dd8caa19ca8edc7cd05a1475624d84991d11474636c91cd8f1a23128e3c85f1145345e68b843882ff3a440bf8e78a387478c2e751c190621e728dfc0610aed46f607780e11d1d46e62678d2b087d46ce01891b18936021a3d3c3010f4d46b6026814c8f4f02143d39202a3571a7416151a990f620ba8d2c343018d468e07b80fb1cf5453e02a914ea34301440164781865a0d4c3c09202a33b08b4084816ca287084c8a1815ca3330ec420651938d76463e1e582d90769463643c88e510ee21bc35c91798dc61d9a18fc31f22ef038c04c517587ca080c3b15023a0461daa8b9c5bf0c91456e8ad83e8a2db13ac3215169893218ba8b3d15522cb180442d9163a0421d9a8b0c5c10fe1457e3009133216e45761e591eca1b709842f790daa2b732ec32750b78b0642da8abc6530ce1455628285830a5121163488845110d44ce2829132a2a32224338514d8b061804473913f8c6244d643d88e4a267160c47385292257217c4705127853a4202892c1350711448e20a802ca24304f41c4511b8bde14e288bc5150bbd054608181d88297054400d814aa223108433d47d58faa21fa886c67b0812149a882c53922071c2433d51018a1e1d1287fc3e30e860f2c3908768a1fb143c29c50f5839e43ce1b390f1912e1fa2876c4fb214543863b98762a1bf039428050db8c9e19241f48cbb07c9435e29c86ff214942be44288a2a1132084842c78d0db941ee0728098a0ef1c2c340506f90c620ba82fc7312149358e3918d62a0bb17fc31850578bd2143c29d505184c21dd4327504b90ba222433786e90a4d40b6282885d0a4d409e287853ea0370d9c1c54f0186ce0e2275bc7111055375e41488550d79374e2128dcd8a1a14f26e5c4250a81371e152838c9b871dd43224dbf80e606ba6ddc82110de1afa6dac50d0a7536c62d885389b5b10ac3404da98eea369638f87629b4332ec1f44d9d8eea096c1f24d9b8bda363a6ccc65d0cf536562d685789b2321fc3174d8f839e177a6c6c4252119362e32f802c9b1340846bd4d878bfe17426c2c07308e1360e2838d8190ea35fe42f85289af71c8c3b34d738fb21d3a6b8c29d0fd135be0a0853e9adb197c32e802c9ad721544144d698a1e17726b3c6f10ec5359609b853a9ac71acc39f4d618b6219126afc82906c6465c1d54d5da3d61cfa6adc367076935661b183aa9aaf09d41794d5380f601e46a64d518e7e23044514d4f86b60f8a6a6c6550d7d351e3ba87629a8b141c2e94d4386860ec48994d3f80ae210c8b58ab322e200340e04d3d81c2031a69dc5eb0bc534de8c4883c9a6b035c06580d51d6d34be1f98d2d887634ae5dd80689a5308ac07781889a4b01542a7889d20e6057a691c33107a1348601b8d1d81aa01a268dc331105934662f9820c9a2f2eec9194d158086025a689c33f1a23137c3664d0f82121e7a686c6150a2a1772684c22d02120762683c6c5098d340e2ec901e9a0302e405b86ce8c9b16fc323c64d0eb6191a67fc10f06ce076267ec21f02ad33ee28a85e70c16177267cc16502da157c0d74cf7820608940fc81d899eb07640ee81110bb933ce21d8cf190862acc15c4cef80ee015c19b821b21f933b62a3815e8d3300a4082810708a21a4e34986990e1d33ae07691370402011c18f831d012e32cc2fa871d19a933a620083ff0e1d339e25a8cd499cb486c21c425580f20cd412a4ce3851607023b2c7652212447a670c269223d337e01a806a993b084464e4cdd89ce1142409c8130705336e02e8233018d3366919920b010d335e11a816499ab0f7c3b143ef80ba0fba032c0cb00620192496c92d0fbd33460658ccf806248ca663c2111001330e1d0821b037932f61ea80c696232c440424cbb867a08dc0dd4c97846e325a65ac3db0ec532ce0a48151020a4202656c59f0a1a1d12655c3ed0871328e3c99262994304040b647a9846601743d44c9d8062079c4004c87990e0e9264cc4eb1905325e1a58f00992742ac50b4c918fee442415d4c8f89ba18825f7cbef09e532361b183a4991321e42e64c87a32e20a2120c6290a8e09048fb8158990b153c0af4c8386961b42640c75907d131fe01382b098fb04b4149802c98f70fd422848c38d12230c8bd4c798d120fb421d4c7789b6114263ac0c507ad31ce119810102c92fbe3f78bcd903a0e425e5c34b05d12f1683386729773009c085838905611e2e21086c10f1619ea5b4c4f322121fda5b0d12f0fed2c463d287e1047d274611f87df0f2e498a496c797246523760c3923291b303bc13248d78fc648ca1fcc3fb07f21c3a46ad23311a71f8c3fb48d187ba1d8a467c82f119b21ec31748cb90a620ba3bfc04704021dfa464c2bb118745a421d48bb8e7a0e4a036c05300d905ce03a81729173015c87048b7809e4172459c07b19851de602c87789153084c89548a580f2481a44fc33722e5227626a915c913717e484248978e9a422207ec0c501f90ad603082b4912b084c9494893842648fa304c4cf0c111fe603a87f880cf019c825488d8e32))))) (q (q (q (ReplayFast.packedGroup 6 0x1acc57153738e2e0ef441053718b62193a9b7c25b25794db60e79338a6d7208442884a2a6d340c41885367823e491a9b2c34f07d14d8e3958766a6c3167c29c50d78b6e435a883c5ad0aed345e8838001001e345a696cd2d05714d7e38586a6a6bb05dc927535b81aa1de29acc17d01ee00cc9ac81570156027c15d828b24654d6601987c520e22acc3cc82bb014223729abc367076d4d561f6843ca6a705ac65081aea6a3039404d47799a5a1de29a7c17d00d54d36275934b846e187a9a4c04d029d0d561aa82b097ab1acc3588bd49ecb102c8ee4ea7878a0f1c54d41e583ca3a9c7b253478bde14ea9a2c18b1bc94d0e8ab86710caa30029a0cc2d0816300a99fc675252a1b623d2c1110f494cf605780ad223e44240ae533b84d20cdc88f4d1581be345299cc50f0bbd4cde1188150a66b1c3c1fc93338cc600b2571c72315c61d9a998c58f1ab94cbe1dd83d6a12f09ec84b532d808219b4207532b89c6176c30f53298d421ccc0b646cb84e60b0a364c6c9018a1b2a422c653108a455a993cd41038925966f8817d1db525662c3858b0b1a308a4abc96512b216244ab49658b1e16144b248f991f2018402e85830b1e23d448185770bf63f0a992c5f904194c8e2fa853e83f707ec04b51a98a0e149a752d1a90c692c460668b1083cb07b40f28ea4a64301740308577017e02ec82b861ea63f088498ec54f02b14c6e10f924ea63300e40f58124a62f19ec382c7090a7d019e2fd80bf0176018402e805b004a008438286fb0e961ebc69890c90afe153c0338962a62b473436b531380c2017438486fd0afd09c60bb80d304e11fe624b87f8a62309b445c517b866645ea985c05b26161eca987c17b04260912986c02100321c7c38e814ca61702fc02f805b004a34c46efc0a90f813366731849d1bbd09c60f38cd884df09c4137877aa6131dec45e53078cb619f2982c7090dfa15ea354c71f20811a9635486fd0d4933660188cd8a6071b1404984c8a6030fcc23f50018432400297fc2890ce934b600a80051a594bf611d81a4a5f7102423552f9806e48cc20788370f294b9e02e805b25cd34de69b8086a5ef1b0c3b152f5823e14b2979c5050a4d4bc639892eea5db02fc05d806100ba1884976861ea5df018402e850d0af53976030805d00b639b470585491cb93f0e7e187f0a5db14542bd4df7830237da973ced525ce0614975c1791bc94b9e02e8ed500b637a66fb81751bd13b560c6818702fa3b527fdc1c12212057a7e1c0bb017e16ac3108fc325ce252a7e1c0bf017a018402f86850da23f0c7fd8689202d4ba68b1887ca5cf02fc05e806100be1cbc36786a8919b233447249058032008c36086c5056123a648288e8a0ef1b0c155907721014b963618682a5c7018402f92e18cb61a9a678c26919e1348e10a8d22914b0cbc45c47798ef207023fec7090e1a0a123d3c5ed04191e962ec81e0810b0e841808085037a000c00887a6810b1f4c3e887fd0f4a229400280848b9317240e247a7865a1e9a96fc21901f6057a96ec0e103f6025296dc51725b3101438752d78666070296ac10d0ad605b2969c5eb090e3432968c431009a1a02967c5a50c8a46fc81252cd836211cc2f0490d904221bc35c487790de21da474c8e911e604844754905a59a241408f890ca59b046c08c8922a597017406352c99322020c4bf52c7938a1abc4e152c58e9a1d8a961c7250e7d31de2368c7708e14b062db8744a57f195433752bd8be6192a95dc22923494ade2ff92b70dd21b9435c92b9a1f21d9a95bc5ff231a4a9a95ac7230e7d148e37485230ce54ab61e392aca5671d84958c209040e011c04c52af8cb619ea956c0832557208442884a6a5530dac098838aa54f17fc2e652a5a3ba4a8e32a888710aa1ae2465c8cb09414a8632b86b8a53f1b140498324a53b105c214802c85b7006c16d529b8b6a415a94cc3e3252f0d3c36c5295910a22ba949c72f24f94a4614e8320a51f0f1c4154ce399c601a2946c07305ad4a2e42d88670aa14a2613083e4a50f046c92352858ca61c4c81c52838bda17827a4c5c121493a6e7a48e9f09323a6a7a4c49b093a3d22940c77307c949fe27888cea4fb1dcc3a1527ba35218c293cd06f22a9417e2de90a48b4f169c82f527784c206a293ac26107d149ce27d864ea4e340843b4526d881619ba935c6ef24d3218c29352678a52218c37752658bf21312930c5b90a75497e03985ad089a11b240ac8571029496e08a820aa4b31ccc17252578bde16746da52558e9e1f640fa52538caa19c2928c591249b141c29452499da639e40f38ed4a48f14142c38528a48b143c2f152438bf6173a91fc8210f1a1b5a412c2df07561aec4378824a47b0d6c23a48b1916220822d7c5af20bd48e641088570cdd48d643786ba9a5f134c697523185be35ae6b586baa45f460c3b44c87877e321a913c75b243d48961308dbea443207c3cd521f832e0f9290cc52910b621c490bc5ff0b9d485628a85e2a427094c1f2478f8f1e14a2908c35b07d135fe6bf8806a41f41bc2934d5d8e223572906c7310b5e42aa753c1eb1d4d482e41588df23d9321e16f8c8685030a04141870ea4131c3c14183baa40f40642c485fd240721cc900c87f0c6147f631080b50a0147de31c8620a3eb03c4280500181f6453a7f7c48f092a3e6e2f591169f23) (q (ReplayFast.packedGroup 6 0x25faa4fc65f052a19f2a4ec40923b9526e399870e894b20bc04187d710a61292a4cc083094b12940fa94978812045429f5495a54231a2a49c5e90a1e0144026853ea9234a84a47d0f923d9523638086a6a917031ca44c2f3290f0f541da54858a122b2a757c49f1d5d520e35c90f91af552069fb8574a4d34a8487c93ae911f49a444753f3878620ba7d8c2891f6140e638a8ac717ee40e45f953838e2a315c5768c6320734e84334c3c320750de638a8ae51692315c62f8c5107860a24391858f270620bc410948110c6215c1bc93f30a4619a481c548195ca2d2462f8c51078651fe3919330a8fb1c54a378af507864f1aa3dc40b241d51e608a8382a0831d3482054778bfe3ecaa3ac82f2072218c1bc8528a8e7141c90754718816412aa32c3c328c951be38a93a127ba40eaa36c07308dd429e2398ae515d2429c56e85ab27fd4e0e38a946d0512201c84f888510be0e0c37586ed270619c2a36cae5278a2ba2a35c08303ed51a60d883b8a8cf163c5d154658512505aa31c6f10dea1a82a30c6a5059211aaa2fc2d91a9951763768382a85f50bc447545b8b024f8aa2cc6010ecd1a3e21a868ea8af1c945824d8b8d0619f42178d8aa8ab17aca158487039e4df42ef87090e1a225c1db8681068612bc21782f304124fb401192baa8a71c2c44b54358e2a1d3c417881710c614a429686ed081250d41c1520f8e2a483aa27c715289e20ba9f6c08d04124fb410553d1a7a20e0aa28c07d03ed513e4319366a31f463c3b4544d8e6611342ba544b84c21922a24c70124f94df62f6937ca5b3100c96c54478b0a163c61d54458e2a0a24a0b83830dda4e0e39e8528a7034e049c19379039e082410582530299510e4428f64a8830f0c50d509ba1361a9aa1fc4e5018d50f63a780830fb207da9b4c08326d14e060138029270150ee041882f10a61292a1cc049012d50de26c8644a86b0a1c341543385420c8aa18c82f10c64e62a17c8630a5950b60d89116a85714740eb85dea85313642475427a0de14b2a12c40b25e5508e39986a0a843180493d541f87fa1384247541d8e1a0edaa0dc58514e15066391872918d9505e32a8ec5a0ce19c2486c65512193af67628ebd0daa3b42a0ac1970aed504e05c8494a82331442c48c36a81f04bc016540d850e0e0a6a8cd512541502e2dc8538a8131cac303918694130e3c5045407892a136426454058c0e30fa847c631211e1cfa619c601186535be2fa842d1add0c5e18b83e0a807040c0a34b578e221c4c5ab54018e221c5c49553ff8e62483484185750aee145c28c849527fb030c0b253fb804e00a417c80c509294fe64398d90a7d300949f453f78e121a829fac51700594fce296852706fe148a9f8d3c316a54fbe12480c6a7db09440a653eb838e08229f4c0bf09294f9e2028494a7cb13bc36b53e38e6615d29f0c7310ae94f7e27d8dc2a75b2cb49d68b34a7bb141c2c793a1279621d29edc51900594b0e35892c2a7b31c2437e8574a72321bc1e59390a7af108495753d5881219ea9e9c22d0212076a9e8c6ed0a51429e80c90a722a94f3e35986d8a79b037419890e4a797217c1be8528a7934dfc62b53c7a772317a9e2d3a10a0e163c6c053c3a56e2d2a8e3d1c70a514f060d883b6a77f196c9d453bd9ae607da9ddc6530d5a48e26c1cd8327414ee681d93a0a76f0d841db53b591424ece45686d6a7630d6c1508328a75f1ca43b353ada56e2cba9d5c7310b5615d29d4c72f0d414e9e12683e4a74b0cdc92e53a38bfe180460353a18a0e4a9a9cfc02d06de4e7628c870ea737141c6a290a70a4d30f63038c3c9dd331ac2ff8c5e8a4b149477453998b1e14b29a9d353035935661de8d5897a71ef45e950e18e3243829cbc58121494e564738b3ea72721bc9c8c8e30ed14e3e3888715166d4e362108680a28701548a1538b8d122b8a772c5891dc94e262c090aa9aa31c8c3588d50a6ff1acc9b6c82b117e4ad2995c2a10d0542be8578670a64322fc39f531984760f82985c35b06513e3e3898dba9e1b040c0a749e58b122792784c42309913ba67738f090c563c326afc3bd1abd36ee32a8dba9dcb180457145258b023b94313862d1f1e14947744ee59dca3fac3148f8ca6072c541e08a3ea3fb163c2c18b409e17230495a4ee58a4a3c2c3148ee4810b0cc40424cf9846a33e263ec2a318f9090610b824084ab086c12a4bb982022ee28fbc4e51fdd21163568844a3731ca43474825877e20927c8c0571f21459e3959166a35713748fe50bb81ae46e2692c2211a491d9619b87648d3313a434c45cb865e172a46ec3c1217500ce01988dc81f303e498c45c9843a1722676c22119d9464611591f6913b016444e518b8bde36c289cc5ed26fd43262f4936c9b1f08c4995488da4ae4c823e5c5f926050f3e11983ce8f7b1ab48ab47b1869246aa3d7c5ed1b1d1eb63b8888c80cf1d3401180bd05f2008405d90c92272017402d87af0f5a03ec03087bd004a1d2c05f84950f82134c985805f0f620cbc03387cb0c46150c10c803f231646448cd47a584621e92978c5a125e1169e3b885a69a0708c46815037868240da9bcd379270602629c3c25707cd4e16248848f0a1e0fdc29f5383803a007c9c0c2f3018a123a9bfc1cf0bc14df60e785df26f71c341dd5379816e02e4179802b091d4dde278862ea6eb) (ReplayFast.packedGroup 6 0x1b3c3648d4b092a0f4c1a48405291a0ed2623c7172706201c4148289110a21c43de86732742316c32893a906f1257e38b8ad30786311c2f6937d12be4e02623c473183220a42ff902110e21734372876692bf17e44af81cf26fa121ca1585df0e1a0edc843801d27da2fde1ea91a494f74a4c6334a758e121a8a12aceaf298e09541fb840901021c5c23992c1092629ec62384730e2e531c62b8121286229d253dcae914f650ec5fb52c188420952241c4930bda4e049be42559d5e531c040871708e609545d38483188e4b0453ad41f298e1c5c2398807105e217c4298a7502424cd48aa8b7b25fe2b7428a93aa94eb20bc43d8a8714c61dcc278874114ea4dae2c186010c5d4cd657a8c0525ff13c404184a2a583163ca63871726da201c358909f10be295409085290dda0e0c143867f0cb62ec2623cad317c629b4278808326d516ee8db846a890702047578255174e17ac36084830e9a43845da4483a98e2e242c786c10e2e4db4a1a86b102424f5c54142559d5e0204239908304aa124424980b909ca00a400f8095029e16ec62384828b7730845748a7b17ee04840418e9684ab1b045d39083298e16ec12a8b9f0e2e11cc9dc425584aa4abc36445bba98e11cc2dd4eaf81023abc7d9c5ed26fa4e0436094549d5f02042399083174e3abc7d9849109ca120e38b8255299e20a49e3902110e21dcc9df93a118b61d0424193ae84ab1c5c56982550786460a12acc2f277e09527d9cba70e361d3436085f90ec611cc3b98c2f28fa317a12acc1904aa30aa757c081174e311e2398737171251f45cf4bfd87862b4c9ee8ae48b7716ec4f0c58f171116ee38b880711821b0439b92c327ae30aca3e8c5a894b1d34016836d2669020604090c9298e17a438e871708e62ff44f084a50b76102420f86c7105e214c2508c471809315e4658a62988f1dcc96245bb894a2ff404090c9298e17a428785df03621c5c239853f0a7204542dd80810a1e2ff49608bb4894b2ff404090c9298e17a428785df036212924f0c425010243242f4850f0bbe2ff462394c703621c5c239853f0a72045462b85bb905e1f5c429887b1d5e07c411e85bb2932532457a45bb980a16ec4f04eaf8b02298c54384f10b4218bc3008a7498af020428785e92192177c5fe8c57188d322630090bc98af143c2f485390d82160429f8115298e06c438b882f0fae21ec62b81f500fa1324277862f0c0232b49608c4a98af4b045434c47a98e06c42f4850f094b1c5c2398c6b258212925fec081219217a42878473188e2e9c62b8409083e531c38b8807110a232c5fe8ac70d664bfa62bd4c70e2e14e42c0838f26da1acc2dc8a0e988f109404085e90a1e0e3ca0589c69887068c1f24bf3852a36b2040c74d08e6420c9e48081188e124424980b909b21394015801f08060fdc15880990d8e322475793e1280a310c5728c5717e630dc14484f10c023eca621c717299a14246215405878a0f0c87085f71459310e6218add28ee2faa644c71718a22ba463583c31911311e20f8c469f9b1c5ca6688070dd214244428c4315ba0a243394c478bea4f240408ba7188e14fc7e692c118bd403611e927a9f9b045423992c10e2e2bd463783c30512201c414909f10e252bc1c14c4788e62e7c2818717299e5332040c081085625de1fb84928103420c23994052822124424980c509961364272802b08061c5c0408c5f15ca4efc9f083c318b630dc285c8290e5218048b1408185e61c5c04083c3158e13c42ff900c810320a48108871203202049df93e1188e09562ff93ae810320bc429882910e22bd44bb8c0509e217fc9538d8709463f34372850b0102020c12a9186a823501436090830e2e504462f8ae5255e0f0c62d88290e5240843b38601186e14349f054118bea504429f8539022a52e41e194b6a97316dc57a54b78e2e20a44388807213e1b0423992a70dda0e0c14394b71b5950463609102a80b420c38b847318a22ba463583c3280a124c2018c89a7c230fc284882f0c0e3222a02cc5121061b049578c671056237c88193af27c250129e4d3c907ee107c24953c9974e52e4239838f28224f24248849309b200ac00f82b1175a2dec5568b9f28ef0a242789476a7931c5c2fa853f0a724f241e283c3145a04dc4d053c98b024f242c0882f10f24064656937f1885504638b85030a1a5044a67c3c31559504623994cd28224f22a66c82f10f24a9aa5ccba70e2e11cc9f4838f16f62ab45cf89c709e20f0c417885310f2128c80c8083172a419452a53e98d8210ac9f494b70cf54fa621586c127d21c2438685110a261a0444b8495018613640ed94b9052a4072a5bc5f5085614fc36093e90e16197c2029087092a040c06184d9296e076a7d8c1650afd3abe62f8af518de30141448fb10bfe3abc7d954cb847a07c2a64c5bb1341531e1e283c3145912965fb8a7b094a2ba2a51c3c30512528a619c5ff18654f862d093e0a98b180493454c38cae31b2a60c6eb070552fe1e18a2ea97b038c04a54bb8c0e17fc62054b98bea023c21684c8a96f17d46b7802d07ee1324a5ac1fd0a7d421e1dd9087076d52ce1c789c2a9630f141e18a28a95f1bb495354ada0661cfaa4bc6ed292d52ae0d894a987960ee2a53c6071875529638583b4a947201ca4bd09f110a0e0ca4b8672a9330f1ca4c54a1871e))) (q (ReplayFast.packedGroup 6 0x4bc4949453254e0f4c5f9871b0e9a1c3c33f8735052a00b42238407092248b426c8bfca54f050409783b703f2516c9534b2196862cec5908b51188f11e4623547d88f21afaa29c05b00c202cc05f9452a8ef111c35386a1080e0b04916545b8cbe197432d8bf320d6114402d945a92531c24494867f0362225a9e1d43b135e163459d5395a18e4fc2494d2e30e1a1c2437f85030102050c09b941128ee4f0ca1d9395125219fa9cad477272a0f2c1db81f9254f4a9c33d543b8b2a16244d552e3a82217dc29f870d285606c41c492e2a857421c103820b003a095c04c52e3810217dc2a0853f0e12140c2c094110cf619fca15947727861bfc2c08929a58650ec9718928a8ef2d0c59d8b2116a251dc23c8607231950ae45f88c710e621eca3b939528560f2c27893870c6a08ec106547796862c848148b50a8d308ec1a783e0a8572c9ca158b1ea8b702cca29c50108d550ee14a82a7203950d61148206a8630c7c1f45395917a408445f8873272a50ac4738b38a85748148148b1ca7872d6c5a58b2908f24f0a9f8cb5b16962ca423c93f0a82317dc36094110cf61a0c385865d112e07f49f054118d8217dc98b540fa33a0692a05d3fd076d501e4d1858b15bd50169fe802d27ff072c84353fd86da0dbc01653eda10612449fe857ea7d317f481f53e1a80e131a19cc33905e54f5e153867ea6c31c9c5c740818bee020428790c9039e178c2718fcd0c424f5c9b053dd89e24c629ebc42b26f30fdc2474081884a020298ac71b0e9a0db432f870e8103020430c92f18a1a17dc9b050ff88f24ada853c50d26c12b0e2fe93f920310206212808093274c5495a496f8cae464c8f64081932602044b6c3c3154902064c9896d15861c5c040896f1927180439589dba3061d9a4b7c5f70e2e2e848538be709e22084414878d20421b6c1a7877321fd020604085f70d82131c04789db12de3f0c9bc496f92de4de24edc0810d8217dc263808f0c0219ec5f9896f25e2258a4c9c96d158602042ff89db0786324c4c992b708f22a7a4c9c6c1132621fc43e88a120421d9c3b686e307961aec33d82d92949324e1e18af518af16dc3f849db8bfe1c5c4108829105e21bc810887110f6264c4ed87670eda1b8c600c6e507961aec2e78ac185b251a24edc717105e21ec41490210bfe17dc9d789db09e218cc3178581032214e42a086ff026e324a4edcc0518ae30024c9c5f70d82425426384ef0c5e160429c85410e121c340fe88971b5925b6561896d1326276c1e18ac109e24f2456b9065071e26629e4c6010b124c664668d7a93b71c5c6c487230e2e18041c789db09e22084414878d20421b5c36d87690e7a0d3c1e593191d49276e5f3906513b54efe1c78a0093274eac1e193bf256e11e49dc838f13254efea6793aaa77317dc09b85b90a814e1e3ac804901320c7c9c3537d8e461ac4849496d81022b0c2fb86c1212a131c277808f26fa4ee44b688ab204235ec1c78601137e41945c6496da07219ec32d896d17e54ee62ff93ab07860df41c78991026e3c4a9d5c5ff27531c5c6c4cd8910514de65f9867a98af1cbc95787590e852b0e5618b9897e717dc384865f0cba503c29f4ac3884a2e9c5f980810bee4de49d483c315d62b0c853847918ad4ea638b85f7104220a4437902110e240d45fc90a717d24e0e3039362a06b11e481a82550d720b641e586e9077206c481453798d8217dc263938103fa4de29c0c67b28a61a0a9beceaf0d914de6360931697e710945f9933587862a9a960c5030a712fce040871717e6174e410882910de40844388b7508f2174a953c75907c92fce2fb86c1098e023c1c78943138204dc29f870917e6407292dc6071af5429e28685a10a7140e635886d6810302042718d8f0c3e3f360608237214102061b980809d5f1b049eb4aed8e361b0482040819d5e2bb48648081154a11cc95b4eaf810243241e185f70e2e11cc410874f10de205c9f486b909261944375840307ee14fc08a8383050e19fa35fc82910e2208443785ff1b0e4a9c0d886e90dca1afc8c38d3d85b252a262dc6c1085619ea576caed154d315e56c8c478a12181c8c685cc97fb11ac5fbc2c70d492bb6864808107861c5c41488712042208443784730ba7174c5cc4a83871e27022e9c6bd04aa1ae416c83cb0dd20ee4241c1b10ba50de6395876884ab1ae4371876881032ab4040825509062e245d394c70e2e0de45d68289100e531c84f888510be1ef45418121070645543768b950a522ec428a844d28b52a0e5419293150e1acca3f4379810209542418b89174e531c239837895cb17b4105820726f2121c69e4ac78e2e201c410909f0f420e0c188807d24b5257e08a89198476081a241c25501022e9c4af89190906100c1fb8d9b09222fdc26c83c315da2b1c57284f1081617fc7f54bf784aa11cc6239383081640e248cc081174e257c3a685f918ae0f0c48c8bfd039e4df424385df21321c345fb83b697fb0f0c2fc847317fa2bd487090a70962045408f932504a6268262bc5f90102315c0e7937d2856121c2ef870d076e421c1a1801d00464fb465e4c5788e6020412a8ba712be1c5c1bc93b915c90de638b9383100e20a4144888510e21ef49d08c5b25260de2623c25518ae311c5724c578e2e11cca398fcd0b02163c9ff93c6988f420c2398c4709ca) (q (ReplayFast.packedGroup 6 0x118c169472f8ee61d040d8896f0e5e11e46c3472f980e180493e93af0e5e305a4b7c7730e8206c4a5c8abd24fa1c04397896e957b1caca2c496f92de30d235fc08106e60d442d7877315da2dec3b98aed29a61dcc3a08aed25261afc0d88b6f0e2e20a48108abd17ce2fc4814c601275d2af638b8829204217fc55e8d898e421d9a35fd4d30e2e20a442a86bf28924eaa35fc717105e21e441588df0d7d2fa643d88b497c3531c5eec04b04152c6e2c087410b822dec5c485070a52047c4fc85fd26ed1afe35f85ff242e11e49d78be0957b1c5c403885f0a0e17fc55e87590ec242942c0852912be49ea55ecabd27012b4623c92a0923310a433f45afa66a020421785af15a21c5c415882f1052237c43c8855163640d45cc8c210bf6246258dc42f0ee62bb45ba4ad18e2e2ba41e1882b11be49f4380872f076e319c1e591ec92331d9c3b686e3079624624eec7010e8524a636089288b5f10bc04081cf0ee62bb45d38ad1266a06c45cc8717105e21e4403885f0ee6141c81485cf0c0e2fa439885af272e2772568c717159a0f0c415882f1052237c43c885515a1277628390290a52047c4ee4ad1982640d45ee4abd88124e24a39493f915a22ac45090210ece1db43719192923f108425f442f86a22c2455e80810ba6073c2178351293217b461085fb15a2163c6bd88e510f618c4317823b09e2081c104891f127e011c3ac943095a317ec58d84f126fa4f24599937b16552af65808351885e02042e98c210bf62af45d4835108ef0f0c55743518e2e0e5c5da882910aa20ac46f88ad16fa2544557895509e218cc3b687670db6085437183511a3611dc35c4abd8102174c0e78c210bf610bca4c8d8927520f0c55e858f27ba2a7a55ec5fb157a13c49e4937d15962b449bdc615089a4dea6c4d3351b114dee39990d69b13174c0408717184217ec6c451699056237c3b64fb389c6123a610c1cf0bda3ecc2f04b1f8bf644e2492c5fb1af52466a3783b88ba710bc04085d312322c7c5968b431696163c27893c9167247345a3865b0e6611343539423212e0d2436784eb124a030c1dd937b0e1a0dbc61049258cb61134a1184eb0e66071c0e591690e66196c22686a7124a1c6c3a683af0e1e145c15f906b253a4f5a8e6d039239a4b0a48cc5d3123210bc9f8510d8cb6536248cc42f0ba602045809387272a43fc2c785070bfe2b8c6bd86b111be2394592885d10e621ec32d8529221a485c31881150ec206c448c539581022c6c23c93aca70f2cd459393950a0e163c278862f26fa21fc43e8b5910ba21cc810865b0a5246a4886921721620454204876103620f2c33f9387041545a61da870d0aea30862bf85ad02c9250608f9250927f52dc9c0836d06de4a722e9c42f0ba62e8449f83c315d625045644b73889a11ba4a0d0ff15e924fe49f8941176a16042838717105e21e4610808110522154417887917f2515423c903f036252542fd937b2975250649f8717105e20a442a902110f225045b98c2196fa11e49d04b73a06a2fe24a0d473105e21ec6358c05278e17fc8b4493f81021c5ca688c228ba710bc2e9896d17320e5c610858f0e2e20bc414882110f640843c68b73127e250439184f11d4a18bc3b486db042a180c06c8d1aa8df0b6435d53aba9ae2fc2610c0811701174e2178c210ba64eaca6994cf08f251ba9d5d3ab0ba5536e32d867ea99b10242948115299a06c490b54d9889a508a2e9d3350ba54deea4c844d0e661a9c2ba909726f5174e5d387170ba5535e905865723253086a6b8c21010243fc5c454d79842020438b8abd078620a481094d58e4617fc3b34c2181021c5c5668bdd078620bc41488792042215404090351841534e1e18a9ea9a330bca3e8be4a99b526444b90870d0200743b094c6a993141c2e7545597f25154629902918d5531e103820b01c20262a5cc507205152dea4c88970cf9485e2839216a95f0a9c34154a98cbe1974a0251118e4a2e1a6ccc65f052a1a02217c6c1085e24a6a4c9110885f1b046cc81cf085e24a4888442f8bf21b0400f808f085e4f82494c1cb038e073c32f865d20d624a4a025045832e4112a4cc70b0cbe421aa2acc530a0e308a6cccd99039e0204a2a8fcd0bf21b043108421293152964738b96a933137424384bea8ab1b04a2a9138a91b138c3104d998842366298ac505241d147e013851f26290bbe9fe83b4850b008c14282ef018d51de1298207233a06a2a2dc05d00b606aa6ccc6c101023abc6cc945b0b861cd4a3b805b18ed516e3608d990bf24f84a2d8eaf04a61cd4a3b931500b601740d281fd0cf61c2c84354778bf21b049f0945b011e4c54a02545b8e121c3428f86812823072c44b53f980b6017c16a4081884a02029cac5ff16911fd62fb81370fea44ec10553139696162459c4ac3958611e458352e3a40a17f49fc52a78bee16042a0813727862d4c5a0858b1369432632b86ba810317dc040850f2192073c29c85e31f9a138c2cf8620a1af1a9c35082c10d9d2ff60a18388810302042fb85b721ae14e43ac910297e718042ff8b38810317dc85380809253187c98940818102504497181370282050c9f893c312521c2ca29867b0eb22fcc358870b0e021c34582947727f92fce59093f1272a4ad41e588c710f60f9411d86350c6213c458f85fd163924a6a0892e30282) (ReplayFast.packedGroup 6 0x1dcc415880711be217c5cf93c707961ee46078941242627e23dcc82b11be4f1c1e5882910e21dcc902939303621ee48504f138e26208442b882b11be300463f8ad705124a4c3de8c3498ff18049b14ac5839e224438683b707961c4c49f882b11be239c5ca81cf0e2620a442a83bb05b248620ffc93f03fe2b145f992450e26276a60cc8df0ecd2b160ff9245127e02040e788910e1a0edc1dd908700460f541e587190ee617b496281cf0e261b1c84c91a5090e44e42fd918683ff1dcc38c808106ce43cc8408389039e07f40fc8287022a050c0ff83e907ca4b141a783cb275a4eac61b9133183124fe856893e8b4305942d09099018e0f4c1dc86bf958a0f8a2d0c731283e123c2bd801f0b421afa49fc081127e21cc572cb0307862aa24b6c08125c621cc3b988910dfe1c34287851d1e92073c8438023003a0edc1e983d507960eec2f687731252053411d90a515ca160489c85fb211521ce3b9808106ce43cc1c481b1039e050c0fc83e507962e6c61992e30ed6237c43994c9240a302a49fc081275218644b693ad127e3c4c8b08f590ee61c643638c7f0bee4b12845d13f0ed53d668ce8169004e0dbc843493f92da4eb449f8f13a99e2c1a49fd3a912da4eb430c80810bfe3f0c8b093d727ba31fc3b98f5925261b242ff85f91f6e0df4789814105620db48458275076a07e40fe83cb07d20d3c49f4c7f98fe4f761bd92450bfe1d9c46f88a124320c0c5444c7f8bfe3d6494986c91f6e0df478991ad009a31fa7acc5ff248a4a4c3648fb71eb21d9c46f88e510e621ec93e87f10e02160444b8631036205e490289aaa7af46740b4816b2132009c1b780c10186522a9d6c7730e3202041b390f321020e240d8828703fe050c0fc81fd258a0f941e593d7275a1b1a9ebc5ff278e237c43994c917114f1e4738b94a75b1dcc1f4834f07ca0f2c49fc5ff256e11cc3b6893f0db6237c2778889293a13024b6d3a9275a25b29dbc583284925b64b68afea75b4ea43b9871901020d9c8799081071207f4143811503fe050c0fc92c507ca0fa41e5834f275a4eae9d586c6a75b30dc8af8c18a75719549d6876d127e237c36d8889114213bc9d553ad8c022e329d5d1dd0d72102423984c0a7531dcc38c8081039e17b444892c50e1a143c1dd83b7210e008c36383d507960b640e790f30bda42648d28487227217ec9d094cf229b2cfc59a895fa29a257c89953a1a43243e43b65179a2f21aea15bc82910e220ac46f872b11ce481415b83cb03624eda901c58b240640629cdc50927d14e5e2ff83b507760f2c0d89187272b1b942e75393a40a52ac473538d89e23a929c3c5ff0e2a20ac9c388df22f13006389882b1052237c43888550bfe19543b68c010ecd4e261439080a70f17fc415882911be21c442a876d242e1aec560c3cb158142be32a86d905fe0c248579218a38f471c90c5363a6c62e329c0c72b25d34ba4318503ba0764812971c72b17212b1e1448ac6a48b1cac57e49f18bfe18044f85235a726486632a86ba86230a24188880324a548263a69209210d22462f681cf1b36178c7e6948c9007200c44850f18266023c10550cf896208226c8c8210caa48d26c3c1cf21e1351620f93b8999713d466548779a8a21dc35c42e980c20ba2610c5f7039e491260bd443100d2fa614387e897c711e420591a9273621840d8886f28be0eea593c71328c92c8638994169253081c104804702991cbe83d809901be11aa28fc02b0a3d10be282928a86a302e4310408186a2073c4948b2106a20204610842f039e52642f6871b0e9a2c9c398920d0a2a185438785e306de1cba593c5ed0ee6073c7e6862109c6178c37f8742964343d41a84b1b8d824e32576cbe90c5d2b0e06185008ba711cc867435186a21cdc9c0435186a22c842e9937b16a1174e5908ac315da1dcc2e9897916352b0e5908ac30ba60d9c62f85ff010230bc60284f1224a285c2c88c171b212b0e040835115862d2460c83670ee61d041c48c37022a457a561c08106a22f8c5938b3509e21dcc8b0874113662cfc2c88ac297c70d9c0408d8717c613c43b9874121021fc460788970b0206c49714d8786ce141c84083890fe2225c08a858103624862590cb2106a24dec57f4b219b0e2c849c385d312e22c6a9c3c77315d92c866c3938106a24dec3b987411641361e6c38aed0ee64e026c3cd872703174c9bdc367219916be2d792509b0f0d440408d87256e11e457c4d878ee60d9c3a1908107121fc4390889703f216040d883e5079617fc3b588df10e6305c6c3847916dd4dae2718490a5430a9433f519389b2124258dc3670d8252dc0e58b1b295219ec33e841b05352fc62ff850706ce163c5f8887511c2485c85881b107964d5a5f8c85f17e140d62398409097d305e283885d10e653342934bf18b5e14a25f3c8710b9d2c6e09f82af071516be08a838886a302041b983510ee62bb42d781cf0bda5124843942b003a009c8b0814c8e5f123c00f86bf829a531a2d7c72f07862ab439783c30d7e0dcc2d790ff15491cbe35f808106e60d442d7872f0ee62bb438b882b100e21fc42f8be7163630625f3c717100e217c415887f0ee61d045768be716372c6c3f84be7986e13c49b5472f8d7e02041b983510b5e1c5c414902110e22154397949924fa1fc43808897210e0eec33f827b12df)))) (q (q (ReplayFast.packedGroup 6 0x16bc1ba8b3518d62cfc8328a08967f16bc23b8b3506ea1c4c61f8ae907862684628860712812cd61ba8b3f20ca2cd423b8a830b5d2cfe59a847706ea16bc55382890d664d842fb8a7b1506160409b9476966b11dc0ff8ba8963f46049d74ae18e661c3c56ec66126652506284882f281221e41e593c10b9d0dd623b8ba706ea0a142d78477166a2a9a1bacadd0caa0a142d784770e261c8c5c183751282141ca3a4941a15e2b821bac37306ea0df44a0850724cd2b7614281cf07760b641db83cb0bda426255fc663057e1a9a2d7c4770b5e2c024d0c283163d16be5fe8477174e268423b8a951e9216ba4d0c5af08ee26848928f49159a164c4cd49a18b5e1c8c84082871ac5266620492c090d7106429f45af88ee07fc2d78b528aa321ac2a845af97fa0a1223bc477133216bc5a485890b2a163c55f85ff167e2b744d0906515a52cfe391871305120f0c8c38807105e0f2c4428879076e06c42e786e90e7a19c255fc4771692163c2ca85af13322cd43fa899120ca2a823fac5ff0b2a16242e2871316a218644cb93b9026e351420487f5082a2afc24981b108f251f47ac83811e0d2cd6389913e94031c4c1e1937e93670e3c4c845af88ee16bc5a485890b2a163c5008b3f1366419459a4a0188ee16bc5a485890b2a163c7a48a00963b16242c085c5214250ec95386190bee094c09b8d45082a109c1068b1d092641ec23c8f991ffd305e16c88a124312d264cc8477158f17fc9ba4a0195222a3c832898e933311dc3898ac705062d248328c1721e616544cc8a01227f1cf4a3250f3982e2d245639065050611dc9df8c17158e0a0c89f8476982f16bc563828315fd2d26563828308ee2d242c78b8096932b1c1418b9f08ee1c8c2d78ac716920a0c8794b4985062cb42c78283169219548e383b505b2425c60b92b5117e228435d4c178d5e2d1c3998c16a38f0f2c35990c6958f11dc2d781ff158e2c7c878914d0b122e328a6cb9f227f1c8c879d0af154943c69898bf326e92b1e23b85af158e2bfc5cf8aa5180f301c85ac723215f0a246b1c6b314f52b1e23b85af039e0edc1dd8d63158e361e2c4858f16fd2b1e5638aad0bda0b641e581cf21312b1e16c8ac69ac7073c2f682d9079607fc8a68d871ac642862c491fd165542666b18d87917e22f445090211a9a42c423985fb0bc1301e2c4858f180d2d462c4858f15952b1e1e182890bda073c3898ac7100e1bac44286b30ce111de2d781ff050a361c23b871d0a1a17dc38985ff16122d440d88aaf05120f0c403882f10f242642e74b518e260edc1dd920907960b64390876b230e237c1e188a124322bd223bcd8703fe16bc23b81b116122d445cb44778e260edc1e594a511be20ac23b8b0896a317145a850998dd2525a6c3c1ff1b0e2e84141c1cf112e421c1dd90970505361e14281ff17422c7e28788908b5f2ff414285af17e2361c58f8b9e9eb3477423c888710e217426dfc59f1b692fa614982a300592c7e2c787230d662fa22d7cb89050a1acc58f85950b5d2c7e89289ba8b5f1c8c9c48a7a850b0a140ff8081175d0a160ff8ba90b5e07fc5574283839e0eec141802b076e0f542f687af0a2a18542f182852132123a2d7cf590b5e2c7c1b081ff0e2636fc1e182890e9e205c1c1811f21422ed41e193871741428614483c30e261d3c40b8383022a073c2f6820704a6272258fc5af03fe2c7c5da81ff0e2636fc1e1882910e2428416c93971741428638983c31b2136fe0ff8b089b7716b46df4b1f976a073c1dd82d9076e0f2c2f6871316120f0c4158ac71b76237c3738473163e1daa43ac44d08cd16be7ac85af0fd20d9c44b81b103fe43d46298c6b0caa2bac4b88877180211cc23c86ad05260a8c5fc8c69071250142fc81fd0cc2111c20984c1080e13d437f90d68b5f07fc7ac8367224a42843f488970362485c43a885f0b5e2722850c1ff21ea2e8284dc40b285e3d9280cc8e111cd3d660ff8b8a9e931acc6004f1380e611b263fd471117d30c61b3889707760e2c16c8115238d2fa65f48a7a982f113484d86a498031c4c600882b1052505c45688550db20bf490c4c01a15e22b444488a124a60c0c90c4b518e2611dc4178879240a2e82562c713182d29ee39f903324a525b62c9858513e521a6434855086f3223c7b241ff810207fc1bc8ba2927f49c4455437983fe0de4574893f16a20f0c14487131042215c3de8a7a927f0de40ff83670ee642b48798c3f071206c40e781f918a20f941e5893e8b4311343524379a15a16840ff8379173225b43898b8f105240849c1496da66a2c024a0cb4307862b821bcc5a10ee607fc1b390b521e60e240d88115028607e41f283cb06f22e3c49fc72b0a12181c8e1876a86f330c41bc89fd1826237c42e92468f73009c9ff437986f230c22d0c7190e9a073c2f687b90e621ebc28a92090bf6185430b86ab06ce0dbc7e18773241a1682439c5ed039e122487893fc8f7317b40e7871901021dcc96288910d8e1c3484c83b70776421c1e583d507a60b6401180c7090e44e42fd93a0856f22143de427f8ee609fa0ffd0ad010224fc0ff8873056e2c0c38b92e31866276a15bc96d03ff24fc0ff8ac50f7217dc4a08b9f172a1c4c41488711056237c9029019272606c415b82d90dd62b1c556494198022e34389882b11be31fa3dccf130e26) (q (ReplayFast.packedGroup 6 0x9241034da58bee4074016812f0a75365e04992649ac704d41c64c138e2e357a4fec729176526ae4d68607135527ce6048607182527c64f889fd0c0e27ca68bc0591a2d351e2f68d0b8392178a683c105020e1c3a4f0c72313c1094612893ee99af1c544674cbd8bf2341a63fc75b040d31462f685dc987f042c2bd4c3b81160822618c51d0bbd305e1e98cbc97fb17cc6a34be78032009402d8061086611b212cc0810be609642c0877521d92f8e273846e93db27b42c2859313f12b2e56585850b26265a565cacb0b1a26524f6cc0f0b1a27b2563d101158d2d6e222846e8f73355c6ad44f795aa2b7c2c389a284b31d3404085f304b21c743ba87630d8e02042d8874d010217cc38e87750ec6096c3278649096a12e43dc85390412143c28684f696a715ec66b8574967f46741034b318c0e40fa563c5f3083e13ec3a285410a222b1c3ac84c9097e08048318646958f17cc32786450402418c2604861839e178a27bc5f30eb213dc2f9886103f21922562c701214925e632a86b8912313ec234487588f22fb2430c541096a191212cc0810eea096c12c86b3218e0de41e58d0a8feb11342d2846c8ee3169443a46ef97d242021bcd1d12569096612c83790df202042f9874d0dde1b1c6a346ef810217cc377825b0eea169493946ef86ce1be41b0870d010217cc3a6825b0eea1d8c5848b8b0ee21bbc57a8c4b0786513c1cc8a168ddf02043ba825b0e2617cc32a89e110c21fd43bd86ef10b621e42948115264a081c25c81b124864dba430cae7158e30e23b8c1cf219e178a334c3af07c90de604087011121096638980810be61d3412c886106f22cc43b88669180a317c20591a910be1dd457a86c71b4a201c1e18b5a8cd3020412c886106f22cc43b8877504b61c4c2f9874d0b4a192436385fb1b4a25e40d88ac50a0e2f8c2e78ac90cd22ca2562cae717ea2d2c1e1828915891dc612c886106f2020459885f30e9a30bc5f28c1b08f21dc43ba85a509f21b1c2488daf0ec52cc630587ae90c309644308080928322249d9486189f61dc63ba825b0be6365a1bcc5a70101096612c8771166225041bc8c4b180a317c282840b0c0e149c42d88710b9e06c44bc437990c22df45f1840b15ce30e41bc8b4a90c32df45f1840b18721414293886110ae4e247b24941810209643ba825b0be6073c4a04b318ee22e2a4bcc0810eea096c2f98941a10e0eec104801d23e60fa21bcc50505120de23b8c7ad010109663b882588f73071c7e64259976a02043ba825b0f721c4c2f982590fea25e456f8c1109f64dbc32785fb0b7e25045a08929078606c4572cbe71051250661889e1036225024bcc72b12f12b1e1e18505241e513c2048a0309f6282603985bf08e1096612c8ba09007200c18949e18e562e5a3b8c0810be61dc24d0d3650db113de31184f70c9d25e630389790ece06c446f8c17077525e639586070a1225068e187668ee3096c3b885bd24e5240605c862284b3073c1db83d307aa0962448c77120bd096604081cf210e096401180c7090e183489c439989f60e62439c50729091fd6283850918210a163568c00850717dc29d41ff940a163461d4081850a07fc0408ba283ff02041428bad0fea21cc832808105060d9c0ff828512bd21ce040828306ce0a144bc808103fe0a144f08081050a07fc14183670fea1ebc2fd870d0bda073c2f1871112be251c5728873119e13c45bb47f581020a0c1b3870d03fe0a1444887f50bee1c445cd8b9112be04dc129820715ca06c481d47f5850a0204141870d11220d9c4bc42838fea020414181ff050a2404832895e92031fd40408283134207fc14289408feb2ff414143758b122402141c7f505060a14040837512f127862c78b8492f32e6c5c28aa916060f0c9c3495fa9662c0a1bac7f505060dd23fac28501021fd40ff895f128330cc3888b9b16062aa45c883c31281257e3fa837581020a141ba81fe8feb020414281ff0fea073c2f68891076e140c1e590f512be25e41e18acf15b64f2c80c4979a30a18045c8495f9662257c59e49018b2a27d23fad44708ef16246054375970a2fc45cd41ff81020a140ff8bae850b11dc5d387f5050a17dc23b837506c21c345048aa68feb11dc1ba836716010a16142847706ea0d843fa8aa70caa1c4c14483c328ca20bc4108829100e2e0c39c886310ae1dec84f852328891fd6142847706ea0d9c7a48a9488ef0dd41b7836d0e1a07fc23b89e10bee1fd42c0853b0a7204dc0a089790b2a105448093fc92f325e489147f588ee1fd4563847703fe2ed258ec13724c1278623b828513c211dc14287f5158f280455647f586ea11dc3fa49b398fe4ad23fac367160d11de1ba83610e1a11dc3fa8ac7163a2cfc83289b2963b11dc58e858f1e922a8258ecac7163a11dc85a8b52958f0dd41b38ac71511301e9b593ec96930e3c4dd4b1d839e17b41ba870d0bc611cc3fa87af0bf611dc32a9482958f3d2423b47f588ee0dd41b0870d11222c745a48b3f180e1fd45634c0795ae16248a64b49963a0dd4386889108ee2d245a88b53958e2a925a4c713180e519439e8ac6963b0dd41b3870d11222fcc23b81ff21e22c749ba4b3f8bee282259ac44f0d41282632a8713294516be04c820888ef07fc55781ff0e260dd41b083670caa0a143868b090bee528a1bac1ff08ee) (ReplayFast.packedGroup 6 0xf2c4569298a74f4dd43b450bf868e42fa9bfc7230ed14dd61e59374a6c70efc999535ba03a14e29acc4d104464f3299cc85911c549e628c857aa40f47b48c087bca3f34a4c872c7cd059d437e06e84d121c93fde32a885710de4dfc33849a18e460f941e5876911c61e344d04fc3a76a1ae27d0c051215d09263ad813720ca0922256c4ad21bd36463898d909dbb0cbc9ad4e5da166149a6c4c2eb010133be11281d8990b1264996496b89ae32aa0c4c0eb00b608dc0c4495789a60fcc21c492b8432056248dc221190918ce278863292070f640d248f78bd24ce247ac41f08d121f63c594528fab109436192ae84df1e649194065927609bc03287d512361c9c4a1858100ba016c49593c7034a08ec97447d5927609bc032891b1286045438893c703461f541e583e106b624541e185b924f224d23ead1330b7224d2137c93b12a625844a141bd850e0b4a032c0bf01761884491894300ba016c03281ab037a09bc3ea8903275a3f0a3eac58b12c909be855896a837b017402d81ab037a23d42ca8964837b017402d81ab00c2017c2c48965275a39747fb8fbd1ea63b749c5935880cb008400c8065029a053c02e805b274d019649d806512c63f0c05f80bb0c42254c72e89430176018402f805d004200642c48ff71f7a3d4c9c581bd03c6051c0ed816f1ee21fdc3e28ab319220ae4050800511a906f64a1858900be3ef402e8f5300c23fdc9c5891b1cba3f0ca0080bd0176008400c802304de051c0ed816f1ee2086407d87f70f7e1f148758ab3037a45ec1cb8fcf0b960bc41ad8fda84df250c2c4805d1ea6397409b826f02ee084c8fc8003100109be4a1858900be3ef402e8f5300c23fdc2a68e5d1f4207e41008f711d8e032c137838f11ed09be2c4872b240e18c4269887d204209bc677876a80cb02fc05d8621276624ec48d89432752397428785e90bbe06c408a805d00b6008400c858900ca078c1e28147035a08ec0f887d50c61019628785e90bbe01944ab890680cb01747a980210032051c0fc81fd1f423b1c0bb821300c9359614382cc92af17dc6b2492392461bfc4ab85b92755255e4ab93c71235248e49193bf1236250c4ab893512760e3c4779363225636229e5c06100be1a92902c1b724092c762fb8b1ca78f0e3c47753c186c60ef41d353bf92464ece49d860112854e8e2dc9056a70713c4498536380ba016c8aa811502420694129890692c318047e1495792864e8c9d98923270625ac4b0850512ae018402d8d8911be239442e887b0a4e4d8c31753b39246250c4958fc292c7250c30085ff12c54eb630088f4a75702fc059806100b61d14280846ea747248c4a193a327533f0c4a953a398ae4e0e300896a9257180449d49238e62254c491873128021ccc48d80bf00ba016c1c7894b11de168c83281ad237e241c83683c521fa102421289470ca61abc91c49238e62250c02e805b004200649d193831256248c2c793a911d605344b253a980ba016c9d0c02100324e829c1d3a32752017402d9383035a23ba9c1c05d00b6008400c938311dd4ea61c7873112a54e9e12981aca7471cc44a9891b071e16b447753a1835a4e0e9c181aaa73b40849d75397878e419a9c9c2a505a54dbe2dc936ea71f0d8c3bd53878bd217729c1c253029d1e3e3c7873ea6ff486414382d906454dd61a783e2a6df109487e52f987da4be29b1c40909de11aa4b8c425255d255e2a1895712c2160c4b8534f8ee64e9a422c729108932f60498cbc90c317b4430532b8eea4dba8d4c6c3265536b63608daca1eb179c87a4c318bda30c289ec6c3235143f62f490fc96af1c5c5ab50db80aa44f268dc77521b5130e10a8d1a8983130c3b084c08fc7056c3f1934ea00301dc80053618c5e44d43b55335889a16b423753338e2620aa1aec35d06ae031a989c5ef26e14b8e08d8d7ea58316c432452a78e4e163439f529b8cf6527c94e527386d60e22933c0ef238949862da9346a48b0f044155243867e47a290bc5b52895236e46d92b4a4271bfc380811281bf037c04c40cf8cba107433d4085819e02128e3c5ed238d0816a078204a41b16a498251fd8d361c3a8f9c25b1a314746283852aa38f31442f18d0d0462031a8e1c25707d146b60b181aca353197c14c867ca29b08940f0513f841a082408191aca273013c0a64f07a9763c1c6295125805a072ca0551238a2e101a88ec1610225357e16f8d5ea1eb182c88b4243a80e2baa092c24302491ece88e87b29f8f04dc94d4fad883a144429f4fa98e664e7275cc237076d3ab67568fc71d720c147d64eb386023b2a756cead05fa0c2c7594ead9d5a0c047d44c31839a30c21d2c2df074943ce1e590c6a1e308b40b350ed84ea0bda4b2c965030e05d470450cf845a04240b250b5845e078261cc1e1045e0f9243acc3910ea312a857c3f7005927362c789cc991b0ef46464d319a6200fa850c70d071127f64fe876a920302d448050998e2e4e3a835c70b0dfa4c1489283890aea08d40968164a0c752342f1505f8bda14740e6905f1f66178a82fc5ed18a2177c24781cd20d540fe0e485dea0770fd47ff5023821a1c3a2aac5550aba09e280cc12d00593ffe1b4836b00593f3639192b50796408a7ccc235035915662b285590e1d3d6628a8c509e0f180461c49f3a74627ca6d7c1650aed092630c86210392))) (q (q (ReplayFast.packedGroup 6 0x15842ab870e8acf159c2b6827c9bef37dc718817d1e5937de0c98df6a33f034c8cf53ab8d960b5a565cacb27554b1e96389c8a07f17b481f51d58bf212fa782c2c507c13bee8ea8efa893b533c782849d1d1d533e24f84991d1953360bb815ca993084c2a4815ca973014421954b7808e053a91cc04b0e361c7491c54ad809e053a91cc3f724710ea638d871d003a0ea2a55c79900d552a600984388bab08c42ea81dc9b032c045538289174517362838d810b993b5608781d89bd33b540b88de8a94b09841f049878842261aa51c4f10c69527628285850a51526621294da83cb141c08d852880eb079403a5497884a429aa4ac5ef0b62372a07bc0dd01ed35ce6b988dca91b0b1c236490d8e262432a45c7010e161a82a42d28f11bd129e04184a6a9071a2473053b18d864ec2a3ec70b0cfd4d7e380935ea8ef39fc3368e88979f179c2f1489d913a2f3c2e4546f8a2a17926c5c6c11b155196360867aa8bf04ac0b085a303551c162fa842b0e0a36b2975c0290a3634ec97585dca8b352b495f5455a8aa0bb41775455805a075ca055453890e18342ee5449864e038c04b54458cbe0a646d6543b88164afa9cac78d279d4de6315821704894dc63ab83e8a6b7282c27889e2a6271ef4348828705660b32987c4e907dd40ce81987bc969304845a452cf81ae03546be52c181ba0d4a925c25b0c91490e1ac83e2a47312bc21951c1896e330269bc0d112ae126c69b51838ca648e22bcc6f10dee08ac1138578a30318449675059983e16544f5504b8b1e164c5034ff794de047c5214ff58d5a30b27ddc165004e0b0a78fc6f10dee11242ba84dd08dd3c6e12981ae9dcf164c4fa4ee38ed246049294edb869e3fda2ebc4030bae1252769cd0700593ae699b85dc9ccb412c9904e5f85421b0c33e4e238bea10ac29c4e0989d6490a6f8c2311d7137960298de496b32a6458b82df16b1379602a80591c0536863b08208999f36849204cc78d6629fa2a8c72b0aa21daa06fc5f726b5010e02180de9893495c2f7859d141b013c29c49878d821a0a496c103020e177a47ec5f70a7d23ee356872921251aae11a84dd07c211d431d905904160f8c25687510d5523266248a150b0e30b2436c489080d2006344833711911b863998abf279a00b2065c0cb00d10956400886f0d72095437091829003238c41086df0ed11f6e2ff902110e24e543b3459b8bea15020f3c715105503e68038fbb0d123fd203ace911dc6079c7734039a87600e429b80f900ea14860bc818d03223822123c027028d07b607d815880eb200431281ed019a091c3ef879701f208ec3ba85ef007214dc327804f287601f403a8415084a114c66781ad0a42189412387df10da24b411d85ef22d61f6c3ba8649130e082411885210c4a24b411d87750bde193c27f8649198e23f447d8da5204a0cac6f2859b0d6228341ac82bf0d4a325c1f34de59c12396c732821309a6211a663c6b30d5a166c72d8de71cc9261e4c386b30fe22632496ce0d1cde3c7c72f48018bde1dd411d80390a6e193c3ddc4a926f1060e683814681f308ec01c877507ca1dd42f785370c9208d402e87750bde14dc327864907d20cf40dd403990020614066943b03da01f48f988010a42189401c8183047651143ba82470fbe1eec07c85b10bde193c324892d1c4637d20c1c625019a20040f68183048e1f7c3cb8cce900308ec3ba85ef26e21dd4a1d81ed00fa47cc11d94451bca17bc01892c1100208ec3ba86371c4624b476d8ed3031e331a400c21302ee20026f2d257047637c431b8e231bca114c6f64df18bde4b026f2cdf11bca05ec2a489829c47495c2f78637046a14ec2898166925b17bc4964da1a4960d4a496c6491a0614ea0f7c2151e3507b611d877507ca17bc3ba823b03da14dc324823707964c4c26e85fb03de078ca1d852109fe114c4968151182e1d248c28952925b08ec3ba864903ce0334312930f1b4224b47118df5031e333c8e0859a9b431dd402e8da0a61f1dd411d8649079617ec0f791849c4703340bd8e22a4930cf466d4f1f8a92165a711d30f0fbe1e5c4368ccf0b2e152470e4de787e6134c21d492d819a388c78f8031042605dc496824483db07b4297c5b1268d07b611d80cd2876511492b81ed03ce078c03e87750bde189429785130c92340c6f38ee30062063c91987990fc24c3c1229249041e059aa22c5b5035d4de626c9378a62708ec3ba9312a5d708c40ec4781846a05aa0b8c18504763b5497540f784d60bf43c0403981ee00e2092c02b0052511201cc21302e207b401c8125048951161b883f8a887084c65b8156a87717bc3ba823b08c2118c3275047846a411a878c10921e141f6022907ca86f01140a6542b98c230942c78c6ca84b13841fe845099e31a24678843aa82f34fc21d940f801e005445c540987ee3ecaa03c35b280b0f8ca00c7590645180e3018766a7ff04040b453f1846605aa9f7c60d286e177235fcc170d7e356a9f6c5df0bc6138c1fb8c1728154fa602882b08e870a9484087010e161d0c3ac867ca7bb3ffc016812907114f5e0399334a79b198422786a6a77f1acc9dac7131aba1b8c76253b3827a16e429e53ad8286415a565cacb1336163c4ca53ab95aa2bac2c889a2959716542c98acc89ef2b2c27b53a99af62ea24a0c94124a54a668ab92071112) (ReplayFast.packedGroup 6 0x5fc0c782271cf932160c68e7d044e2f2e0be8e7892d7153c21f48d58f2644bc67e48a59d2e3764069820f114a39fc01a88d5246639ec3c98795046244bc41b8e93299a055c2a1854f0a8e004c7458e910d3a1154a1284591d123a346428e8e91873764743833101a6229473f8ccf05f60bf4741827b05e522ee2298e88914b08ec782481f88aa3a22400c4e908a11aae119816c87a31a24696419f9d2e00d467887930f0a13942758e8d1d2632c44ab85450a9e3a4473c8685018600d467887990fc20cec7dd819f1cfa057606b818d26f1037636a8e94802f3a541e88e8b114a3a3c0ae828f058e39fc8e98e8900820f4474583ed1d2a229474782c900b24424743805b0b02037473c8227033a0594687816b01ea043473d854300ee1aac749857512d61ccc41e87cd002e09ac741415d88ca3a4206ec21f0a92057406e87c71d0a486c19d896b1a523a4a1e8c0e7051e0f4474b8349261d0f461e88e9309ce0a3c02d80e70456031c1f7c3491d2d0f4673c8e9707de1f1440f828f22123a1c74a82c91d0a0f44748818111750fbe14780e700b60d2427480c7044a468c5e5428f851e3a441f7843788ba3a2a1f7c28f1d22230c74984631d123a5c7408e9500b61a241f684d70876210c559917b1d060d141f78e79044e499c89643ef9d023a54344828f1d22118c74483ed11863a4c26b843b10862acc42090710572004448d428f9d2e3a0474a80e700b6474c74484371d1e137c1f78e8b07da0a3c74192bb068a3a1c6948e9309ae2002147ce811d2a0fbc74586891d2e10dc74791d31d12039c02d828f06960cfc7438e85223e33b48bd8e790fe6486c9aa854321e20b7473d4ced89e61fcc90d854926a90fbe21b9146851f3a04136833309be499c69483ef051d10de74b8e811d2a039c02d84371d1613a46768e83066609b496b80c707de08ac147c2251cf23a4c73d854724760a3a96bce971d2a0cfca7051d388c63a4474a846108ae3a3c21b8e8aa2971cf435a514788b63a3a88fc26d065e3a540b7911f0fde207445d5109868e08a4073805b1d2a44240638e8b1d2e137c896c8a51d1d442602d80e704520d1c06390bb89d23a5a811c4591d1d0f4610f833108ba376406a925d02fa3a048a3861d101a0f441a9839705f640dc741807922963fee26591d31d2d05762a4818102b933b627480e700b64aec1a28e87018e0fbc19b822b044a39e474991a317961f14559923b05752f2e67687e588ba3a4234dc6891d162f2c74b400d843e015400691712336469ca68400d801600347fd428f8382442496f40ab9d2a02e405a80b70156376407583f129c23a3a055c26b050e1a747458e950d0a032405c803500d234bc3c987951d1a02ac3f28e8505fa0a3ca3b86d507ee3a3c254848e815703c474780ab099e53b474540ab81da39f40788e8f019202e405a80350d0a01e46548ca725ae3a2c85d8cf10a861e643f094ef01563a5c34a869b204639e40bb854f1d2644b4310502382da042c81154ef80a622a44238e790422467473d52d781e23a3c01a8cf10d0a1e4c88a92d71d0253b634e8e96a5af09ac96b54eb82de05dc0b28e78a9d30d1c6548ca7004e043ca74870f0e660b0aa74c027068e1a5416154d380e20324a6954e78f0a1fb43e68e8b29cb1a1421f54e3a4ba3a02a6fc013002a056488481c0a9bb2104421907115660564a68c01103810fc602d83f0977710ec5dd9262a95301e419a9170a67b13cc74152cb899e13342688e8b1d1a3a4c74b94251c1253447424d93865e0ccc7428d931d0549060c4834b1d2d46861fc91a09187016c073846304563a2422e84651d163a3c1f684cf1d2a3a5c27580c706560d141a48e8311863a028a1c43b19c31a2474a418989ae062474940dd99c23a040c0914301ba02bc1988e871d2e255c21f8e8d0d0a1394641514380be210490d90710f3a53240ad815d1cfa000c04f821f044248cc7438e931bb2039c655cc971d2d03760c080dd1bb203549208793225e056c0ae8013015a10e206ec1811956133c06e8439001e450c73e84371d2932ae0c08e8f195602b426b815d0f8a207c1c988bb0e46424a655ccab08c23a22670c181065e09a4670933d0fde1fcc838921b2952056a452c8a529c133c606b8068914b10dc74884631d120fb426782cb1cfe33c41648e80886f039c02d94e3001e00541f98e8d1d2e537427288a50d1210dc740834907de031c73c822b1d26189c36a8e8529be1f1c39e818110621662452c0e700b6133c21f85430a92151473c8e93044e067487892cb1c12325c73d83491d0a3a1c10d8e8101ba2292a71ce9701ce133ca6e843b08721a242a485451d0239e47498349044e13ac96554e18daa3a12a6fc0e700b60cfc70480c707de3a4c1128e792346246aa6ec84315661b5474282cb1cfe0b24740933b07b23a1a2ebc4e30bad4c4603c9310a9b301e403d8e831d1a13648d24189899e062474752d588b63a2a671ce8f0d0a0cbc6718ca9194e32fc26784d11d163a5c74994d11cfa224c73c823525a9338e000800d19c54b5622692d48b97172c73c54d19d2a08ac273844d0c4218eca6854d7813e087c73c856f21e205bc0ce94d3a4c63762a68c6d51d1d4b560b692d502161a4aa67ce7902fe43ea796ce971a02325a718c08b041915b602681488ac3164c2ca8c1c8aaf)) (q (ReplayFast.packedGroup 6 0x1516014839708a60cac07a8005021a147408885191cf2125473d8e8d0da61a1434e8e8b113a188c749445386563a5c3678e8106663a0c195802705f23a5c2728e8d09d23a2c1f984eb1d260ccc74183371d0e02bc07a8397076239ec2e487cf22d6450a21bce97000a137c6c9428f83263a42120c40908e107a600281e906be35da0f4c4e9033e3a2a0bdc03502bb0b1473f407f89d20014008c33f07e1003e19f91c4801b1fcc88a921b0f2610ec003806a800b00147478315001a1344749800f0f623762007c07f1d161f940028e8f001a134474982351cf208ac73e823123460c54316817b288500360028e8f062a083c1478e7d001a3a1c119822f046e39e473d91a31d2618ac0bc800f1d22151c120815903d21f1c41885990b2e079c39190c4801f114c6ec807f086d00360028e8f062a05742298dd9001a0a3c73e807f1d16003c7408057041e0cdc05887e1002239e411a8e930c56091422e8ced1d2100460078e8100ae00147478315001a083c19b9171234e01fc74581c10022117486d80a782f63a42006c0051d1e0c5403f8e8b001e3a0403b80a71cf608b411782311cf23a1c749800d0a8e1f92229c28f1cfa0014747831508a601dc000800b1cf608b41178e791d0e05dc46b8cfc88a70014747831502ba003c740820f197e0cdc7438233045e114c73c8e7b0a4b234c931428f800a3a3c18a800f1d02083c14782270452376473c93a51d0d0c5606b80db0a49057634280c30182057215cc275062a0bca03fc0051d1e003c74084cf00fe39e411982271d0e39f419b80db057237641f6cce10ef10ae60028e8f099e01fc73c822d1cf601dc107800f1d02015c1138e7d01b608cc743833722e245ac11a8e93018603041f68e910a8a10fc342815d8da23a5a03fc0051d1e133c0078e8100ae083c03f8e9102ba39f406d82b90a9e3a4c11b82311d0e39ec8d1833700ee45c486d916b02ee37641f6c4631d2a31e474442b9800a3a3c0ae8e7d01b6133c15c8e87045e39ec1f6817920010fb60078e8101860ccc74b8d4b1d050ae60028e8f02ba39f426780db001e3a0419b8ce1001905760028e8f099e003c740828f044a08ac1148dd91cf63a4c74380d70a9e227a03fc0051d1e133c0078e810a9201fc73e828f044a08a46ec8e7b1d0e035c44f407f800a3a3c10780db0c5a05ec65b817b299100160028dd900fe0fb47428e95001e3a041658e7f04d2057415c407f8fe6486c74a80051bb2003c740846508b611847488e8b1d121a249aa85450a9201fc74943ed9d2a00146ec80171cfa003c740820f065e0364232845b08c23a447458e890d120fb4a0b878309ae1fcc749921b046a10f42a48e7882bb1a2496a407f846a39e2002ce95001e3a0403f80d31cfa089c11282291cf239ec7438c8522121d948388005295501fe0ae800f1d02083c03f8e8b0d12505c19b8e8708a63c1444c407f990a01fa229c229046639f40bb8e7880ff01fc746807b0f623a4c0ae84531d221ad4914881e8d6b01ec0078e810f261e5c8978f911d0e08cc11790f088a7003c74087b11d26498c3c98797225e3e447438233045e39e473d8547234624aa03fc00f1d021ec40ae845908a6333c7449263006e1e4c3ca879b00fe20dc41d8e9710160ccc1978e831d0a1ad4689480b999e003c7408057041e43a403b8e7b045a533a35ac44d0d0a114c74484591d22507c841849709f612ac757880b04ea51dc35a94470821202e2e2820f01820be41cb81d51cf6177c0e2870d01f60edc1198e78900b0a0417c415d81461ec474984d71d1605743c9926308b2333a3d8c00f1d02083c11a8237045639e43d88e868f0702bc0078e810d120aea0aed115015e003c740815d0d0a0aea0aed12f0146003c740820f0f063a1c0ae8e93046a08ac73c87b1a6ba39f23c1c229046608bc11b8e7d1cf2468c749889509aa150ca128e8c82bb028c057800f1d02083c06185fb09aa3a341fe942508b2533c1168fee801f003c0ae8e7d002e089c5e58dd882bb003c11d815d1bb20b240bc8e7904660f820aec18d001f083c402912f001e3a1416482c51d2a37644528cdf1d261e643f091091cfa034c122815d0c4a18a47478e91018602d4280845908be125c7458e8928ee4be2007c00f01ab036406a85259cfa005c6ec400f900a44bc107800f1012202c3cb88830fc2337c6ec8017058e39f474a8e7f048a1e0c745852505fa3a0c88f87cc8f07005c73e88991d0e1e0c74986290c563a442328e8e8f0708d41188e79234633f2292c017069e32a465394ed058e030c06082c30f9a00ac190845108b601cc22e84570ace37342928994801f0d3c3c1800f1d160b5c13987878f623a5a007c7831bb2337c3cb8053100a44bc10780c111323a1c19887870d963a5434288a51d26135c8b8800f17751e1e1a782d68f07201489780c1002e0b1c73e8e7f1d2e1e0c741827b0fda3a2c44c8e870f0e0bec1794899841e08cc11782371cf2468c98e8e92900b1e4c402889919be376400b82c9058e39f47428e7f225a1f347418783865a0bf43c1512d9d2a0b2474282c7223f1a1436a8e8f08ca118474894772295337e0368e85058a337c73f5109844e0894878ce790fee39ea782d0710f32498a696c17d1bb1343e0bc8e7c914b08d411b822b1cf2229473e4ced844e064473e4ccf9d22) (ReplayFast.packedGroup 6 0x5560be926281633a5c0848e79044205540c48e93038a029c7458055015603d40da84eb016241c40af422183123a4c0e281091cf202ac07a82211bb2005c73e82131d2e06d486d4221814e3a2c0848e790a923a442a1822103123a4c0e280ab01ea0d0486d8439842639f474b83a389d646421a0c1891d26042c73d8029000a01ec0008e8d2466138c2ed848d0f3a186c24b883f22dd08860c48e93038a042c73d80a71d16042473c8055015600840028e8f1a52137473e80c7042603ac6ec81770442150c2a48e910c6e186c2ed8e8d00f6211c3c984528443029c74580ab1a2d0716010800501920c5406384dd1d1d06260c48e81038a0d1c0848e790442029c745854f021639ec05580f50f8e466c03c8e8305f30ec48f741c5804200140ad8e87014e3a2c07a81091cf2246c8a081891d0208842a780550156466ca548e83068206d474b41899d2e062474281091cf208840538e8b0a9e02ac07a833f0d6a466c0dac10b1cf600a4013807900f63a0c0da8e8c8313042473c8221014e3a2c2a780ab01ea03540c48dd9002e39f474b81c504db05e48a741c5804e01e47419129021639ec0538e8b021239e407a839707623a1c48d86b71a45062606a8188836b139417c81d7092906260848e790156088492e41599a7e503c220410b814e3a2c0848e7900aa02ac03b821902b23a1408580d50d0a06249378e928313062474380211e5906260ac81c51d09056674b81591d02042473c82190156001419f86b503120fc492e8dd883133a5c0848e79043201dc0538e8b00aa02ac26584e509d61ed47468e9324360fcc2a7843882173a1408581591d02029c74581091cf2008400281c51d0e09b426584cf031206d4063426d9d0a071474380d51d2e042473c821900ee029c74580ab01ea466c2a78c991d25071608580d502b23a0401381c504da0e8c2a28e82838b029c74581091cf2008400284cb099e031c74780eb036b46f46ec88931cf9042e06a8e97021206c49098e790432029c74580f5000a03141a583451d0e3a0c1d0810b04da071426b84cf0b8a3a4c7478623237614648d7415b81920c5406a8e8f1d0a003c74b415982b2009c74b8349058505660d88109014e056c2a58e8f036206d41a38481021239e410c80a71d1603d4010800509be499c0638e7d08a603ac3c98dd9225e05dc0ac454b82ae152c74782c5059239fc74b81e91bb1152e0d880a70212008400280f1001e056a240c0a702121ad40ad43a3821239e403b821901560154416426d821239e403b82190156015434f41b58362029c74581091cf20084002815b069206d426584cf018e3a3c8de80f101d639f47428dd9043b05dc46141b58212029c0d8815b06921ad473c821900ee3a2c02a80ab01ea02c4838891b1d2613ac0af415ba426522c35087090225055e06e8e84814f42ec08480a720e21e640ad8dd902ae3a040da8e85043a05fc22a8d211d11087606a9262836b0cec10e415782b6376405390710f321f1455980ab0372055c74280a304d9056e22d8e8f01ba3a1403f8e9682af02ac0da40a7821239e40148ca9194e029c110821304323a4c73e8e7b002e043c0888dd902ae042473c80f50a86156c0bf815a82af11443498e96814f042473c80f502ae34b400b845d014e39f2136c26d04df0cfc74b426d821239e405580f50042001406383f1019203b46ec8e7d02ee084c0ab90db20e20004137421da4563a5a085c61d0fa5042605580f50052042473d80770746087474b833f06960d141a48e851d0e3a0c74080d50742015c085826d1d161b3474986d31d1a172426a848084db0e8c74b83491d020d1474184f307463a5c1a48e8100ae042473d834b1d0e0d1474183a1067e3a1406a821d018a01dc05580f500521fac8d390eb0f0645c2085c3a31d2e0d2474083451d0609b419f8e8501aa0d2c74380c5021239ec086810b015632a465386850d263a2c3d885c7038108761d180b7021239ec010821d04363a4c6558e8687473a5c36783a321763a2a1d1c5991d021f1c2cb8e8304da132c02b81091cf601dc05580f5194a3a5c27584e51d263a3410e80b122e222e43e8916b0d161a342e48957073a0e8c2a547c78d6a3a5a2cbc1091cf6165c10e8e9309d63a5a2cbc4cb0b323a0402b81091cf601dc05580b10fa2165c74b428f851e498a2cbc0f5004e13ac2728e930b2e3a323d8c21b015603d401483a126221e0e0e284d30b8a12547464765892a123c2f585de8da747dc40046cd8ade200235ac021000a032418a80c709be3a3a34fd1e10c3b18743fd469589be3a5a316c6970d3e1c3a2cccca71952043408580270586151c74b45978b9215161cb82f882b3001498f81591d26150c2a486211d2218e431b835f01e5057e002891b02ae057c74985430a92188474886391a1d114e74791bd01d639f46ec817724c50cae01a88d702ad02ae0558e9682bb057c83989568157009c229832b058602ac2748e8b09ca3a341f984eb1d26114c05780f50052006c0108ca9194e1a1421d883d21d605741cb93fd0b92151c0888e7a82bb02ac34284e51d1a13ac74984e91d16114c19580f5004e0be474183351d0e0f3c6928e788157114c1958021004e0014063854505f23a0c1968e850d9a02ac0ae4545865600842298029003632a465393fd0a8a1b4c2a3c69523f9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc00a80ed00fe004406a80a30f0a000c00a80f11d1e01fc2a184cf19c210fa06ec003002237640ad801481ab06bc2b18e8a81471e4c001801501da39f406480111bb2063493140158022376474280a31d02042c3ef801501ba3a3a00ac07f002a3a2c2b78e930ac63a4474280111bb2000c0778e7d031e085c31481b4802b3a140518e81065e01fc2a180d50f261e1488a8ce10382005421e40d58022376474280a31d0201fc2a1800301920354749855f051d035619780111bb2000c26b80d5042e39f48de8cf10372001c67287f281ab000c06480ea8147029c002816500fe32a465380a31d1615ac2b9827d0f0d028e0b78003019200446ec8ca30f0a01fc2a180a31d26004400180b701aa1a149d540d589ae1e1421f40a380fe150c00180b70022029c6548ca70ad215c467c827d237a0b0c26794e480ff029c002816c80d3000c008815b1bb1000e00180691d1d003601b8cf08007028c0068e8b00c2000c03f8e81065e00446ec80d500a6001426d8e97018e0d147418079021245c43cb80e882133a5c0068e8b00c2136c00280c706963a1c1a28e8300fe3a04111821b042a3a4c73d8e7d09e60a2ca6b40b1842639f2051c1591d26000c03f8e81065e03540088dd9016204240518e87001a3a2c0308caa82b3000c03f8e81065e03540088dd9016204240518e87001a3a2c030800509a213547478e971d1a0d2c8a24109801a3a2c0848e9309a2408a084c00d1d16156c81180111bb202b40068e8b000601fc74084cd1d1a0424a1240b1801a3a2c03080111bb2000c03f8e81014e001405881670ade3a4c26884d51d1e3a5c7469145068a3a0c27991150f2603a669088ba81630034745806100223764001807f1d020354053800502de05b42b78e9309a213547478e971d1a45140589262801b029c0028159015a0034074854302d9056603f8e8119c2000c19780111bb203543bc40e9801a01740ac84d301d23a320acc00300fe3a0419780d501d733840ac40e981d23a3c0029145000601fc74080111bb23a5c74a83450d123a0c8bd87f3222a486c3c9843d000e3472006c00300fe3a04008800c81d3000c03f8e81065e00446ec80d5099e0fb203fc3ef00d23a3c02f8005038901a606e80039d0a000c74a4017a9d639f2001c0111bb200140018e8100be057c1628e7f002e3a2c74b800f00d1005e00881891bb1000e00180050d123a5c745833f05d1000e00b80030022376402e8e7902fa240c47740038022376402f8e8100ba000c73c8e87066e0c6200bc0171d2d01a60cf8e8e802f00446ec8005001e0cfc74780c709ca3a342748e8b1962486c3ce88431566132c18a80171d0201a4008817b1bb1005e00883d11bb100460758e85000a016c00883151d1e003c74b401181d63a141658e7f05923a0413480e91d2a016c00281e907e2132c00b83371d2e3a1c03f80110d363a2c74683f319e5005e74a800501d63a140f483f109960b2474080171cfa3a5c03f84eb1d163a4c3448217282d07a611080eb81ba3a3c22d80dd1d1e3a2c0f480eb1d2a016c00286891d023a5c1a491c483d33a2c0f48e7901ba3a3c10e80eb00b6029c00284cb018e3a5c1a483451d023a0c039846122f6059c74487f30a86486c9aa421d802e39f410e8e87042a0cc407580d500b6001474b84df018e0d24a0b8e80843b03ac3d48e9683d30d3c00b83e1002e39f410980dd1d1e03ac06a8e9500b60014a6c81e91d0210dc3449241073d07a6002805b01d60d1c0e2c695018d06d606a8244802313940084189a176057e0028d7702b70b1473f80f11d1e07a474b4111814e00142a1854902da39e2085c32f0f2e469c0dc410989de035467140a39cf2087ca67409f9d0647c473d400d8b963762001c0d51d0a0c54747800504de0ad474580a3014239e45e580030a9e3a4c0dd805f1d021a2400682ba80072f2c73c80d51d0a0c54747800504de0ad474580a3013e02840018e930376017c740868929be537421d4003979639e406a8e85062a3a3c002826f056a3a2c0518003021225ac02f86891d01000e420921b20e21e7498f800300d50426002815a81631e4c88a8110801f03c400740ab9bb2028c05680af01620014055833f037502c602f94e2815739f46ec8e8502123a040588dd901560872058ce7d1bb2042474084cb0156042c0588d8f1d1a134c745869d190502c600280ab234639ec058839707ad042e00290248213028c05680af24b902c605684cb0c424d342a185c5264e2252055c34911263a02053c029014e3a2c0858e7b0156132c26b84d3099e3a4c7468e8f0bb6123427d8d8e81570d040c48e931d2e06d40e2815f021239e405580f5016239f4109826c8163029c74580b11d02008474b81891d26382474280171bb2338476e434184de3a5c0af81091cf202ac07a834b068a3a1c741821f1a6509be06a822082bf0624749815f01aa0714110c26f1d09057e0538e8b021239e42a48e910a8606247498439014e3a2c0848e790a923a442a181891d2602ac07a815f1d2e06d41d18d0f21b5057e0c48e93021639ec00280c502be01ec74685db0c45057e0588e81021239e402a80ab22e2469c74b8111868a4cf2058c3ef03123a4c0858e7b0222042473c80ab01ea008400281c501623a5c0da84eb018e466c109821f1cfa3a1ca7482630c41) (q (ReplayFast.packedGroup 6 0x4dc2dc8dca902b0d3c27786dc902718049b0481181021b14820480d88124ab2405c35f2385200e2ff936090034ad43fdc8c50f1a09ba3f9c47118f611ba3f6c35b07c103ce11580f28fd7143c58e47e58276109c29e47d38cb64b8488586a08fa31c546bf47cf8ca219ba3e3c7750be6456c6ce47c5882a14e23dac1b715c91ec62f990a28f531134a40479d8542261a3cdd13f06511e1e3b490910db51e0e38a92e28f031134399850d0ae91de62f9924a8da743f43dd8d688d9b09848b946b78d8a4b1235ac71b25ed1a7e26f800c8ac7158c88d469b852a09ea34ac073089a1ccc99a8693a1ae137ca114691878e201a346c5ef242d1a2e131864e8c531b0c1ad94328c3b15143e683b48c37048429645fd824207c22e8c28922ad172e33888150a95172616994db0585171e67e8d41198516ce399857a8b37195c34845998c2e40fa189c3c7010640c418945978ca64ebc99c91b88ae724fc36b456b8bea14e22b1c645208a19222afc57b02022d4a2a5c363077a0e0a2a4c2cd0a8b0d1c1614525958a4202290c5b30e9113ce02181a489d304d40d744d78c4e4eba26ac6530e4a1b5c45688af1112222c98944d18512222440894c10ce1132e38b8591023e132c38b811f1025132e3768d7e89030b7c6ac44538abe1e02220c3c707822aea21fc061207510f638a942683b307640ef82310bb910ee72a849b1ca510e674d8f46886f0074013814887df04fc0968adc87db038404d43d18eea4b12073c0e725750e8e1048047040d0e7e695895686a70b7c8644345820e4fd21a0c5ef027a14ec38685110a262fa41c5433f8cf619749f043319d724852195cd6d055602b218cc3c11ae50c5608181da85f30384023809685d31c7c7ff8d310e1d0b962d682e4857717fc974428f8c1e40fa145c8030ce109ee6b6867e84df13c436b426d8b5a3c4a134d29b293e35b494e94ae84bf3ffc1c54245a8fa4332110c67f0e160e2a10ec42d2645085e32d891883d31d6c26441c58dca35fa0dcc661166906d622692e0833f17bc327418f84be19320c4c029003e051a0bfcaeb09e22b220abc95902ae164c2ca8c0882f7017c1a4943e82ef412c82c416789c6479a0afc5fd2405002e0058ebb1d620bf475a415b8eb20f8a0abc95902ae31020acc4fb20a5055e4ac8591182105560aa8ed9030e381a0aac17502fa37ba088cc350c02313a085c10b141627bc2c189fa8217042c4b689e68217163c4f2410982123cbc0be8e32821306340bc8e0a81e741d431040f18e2e357a076ccaf277903ae23c918d0ba103a635686530dae4a5433740dd8a4237da06ac50d1c4503262d18db481630f1c9b440af883e166a056c6c30d0102ae37e86ff1b19029e63f83e881472cfc0d2409f846e188203fc2a9028a0e2a034c6c50101014e3ad8759097e131c025c0e5012900be3628d96802f3c1c3b340158d860a84983401192ca06040c99344801b0d2c8f5400b80163f241828fae80170c2c1808faa800b012c8574003895e44ea000c00d1d02005473c80111bb2002c73e81770002000c06480a7000a00bc742832d06623a0c743827b24c6005c3c98b611cf500be00680691d01005e1d891f1233207842f68e30801b002c00080a7000a0cdc1998e871d06003473d83b123e21e9c0f0400d802a39e400180111bb2002c73e817701921492005c001000603b4742832d1d063a5c1978e81015e005473c800b1d1600343c994e70a8604442a78e9107463a4a006c0030022376400a8e7901920552005c001065a3a0c74b832f0fda3a02000c001015a005473c8003019200446ec800d1d02002c0768e7d02ee43ea005c001001a3a0400b84d11d2613bc0058e8b015a005473c8003019202cc0088dd901e64b2c87d855b02fd005e00a8e79000600446ec8e8f237a03c473e88931d0900360058ffb1d15002e00a8e790006004426784d71d1e46f474b80ab1d25000600a8e79002237640be80151cf200bc0588003237a00040068e81002e002c0ab402f800200347408017002a39e400180c9002237640299148802f01e403b8e8305f239ea006c0111bb2005473c817d0002005473c8003019200446ec8053194a003474280170f261e643cd802f0fc2203473e83530426467c42383c700ee4952017d115225e005473c8003014e095c27987f7013d005ea698002801b005473c8003019200446ec80ed1cfa084c92e400b802a39e400180ed1cfa084c06480111bb2014c8714001802a39e400180c900223764743821f00023a140768e7d02ee002c9278e808017005473c80111bb2000c0008e8501da39f40bb8e8701920b1473f8035115248cc00588d48003000c06480111bb2014c00a8e791d0e087c0009171234e211c3c9800d03723a02006c0151cf23a1c10f80111bb2014c00180c90002211c3c9800d1d12005c01780351cfe09cc00180b7016600446ec80a705861a1401690af07ea3a344598e8a802f005473c8e87043e00446ec8053000603240009152801b00446ec80370019000674380151cf2000c05980111bb2029c03c807b0002002c7418e8d00fe39fc13a8fa11d1200343c9912f02fa33f2006c003019200446ec80a7000a003491991bd002d01fe74380111bb2005473c817d0022376400580151cf2087c00180c90655005600a80dd1d01005600280a702ca) (ReplayFast.packedGroup 6 0x16c00c8023016623ae15882d281674fe41ad80190166026444880bf00ba016c0a191f3128605568fa88e927060552474c88d11dd224644688ef1122223405d80b300c2017402d8021003223a40a4859f237e0374132863b08dd23a605d80b300ba016c00892e70b4a0992448d3f906b622444a988eb11d20e3c48848e9803200844468891028e23ac02e805b0022346c02e805f27f20064010888d1122051c47592e700b60044032863d01660d6c04a88e90002241c498890505a5241e041890691d7254c4468891278e23aa482d3f906b6019c00c802305622414973871b19a922464a98891071a017c030838926be0a1c6e3888d12c623bc4a3894b206634b249dc179193923d60be81791c69224644688ef12a6338c4468021003205249fc835b00ba016c483891512760f1c2c6889101ba14dc1228d5d0d66251a448c953127616349fc835b122a241c44680210032052405980950176018402d8265112205f42d88e5b1bc2153c0418e6d126218ec47a489180c2017402d85b11d42020c498841f1121256e28287d0911b254c9fc805d00b6256c4b9888d0e3e328c0d68be780ce018402d846f08da2f9c2598ce6911b256c446497392b622344aec05f00b64e4a4add3f91a4635044a185ad1a420d3c02f805b05a60a944ae811512b622fc462885d0f1a25cc8aa8d2a92b7250c2c08d590d66256c8b3896692e74f3c4b34963854a1acc693495d80be016c16982a51a4234746a089430b5a160405f80bb00c201740128019034a0e24671823b0e1a4d7c67f895d0c6a18c48c884ef12c611ac2ef85eb0865257615282871102257446086b3258625ca69fc7752511223669f805d00b64e8444680649a5b4a9c49d495d90fe220444488c10e7e163c4ad87bd12b9348e6a08d2292371dd48be488d8b46246c446438b9a5a0e2a6accce30e7d35561e087b4923f1b0448f4d4b8a0e1e0a6a0c5bf1a7d347602e805b04a6347269fc05d00b609840d64d338bd2409a698c54f1de134b6386853e9a574f3c4ad4d278d6225ca692c0930d8a0ca2691c92300c2017403285ad25da441a48dc13d123534862dc813d28b5347609a81a49a37167c2d880649a2f050c85088fc9a2716ac2de80649a1f17bc6b04cf38bde1912678c58525e533b632986ad0cdd30ee12b8c3a97bb013c5ee4ce58e264eea51fd4b1152e0f1c51f49758e7e22fc4448a7b22ae25d2671c727127533861df83c1145d333e2dc8ca3827a516c890870d199e328a402c3431009337e239840689e746742794ca38ef24f7420a8ca2999f0da48904cc38d8210ac2fa9316997f0a1c4c34cb7884a16dc85287590eb64412631c0570dad2d4637e86ff0b6e3632299c71d1a0e14cc41e4acd96a22b642c28acc97a3318c16f8bd097e71b547ef4b43a3de0c8a59dcbf316762d0a658cc590bfe319203cc083000101de03c80771ed932be3898715185132ae2d885ef0a8132a680e853e82af102c955410b82ae042a653cc6518de4adc62c4ca591aa14f264cc74b1931328e80e93b299331c3c28ec51d19310b96172851727b5326628d802c8977163c52444399d3610e425d8e9c990b1d6c1f444bb893e3d320acc6c502b1087e1808ed0843312ec660421187820ef452141ef83de0864109821f1ebd07be0f7821104363c920f7c1ef1e2d31fe63f8f3304223c8263fc21904263da263dc29d071931e628e8112989308bc1d78ed49677181c59d405789321ae202ac05500ae3cda61ac05b008a3b4a604c1d30c2e445a50ec3bd14392f2e0008ef306023bd25dccaef240e2bca59fc3c7230d2ac61e38ab0966f2cdc59f89c90b0a26f259fc5870b262e5a59bc9bb16fe16345c54b35a042224a572c6b312bd2b1e3f28d5512ad25b6361896d227a4a723d2c40b285e49b22eac7a5266e175429d44c5898a349c25f46d38da622942dc848f158b06249c24ab380e611a24fec513028d27ee71187091b59279e2dc80ae93cb1ca42ff876a936b1c4c922499589e21b720b9c58f24990346068817292db19ec6b682ad0d0525ae148829f005907ae0f5808482e7126c0b949658a1a446a0b9c4cd02e525664ac8ff70236046459b495993de263409089b489ab1ac426a462b9fe23e543158fec927f4ebc634492b8bf650b248dc92325dd246640b854a900b1c0437c87070e1a2012351c70b0e021c1c386828123de44a4351490383b2178a47cc10f03bd235e391945891ab04ac09d802c8da717a4369469f81de1a7a2fec3c50bf9166e394859a8b2f1ab42cb42e58e660b92122c2a50489234e24492ea9187084c8cf48bb8bce4fba423c027108d09663338258917316c45634085843602123f2c4d326011de62dc87e48d1b1dd434644ff8eea1de20c7c4ff031d039e02d80e683731ccc0dc486b8bea21aa459c5e728a506660cc907c819700c406548af8e664f32256c4d9095922a62cf8dd2914b17a46b442f984020be244fc50d189108b611690e6913b03948e048998e2a49aa44ac515238d224e85889fc91071c449b644c38b6a346a06cc0d90985211e00d905e9087160447c484180362ee21ccc5f107310ffe1fa83ff0a7d20fe2869065270e076a0fdc0e103f520f602690b89077051c0a5804f21f907b610c81ec906f09341f048318be21b0427d891e8a4b1dcc292482d8816163c732481f8bee))) (q (ReplayFast.packedGroup 6 0x1402732c5a516e5396e46a92608c1f183c3254e47803610c47238d2b819e1c6c33d87090e061bf46954e53825e23f24b6c4250b7225b2534d41b14d125b6067867b0e12197c4b64e478d0619f4218894e9c6710ac8818e229a37033c2158cc30cf6197c46a45a38b460352606d45f0059302e68d8ee7181527ae7198c0d0b1a27aa719c5930b0a27da718c3c502421f422a8c5050c021544899908b022a054c97e4e0b940a163c4f44e09882a248a6fbc1b11f3537ce03e83249bc333742354ddd8b7251b26edd4a71899376647b84e31b2d374e12585ed03924ac22ccc5150b3136965068146833f16d4130819e835316e40d44d978a1e17a46c9c9030206178a6c5c9f1071e2cea1a8c0b506a135ce38e870f0eaa14ea6b6c71d0e96143c3874045884e11c402285409ad30b1c2354d61a05a237a6afc711192535668108abc9a8317743af870e88ef11dc60e4d1d828a3472697c42d0a7614e420c88d4885b17d4288874911aa10b42a0408d811a031a696c2510266069234bc7090d2e15fa506ca0d0a7534ae41e853e9a5311cc452468b905a1a2c06343a58a0a0e92693c10303bd348ea12846a9a4316943e34d1d826200b23c1c5050f05142628486071aa91ed628486070f69346e2c6858513d1344e2df87c698f318342ee88b32656122ca1441cd839a31e267fc073026e16e478d4cf5a2ca491a675c6010e22276a673c5fb1259258e08a854a87df18044ed41299e020d9c8408293054635c438f874d068a339c4b183ef026204a46654ce7868a526a671c7610a71336628b896284c7098c8604ccb86ce420415188971e02040c0a44cbd89e24ab265dc92f05dd32a611490d104c90d062da83408ac714342f78562994b16744b24563a4ae16742b14ca3878e4cca4eec14313ba4d1a64cc0930bf2082264bc2c107ad31f616f9218982f0d6c5f4c77524e91f1e12d87c709fd2b165628fb297cf0d7c1ac80c6871724b441d42a98a7e0e2c289851105520a5c016422781ae34ba0b5c22702d5082e21c817d0043008466c8499093e3772030c06104152b86737817d1ea92b76119857e93bb050c85043f1859e0fc416949b3845e50d2299c9150711038e071809a803300642994975803232a24b9c0191931147600c851c92db006465242e580320b9241ec019107925ae00c896a91ab006446a4969803225b234fc0190d3d1f1e00c87c6868300641a0427b803209ea12fc01904bd0cae00c832a82cf00640b3434580320d124b3c01915b9258e00c8ae087df00641f742e980320ba2002c0190009258600c91a092bb00647d0400f8032003a006c0190019254e00c9454929f00646b6494b80324e7a06fc01901bd1b8600c86e085df0064177435d80320d724a3c01927d91afe00c86be928700649ee4269803209a249ac0192249094600c8250912b006444a4931803242ba497c019182d248e00c8da4922b00647ff49118032332a483c01917d1241600c93fc91e70064a0544a580321292477c0191b1523ae00c929c91d300648f4489180324692261c0190985223e00c8d28911b006463e487d8032325a421c0191975070e00c81c2837700640dd429b80320a6a063c019018d20b600c9024805b00640164749803240723a1c23b03ed1d0623c890c8ddf06c42f045cb8512172a371ccf50bc11a6e35989b28c471b148704525881620b437186e5111e19ba241d471264110ee0498cbd041611cc24143a58b261e0a183c6c501260c9a0aac78d1db61b6205fc3bf074902f62d19056817704a4059c0190ddd019e00c869a80cb1bac35d4061a29a083202fc6c120a5017600c94b7005a4074012c4190ad5008e00c813f2031008621d8dda803300640108023004a16f42924025804a0062011c0190ee6008c4918d132149008e00c80210ee6277484040218042006414380231a2600643b98741252625a43a1896700b71ab494c40259a261fc2010c0211286258400c4021803216f401040238fe20062010c7490033018402e805b004a0064446806500ce017c21980b30042160406e846f11e613ec4214021817a4f2c05d8287003201944468021004605340aa89530e46258c4ba40bd817e02f4367415580be251a059d3f9017601944468023261a017c5f38581003200840a68287017e02f436793cb02a9017e00c888d00ca0084011895d0299008e01192e711d1008e059806527f2018402f80231b8e0e341c4828726be2f9c2c0815592a6258c391894714f6253a011c89104b6250c02e93f900ce02fc02d802308420552011d3f906b6017c02d8019004623aa059d3f906b6017c02d801900461c7c38d88ea80cf23a4033806512a624d42c980b2837b38340c68f30816706f4059824527f20d6c4a98947122a0c1c49783bf277d0c1e9fc8953016609144a386b300ca24d438f889100ba016c7068f4b031a102c798893107be096c40840678166091444893f906b6223403380bd00b6008c474817502fa254c4a386b311ea37cc1ec81f919d64d5c17881bd016609140c0817d27f20d6c02d8953128e24543598de31c8e0c1c9df41bd80be016c0de40bb80be016c16940b3803222340328021029a22449fc835b00be016c01182d3056223a497383df04b621f2032c891017e02ec2fb80b3214e345c68d806521fa188c27f40b3883e10949fc835b00be) (q (ReplayFast.packedGroup 6 0x2084810878d0d9a169455586c90e462ccc5208a99164a1da436d808307960d3c76594a50b2626c2366c2fd0d62227427786cc99e316fc91246cd8e461c44410878d105e218c414902115fa2bec5828cf10ed2102436d83cb255e0d3c0ad42fd913a1b3455580d90d6216cc2778a5305fa2ec2555d10d036a0d2417042fd8e2220843c686b10db61cf41a787230e2220a48108769079635ec2fd88550b4a0e3c7a38f371c62140c374944d0d760bf455546cd8e46036444e84ef0e2220a481090411492292c58b8d7b1e5e1d643b085fb0d994106391871110421e3441490210d621da436d83cb069e1cf41c78b3d1e8f52944dd461b95224f2454a45c9878a0f0c51193c9149d036673c82e10d6222742d984ef0b9203641e28f2d143517265808b052792443457e40d99cf20b8435885b3113a13bc76c910d170e382c5298711105e218c3588f371c62186c14386e90812536c33f80d90cbe01cc2e44ed99db23bc452793c914953bc6388882f10c6048459e949d0b1e2e3a76ccb8327922dfa59ec711105e218c76c81211e6e1024a4e828729b62e4a44ec4ef0d662cf444e84fb195a2e8c9e48b90913b2cf42d986b309de1c4444e85b11e8e25942048ef09e8f2cf444e85b10e2216cc3598a3f1052408427787111de22e4420490fd24b62e6a5aacba316ee2eb487f8b9a967b13bc7a384fb0d661ac45aa8b3c9e8f1acc581889d0b661acc51f8711105240849a886b109de16142d2871115523bc45c28b7714a22eac2048d7b0106048422687f50bf641040004585970a29442c29067172122762d986b30d6213bc59e87111de22eac204925f12bd16ce44e85b296472e442c689c28b6716cc60b8ae494e729aca4e8a728b6716cc44ed1a9113a4ec22d9cb2321221acc3588cad1cf20b845d5850d0b3e11343c085b30f52411c2f48fec96472c8c84886b30d622d564af8bab169b1ccc8254b238e7a2c8a3d4c44d0e6606e4a1187a90d4a4c1426e823521b205844b5928c9647424435986b11cf213bc1708f47160e2d345918b5521fe11340dc9423168a50a438490590bf64c6282cc44d0e66417a7a3c6b312be2e1452890591e8d42462778b3ca0cf14147184b3d8d66419c8488b4d27922cf2848c3c520fb2e8c839cd5f1721419e52793c914e5417ea37944d0afe16b4867505986b60a1c946504b889a09b455f8413084600b40b082e48b0b2e142c28b90a08b1c9c5c85041833215da080c1af020206b23fec2ed0ff91b4e2f488a509b21b4a81dc6b3170940ce2cf8dcca063107c264502d884e01342a050278e921f140a3802d082a25d23e2c5b90a7616e43e288d49bb730cc6ed50258b0a2e3a5fbc45b17ed408e2378471088e10ca80ec1d5203a17843868df0a03b07542f1501996860b420e8c02900360bbc47982eb03a2031a800d3ab05a9209632b88248e4b1b94392911120022de223bd44708ed4006a3d8baa9fff1c9478b4e538e12394c4a74c3d9382164c5c14111822217fc61e46af82ee1abc2b04b5b8b5a2d6a3ddd41f0f7611b255bcba50d5e2e8a2ddd4250b75297652e8a2b07822ada52ec3c7077e2972705cba50b1e2e1a2b0c5611c153fee624822f02a20e227fbc5f720ca3fb268bc1431a2e0e247f8c427082a24527f7cfef077e0ef45444fef953a0f0c57b4fed8e6611342cf850d0abe36fa7cdcfa105460a4c7cd47fd857e1ff27e4c5990a2a30c47d84a758d4a507c53a44e980e613a27d7c3450abd3eae386836b16a53e86840838d027e245258ac237046615da53ac5dd0dfe29d254bced3162a0efc54b4f9b922a008c1c4460f849e183a7cad2c91371340e399844d157e421c86785b31a0615da6abc3670fd2355c1da4f91827a4e8a5e3cbc70b1a274a7b6c0c105e63d361ea8d5a992f0b3c3f48c9695170f1c1e08a8a9e9716e487e4f478e7a1c4479bc121078a201c718909f28b93cc683391dc836b1ccc0da4f2fa94228c2796c3c3078e28c2790c90d0d7a0b7c5b34f178e4e2e4a789c60b0ac53c161c789c48c07180c47f429b8a260a6a694c5fb1a513bd60d881f49b4b365c82b460d8c1a369482b44f38bee419409b8253041a13cc1034ef38c26158a064c8d5019118360eb860c958b34741c4460d8bde143c47b85e30c1a2b12778caa914a24ab45bb4ee7a46e0f5a76ec5a90f8d3b6e09080009db3483c21e850502422bf23dcc0c107aa1ee20e9c51d03a634ea76ac3c7078628ca769c3bd07862ad220dc41b28c93aeea4692e09d73341c0a44eb5809201341064e9d84f601bc1694e9b8d6205da74bc4251d2d088615282209d2b338c74a85389d2f16c48c58ce31d2b14442898e829d2716c43e34e918d82330c09782689d1f109403985b918ee1974288908c9d1b0b643144e8b85be120496686bc9d13180493f4e8789e24e34a3486da9d0b0d6c9464b178a0a161458b920f0ca24f5258bc71128e9277e1ad891a929b30c413448ff95320efc1e38b1701022902301c3c3077a0f1455b8081145503660bb894d0e2220a4410902110aa1e34391838f13be281c47f8a13133e13c49c686030ed21aec36d82df01b13a0e15382950059396e3a48e5a9d030f9432488430c9d39fe13081ae9cfb040c44b4ce38cfe1a0c3848ce2844319fc1108e7b8cba197c68e4e79816e03142804d699ad219fa736d1f52152) (ReplayFast.packedGroup 6 0x270c59185930b2a2e145d18b598bde3fb2299ccff00890dd6832850d008a1de49d9813d082a14ca0ffc37503fd028e12980a290db198422384130a3621b2504cfab21020e241518fae81ff1dd4504825b1f36367448d84fb257a111c20980ff28c12d2605a8dd284a301cc75785ad27ae06d4226910d1cf2137c15f826d04a204044754b0f80e620bc4318399002a3abc1298205022a049c6bf915504d21bb45878a910eb2472c643420584a608140d28099233a09743ad94c6967b01cc2d68dbb035a040408a816304d24e643ac840907d211b4238835905692cce2dc813d0ec2372a54cc5ad00e63614a368b5b087e250e4a1802701652a2e09e925694ff16fc1308d3f00e616124eec5b113b928ce11b80a4941317cc12d891b1b3a3e6c1ad835f0052007c36380991b52443c10443a5854a4204122c70b06d20dac47592a0827f371c8668245027e0e9210bc5f31d5e096c48d8a09260e085c18f8d190412040c0a64a09a27e3ad418ec31d22ed23fe995845f09fd08862128220886f371c8668245086e0dac47548bb82d24ffc28993468feb16c487e91010a1e22ec6d28415091d1e062f785b10eea1c7c9628d710fd21b1c14982a30e921d122e4c59f0f0113d638f829d06b635c489386a30645090602284f5048216fc03985b300e616fc3fa8733089a4f5c5a682db09f2435c4b3920d27b2013c31d8cf8817702ec78045b384c234fc2c2d353046606b2120c045048213d632d8399254243341d2c417122909060228241089a2d3413682db27ae2d3473c8733089a2afc09c82e512ce058c170932884831acc83e4139854604e206cc35b053a4a32022c04501b21ac458240d9808a161400a86cd01b209042c285b3008a3a5c518839909ea0e922d9c65b0e3639942d28733089a06d43b88abf058e23ac98385190ea630fc38743a595f626941d28afc89eb16fc03984f48b0b1614022c045078a16cc2e4861b8d62331a2e4c5b3008a0f0c1e286b10c3628aa2d9c04507860f142d985c88ffb16fc82845c98d660f145284045808a1acc35885c904823a5c5d540458d66172412085b101b217bc02287fd296616c438e94950cb6432c05581828ffb172412085b101b217bc82847d58ffa1d222e4c5c90d622e1c358838f138a1ac412080d91412294c20481210e7a10f22e4ccbb002a3abc1cc809d0b9252840a5838f16923e5400045c980e609042df8cbb073213d61308e7f0202053a1ccc2a7042d0af63ba8261073109063588241057a13d421285c90faa46a447f47d5884a1f544b894db0ec21f4c21282a7052a409c4ba81051cf91f4e5458a19077e28ca2e4c2bd0d622c1415e824109ea25c43b09497084a536c388882b11be0a9c14a902712ea2a646738d7a89eb161415ec2410d62036427a82bd084a2c9478244f584820af475787d512e21d84a4b84f5078a0f0c54f8a2709e2172227ac2bd048225c43b09497084a196c33f87530e3a036459282a7052a409c4ba8d07071e1c844de8ceb13810af612086b301b20af420f8b2512bd0af639e82410d660364528838f057a0d6c1af809b17462aa45bb89c3010613c42dc8ec2857b1acc5d18b77138613c42dc8ddd00e6402415e82d484831ac412084f51609186e3ce8b5889eb09043598b3304822c1c53f865b09ea28d451e84f121fe4f2451d8a390a2a1ccc226910d21ae1f4c272905889eb13d41e38a7f0cb609045838015153e2a54278861b0e66113488690ff21ae1f4c54984e50a2a416227ac2410d6613d4599ceaf160513d61208a7f0e7a28c400a871116022a2457c84f1271a08ec27a4a7f848216163598b0284831acc3588241078a2ccc2c286030f3a29fa599c241078a1acc35885850c062d6453f458584820f0c1e286b301b216142d9c0151435090659985b304812cce1208eaf1975090635880d91a362ccc5c38a531c160e3c09089c5167a10f403985ad04812cce06c8b331a564f5c61ecc3d0b1e16544dd4d2b9b0e40945c14b3381b238cc2048b3314923cbc9eb931514952cce71984091a361ac406c838f16664f5c6958ef117052cce59989ba9a57346c3588ef11a5538ce68d86b101b2536c1438e33148e293c79784f127ae3b62719c38f0e223cdc5c189bb27ae34ae5b784f11db1346e44e8cbb8d6603642c2c95f27ae16125acc2a1276218a45a7c35b1a2a476a599c12108792c962dc8d8492cb1b04719489d8d661b4e3588baa8b671ac435986d3197e2eaa27ecb010b1e2bea27ac65b0e224ab4204867f255e0a1c3ac93650625036644e80d90842519432e84fb130e3abc27e86c10b6613bc38884f50bea330c7198d1b1a56391c2c0809527c224b42fd86b10c06233c5418b4e89eb227406c842128ca19743288987050e13ec75784fd09ea16cc38882a70d62180c41488550da62c1c35d82d919762d62369ca530e222e1c7058f3681b316cc44e84ef01b21b4c35889651666180c5558b2496673a5c44e4b258b922c1c30d83c7147a28d487f8a3a92cb1c44414902112c92a666bd8e971675259635884251532167c5558965173a2e945d890ff16f12a6674b86b1084a35ec08889710ec23a542dc8d8a8da7109428785e90da6462ca4b91aa81b316cc06c82fd0d99290652083c715311b367968a8885fb0f14a2040d981b21ac42d99351113a13bc38882fd1052)))) (q (q (ReplayFast.packedGroup 6 0x1ad23d3c85d181e51c49268beb10da30da3c5c04514c6120c536444f889e104c13641a1a24e31ec6b8829d06b61e448f78805059a06841f04777880e1bfc353472f9b2e123c06181511bb118b6316846a8ddb013c21946a385ae1a8c68a9290884709448c542e98826108c17446b581021604681810a8d2701cc05146778e460dd2334c7c7199518de863937506f1180e68e8907071908761b48d1d043a245228bcfd117de3efa23ec4470cc200a439986032846145c86b923709d63ec2102c045040a1c8c23e46038e661a4c9eb45d989be435a23ec139086e111c039871110563574456858127ca11ba102c20508f914be45688df274e1b6228fc6510e164e24338447d808a1cdc4418581023a2cda1cccd5d0dca0e6221bc91512850e668408389050e04549df87d117090dd60228d5c840b09ec02282050e8a1604441420584f601143918d5d0b020dd484083890526347420a820486eb3fc41b482050a7909ee38685130a2202ca128c427082a34743a4852e840b04c40a290fd1a3a1d244b38447080e07968c98466822f1134399850d0abe3732022c375074a01140f28073040a344c08b420585420d6c16b411783ca0dd41d2804504a601cc08b80810d62180c757839904a2081409382690eb209741f483e524464aca0f2c375074a011421b85f30eea079472f87030d6907960f2873706ea0e9402284371a423a5c39a825b0be61bb413489290bb211f40e7827b052a0dc428f427b8eea1e2c33f827b0e1219740378c770c6e378499546378c6e50a4628451f8e360a54153867712e511f61ba83a5008a10dc74b81e51a421dd439b87350dda17cc12d89290bb21e2c3bb851f0cd209a43a9861d1d3a1c6c153847d227e33a4397477786ea0e9402284370be63a5c12d86ed125242d46ce45d984d21d4c3ba878b0e3610a447f88eb0cf244e48f9804301320c7c16889010bb209f2376c7750f16006c01488470dda41ec04c87b12656169448044378d6207941ba83a5022e180c15091a90c520d6c21287cd1d360b4423184610d92085e5f9900883cb0dd41d2804503ca10dc1d282168ddb096c2f991f3020608222a8ce7905c110de1ba83a5002a045c02280811fdd07961ba83a51d2e079209fc13f086d11f6a088e8286eb1e9c1ba8d1315ca1ac43598bab0f4e03fc1bac1170d661ac45d18bab0f4e0dd4581847d077a2d9c1ad8ae500e61ddc12982d520760f84160858f07961bb4391855117210dd63d386b30d622eac08b871f08762d9c1df837515511e9e3598117008a29441e083c716ce35c45544781814617e41024777a7722c7421384150a2625ac3ea4739826e17dc10346ed8b5a4f5c17087a88cb30364299c53314b60f1c55a4533877e0f0451444e5959e0f1c53544918bee167c6df90a7141a04bc20a890512d600b417683bb03fa0c8223ec081152d10ee6b8808086eb13d463d835b224e1d6435183e904024a42120c99d077e2752110c2c102e748dc8e78fb0829b1b1427a4117822e05340b985bf074a1f1c022417382e6053435881170e2208840228241170e2e945828073100e217c1ba8f1717262c5c8aa8761022a028a1bac14d0d6209040398221008a045c2d6837516f21b0413481271e350dd63588241174a05cc5c38711022e201c42f8e0b029a4e3411d8b3c848305cc08b8221008a05341288d2b002a020403983991d5e1c44403885f04820dd45d38b9522aa045410243758e22201c84f8073073200547578375040a045421e8d7f08121bb4a0694da86eb2c3c58042418e722dfc6758b8282e7053408b881f12da2ccc022414d8d6208841208221008a053408b8e97042d0536358822104821c440b98221022e3abc1a08c3d087649fc2fd938d047601141cc83751b1630c4134814d0eb250c43d343758442011408b801501023abc21d81b505820dd221dcaf9081f0e3c4dc4375822e44343888173105622b41108341187a3b9c743434193820e3c5804221874a045a0b9c6b102e60884120cf051609088608b817303cb1094a6d8045073217dc14a8975025e3a0c223865b0e92101c74881e5091625c43ac8e6d08d635a416586a521de0f8a0f2c65b232612446b484e50d4905ce11081178d621acc5d5811702e616fc0f287c7048107960b981170d662eb4388837506822e440228d451f8e2c745bb8b9b0a062cc20b9c6b3022e1ac45d58711174605cc0f2903b048241cc03985ad169a11349eb8b7704da1eec93f84090bf651cc7ac8b9a83cb05cc08b86b3175a1ac45d58711187e2e44299813d1f22279c5cd939b16ed05ce08b86b30b1e16245c283751721045e359895f0d661ac45d58b231386045c0b98b9103ca40ec3c180ff14a1079635986b11756045c0b98b910e22277452887750f021fd45b387b5173505ce2d2811d889a1ccc55f8a08822f1acc5d190730d662e8c3588bab1646270c388844d0e6630fc81d882b100e20bc43f88df10be1f5c5aa81e514a2045c5cd89251f91045e2fc84970d662eb43888ba310522154438880710be1ac45d58b23138625144a481730a0e51cc08a811d022e102421d8aa901023c845b3847d05be103c35d88350cb21dda0f2c11b03ca42f411e81f1173617ec6fb4b558e6611345d189c316ee4e3493f823d0bf629447e48b54987f1434656859f289a2ddc2fd927e9647) (q (ReplayFast.packedGroup 6 0x2a601f87c10f660b140544bcd979a2362603d20b18d91106670844114c12fce3918b339666357220cc23707ad048e25f84c10eb21b1420c812297d70f840ad913709912f36052928094371c4450d92b496cf2d9c2bf4bb789c64dac30b80c696f34204169836905852d9e0cd857496c341d44ce83e096bf151455a82c296bb267483a928086670ccc7ec4493980e00a424941eb9fba3dcc7e88fe51e1e07ac7644b559f5233640164b4d9d3e3ce41808f3c893b127477d8ef8927739bc7aa8fa31d9224ec7b94135826a3c6a34fc3e90d3e0f8a140cae10e9a1c7c14092091e9a0c5259ec977007e413486a943896671f5453d853295c30d9c8438f6d06290d2e506834b0d49064e570819303023832598c2d513aa40042a2877515692c8e24580c6962f13045be820b13912c4621c8a65177a2b245fa82df036e3c6235fc2f305ee02dc06080c50d7d2c3e8bf812295db299c534456b8e9215aa562c15b07d20be41d68320956b20641f04ab195c2145a54ec91515892a5e2fa84c694db0b249af4a6b82fa061c7704a69a9063902533c1bd031a05f479386891e45298e9318cd101a63aa252fc24d018d29664f0878691b31dcc1f4404f809e3ae231fc63f11b128b67c98f6f1d7e327472b40cd819a4462255c4ab285123d619983371f9506f647a81bc94130a7409c816f06e60d9c3dc889726a64b745048bcd0f3128a67ff8d5c9297252c50945858b0a0f9250dc8bf10ba23042968925100d206605b80c104c90e461c88bef103237f45b08e16941f1c7c1b38972941b1984352922d080d28267378cd11d9127ae910839493cb0d2c77349dda546494a000c395244200024eac2d50a8a0f8a331c7b307c500ce1f48ca907c5000669a8cd10066000220cc6c7297a130201cce350072378a131c77504c5087689b90c1012902ce2fa827b0ad614ec20c8131043a02ca10bc217202914c638f83671e0214c438586610cc62b120f3c1e70a5d26a616f8ad4933b03148ca4999846e31d404f498595da1b724c1d07512db03bc280495d84660f922b6d0810712013482a4519889a1ccc7d5857b21020e2428c856c9297016c5074929999e30bc28285291ab2216a298c5310e1d2406494838c8f4b1ab432987a4886310c40a08d328e0b10ac729404980921c12072c9010c8d012621585f50d823eb49f0804912ea511404a80b901ca125484a47cb9112228495f903512f10146692929f0f9600bc13a805107ee257449a8c3127f507160e28d5c8e4f1c9c2c48d5c92931c146d6812b0276253a392c7251ab925165af8b6516ce14945ae4943a8ce2e12498cafb1602149457c429b827a0a6a47fc13710e22352477c2ab20ee420420b8429122910b6a22842d1c450a5e360842b1c463664216425f852e097a469c6550cde26643bd48c9885634ca14dc42b06560e7c14d932290e30db4176886b8776521c18a484791d602b241ac9850b12260a40ac9a90b1e26ba402c4890bc51f9e5db84f1177d1f8e0a0812f129d1ec63e58931005d1e9e00a82a10d864394191478b8bde525a36fcaa1249a2a9235acb83170e27945c046a386f2431c6bd93590dad1a5e36093068d2b1c047d5844512290cee19d82c28cd3269c23c89ac865736b473d870480ff4aa419580ad0e1601fa10ec70d043902ee1b380ba8c1f179c307465d8e2e4e3a32cc6fd0d2d14962c7852489a30f0c26845c7883623ba27ac7750f6113a61df8ed4833f1dd40cf44e58bd6234a23ec029108d106e32e841a87931c4465743ad875a20121cfc51110d50e763a6894a838b1b7c0e2439b82fa1f8a19fc70920d50cc607d85c6862300dc1cf43038d820cfa102c515066103fe4f588c881b30f0c188403b807604e421b826b01fe160401d80d904a613a206cc0ff0b02081401d8ccf01b201cc2d98acd078e0a36534858f0b12299a07fc03b027210dc07f826b8cc21a5207fc03b0272036403980ff027f04d43c040ff807604e41028437088e03641d28073199e011447f873f118a1e3407f86590faa516453d8409050e11ac40a928c81ff011439f88bf10ba00ac1b387e91e02421c7b68287022a0c5407f886d14f61e9c3c5949d078e2b4a07fc4e514e652741e38ada807700ec2c0811d0076160427a82050e6e03fc41a87c71a2e042a07fc03b0b0213d41b387e9112e03fc33486b481ff1fa47808103120e1ee42c08143062a105487e403b90e23e6c23e8871128604fc07f8f9b088e1a8c27a802b05ee198410280450e6e05a42e1894512923f4401d826b06060bfc7da8a7b1fba0b1439086a684d719543888aa313222a743938505254e0e6c984403b9fa23d5401d82a515520efc5b3403b83c60dcc1c68fb5060609ac14687e707920e747b98cf703fa3e8c7648179042600ec588494995420efc5af4945955a0efc5b549439a2e21c2494c04f1965249649283c11561249652c83bf144123fe3938aa3078e292a0b4d3ff24e605a2438c20509ea1a8c41a47d58faa0f1c1df8a5e906b20d41e383bf148920d654e83c114351f5655c83c114591a8e27a8367219a1a8c07f80808d4708141b384f50fd20a1c86680450e461cfc45f88890d461ea655483c714a11a8e022925314aa0f1c55644f5853a449c1ad814d1f42111c27a948b02b648dc64b414d9ae20d6c893829d0e3e053435146b58e6e) (ReplayFast.packedGroup 6 0x298e38986ad14ba10f441589f3183127be1a789ef267e30cc80b49efa67e2e8a3ffc64305960a1c27787650bca1ffc401823b136a27bc2998ba319ae2e124f7c7130d5a29747528ba4936b376c35681109007478c8bf82c50596200c4f888b5872a20743cc8a6307223902401c10915da04423ffc34f0ffe06f411d86dd115a22d4444887b0c6a293c5d189b517a51ffe4f89016895716040058055120e041c14e82a510820a4c1518a9d058a0d6408a85ab05721ffc390855d0956102466582870c3512ae0058359058a0a741528055120e210408382b905260a8c54e83c9020645fc165834f070a0a1c23584ef09562adc1dd935705b20f2c1ec83d512222b5c5dc89ef17f602c4527880314f127be0de8a2d1422278c20589ee95af2b5c5624ab789de0f241a78ab708822b9e41588ad0db512ae081892d095651ba55bc4ef008a2b123ffc00b06b20b1414e82a500aa241c420810705720a4c1518a9d0b561604081835f069e0e14143871f0afe17ec55b83bb26ae37c416c83cb018e18545738bb90ffe0f1c542920715011ffe1878b350ffd2b9e46d8ad78d621acc6128c6117e2315255bc35f06b20b2c1a78115050e2adc054909d1d712ade2fd83c908e6138c06386170c36102423584ef156e11044678c230b9a314a55bcac50802233c55b4ac5a56a296684288c48c370b8430d8441087a3fd45d7461b880210f481d44018c360f045ea42e19436110421e906918510ae639986a5239e15fa02ac00b05960e14151871f0052052413d841500aa1fc423684450299015600583590572002c15180290292167c2db835904f6105438f83850596053423581690a6a1604152829d00aa1d346ad8f4d196a2444363414d888e5094200873501521c3a02ac029029210541628359059611ac2778a0d0e6a01541708d97050e053411d87838f06280e0228441002d0536165834f029a014c1f283cb14b11e0e30c8bf31e0e405a0a6c34f029a01143bfc441192e1b6a0a6c619069e321a02ac40509b21c3c8e482e2801701541c690810fd2002c167814d1a4a0fc45a1414d859e42041b4814d16bd0fc63ac8ac48017015438f838d21021c1c380870b06d21e0c61a80710e1a1fa4501800b059e0fc42f6877f0586151406080c507c2188467b85de8eff1c341608447291621b45a480c702f613ac62843f180aa280c68b90810e0249f4005810b0b861e0c1f887e9059e40dc38f838d21021c1c380870b06d230d493e8447291648dc4f2803b07c21dfc7568aae94db3f7c17f8fd280174204380927d048a280c68b83c900aa1c7c1c687070e160da43c18c3500de0dac38687e9088a1a542c0846508c6101c1678473206e29b4161854501820d241f0847517d6059411d877f0afe17ec00580451975002e005890102fe403a536c7010e1a0b040b9948a940742043808055071a1c2c1b4878300de1c343f48b61006632cc3ad8ff10a72117416790d716bd005e4f08f07002e237c472933310f618c463248f98a2e11e45738c59050a317228bcc2f18e21e9463741e59eaa145c0bc8fa280ab015468b90810f061c7c1c687070e021c2c1b48c3514da49f408a86c903ca170c0859015008a27845cb89c909272e2c67a8ba887e3042c2e186c90c32338408585c30d9240520f2c0551a2e42043c1871f071a1c1c380870b06d230d4536835905920d3c037927d048a0dac38681150fd2111434a858108ca118c2038473195e0fc41258599092617e40f28c5f008a0cce65386ad18d2317495b8c7083cb1d642588c391b410346280846680ab1e0c0378c3702d242041c68cb31fe20d6c8db871f0e0e1c043858369186a29b43f4835905e20b2493e82450e1a2b5c05990fd11f21b2467381e5080e110c22d83f1041e01540228bfb08822ed45888cd1030211e4501405580aa401c7e2900f1fe63ee47ec8ed10666010418280d083cb50940f24ce78c324054670c04519b33c1c8094ad7a1021c0493e878300de30dc1c68cb31fe20d6c38f87070e160da461a8a6d0fd20914386845d080e11cc56b804508822ed44868c4518ca53146364cd1976a24346534ad7a1021e0c38f838d0e0e1c043858369186a29b43f4824524fa0d3c1ad806f186e32cc7f885810e1a117420384730faa110464b86d894db111c53647838f060b5a439cfff15421e3c282887315ad32ee5da926917b731a45ed8af3077e49ea480c723256a423c45f88a1174625e45d34783a1020dac1ac87831a2e3e844808b78995f1214245849298bf0de465386d9115a21743e58c2f249a317a480c3590e0249f43868447291605cc2e1846d08de104c26f91f48f070d645bc90810e0249f4657835920ea23a41c6819704761fa41ad8245197624041e48cd10b86042c23884ef007611047528c41149e282c3c18c2299a31c0438691e4995f0d645bc8caf02d232ec2e18cc781ba00ec4e44cbb86b22de4840836906d6180c7f8844708d60b84a454caf86b22de4840836b0e161c04386844d02e6508a3eaca290faa354452e4c87990e110464b86dd26b63c1c0844c97915a4ccc5d74c87a56a28a446293950a6531d61e48acb116230fe29987d5050a297261bd081071a1a542cf8cb2981f080c46849e9803e1c2c380870d224615fc6c7861f0bda1224a63420b93d2082c5ef47c18bfe04223d9c6110c8d))) (q (q (ReplayFast.packedGroup 6 0x10d415d82170d5e100215dc00b054a0f2414e837303ca0aec20041778ac223ec0bb43338882461a170c3c905c2080c220882920d240849d7942a840705dc58f8202857715842cb817685730a941e4829d0aae0aea10fc149005200cc3b9875b0eb22d845988071236e0ae430f82650aee0f8422d845719061034264821e857346dc06091df0da2087c15c846127c10ae624a84c4843f14042598217159631d410f8fd8840715843de817682bb0154019877300160a94149875b01520f241c2856d054605243a8875916c20d1414e82870e3e1604101815d125a17ec2ae8eb905722cc4038826507c20f2c19983f50803110459a882887eb10049df86d286670a941e4829d0aae14cca0c918685730154019877300160a4c3ad80a90546052438f829d054a0e142b6815d125a17ec3a8855d1d7219442ad8103068a178c5b087590406160401483c9050e123c01d8441100e20bc442887b05720b5416083d712220f84235823b081218c43398ba285731d6c3ac91b708ca118c264415d868a2d8401987590eb61dcc0a48203020603d401487510a86187c15c8071236e119422e846304ca13242bf83e1091a1ccc64184b318fe057215ccb3105aa19645aa420381ea00a406080b5041e46d460482030d961ccc226857f0de608dc1f042038b02150c08a82d508ca117423184c905721234368815d17f6011447c833282bb3ff47ad815d200d02a60988603082a429a02ac00b053a015404080a88213071c25a40a9801601544468d17058a0d7c1ac82cb054a0a7438f837323c602a40b481090fe2042c3e18ab1040603744e486b31385072628d85ed039220145a442038496080c66a8451018d0f7e30c89f11f9e2fbc7de41098152002c02a888d1a2e0d7c1ac85c324fa1bfc08485ed07be2f340638cf70916178a1efc24b207e08dc94041098016015468b80a90b8649f437d829d054a0d648f1877302d222341af82cb0e3e0f7c084849887230e443568b91170a33d45d1439197262e9467a8b868213002c68b85c324fa418415292930e6e0b1416583730186092c3219281045e26d408484a907ea11641ca881d0f320e44931806b01ae00dc7f54391872238fa254d27d20c21bf437d86ff0ee61cdc16282a306e612a42fc84130d520824258c4b1080d12a6084831d11690f7e00580551a2e02a42e1927d0df61dcc0b491e3111a0b141af835905960a9414e871f07be126605280c722ea1146221820b0d8d0f7e93e906104964a040de822f13e23d5c7e08f7516d23f52054c00b00aa2234096835f06b20b2c2228271015211b423784130a02030c26e8dae84e3166459188948153002c151829d054a0a4c1ac8055025a0b1444688af068a111468b835f05960e1408a871f015209c4061899d03c2082c18e82410d921b1c17191748623317463485ff17b509c62c090ad115e11141a780c70c86092c02282e304e20fec23584ef0db622b4455885d20420ad43568cb1275d0ad662e924d185909c638785590aba09c453486ad14ce2842138cc5d142a1f0463440a98016015444682a305260d14222812d06b20b2c1c282a5053a1c7c3d580a9018626740f0820b063a0904363917484831d6c1ef82088417104c488846a8153160400590ad058a22bc2228d1706be0d64165834f054a0a74143871f018e190c12580a9037a082c2bf87210482268c5088c01142d090695a88bf111209c4120839884e329ec8ab8a1284171eac2c084450bf615741fc846b09de296495a8985141502a63d584450a8615941fc92db1f4e3fcc73b90071ffa034c188405580160d7c1ac82cb022a0a4c152829d054645fc02a8907153a21040838103015212a42289357096a0f2c1ec892f056a138422584e70bca24ec3f8927d08aa1c842608271136a04243ff880313ea44cc1054271837a27c451690051eae39cc7ba8ecd1f4a402c24c82709277170c08580dd258e24ea228c4a901520154503929316ba1142503c00b23c612a40548055120e040c083829d054a210414982a3153a0b141af835905961c7c1b985c302161f0c5588699140e298ca128cdd0bc9298e08181070896298c2f58d3b125a01140b380dd1391298e2809022940f042c2e189ef8c323382254c00b00aa241c081835906be02a422480c7096a478c22690ad053a0a94420829305462a7416282cb069e0dcc25484b313dd28162558bae93df31d455844a980160154483810306b20d7c0548449018e12d4226829305462a7415290ad070a0a7438f84a88c371ab43598a8506262bca2abc29d0a3e215c0e944b587aa4d5a254c2cb050e12a4259c4ab0da62eba255c6ad0d662eca254c58107921eac2ab865103a6215c33882bb8a66220c5d741d3918a208495a84408153002c02a890702060a74152884105260a8c54e835905960d3c08a82870e3e0aec3f8846d08de102421984a90966244425a80a903a632d466a935701ba08e430c85190c3631d435789c88577002c02a829305462a7414e84ab0b861dcc15d80f307ca332c4cc42bb80160a4c1518055153a0a7466582ba90071c4c356899f167e26223ffca050d5a281a15dc00b05260a8c02a8a9d0956170c93e872125261cdc2c089070206041c14e82a510820b2c08a828706e62d7432187ff08d610243b285e513de200c11d8a630a662e8c21e82bb1829) (ReplayFast.packedGroup 6 0x2eca101c6c9079216043a5811525b612241fb855d056a445c67b83e107960f5c5dc8e790c5603e40988285268104c615c8c0681f3145c60240b3802e04b401e859902ca002c151829d0526008c22281430152015415282870e3e02cc2bb85fb040617b402285fb0b3204c490a8cf701f104c62fd85ed0e9611cc24485db0d8e04c41eb88d1016e16ba098c04507c208ec48040b38bda0a8c149834500460e1438f8581008a02cc90a8c5119ee17ec07ccfcd07c102ce2c080450e964b6c2ae911719ee43cc1f0403d80160a8c14e8293068a005c0118445028604b40548055054a00f43f8833f16a60f2439080b301f20f8410094150bf641b409884e315960ccc89187670812237c444882b19da0ae61df8bd682631b2417b8fdf1fa63acc55740f998e626749a58576816700f400b814300160a9414e82930046111419f80a900aa0a1c61e8045088a045495a88bf1112217445080b32246102433a852d17822b3c6128353184d02ce08a82e107960f84a0a84e320d900f600582a3053a0a4c1a28017004611140a180a900aa0e1408a82a50e3e02cc01e854518e6267407c934b0afe1bf41c840f98b5616042398130807b16ac2c08345088a078c08a828707c6056c23a83e10ea208ec1258201032e00f437e855d0572448c20980f911f22df215cc6c907c208ec1e4858108e6329c15c86ad06210ae680b89dd1dd103e615a82b9294621fc444885d01f10ae65fa8d8317c90ad66118bf918ca1e9463440f9856a03e43de8a1081f30ad43de8c5918ca4944614403d84760f242a183f925b615fc26385fb0c3e46ec8248bdb018a0b0c07c803d11f22fea01ed00f1fe63b447fe803d1a6d02ce2c0800b053a0a4c00b8023028602a402a8115054a0a1c02292b5117e222415c86fd01660f2c1704391a2460d2e23182d485c3011417040b38b02011495a88c710f622fc42e8889088a0454143815b08ea0f8411d82010166448c20484130cea14b45d194a317bd02ce02292b5118a1e341fb80b327ca1322059c473008a02ca15cc00b05261c8c1518345002e008c2228055070a0a9415c8c73133a4d2c2bf42b9808a1c7c1f183e10ea208ec0cb870f0afe147c2fd8281a11e2e8a098cb8b1742360c5d440b3a56a1c9445f88c710ba21ec36f80b3077e18d45b240b38dbe0efc3f38b65278a2d8a054c00b002e0a74040800b05460a4c00b812d111a111c0548055053a02cc2f6851b039221b407381f907c226644f283d7068e29d2073d0630bbd02ce00b8d1725261c7c00582a305260e14096888d088e02a408585c312ce045414e83730c3200ec8768f071b9202cc37f87212026151c1ef8493172d02ce22383f9291a1a9a054c3450dc21ccc11081b8802f0154005838505260a94151871f015202cc0a481030262039c39a8017213a25ca00bc00b05260a74570801682bb014c4888b0f0981005e0548619016604c4005838500aa0a8c0a4810301ce1cd415283c90216170c0b48115053a1c7c01987511d7205747838fdb1ea6005c2ab8bae82bb042c2e1800b05262d7c0b482a5053a0dcc0ae8ca9081a22740f2415d8e46002c152810b0b860a4c5af829d06e60f8440c91df07be0e4415c40e780160a4c3b988d907c600cc4ea907501ce0eea098c00b054602cc0a48103015201541c2829d0262225c5b080330eb624b4079809f07c104c605980a92526042c2e1800b02d2015414982a5053a186401d8f071fb640447a98ae1002f042c78383c908821b5400b88cf02f2282a091c4670d32085a059c0a900aa002c1c28293053a09ec0988603082a02cc09187f10a7243f439a875b050200ca091c0b30262002c1498603082a09ec0548055070a0a9414e82a30b0216dc29a873506960fd46b684051b2e178c2ee815d03aa17ec64783cb0246224c46f88e311ca22243c6887b086a2fec9bb8ba8886b002c15286d70a3e4d6c63290bd15010fd639a83850e3e0a0478386190e6a00cc55787510e1e101402986c921da36e47f08fd706023b3a1a5c0a9016616dc39a85350b0204c400582930c0609ec02a8385054a0a74143834b1ada10140228d970bba05742fd8fcc86970a04179c04517e502ce098800b0526180c20a827b01520154152829d05464a4c4b38447080e11cc059858100760bcc3a6853102ba1c841e5834b058e11ac27783f515be204c57543f5886a204c1fa8c64886b312c53b83c704a90fd65278c6b078e2432179c415080e0bcc1fa83e11ff6266447b43f599ee03cc47b42f3888211cc66840b3888e105413d80b308da119c1638e79141905761f08d5b10320bca054c05500160a740ae80a919950cce50a8c2d0b2231a210fc3c9043e2a1450a8c2d18ba0f1c6a542e1a56a22fc45e888910ba4084391817685770aec10fd1ed240e087a15dcc0301622a1210fd485150105de86186b50f1e4934374867118a902a600582930262180c20a859f0152111487e875b07d241d4836941482bb002c151829300aa0e1408a82a5053a0a1c38f837300661d643a8875b0ee602a40a4856d079200a40ae851916be087c604892d0bf62cc403891b704ca0f841e5840d05761994683872102ee01141994177879207941708409099213bc0bb8441247d0aee005829d05260f842068b3100e221f41e585fb16be00cc3b982a507922d8416d850108ce)) (q (ReplayFast.packedGroup 6 0x43f490810e0e0154122870124fa1dd405484590c1e420c068c03b162d02a623580a789de1dfc3918786811b00043f4871f21021c2c386836908461c0438380551d7201bc1ac804f04c61dd41f28641049e031c235844b16f101d64bc94c30d7101862d2811d16f10156131891b06b600ce3ba8d9d1236096c2f98bfd014a08bc11b8209256612e432540178b4a1a52005cbcb02ea3a8479f83011e75000600b83890e0249f41b5800b053a0a8c48a870b0e0e1c3478082930e3e0dcc0008169011a10344ce89990152151464180331a2e170c08580f305aa01c402a845b042d015602a8c5107ee12240684055a16a029c1ee80550bf239b410b4055a16a531c03088d1082612c2019c08d002e3c044ce800b053a0e241518915052610340548c830a8a00044cc81690e0249f438682a506e632a4624807507fa179402a80330eb60ffc098810b13de079202ac2cb22fe01546f4893b008a27c41cf8a1514224d6c47d4075802e0e240468c491e0232a4005829d05462454149840d015215140008999079605a4380927d0e1a0a941438373025a00cc3ad85df026214ec08583df002246dc03a81e5008a087c51741318b860d2c4ba412d80160a8c00b8f0107122454046899d01523124654800102d21c0493e82a5059645fc49d839f1fe202ce8fa846a815326743858701088e435a046c017000205a41c4870124fa0dac005829d054624543868f01054a0a4c1b980a903c6345c2e1810b016602341fe844305ee1b2407983e108ea092c12b80c70c420d342ee82c703c200444f88fe31f9e3d4c1988f7081e70d641af82c50596031c00881c907bd02362e180f307c211d4125825705ee1b2404680c5069a0b1c3f9846d082639e2046c6c90216170c063808d0132018424585dd191e085a079c2c523c604c2059c70b0e02111ca45935f21ae137c163846e8153005c000816907121c0493e836b00160a7415189150e1a3c04152829306e602a417880b3025a0b0c07982cb0262004421f844308e214f48fa810b09ca0f7a079c3e108ea08ec67780f30a76177c08583df002246dc50181ea82630b2c2368011082a042c9638ab0825b1c2c380844726be435c1628b608167005c780800b053a02a400083890e0249f438682a5050e16042e18ff10a7e34cc3ad83e5047641d436787828003005c1c4836b00160a7415189150e021c3478082a505261a5422280b3000226740968131014a05941a589e882631c04386823715b900060058293053a0a94151801707123c0448a836b0d2a02cc380927d0b3e0f242c084450e160d84386828706e604c417b86c902e602dc06080c506b205941f08475069a27a42bf823b05660b1c20482e908be44ec5f085fb036200040228bdb108a2ed4577882517ad000636481bd1cee3c540c38000837b1c8c95a88bf111219d4140417382621b2417b927d0b3e0f242c08445050e0b0c0de835f059609c40b980610eb60f940fc823b049601140b2831114d2016c5358a1083f30b2c3648f151fb23f1473b818717dd06f622283e10696092c12b9123195e031a0bbd2b5118a1e3494b4173888a0c742099123095a11aa098c4450d4e0884a1140b38e0249f42cf83c9088a1c2c38680b302620f2c096935f008a1104414902123da2eca098d27d088a02a40b9804528462812059c70124fa167c1e48581088a1c2c386828701660f2c6548c49025a2fcc22081d310521e3481086d9069e0fa41a5875b224611cc66885df0bf61db2096c3cf068e10642bf40b3a4fa167c1e48581088a0a1c054817328460b0c5f9844103a620a43c690210db20d3c1f08475069608ec677912308e633442ef85fb24f624fa054c35915690236209891108ce5094221808d0981015616583d900a90216736846a80ab18640de89f11d9a39cc7d28c9d1ee900f62cf8415088a11b200bc00b053a005c040803d00160a741498017004602a402a838505461c7c042874b0bda072428e80e719ee0f8446c89990e6a4b646284085807a005c0a1800b0526008c0548055070a045415282870e3e186405987f102161cd40428413025a0f2c4ce8c8320263c1c3918f07136a4ad445f88bd111221748108176825b0f8c098875125b1021638f800b05260a9400b805501520a740a1803d02d202cc3f8810b025a0dcc0428545081a267485a83df190600243638c0f07d203743ad8043041102160a1810b03c60e1408a83e103f2080436482f71fce042c30c80851e0e26d44398a6d073102167e78fdb1ee2021476341318bf2056c1f08201098d02ce01e80170286002c14980230152015408a82a5050e16042e1877324fa23644ea83e30dfe1bf4390823b08c611741e5840708e602cc0988ddb211504c660e8c4d1bb61732059c0b32116481c08840b3a40e313c60f81110b9900f6005829d002e020400582a305260d1400b8023088a050c09680a900aa04541528287007a16640b280b302621fc419f8b530aee1c842fd86c904060ccc3b388df11121ef46328a110b2230a2101c5c5088a150c7fc876711be2394450887b0406448c8018413158e4ddc15a420388e6122415a80f926ee25e45ff41318bda16643a582a3053a0a4c1a2814300460e1408a82a5050e1c7c2c085ab0792080c90a8c5103fa33dc2ae83e107d20fe41e587591772131c07c8131050a) (ReplayFast.packedGroup 6 0xf6c1ec80170b0900ce840838d000204e421b802b00660d6c0d083f123fe0be41f04033800201cc09c84370016420403a870b0e020d84386838d022a1fc466783a5026a05bc03084b30c3200ac17b86c90052077c1e48033010a110478380771f6e334491f8fd71fd23ddc73a84cd066a086c01a80d705cd021614684770e462b3461f8ca31e92237c6bd8849022227cc28392848067186436483c903a600cc42c8cd908121c8c3ea8b33145211cc2998a5d080e19ac34740758e161c0422380750bb211ba030c073088a2d9c2bd904716b5008e633858f1855002e0008139086e00ac03985ad00161474011829d011a139403089991ff626742f285df07fa0fdc3ad808480c300042e083a500460a7466785ad011a04e421b800b09ca0f242c0828705e61104410878d0f4200ac28e802900c2029c1a786d90db62fec0bf861b09e22f4418740a787c211d441b8cef01cd018600085ad053a023409c843700561474223866100c20e243808075014e4d7c86b8d01246e05ec275875b0dc501860d18c4307c21d6c1ac82c51b260fdc5064023800204e421b802b00161474039838d2102358c05484e5034601cc62183e10eb6364c1fe83f7091602ca005c0010b82333c1d283c90b5a16040308287053a023400582f30796008a046c13900e604fa005c001074a018414e82870b5a18642e0858100161b241798f07140a405a005c001199e0e94030829d0b5a18642e083c90b0204e421b8073088e198401d8441105e218c00583890e024d7c03a90d70582137c91b820b19a211ac43a840925e62e2a005c29d0002170401d8441027210dc33084470052077c1d28ccf079216b42c081150346002c04683e1018a1024162877708062832030c0010b5a186409c8437005601cc84080610153267487780750a8a0b4a03ac447291501860008d63071a349c0d181152102333c1d285c1079216b42c08139086e01cc00583e1018a110c1ad8b790076522c22084df25f6023202ac9eb0195013e209815c8067286c054402388823c1c09140178e021c3422285ad16ce15ec519921e8017068c0cd83e104722f9a000c00104c61dd438f80231b8e31ec1c683891e020a4c15187070e02005c030891500aa49f40b480950d7e029c005841309f6130423983fd090a119c01985810796013c5da807510de238c4f08768809f01143ea400b8d92015414387750d8e1d8c07a804f079603cc5dc89c900220b2c1f4800b0452061c0c0813081e7011439180f3166503d614387750b0218f41f482cb1bd20bcc4e440a78e161c0422386a126be27943db404f8eea0f8c01982cb088613e4237403384c61dd41f183e506b2093c0634023809e0a9414e82930002098c38f80a71b3a246c2f9802306b20b2c0198109125e11441e840339b3a00cc4f282e2814f0004027829300c20a746658001009e0a4c03082a5014e1eb41e4877505960f8c1f4822907960b1c151814900520a7414382630e3e26741eb800d23b20474231843308c2115c44d86a51b8642742fd8d070e4203d420041319e823d6c36a8b4c81eb0f8c1e5804502e603d208ec0010eea013c05382cb07c60fa411483d723b2098c4ce800d053a0a4c2068061054a1eb41e483cb054605240818029161e0e142b682870e3e047484e8d070e421cd42d290f5092a061c260813117722ed45888217030226344f180831d7904c61f183cb008a05cc4a581311dc614ca0c3c4fb0d8e18fa0b9c045042e164c4928131905614ba08ec0010eea013c05382cb07c60fa411483d723b2098c4ce800d053a0a4c03082a50f5a0f241e582c705460524083810300522c3c38f8bf70d4a1dc422e803b088204745e787650bf6048a096cc2f1dc630a2091c9e1230d04762209083176a27242608b8b0246161c43a8254814f013c000829300c20a74665804f0546000414980610292040c14e8775070a029c1f183e9081a08a499780ff868e0b5207ac94b1dc614cc8c340f381fe016c60540a7809e0a8c000829300c20524081829d0eea2c3c1c2856d054a0a1c1ac80a701e603d41ac877514660f9431d8be311d103d6014877501ea093c41684710c8a17c421940f58f5a0f241a780f500521dd41f280dd1d02267464185f105b631dc2a1811d008a2fec30d8a10823b28b473b803707363d6a079c0010f5a0d6413180d1049e331a068c0c7105a112c23740a7809e0a8c000829300c20a9405385a50f5a1cd40a4871f213a1b241718d06814f013c1518001052601840a4829d0eea2c3c1c2856d01e60f2c4ce83d9014a08dc05385e71259029e00087ad069e00a41498061054a0a743ba80a70c9617c424682db01a1029e3d680a681e716942c0829300c20a943d683c906b20a7408a82630eea0f9412786390c8218f4063892d089611ac204803b01531104046c43d182229bc60d87b5178501862f7825104f636c2027c0010e3e42043f4870d0e0e1c0438583690846015475c806f05ae0d6c38f90810e16000438683690fd2108c380870700aa3ae4037804f048a49f41a7835900c205a404680f307b2029406e82370c8e13bc4e4803b008a2b1427b80ff015227b2079c3590eea0f94127882d08e102a61428c0a811b00043f4871f21021c2c386836908461c0438380551d7201bc1ac8061069e011c027808d079602945bc81690e3e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4c5748ab9077a4cc211cca8d077e2c2a119c7fb0e7d080e08094ac84032a4c1e38a3a83bf0f141de8a44837b06f4361930b0c5200545a741bd837a077c0008201040608cc0fd83c50786163c51342338406077c0de80450465080e101820183be06f400080450402086c119cc3d044f01cc16b8221869e04fa10dc1fb0b1e078451e4201837a0004022872311061cfc46281e50f1a293c1378a34837b077c00082010b02086c0de821f83d6164c0fdc1fb078a0f0c51041bd8eea098403981bd0b09086e02282178e221c8c415820a837b09840398dbb020206f4014801d029d082e3ba852e84030804101c2fd0ced08063ba8001008a220c391873f03ca28641bc89a106120c341f68eb083f72a3c1e38a3683a7074c51a41df83be03ce2c080f283d707ac1e283c312f507ae4c783c712f907861e381e083bf077c000804503d64ad452388bf03a63ada0f5c001008a4ad4462878d03d607e61378a4e83d722fc75b81e5917a4084462878d078e0f14489890f0d4507861e28a9483bf10942d88ce283a70f1c1e28a8c83931ccc1ce41bd95562dca0d1c58b1911068605a8ac28337244426441238246090a0cbc0c3091d061e1f693510c9d05ce68a81fb034d029e84380a7203d05a60a182a9084e105412f802c82bb4d8c578414d8b2a27320a4c59313a504c60988bc6827f1c444584139808a2eb45c48ba70a4a2dea096c8350b2a04b2088cb8b02222e5a09ac40b230504c62ca8589139d04b62c68a7082532e5c3968bb2809323240244123824616542c489968247266c2c68ad8823b23740fb8083139504462c18ba88213308c2058bf881f317e428e84891a76314468581fd191e499207ac2b7100d03ce2128ce281cf1c4c5e2404ba7c2011c0258095097e02e49f340cb8dae174c6a840bb809612fa059c6d709de1f2a054c27d05a5029e0609488813b03dc36c408d851e031a042c35d05a101de8fa82d680eb3e649a94061a19e114c47b4055985e26a45e1404f8dfe1bf42034035806a089a01dc5030fa100cea24832280530b5c19d82d28047194c005c7131d890006000800b17d234fc1ac85bf00e609840d68233027216cc4168a9880170004667800b26f645841e4843b1ae204e405d87e91e021ee40148367112e076c011802b0a3a0a1c039871f00aa0534019804500760ed41e589e1245e013c4b383fb177211ac15d82ff09de1e1a027d22f00ee1da446f88891142013c540928f15dd013e8ee89790812337a01dc339212e0b52019c03b00aa002c21d80011ae204e405d87e91e021ee40148367112e076c011809d005614749bd9161199e01cc03087e9050e00a40158f0106ce1d3438f8373029a1cd44b0804f0066160423489e1010900ce08a816f006603e44f081a300ea0f2c5dc8ee3078e2a02030c00100164dec6b88139087602ec3f48f010f7200a41b3889703b6008c667802b00e61c7c949896712e61c840308581204602162778e791aae0f2c2b9407795ea0f1c543406180760154000800b26f635c405d87e91e020d9c6678115050e00ac0398a09034601d41e5812d00c231948998c4480c30184938888680eb0ed419c83e080c3494c6358929189500ee02a800100164dec6b88139087602ec3f487b900520d9c44b81db199e00ac388873700761cd45078061051a11dc56693970a3d01860008ccf001610ec6b8937b0fd204e405d8f010f7200a41b3889703b6015401d872300e61cdc0158735141e467438f851d029a379408a873f117e231445e888910ba1e34810851f14e628a41e389170d450156000800b1ae204e421d80bb0fd23c043dc802906ce225c0ed8023199e00ac3a680730e3e04a42d684450c3a2a6423682d509de39e445b834f1aae1c84029c3cb0f0d013e1e4882110ae1e3403a8c6504de2ffa019c6c91ce2015476540238912104c027805307a6490a00bd2071dc6008a005c00b06b60a7403080a8801700cc00083a5027210dc039800b026a005c2728ccf005614743f883c900520234059828700ee11044148821010a40843c68bfb13c21da41e580a7069e1b6c30d84f118c902ce0468033000201cc054835916f102a60198001027210dc01580170a3a01cc005813500520b342a280a6811b000409c843700660e94039800b026a005c2728ccf0fe20f24030828700ee1104410878d16b613bc73c86db069e4002042c3c91042215c4148855247e01d40bf8bd718da0d4c6374077808a1c8c5998077124a30fc2c78aa680ef01141e4882110ae250c03acb2120d24d0c8ab840b185501860008139086e11140198073001604d400b84e5005614741c690810e0215d42bd80610a8a28cc1664061832e489c1f0820506b20d7c5db4033800204e421b8073001604d400b84e50056147401483a5199e01d41359023071246ac3dd89030bca1d6c67b8584802f000400587f1199e0e941e48073026a04e421b8017050e0a740308085006601da042c441176a2ebc2558b2080ef0f24022872316662b3414684770d22021444286eb0ce10186223803b08da11045da8baf08123cc2019c001027210dc1358445074a005c14e8287199e01cc00581350fe20f245ad826d09de10242098e7920020d3c0198441175e12ac8444033808a4cfc2999088802f002c0008139086e00ac039838d210201d40198545059a) (q (ReplayFast.packedGroup 6 0x25fc01c82871492102c2929069149e305c17e403d8e3a143401e945f0e6609e43bc802c831f162457e418b91be22b426b9038823b11e4760405795ee0f045184039808a03cc02b8b7701e6015c01c835b251a047201cc03901e6015c0008711055222b408e928d069e26545d1411d8002257a054d0391755015e08e873d01520d6c946805683131d849854057823a062c2ca80570e461c440c48981078a48fc31389da831304740c5859500ae06241e284f113160dec4a0418b81520d6c946805700722a0a02bc0a906b600e408e805703164a342c0800127861434399844d0b92157c08b8fed20ae1d8483c82192615062e08e80a9031616541ad8001031e4a344d3418f823a015c054818b0b2a00041ad87230b02063c03984f109aa2c1c32a90ff1f86424c6948b46831f13c484985fb0bfe0b444d6418b807203460008b00815304742c080570e3a000401c80a901a209b40f083c5078616542c48a2312f6287c278850d00e61de4a2f818b14561ccc92f803d0949062e074937d081217fc87e8a2481a302a40688a9f164e2dea068c0d103131c4441588ad04dd034601c8b750072293c054871115062a9c144818f062502a601c811d0b02015c38e8001031209b40f081d30b2a162427881eb01a201cc286945f0ef24a341a78995115640840c58a410152259c15f803d0391062e07494d5081243f410041898002062c2ca8189044e269a0c4c18b0e2220ac4568189132a063e1a7928c831316540008189131d062e0008039152a06267a48b06829f06440c581f6823b1acc08e8039256a231445e878d2042053c1e283c3149e20040c4414fa56a22f481088c50f1a0474000814f03a6247449082fb0d45053e95a88c50f1a22fc00082b2823b1acc4414057808a015c01c80f31286015c08e800101e6220c7428a3e80af1acc02b835b029d015e02b80010072063c0fd858f03c1063e110814fa51a047202bc057007200040a78883078a293c17d92b5118a22f43c690210ff6062648589090d45053e44183c5078607ec34d8a1e80af1acc01c811d00ae3a140008711043620ac456928d069e4f3a02bc00100724ad444188bf118a22f402b888911421e3481082fb160e0ad46a9891d0d45047608e8039000203cc4af838f187a26ec34d89b8823b00040798ae5000200e461e8254815301cc1694057823a07ea01cc001007203cc02b8ae50eea067c34684dd00e629fc16982d71de6436202bc03901e62b94130814f0b7e29fc0398dbb0406497a01cc05709860004079895f042e02a410b803900ae2d640008775043e353c1e58b070caa063c86388a10b02061c35c81890cd1034654883c71471015e00080390eea015c60b826103b609b412e83e507a60f5403985bf01a1076e02b8711110616041308001251a01cc1a78e7f02024224a5684ef1b09015e000877501e6257c10b821f1a9e0f2c0548b070caa1c8c0c790c70ae6222445082f10cde015c4d3418f8e4614ba09ac2b72605047634d81d280731dd407980010072305c08e858112be04d40c4818f071e25fc4e389b9137e0f143a0418f826a1cec3ba8b070a5e222445092bf081232940c389b1134e2b444d641358e761dd438882f11376063c4bf89b9138a0f1409a418f960e269ca1d88890a5d062615d87f4823b00e43ba90f31a9d02a61c783c512fd00e6079818f0e3a00e42c0811d04c21a3403981ad00ea15c42b480290f5602a20c3c38f0b1a2bf208ec00112be087c2c08737030e047439a821f0e2220ac40388df110a06240ed89910ba227120edc9ab275e26c20c4c71d0e96415c87e883b08121f3c683411d8002087c4af85ef0eea1c446df8ca51e26158c779889f0c2204540c484090bf60c548c283cb0d1623cc1ac83e104761d3c67287d91312267c08e89fe830f1c440c8838f031628c4544943d15f100e60c785ef0eea16c40c382f302de09843468073035a01d40808163194a3c4c0ed80391ee63b2464e8fa285e70004441821f83d60e3c366418f81e600040c7814f12be087c17942f78e6e2cda179c2f113761c444e2813513710bc61c7859315f5063e0a7800101e61c8c0c7414f8002098403985bf029d063e4af888303d607ec1c7848315f1053e73f8101035a053ca56801d031e01d411a856f08d220b41ac85492949063e1308073035a39fc3ba864d031e192427c922724922fa2155c42b0ad5019e00e806680ff0aac03f42e98a862782012c51100490b9e5a88cb685c71434248405d808e01720abc71502ad0b863a58d4085a317a41c5905683c3078452742bb8a1e17a430642b9952a2a342928a8e811b17cc63c808c856f0f141de8a5a8567222458392bf0caa0aca15ad43b04de2cba159c8a118c50aa651f882a854b1dd42d4944a8547094c1f4429d8e121f8c47e42938eb209a2147c14f035d0a361368882850b369482b90fd07ee1cba140c50f0bee08242f1816711ed09ee12d85f3256109b63e984e9078a2872079c0f3037b0d6c3d340f3837a0004022826d04f603cc0408fef110509ee13681bd010200047f780450e2220843c6827b0b0234ac61e825300e606b416b82d302c60d3c1af8d770dba1124277946c84f709b40de808100023fbc33b426d808a06f4135c25b0eea268212fc6c3260d095657c88011601094621484171269091620494da8487) (ReplayFast.packedGroup 6 0x2dbc08b837d1105052600b800b01ef094c07b41178e464ad46ae878f117e0dec374915081ef17e4049820906b608143f640178016045c3e385b1002e03dc08b814915f2002c3e385810e46120c57d414980161f1c2c0838f1402264208bc00b002e03dc09885f7068204fc2ca811702674f0c0998af9214e13c420480e8822f26441e18289022d04fe0988341256a2314463878d10f604fc57c84f126ee47342fd8601160a172457e413f84de103a098c34112620e3c2078525137503de0058d130016005c279800b002e094c3338081026222fc46f92b50b0234ac03981ad02c6086c3ad813f07c20d641af80f6827f0f2c9bf413183c204fa00bc00b04d6005a059d19d0351005e0a48017001617e439b808106ca19540598581195a02bc0988123278604542e54149802e35140054017801609ac005801704a6036661e85f906ca02ce95a8637117e23143ac878d0165005e00b840901b20d9461e88d681b3002c06c83e1069e05240bb8d2b06f1052600585f90292045410141498016020406c83e106b20d3c00b84090bf2063c2c0873b1a5601cc0d68163045a2f9c488820908924f5c25786c909da4f3c2fd9163115503660058081002e055406c814902ba002c04090bf07ad05762fc822f046e082425785e082930f6c0529043046e40fa06cc00b002e02040aa8409029212dc06c815d256a063c39188bf28b22224583837f0ce905761e5800b0102160439d8d2b00e64f5c0d6815d079e35920aec15d2189063e95a8723117e516410c8b0681b3002c040899d2696434c1e585f907b60cf405281e52086336c4d9811501b2365469541558bf21d6425e8155043505262fc93250412049c85a40d99b2a1c8c39f88bf04322cec46d4017801602042fc8017264a01f410f836501b24ad40fa90c681b31cdc5658149031e0b7c06c421f801617e400b82039b761a4a00bc00b0bf2005c61e8723256a22f481083650ed207d61e5820282ef16649698be6802f04540bb80730b5a46b4005808103ea0f841e583d7068e087c39d807324be0b34143801682bb22248ab925302b9087e005808100e60b3439192b5050e22fc53d8b0709a2090a0fac5ad00e60d645f3891103e905de10f8d2b02ee43cc41b41779a5605da10fc00b010201cc9a9858102ee0f8407f83d68437444c1f2421990ba134436f420b8bf212f4a5a415d82ba2f62102cd43253d080e45f8889257e1024462878d114225e436b86d908e613bc1a784bf0eb20f9a0fac44908d1079637d8d66831f20542c98595165d05561178208829b002c3898889031e05540988ced08124bc20a4c14d02922efa0f0c7130cce25140c7c3bd105505560988ff713ad04fe15c93632666082c15c823926c61a6c5864133a7863fb44d840f780e616b46dd81ad0266058c04c8209018e08b42248d0d04e21364376846880af143c046400b8d6600040f081550016015c1cb8203195a04fc0c78589172a03dc525418f83c2293c5d380f7878a03da09fc18f1601015e0f0813f001605542fa87230e26015c403882f1052357444288790b0207940fa8b9f14aa2e9c5b59205195a2e520fac71316420ddc46941e7852223520f2cb010e4e32b457e41e18eea055400581e103d503363a788270fb220ac46f81b71aaa0c641d3902b03ea088c1e680cc82ab081400581550eea000417887230436079460b897f13760f140f341e5801600040aa82f10436079417e8397057a03dc4e34155840a4ad44628001001608643628c1702aa0d9210dc2bd134908660058883057a087a105cb130b1e2c320f2c00103ca0bc4136800b0e261d3c40b82bd04da26944dd89b7132225fc1b1828902420e0a0f2d2b5117e09b4999413f801604fc12a8202827f079410240f78e262c8409f8d9101ee48fa102c001040613f4102821b078a12ec52742058e460bf41138aa126622a9a101c0010e46002c38992b50432357446286c502aa2c1c1e28a5483cb002c10282210bd607942c0820b0405079600081e5110508861318775205e353c459892e83cb4ad417e81e5146108660008723256a357445f82fd14624a3c5444205840a0004005805704320a3410dc00b0d8a1c8c389882102aa088210cc00100ae0862102c21b04090a3612a8882840b00040058205051a09562c09100840b0004136800b0bd608142398227121a2ab2113c7231e9208865d39331171108164418581187a34ac102921500e634240d5421b800209b400582199106160410b91010405085e2f5820b8c164f7a101c2bd05ed08062fa85b91a5d07e61b7896a83c3107c0f041eb89f617c420f8d0f0b62462c655864f0bae44dc26041e18eea40bc8c541df84020f1410083c31449015e0ef8056822f1c8c6ae906926661c9c2c08595031610244de81171389076e2f48d6d214e1cd2005c00100150726189882f069e1f5c3a183e880171acc0e4800b00720a1c52383c516422dea0e4caf900171acc0e48039050e076c1e2838f16424ed4834800b138e10243298bb124be2e5453f8589174d076e01c828703922c1c59083c703b61c8c1439253111222b4443902110aa354c1378d7b24323b8c4a0892704464f3c19690de83b700e4143925311121c8c10541d384c21a342da807300e9072601c8287008a28c41c781c914aa25fc9298889115a130c0fc41c9871e))) (q (ReplayFast.packedGroup 6 0x1d640f44175841a08240819436816f12740ba84388163020417a409b9e0e005c6ed408d84ea00041584065925e0eda01dc3bf176a0b7c0328b7d00760232032cbb505be0efc0328b8b0e2a35ac6c88657175e01fe7578bb280cb01945d48bb500fe32b45d78b9718fa43e455e4065976a0b7c1df806517163a5c046cd91175d019627d85f1176a0b7c1df87151bae3644239891f175d00ee01d8ba9077e0b7c04d82df077e11cc23c8ba10bce33ec4f0806517161c546b5874f13b61bac41385fb0dde0eaa032c5e70a1e22942f1808d0362237c41188a100ca0eaa04dc6bd10de073474b8b8a807700ec0ed8a57155e086c42892ff08f22e8427884a7081211cc43783c70cce18940008b090e2e02c416f8b6d0136233c05b85fb0cf61a0c14a82a70a3a17940eb894e813700ec0ed8a57155e086c42892ff09e2129c2048001161211e45d08581013643f45c540b180022c2438b80b102bf0a1c188403b82be1c5c01d8a57078a2084437827784ee00545d942779d1a43220afc8ef161100ee01d815f1715086e10d88ef161209a638b83c51041086e55781db14ae0f1c410871702a9076e0aa86250e2e2abc04083c316da208441582df10de237c60981b121fe1af48bc8ba108e617ec94140b78ec22ea4278849700022c241e188211052233c7528851232e17ec11d80b714ae4bfc2398479174222942ee8b8b0a0638c205bc2fb0ec21d640408b6d05be120464681b1079608241d1831f07cd026e3128591139201cc2c18b9709e21c5c24b8aaf07860734437878d0db60d3c16b82d503b62ecc80090c90cae02dc1a48e79060203e404d8ebc83b70a9c14a925f05ca0584475415f8c4a125c0af90ff13922e842c8847d00022c2408f89690e2a2abc07c83c30dd21f420afc15504a61c5487f8ba10bda18940af8baf0caa102c07c835b251a0a1c75a829101ce4a9428e83bd08e621845b6415f892e11f4312896901022d24149821a80773a4c5d490ff17421fac01d40f9976a2abc0408b6d077e48c203fceaf084232b45cb807f1742143c9b7918b13922ea455e88e510f6068c52b829d01f2076c13b8dac80ff108436082cd1d2e2ea46568b9708421b0452b826900fe0cac14d82af139202ec11e847302bd09a652b8e97175232b45cb86070bea2c2438b8223004e006c09882ab139216040fa42238d8209a20e6c715104105a6144815580022c22046c5fb0c1627843b340618b6202ba02bc4fb206100ee28785ed0c4a13c401d8b6d1b36073c61085fb1876055423984e3128e24bc29c83b90b0236249bb828110fe01f442684a28077272402b8d33022a050c5848717077a1d3c01d891880af17b42048425175e015c1de8b09275a050c7f8816900c2073202bc71309e22724287822319ca16042c58bb305060c345cb403b86fe0ef41898ba90f8e246c131858106b2015c046803b17150c4e14383bd0e2e0c545578289175e0c640d88313172e162ca278b8b086223dc2fd927f16fa1c146d64319877a1c5c3a7882709022ed218ac28706b634945be8319172e0c4c18a82d918250c6638b83bd0b163a2218ac3bd06b61c5c3a78827050e0c4c19193c10796056a189c3bd0e2e20ac46f85ed0a2a06c488b85e30bf61db4239882110de0e8435e8bb486232ebca6d90c917650c3e38b874f0fb207d449594ca861b1134399855e861330f44e442ff875e0dc217cc35b05423492179c6e51cb90b8e2fb949685a320b43d942cd853a19ea15dc6c30cbe0a6434042b98e9617ac31142b5856a417215bc2a105510ad6859924c8567349407942a9930e03ca110c4f104410a362f785b51cb61d2420e853884e3460406340d58b3a0352135ceaf04d5038e8db80e31b720b5a135c4fb10621b0421085bb20a50956388825481971cfc462878d01950956441882b031508e611c865f18b5090e32b8d6a8473106c46a8cc2845b25240794227a56a22fc450882315c617ec7454223919e34a446542218c0218bc89a93ae843f17e43d142198d921c5438b8b2b165e18046e742119d4e52fa105cad5024228ba0dbc5050e5618040db420588e640f2101c2890786132a0fac3c5201907860c7837d22bd06de0db818502f24a2c8aa41b78a0a18c485b888102ea21a20bbc37b02ed06a68aa90b30345063e300872b284245748c341778d5a455c9038845110e222419b9021115a4ebc36b86d90c0a437a0b1c1b7278105761c991310fed05562fb814117ba23f207ccd330a1e17a46b7812f005a122407c88a50bc6351c1058c8f098105361088b19078a29820a4c14915360efc58c414987860ef455d40238d5a0a24011413f9ac22af209cc75b07c902ee2fa80bb152d04de20a896a81bf382406f41338e8a27f405741318e921f1208bcd2323a9023e2fc808f1e1103660e583ba802f000435980168167149c29683810a45005e005801713be005c00580b306820d6c06c81310bee04fc2ca81330b12165400585f7137a0b8c7f6814d03163c1206cc01701660d6c005929f1a4a09d4143829f01b2045c2c080251245045e391811681b302cc06c800a822f29ec1b240b38016094c08b813720ca02cc39c4117802e002c129835b07c20f2c08b87231d0a0a1c7718b06822f002c129801702920d6c1f083cb0cce045c39d8e85050e3b8c09c4117822e200434d8b82822f) (q (ReplayFast.packedGroup 6 0x13d42d8825b0be609ec0e5810708d644ec02091f2820f010c0ba409d8e9a027412c895f175d03ee17583d3077102569f08095282602ea06dc19d0f3e05ac08693e281a70ec48ac40b1870a4d22050c14b028e041c29c409d8e36087a04cc77303ca49f2017c167111e00ba047c6c51222023c3d840878ed2238c3c692351dc602742b9407b8e2e201a03ac083039101ae52b81211715016611d87d9037a083202ac601119a2af2020c537227100c611e8634802700741234003802613741ac81c30006094c0b781e306b60d7c03981bb1086083c11a8d9d07ca34b40d685010eb611642d684970c3217146a3901d0dfe147455f8d1105ea00c402080371efe3da479983311f09010670e8e4b1c060cc47214031806200dc72880550fca010442540559c3e38141988e448083383c40e90710fee0e4c0228e24806f034c4e840319ed23ccc7c5833102ba01147c1401384a60d64018801300e6473c71b4013806e05bc0f18359002601ac02084eb17ce083c36890f70d0a1f7c8b58de68083004c039803704a60d6c1af835900f61f7c3ee916b1a0a255c2a18a7f0082030c11b8231046a0f941208d2d0c3202642e284970fc901060398013006e01ec3ef916b12ae379c02c803108d610242a18a7f103601cc67f916106b6150c020825300ea1604396868502de39dc7078a690d0e153416287cd1c763924040804500aa0e541bb889880f701ac039803102de078c1ad90f7041e084c03d85ad0082383a03dc07300b251b2035c037002601cc018806b09d639aa035c07304a605bc1ad835f06b22f9c11b8231046a36741f28e21035a34b470382410b5a02643fb8619092e1efc2e28d050fc9004e03980590062004c72c40598006094c1ad835f06b2139c5f38237046208d41f281ad1a5a1d643ad824108aa0e1a009c0370062004c03984e709d63982009c0db099a01cc001825302de078c1ad835f06b22f9c1078237046208d411f8d9d07ca06b469687dd0eb209042d690eb1a0a026430c849723aa171422a847f1c3a004c0df4037806e00c4001807327ae45b4733403786b629fc0398037046a010201bc031000605bc0f180731cc6381406d8213047e399c2758be7046207b470f4031806e00c4031835b008216b42b7946c808305b4650801b0f0100c601b82530062034c06b8be709d63e7a018c25300c60694001816f03c60d7c931879523120104018806b03fa21f402c406b806201041af887d04a605bc9318793225e3ccc3fb8f68806301040b792630f321f8412981e306be08fc018887d18fd00c60b792630f321f840f188c300821e548c4825300c60694001835f03fa21f47a78ea30062021c24d8f50808305bc93187990fc21e548c4806304a6069401b800303c60d7c1ac80c709d601040f781fd00b2230c10a8e991e8646cc7a2404186b200dc1af8253018e13ac0b792630f321f843ca918900c6069400181e3047e01040fe80599f3a3aac01891b11f3d01060b792630f321f840f1823f06b200dc1af8253018e13ac2738f8b00b23cca01bc063000617ec129816f03c60d6c1af83590186083c11b8231046a36741f281ad1a5a1d6412085810132125c8ea8455008200dc93187930f3220cc3f0823f00d63e1c7c287e50b5a0aaa035d2630f321f8411f87930f0a0d6402c8f291e4e379c91d8f3280b3498c3cc87e1047e20743c9912f0f0a33f400980fb07263d8c7b38f610d62182201bc0d300f6035c01b8f7d1ec60cc42098f8111e640da020c0410142034c06b80371ec63e5c0ae938b1921010693187930f321e5c89787e1047e010419b931b1e52016479340419e4a1fdc7af403781a6035c795400389c62f9c11b8d9d06b60d6405884e317ce08c411b83b906b605bc1298d9d269e0f943ac87510eae1d6c1d1835f0482026400184ad008208d403181ad040e049c15780370bae01ac19d827d0aba1cd2035c001057e0dc4316403780c608d41188237041e078c00082d3056202341338555022e1a1491b803701ae498c3c98799222a1f8403590f71ef63d7479183311ef100de01b8f1d1e8a3cd416e8f38806f00dc0358f7d1ed607b4461406b91ea070201bc7ef222a1f843c988c300d600dc7c6404180e6094c2718be7046a06b41ad81e308e6083c11b82311b3a0f941248001269e42643ad83a306be090404c8003095a081c08a812700821d5c3a8875902de0a7471e8e4d1c0e388419b815d19221ac4734429d85a60abc046829d1bfa37fc6fd82dd1be90abe4a79464853b078c00082b1011a155408b8685053a43dc7168e291c2211ec715429d8fbe07b48d38e1522f6385a020c49702de000416282c90b8e06b42c080411c7237e47098e2703da43da020c5fb008239a472a866d160636041bd88ce808317ec02090f71c6a38bc3368b031b020dec93d40418fbe45040208e4f1c1a389407d8cfc80831f7c41c9141008238646fa8e1b19fa004c99640418fba43ac3ef88390bf607b47008041265a19b4009829c83db1f7487587df228203ec0f681bf0a860aae2e28618853b10442e681be853720b422485a508dd082e1058a9a842308447538a4285270d6c15082b28503196c58d80f284370ab414c802c841b295c557946b16f907a61848c3d171616445d441db949e020c553407b81ae034c7c4405980b201ec2699170839b) (ReplayFast.packedGroup 6 0xf0c278882f0fae21ec05b80b90106053c01840b7816e03162c581e905c62e5a05bc4f11d4a49fc11d85fb0bfe32044a68ba0813b0044010805900e201fe58480f305422a2403f8fef078e020405c407f9612165433b4079804201c402c834f00de01e4584859501e613c416291cd160a06d457e8601008a261203cc02100e201641ad834f00de1c5c1c78aaf078613c457340718fe2160493e86fd215a0b9c9498059004201c403a818d02f2061403f807909e2026657c804116e101fe6f793ff1c0d01d603a8079036e2bf41e18e5f154501e65b78b8704422dfa03ac0750e2a1c5c57d40759056508443f94a316e101c63f8927d0e421bf485682e725260044231867b0cfe1b0c165815b190201c41e5822904ca02047f78999043248ba037caf9071e2df202cc06f0bea01643608021002210844c3867b050e1bf493e80b903d202743ce8075071e011457d8a89078e0712037c0590d82008400884211d5e261c33d82870dfa49f405c82230f3a01bc0f48075071e0114a2b8b0701962c1203acb8b16123a9c265406f847a1b04210867b1d5e106c6618965195a040c025858111ee17ec0378fff008a423a037cb090e2e07d202cc0590bf23a44360809904462c24037801103d20114571406f8bf617fc6188afe80b3008436085f901323a441c78b8b044600841c7804100b217ec2ff8c31174242b45c64059804216442fc822300361b04a4f838f0e2e0be420d801100b2216c431902100de1c84394927d00fd01be3b583cb126a3fbc4174059823e1c5c97a852908121ba433d870321c203e2020c5910c021cac9b3804110ba05e49004041885e4d9a010c04100f226f403789c9002e270c3888cad084a22a48538021137203cc97881150eb60a1c4bf807500b101e603789c9002227040228727004301bc4e480170042270a037c0410b6e010413f89bd0022270482790ab0e8e1d6c37f89c50a7240a420488df111233b417389c280b30a844c84041802227044dd804100b2272485689bd00bf1cac300871513b501663918011138226ec2c78375008301044e18059002e272202cc9bb0e2a00444e090ad137a160c93e877322be1c040f0811507122692020c9bb0022270402089a506fa00844e490ad0ee6457c4de4041802223bc4c883c7077e25fc04089b6804300044d283c5078625fc14989908023004401087ad139100860008041001600444af802100b200e44dc82a11b724b2474b897f02963b6c4dd405980420044020897f078a23c4476800b12be1c6c38886250be21b043ce83d1136e0d8c3918059137e14244de80d51376141c09080cc80b317c438d86c107a226dc4c889c7008a089c2c0821704d500864d280118022169c00080410172169402c800b071e257c74b802102960274178805f1e1e1ac40da8b0480b300442d287750042016412786130c8e0f9422d8b1480b3010400885a70172000458483c502321c5c131877500b2353c1f183e506b208ec13885f10e9e1f6410640598022169402c835917ce0f641684059879600442d380010042017c02080b916120f1408c82630eea0fa4167828700b200344978b6d0a96203c81091ed0b422eca02cc5a5018a13e4224861104e2119c67985770bce17c42048b8b02ca2e8416d91d100b2219202fc5a504c61dd416483e907c6093c1a380c7089218442bb80db1f7500862d282630eea017c01080c717ce03fc1f1405f8eea093c4ae80dc8043031414d40118002004402087ad01722c2408c802100be3a5c5d74063850e091202fcb09172e0ba402f8aaf02d20f1438b877500ea07ac5be405f878a1c5c3ba8d4f079648ba010c0110f5a2c2402080b9078a2e5ca278b8a8023004402087ad0172002c1c7802100022c0c0a5809d002a0a047578a8915f236e403c402180020e3c020800b1d2e2c0a008c04100020044005838f1606008474b8afa80430004008838f15fa2c1402081870f5a02e49438863118e4b0a008c00100821eb405c8bb302522c245cb811900de2cdc0a58b8b0a0a4a1c42d88652042219c3ec80110042017c05b836106c6018c5b640b78a0a1c5c3bd86571769018e5cb812917660eec1db87cd07964fc4083854f0edd017e08c81b1219e17f40bc8ede80431eb45d9812900022c2402080b9023201bc59b814b172e2e2c282928710b6219c43287d9002200843e487170eea1a1c344865d16da1dec1b0837700be06c486785fd047605c40bc83e905923b5a02fcbb30d1202e40008b0902322e5c1dd83b70f9a0d0c775805f0eea018c16583e9047618e4698819480bf02e40008b09078a04645d990011bd60d6c0c686ad0219008638b8f0f0d0e1a243bd8eef1e220ddc1a486cb1dd900460008b09078a04645cb81291766154c0a9817d02f207dc03e805f284a0084008845708b602dc08b402188b2117422a8021022f13045be405f80fa3bfc7818ded08ca118c77e8ef7093e2df402f86ad175d01be2f780410f5a02e40008b0902322ecc3ba85b11d2e22ec5d786ad032601bc08b80a1081211846768645110e17ec9ce41179dbe0604787410d841a09ac5d741079dbe1a2476b40b994ae0e3c0008a30813b046c08c8afa8083367448d87750082202c4ef8be7046e08bc99584fb04f5010606280c3105a1eb46ce891b265628cc99584e701721dd400089df013a)))) (q (q (ReplayFast.packedGroup 6 0x1de447982ef12a64f4c17688ff026205cc0c4402d804e10542868779005a0bbc13a923d026100b606284150a1a1de42cf871d010a09e401688d502c204140d54085a0ca167c070813702c204ac90985d503ba441c1128457034d009e832859f195a009c58a8085017a267405240bd882a167c0138b15010a02f409e859f082a14343bc9065195a2354176887100661d64064907f242103262bb861504ba24ba05ec50d0ef241946568dbf0ec200cc6a183ad06860f5c176911d005902160138415010a02f4883816112d502f605e92570b3e2c5430f84dd28d9021620a81e6804f009c22b8415052214343bc8c0c804f32b483284490192029420a850d0ef22414013813111aa00b43b081610226034c0194027889232b42868779082a241422b941f018a1c7401382ed077620fc2b38084814b434c0528cc111220c82064c4570b3e0392062c59f195a1d548538415020e41940648e850e9625dc01f874d018a09cc0528ddf08ae2c52083c59f0e9a32b43a58755214e25dc01f899d0df6143438387031ae60c346418008820b115c231927881ff2b7c00b8ada81f3143c66940f590a61282071cb030242294206fc0e314fe037a079c34f17d103b607680e39a56037c079858901c501262fa8025009210ac360813b21fa0252079c0df0b0203cc06a8425052a3a3c15387490cb64232079c0171721037e02282f7002e004400081ff278603cc2c080d50e6e0f0c1e28123025a0a6415680de81e74f0c54181870e4e26f2076c5810f8d038e07191611751038e2dc80171746207c9b78425008a08b45cc829700e60a840718b2516ea2e9c3dd81db0239039e5548017155d01e611e807881cb09348d6404d885601244fd804d01b90386287874505090376050854081b717fc8b440d593f603ca068c10f05fd02c608280b080cf009c03340cd82de0082065c047043903163a58b3c814f1c3405340b98e261d3a05bcebb29b502761ad8629054247e204cc71727e5022e20f8cad09f6462c2d881eb039a143c86e913701c901fe2a58b6c80df01bc55740758caa039a018c5b90b6e27242d885b70b7200c42c0872300ea011439f88bd204201fc55e84250b3e16e42c089d913f217d43608eaf019627da03fc0170b021c8c022873f117a40842cf85b9157a27d203ac58109e201144c940718a1e177c6999493280501be0b48bae80b703841f340418652500404882ed005900ee175808e8063282c5418001135d008600880210062010401d8ba880830e3c068403b802200c401d8041154e0f0c0684041a4fa1bf49498ba50ee6397c5d1805b06f6034201dc011006249f43988b8f0fe2008401d8b01289e16dc5c1403ba4fa1cc45c787f10b021c041c485b7022a256c5c140318002008401d927d0e624a4c0188b051726010462b8b8680630084018803b00de1c4c3f8858124fa1cc40388afd00ea20bc43185b716fe047c101843d24a22a8c2058b8d0572026203ac939127a01d2038c021006200ec03787130fe216043b98071036e2bec49b8933031e01d61e1817680e3315c01d406f8fe249f43988b9100de2c0c02085b7170901be93e873117221fc43808773071216dc08a915f170900ee018803b00b30004029403b80420004584803100762ecc3948baf0e2625544a88059155e0d6c356817701ea142c4ed923f245e01bc1bf8b970bfe189c1e580b9174211d4187406f8d5a1c4c07a923f050e13c46928b7c80b300045848031175e00ec5d9871302d20f0c07a403b800200c45d78021002200ec5848713176a195402c8185032208f405c80f906b648440378b6d077a1d3c6c8881705b2152c143940080df32141f08c81176a0f541e980710126022c03780c709e243fc02a8ba1172e18543d74071864a082417680d280b32ed45848079172e01641ad807119020f8464283bd078a2db405c83d500fe3fdc045879a80b32ed432a871301f20162038cd9105b21c4c3a787d916120d6c03a8c8101720c9408c9450807700c45d78b0900421c4c008823b00e22db41de93730e9e21bc3ec8bb50076486455782d906b601d405c8ca9023207dc0ad8df280e308ec0188baf0042004403882570496020403fcb0906b62ed403a837b06fa01e45cb8ff703d22e2c84d82b516fa2e843628d250bf2024c94f8515039e0a7c4a38d89033501e62c58601270101d63898821105621bc46f8abd172e0d6c389921905b24a7c037938d1fee07a2038c23b00622ebc58480210e26004405c9075103204641e2882110561d3c437887f0fb2068c0f881f7172e06c403e805906b62ed4367921903720b641dd81f90641016605c871316120f14415887f03462e5c3a787d902322abc1068203195a2e2a029c01712bd00c6000802100b200c42778071252649f43b987f105ce42b437e87210b0201d411d83e907ca0d3c029407180b20084008807f00420e3c0de8aaf07861c5c02c806f006213bc008807100f20274062938c813b1c5c1e1838f0e9e205c41588ad030a02740408b6c813b152c18586da80f300841c781bd155e0f0c38b805900de00440188071104221bc3a7881709de199c9558079081206145da808116da0b7c0af854a80f34e34955858b03d210249788b9680e30f0c05c9351047a0464041898301d900c602c8021002201c40378079013a1c5c1c781bd155e) (q (ReplayFast.packedGroup 6 0x14a02bc3c916ae333c06440539a260072026c0f70039012e1b9801c80931d84194400380062ff2023c003107900de00188108057000c35b402580060492009cc570002004c0678024802700ac0098058804b1b040098025083e17d429c80af01ba1c24968402b8192004e01580250026038c01a8cad13ce04f408a80370d821b14136804704da2d5c417874f10f2205c024806f00fd01265808a43163248145a04047802e037c0228106806f00ac01b8017004a279c09e8cad047202f201bc9e7027a2c240718025083e279c09d8037017611cc009813d04da17d42dc85390a0600d438b903d0056038c6568f06806f107c10082bb13ce04f401580250026038c6568037002e1c8c06f8045021900de5ab89e1029a022a015c047006e00aa023c7590d8a07aa01bc4fb0bea1ff2015c0610bea015c02385b1004a00040994025804a033403840259d22050c20f93b9003b014c064401381c6004c00e802b02860092015c41f00d217d41cf8036804b004c00e8025002617d420f801d01c600ac0a0812f06060204024809f011d01260348d89060e0d54192402b883e01a42fa802b006f4f84012c0930101007645c801381c6107c00985b100c200dc8c580250d8a05644388513012a0172009ccad00921b043628013002e037c02287a91105004e02486c50d82038c6568f070096272403c8713009a00742c08013015d01360008210803b20ac43f88df275242f452b401380921b0402580e3083e1b142fa85390e1a029c435801d002602343f4404b81c632b478389e100921b143608035083e17d42dc89e7027604f429c802516ae0844281882f105221e481085cf036223cc1e5876a8093012c0718cad00923c1c0008b57009a032204ac1450bea34744388094809b17d420f80e3006a16e44f3813b040214e443885030422081405d404b81c632b40248619018a012c20f91a880973abc2fa8cad1d1e012c6614049995a1c8c00b871101c6037c022873f11820124000805913ce08044388a3f100d01260248001009901262dc8048809b17d4067804c817b29445d18b91017a2c0a03ccc65188a01e454040e3819e4402024c42d0091035e2f5803481633c34058908681ab1aac09c40cb8d1a08d42da9276813701140408ed3110500d601a916101350286473912b276d00d65d08035002e1c8c00080cd15fe26fc5cd825305262a941e1804513421dd45cc93311dca2e045c685a309e5027e12593ea813703344df403580da00d45d0408b9e0e276a033c12107060a1c03994db00ce00a2044c1d3033e3294277880c806b011439180351aba160400080cd0136022c04489bf055201cc13082a7022502263918045006a022204dc08b013601142128723006a2e646ae8d5f0b2a2e3412a89bf24be2e7204dc08b000217bca4a84250f1616c406a902d14fe0282045c00b173502265c09331173101b68b08020806f022c0304035800229341e281df006a2d1404e82b7169500d652683c500162d2c3f891610b6e16f42d589a5165a2c0408d8b38800700d4001400781c62e12001c00305aa001c0018757013609cc4ea400780da327c0018037259e01b46e08dd50d3a369c2358685019a498c3c987950f0a46246f386091b6e0fac003923901123332036c0030eae0b0403681270896097452f937080db00dc001806d191635f42358d75099e035c34280cd1776498c1f5800707e61e546bc9189247232e4044c0030e361c7438f82bf05ae4fa4a5c82fb092e0222036c685006e000c38d871d0e3e027c96786d51b8a1a746cf846b057e0b5c9f480cd05f601b43c987950f0a46246f38dab07ee48e4a5c87f91989027e01b86d5192900de01b809b80060b5a01bc75700060fa41f1822901de00dc04d8273068e0b0ca3184db018d026e00182d4806f000c3ab869e806b01cc093400380060082007c4dd09ce51b2001c35f06b60d6403981230ebe1d7453f80370186003c01a80030376139c27184c508d60ea404d4035824601cc1af8a7f006e003c1ac803481371c6c38f93e9005100d653f80730e361bd437886f90e3a1bdc01a809b05c2121c245942509b251b423583a929720b0c4b740358d923742007c0c302461d7c37a86f10dee1a1422586a728c60b1400784eb02f6177404d8c9b1b4635246de80351b6500de1af835b06b205bc091875f0eae1bdc5f3820f049a0f9404f8cdb045e06942ef809b1a72326c68f8037193a078c0658cc881371c6c38c809a8247048c093c71f019a1c6c38c80531391048e1ac835f0b5a01cc78f80c70af246b208dc11b0351021e3948086823f228c470811da31e486208ccbd705122c6208bc0cd12fd044e080828e821f000c151410d826a3572083d0451ab9041674180730201033e06680308033033c46a865f0cf6006433e40e58e66497c2268abf27d103866f481a51391034e5199172811b0c6c04640c9819a2722062c37302a901ee1e1807a80e300c4057404b88561b0434194651d22106c038804a817b0f146af40a582961c740c140859706013e0138020805b48741944027804e429c656859f20663d2c016812b0eb614349d9877920ca3a14908896b20fe1114027857a805b464c2be8ab2804f32b4832802d010a109401380390b3e1fc4667814d280e0b645d78d91176902162cf9065195a00b401384150a1a) (ReplayFast.packedGroup 6 0x20843c684ab04de037a064c113005e043204fc27f009e167c28688a91b9a0a0c09284090002043404f8ce5022d027e2cf8db50276143492b92590b9208d404f800f02b9027e13f800111520072049c11704860162042c07f0242022a028c12f160100de39482431a7a48ba017c0e1005b001c0404023818e059c114941d0069003605380231601001e4ef800701e600340928059000e04fc0a080fb187600dc4f0802d079600bc0ac870d07760b6491a402f805a0f2c003814101f60164239941f245a524408b80510dfe4fda016c00702820edc3868050800f00b4017800d024a016400380c908f2311c4bc890d01da228c027888510be041c5c18f6523a20a1c08a8381203602c2016c00d024a06c4049802d0192016432a80eb08f203f443b80848127001c016c35b0059014609f80fb1876056401a816709c608244978317077100de0918015006900be2fc8093013e00dc64c80fb187609041ee802f12220142079c5f90126027c0a08c9901f630ec01780c702a603ca00ac1470292031a006c00d002a045a006d1a900b2195c89e825111d60f2c00682d9291e1aea071c0c901c604d406640f3828204fc0ad40838a0a14aa029c053057a0042029c1250956000408b808300a602c2070cd130021020e0088c170002344c08640538022305c092865300a601bc0448061010603cc14540cb88f2016201eca7f002100ee01e803a8107022404180de8007000400180cb022a1eb4678810480870514152403f8246009a001c11523e61dd42f9825b01f2192c27f8207007e1694001403f8f12475c01f4003822a47cc3ba85f304b603e432589df000612e40218207233a1eb407040f98eea043c00840cb8a42058408a85210072495c0cf9261019603e20b5c13b004d05a600d813b0a750596261801082c31a3401c415f8276006c2fd93770b02175429c940902b105762e2861e806b177c01a415b8bc200d20acc5e3006905562f2803482a7121c01a414f83aa00d20a6c48b0069052e24480348293185401a41478c2e00d20a2c60b0069050e0eb80348283073c01a413f8bda00d209dc5e9006904de2f380348247145401a409d813a048a09ac583027d0096012896a8267305c01041318d2e045a097c4f101a904b68c786ba825303741c14127a1fa00d206ec3630119036606a828901b900361b780d8800f001c0064057800e015a092c007175d046600381188223001c0884123800e09da070c00701c101be003806e8237001c105406b800e01aa08bc0071765044e0038148821b001c1084109800e0532083c00702110416003895881ff001c0bf40fd800e52ea07bc007182103be0038bc881db001c62040e7800e2d02071c00717c9037e0038b7c81bb001c56440d5800e2ca2066c00717d903260038bf8818b001c53240bd800e29f205dc007163102c60038b08815f001c5c540a9800e2b52053c00715d5026e0038ba8812b001c5de408f800e2aea046c00716d9022e0038bc28113001c557407f800e298203cc00715bd01c60038a9a80d3001c5214063800e29da030c00714ad01760038a6e80b3001c5da40458e2e32f42048066807b1c5c403885f213e10f403193d08077001c5d78717100e217c84f8001087a256c9e8801d08120a2492f80fe8073001c064401b8a1e00d200bc07304a63c6c0d285ad0f02028c00d80d4800f000401d8017007a2c0c1e2872300b201cc0f18045174602f42d68007035e040401c8013170a52b492f86d3266100e601e805900e600ec0f18017008a02f42d68007020206bc5d18b0316ee00e4278934904d2013c3c680e50151011600b803d0e6e0164039803b03c61c4415e8261182e16fc53f8b77007204046dd80e701124d2201ec02100e600f400984250b722c9423684db008a1e2c53f404580e639e40d091f512da1b3c800910d26a500f6010807305520a9c14a82b70076078c388803d03f62a8457d8061170609a4415882f1abe214443f87d716fe16b4089823b008a2dbc04184f125fe18cc0f9905b08e617ec0d8946f006901167578b87008a095201ec0450076078c010807305520a9c14a806100d20f1401e86770d920174695406980760adc5448b010e460f1c998403d8076078c010807305520a9c14a8061050e0adc38883c50242201c33b909f0b1e152c5b280b11e2900ee01d8117002e29441548295054e01cc0308a4f056e28c417e803c80c309842df828d022500f600b8a51055201cc388882b0cee1cf42c7818b0b121eac5248a53007a292a01dc01700c201646898ba30076005c02c8d1319fe250c3918045013608cc07b8b7680c300ec3888293055200841438d1300e602047f788070cee018484f858116ca258c78d40619a2633fc039825305521c4441586770b0203b42c7818b020a2d6c5c3844f0aa206e202ecaab266900ee066801716062694149881f1a2602045808afb008a3fbca3f402d838e072c04986c5253e00b401d40278bba00d2005c8f70069001e13082530016001c01380130072333c51f80e50da62e8c12a8baa800f094c0058ba30002094c005823b12862e145288b03000e01741e286d3038901762c793d709de18d40228f0b110100365da90ff16f90026004875306b60c8c8fd82ce80131d4402e82cb058e0fa41f1880b001203f4006405d86b61d44331405386e6))) (q (q (ReplayFast.packedGroup 6 0x4408b80030002003c00f802d0e52005c0108b570b72002439a800d13b6000c00f8011005a045c39480170042002400ac0b1078a0052006c74d0002003c2fd80fd001604ec00d81690286001c002804707ee14e2004cb57024a045c086800907de0032010c0270001007e000800f002e3a3c0088001001e045c394800316ae33fc00c810901fa276a00bc013000100460b280008013000400780cd01da13c4255923e800f006c0b540038002333c01c40018002004400b8009011e000c0458373000e042438b8059104221bc1ad809d024a007c90c828705b20c843c8807d012a00d40ab400980420f1400a80088043000c04d87170e9e205c410886f1056237c010800900b201c40038005050e01ac1c140218e2e20ac46f882110de20a42ff805901b61f6c56091788013004400180070e2e0dcc08680a7005241bc00440118786000c00387171056237c0128011157a02f2008c02505f600440148021050e0a24092809910c60f0c38b882b11be008c090802b0812536c01b402585f600440148021050e0a24092800707861c5c41588df004601643a78817104221bc00180ed00c6048401b803b29b64c1c085807108121b0402280e28047000c5c18abd01ed008600882fb00520f0c001871700422e0c64980f68043001c17d8011005200840318003017a0f0c02f402180220bec01483c300061c5c09080990d22218c84f811127a100461e18011003f005c00380850e2e201c84f81288023005c0018b65000e01fc1e1871706e620844288011012a008c00f4011802e0dcc65f8118800704cc00b8003004a023a001c0af06e6001c0868717100e217c84f802f0006005c008803d0052008406e91d1070610240338118805f001c00b807f004b00a401e4017800e018401c8017004a0f2c69f4025802e0ef438b8829232e058c09b8039002e09843ba839707d2034c69f4017802e026a010c1370085005e01c80af000e018400b8717077a1d3c40b882110de0d8c090838300b202240378033008a037a00bc0070e2e0ef43a788171d0a0a1c035854a8013001c1b980a90236455403c4007802e06f400b8007005e022c4ef8b6506b600241b981250082025401a840b01d2045c010825307c232141e580a101de1ccc01f858100e63a1492f8101004900fe20580490bf6012c2ff8473007d012e20587170942232c427888510be02ca024c62f05e64d82020c01706e60132017c717002e0ef49b9886f005e1d3c40b835b06e60104143854b022a007412980731b7632140514041802e001c9b9886f005e0d6c025825300e6320480c402f813a016200bc0e1004200bc00b828700b2261c38b8373005a044c4149197105622b4129807305ae0d3c1af86db01fe00d41b180f1017e06c41e58139256100d65b284f10129005e38b8373005a044c3a78817002e0082017c37300de00741b980c9024a02e440b802f002f0374a3c801680670a1c17d8353026201ba015c1210105006600d813b0b7205a429c841500320122013c00f1d1d008e06592fe803f025405d809910a601fc97f84730e2e32f4204887b00f6427c06e8021003e0494033808b0276006c0af8026803f1024205808b0b72049a00ac00700c10016003802b016a030c1ea814f00ca1c341ad80050eb6035c01983e7003e08ac2478154800b00ac0a780b501860194386835b07aa0ee402c82d906da1c2c0e880c102b200d400a8473004617ec4f083e70eb20ca400280ad024a4ae46a6402b80560d5c1e982eb280900ae09987e900d201041ad802b06da1c3402d87590ec201240688d4e80b71c3419183ad076648f4024c1591f6600d2020c35b003e01a438687e9000e00cc0208049018e025c0a680770641012602c80b100ea0494024940103660c82024c70d000e0b641d98159006a11cc1a88f8f1a9a003c1e288a7017a031402e80f480671d843ad80d7009200cc04b83ad00b50106034870d0d8a035c015814b02b2009c1d983230376104c3be402b81ae00ac362836f0e1a2414020809106ba0c9c0a980778766056203ac70b06da0dbc42340698fd201a412f8e85003901a602c800705f6045c03481250d861ca489e898725ca10a4475803302860b641db9391219101a608b86570e5201a41cb811f0956221444580870b36494c36b86d9065e4b0440491a7267501a645688ab11424084096405d80ba102c06240298052020476e8038806f016441787d7022e024c01b83051de900a6044806900520162034c001001e01aa014c0010e2e0dcc086882b11be20a442a8071005201a408b40718dd60d84373812c80d3000438b8373021a201c84f809910c6003c1c182870512049405780690dca0914295406980020dcc086871713b617ec01d94db0b0210248e88123289900a6000871706e60434403909f1052215441588df0d0a195c394806907060a1c010807300520db409640698e52195c1b0812c80030004058405380ea0162027c071255a01a200cc10303b2065c0a8400f84fe003c3c580530a1a167c04f830d02563fdc0078a8b113e113439985ef157e409a007c59f00321ccc226800f084a02da007c09f0b3e143400c830d027a3fdc92c81990b92013c00993d701ca003c03b4019813e167c075949721961d840558019004103ae000827f009e032409281170026003409280c916ae) (ReplayFast.packedGroup 3 0xa1c4bc8383024a04547d6821a801300340168003021a20a442a882b11be016400486fd0e021bfc000800f13c2004408e81248023000421280cf2119003600b80090dfa000c38b805700a2003406a40098002004c004802d00062d5c086882b11be000400780110812007403c8abd014d00760018125021a014c5ab812505120364028804e802300e4000801d02de004200ec00300022c9400e4011801e0684018807308da4d4c26d896c801300240008971001200040168011052a0a9c32d80030e9a1d8433c874912ea42342dc80a480230024a4c8000801b2c04000800f01ce016402a8c470b02006c6c640098072)) (q (ReplayFast.packedGroup 2 0x5940008013000e001400180b100120ef404640098e2e0164000800f01fa20ac06f88df08f24adc9d440078002006c0038b1d0071001e00280010026006401c4005800600240588059000a000c00a8008800b1c5c41488551056237c3a788170002003c4f0807113b617ec07e813b000e002c0a1800508e6) (ReplayFast.packedGroup 0 0x6d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43826 : (runProg 6 (evenMask 217) (s43826,get4 s43826 0) p43826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h54 h55 h56 h63 h64 h69 h84 h91 h94 h96 h100 h116 h117 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s43826 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3531,Z7837,(R u1 Z4 1)⟩,⟨Z689,(R Z4879 u117 117),Z689,Z689⟩,⟨(R u65 Z1701 65),(R Z5743 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2407 63),Z6756,(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨Z263,Z3760,Z263,Z263⟩,⟨(R u65 Z854 65),Z5045,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,Z5968,Z1895,Z1895⟩,⟨Z2611,Z6888,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z415 65),(R Z4034 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1079,(R (R Z5320 u27 27) u91 91),Z1079,Z1079⟩,⟨(R Z2080 u120 120),Z6220,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2957 121),Z7155,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 Z556 28),Z4740,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1305,(R (R Z5465 u27 27) u91 91),Z1305,Z1305⟩,⟨Z2242,Z6524,Z2242,Z2242⟩,⟨Z3322,Z7429,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z723 7),Z4927,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1750 100),(R Z5770 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2452 u127 127),Z6774,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u7 Z305 7),Z3803,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z903 84),(R (R Z5212 u27 27) u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6024 u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2660 u116 116),Z6913,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z459,Z4271,Z459,Z459⟩,⟨(R Z1123 u94 94),Z5366,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2136,Z6284,Z2136,Z2136⟩,⟨Z3018,(R Z7187 u55 55),Z3018,Z3018⟩⟩,⟨⟨Z583,(R Z4780 u117 117),Z583,Z583⟩,⟨Z1461,(R (R Z5486 u27 27) u91 91),Z1461,Z1461⟩,⟨Z2271,Z6636,Z2271,Z2271⟩,⟨Z3373,Z7483,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z780,Z4947,Z780,Z780⟩,⟨Z1791,Z5800,Z1791,Z1791⟩,⟨Z2498,(R Z6817 u55 55),Z2498,Z2498⟩⟩,⟨⟨(R u71 Z330 71),Z3860,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z950 84),Z5260,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1972,Z6076,Z1972,Z1972⟩,⟨(R u126 Z2815 126),(R Z7025 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z484,(R (R Z4339 u27 27) u91 91),Z484,Z484⟩,⟨(R u71 Z1167 71),Z5388,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2188,Z6360,Z2188,Z2188⟩,⟨(R Z3118 u116 116),(R Z7247 u55 55),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z623,(R (R Z4806 u27 27) u91 91),Z623,Z623⟩,⟨(R u62 Z1510 62),Z5545,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u100 Z2288 100),(R Z6682 u116 116),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3425,(R Z7630 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3712,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u96 Z803 96),Z4977,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1857 100),Z5838,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2547 121),(R Z6868 u55 55),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3883,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1034,Z5285,Z1034,Z1034⟩,⟨(R u71 Z2016 71),Z6140,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2935 57),(R Z7052 u55 55),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z523,Z4582,Z523,Z523⟩,⟨Z1235,(R (R Z5422 u27 27) u91 91),Z1235,Z1235⟩,⟨Z2223,Z6452,Z2223,Z2223⟩,⟨(R u126 Z3207 126),Z7300,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z651 u69 69),(R Z4855 u117 117),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5712,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2345,Z6727,Z2345,Z2345⟩,⟨Z3472,(R Z7731 u55 55),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3547,(R Z7845 u55 55),(R u1 Z11 1)⟩,⟨(R Z702 u94 94),(R Z4885 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1712,Z5754,Z1712,Z1712⟩,⟨(R u63 Z2415 63),Z6760,(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨Z270,Z3776,Z270,Z270⟩,⟨Z882,(R (R Z5193 u27 27) u91 91),Z882,Z882⟩,⟨Z1902,Z5984,Z1902,Z1902⟩,⟨Z2623,Z6893,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z424 65),Z4077,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1087,(R (R Z5325 u27 27) u91 91),Z1087,Z1087⟩,⟨(R u57 Z2095 57),Z6236,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),Z7163,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z561,Z4746,Z561,Z561⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R (R Z5469 u27 27) u91 91) u117 117),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2248,Z6584,Z2248,Z2248⟩,⟨Z3328,Z7456,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3602,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z739 71),Z4931,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1754 100),Z5777,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2461,Z6780,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z311 7),Z3823,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z907,(R (R Z5216 u27 27) u91 91),Z907,Z907⟩,⟨Z1951,Z6032,Z1951,Z1951⟩,⟨(R Z2664 u116 116),Z6943,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z469,Z4294,Z469,Z469⟩,⟨(R Z1128 u94 94),Z5371,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2159 u46 46),Z6300,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7196,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z595 u92 92),Z4789,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1471 u61 61),(R (R Z5492 u27 27) u91 91),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2275,(R Z6652 u55 55),Z2275,Z2275⟩,⟨Z3380,Z7508,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z785,(R (R Z4956 u27 27) u91 91),Z785,Z785⟩,⟨(R u100 Z1796 100),Z5809,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2503,(R Z6828 u55 55),Z2503,Z2503⟩⟩,⟨⟨Z334,Z3866,Z334,Z334⟩,⟨(R u84 Z1002 84),Z5266,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1976,Z6090,Z1976,Z1976⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7032 u116 116),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z488,(R (R Z4347 u27 27) u91 91),Z488,Z488⟩,⟨(R u71 Z1174 71),(R Z5393 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,Z6390,Z2198,Z2198⟩,⟨(R (R Z3123 u92 92) u116 116),Z7267,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z629,(R (R Z4811 u27 27) u91 91),Z629,Z629⟩,⟨(R Z1521 u32 32),Z5557,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2310,Z6692,Z2310,Z2310⟩,⟨Z3439,(R Z7641 u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3719,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u1 Z814 1),Z5014,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1866 100),Z5845,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2563,(R Z6876 u116 116),Z2563,Z2563⟩⟩,⟨⟨(R u71 Z366 71),Z3974,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1049,(R Z5294 u117 117),Z1049,Z1049⟩,⟨(R u71 Z2022 71),Z6160,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),Z7079,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4602,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u121 Z1270 121),(R (R Z5426 u27 27) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2228,Z6472,Z2228,Z2228⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z7306 u55 55),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z655,Z4862,Z655,Z655⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z5718,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R u126 Z2380 126),Z6733,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3498,(R Z7795 u55 55),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R Z7849 u116 116),(R u1 Z15 1)⟩,⟨(R u7 Z707 7),Z4892,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1738 u36 36),Z5759,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2432,Z6764,Z2432,Z2432⟩⟩,⟨⟨Z292,Z3783,Z292,Z292⟩,⟨(R u84 Z891 84),Z5199,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6004,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R Z2635 u55 55),Z6897,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨(R u65 Z431 65),Z4190,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1101 u54 54),Z5332,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 Z2117 121),Z6252,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7169 u55 55),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4769 u27 27) u91 91),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R (R Z5475 u27 27) u91 91),(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32)⟩,⟨Z2255,(R Z6600 u55 55),Z2255,Z2255⟩,⟨Z3341,Z7465,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z746 71),(R (R Z4937 u27 27) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,Z5789,Z1758,Z1758⟩,⟨(R (R Z2477 u46 46) u64 64),Z6789,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z3829,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z915,Z5225,Z915,Z915⟩,⟨Z1960,Z6044,Z1960,Z1960⟩,⟨(R u56 Z2671 56),(R Z6957 u116 116),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z476,(R (R Z4326 u27 27) u91 91),Z476,Z476⟩,⟨(R u7 Z1137 7),Z5376,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2166,Z6324,Z2166,Z2166⟩,⟨(R u121 Z3047 121),(R Z7200 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z599,Z4794,Z599,Z599⟩,⟨Z1487,(R (R (R Z5499 u27 27) u91 91) u117 117),Z1487,Z1487⟩,⟨(R u100 Z2279 100),Z6660,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3386,(R Z7545 u55 55),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z795,(R (R Z4960 u27 27) u91 91),Z795,Z795⟩,⟨Z1817,(R Z5819 u117 117),Z1817,Z1817⟩,⟨Z2507,(R Z6855 u55 55),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z338 7),Z3875,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5272,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1986 7),Z6104,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7036 u55 55) u116 116),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z492,(R (R Z4361 u27 27) u91 91),Z492,Z492⟩,⟨(R u56 Z1198 56),(R Z5399 u117 117),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2212,Z6408,Z2212,Z2212⟩,⟨(R u126 Z3195 126),(R Z7286 u55 55),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z637,Z4818,Z637,Z637⟩,⟨(R (R Z1574 u27 27) u32 32),Z5566,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6706 u55 55),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3446,(R Z7683 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3733,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u1 Z827 1),Z5022,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z5864 u117 117),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R Z2582 u54 54),(R Z6880 u55 55),(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z3991 u27 27) u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1070 u69 69),(R Z5303 u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u56 Z2044 56),Z6180,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2949 121),Z7104,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z547,Z4666,Z547,Z547⟩,⟨(R Z1282 u91 91),(R (R Z5455 u27 27) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2234,(R Z6492 u55 55),Z2234,Z2234⟩,⟨(R u126 Z3302 126),Z7392,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z675 u46 46),Z4868,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u1 Z1668 1),Z5727,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2388 126),Z6744,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3505,(R Z7816 u55 55),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3581,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z716 7),Z4921,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R Z5764 u117 117),Z1743,Z1743⟩,⟨(R Z2448 u127 127),Z6770,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R Z296 u69 69),Z3793,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z897,Z5203,Z897,Z897⟩,⟨Z1925,Z6016,Z1925,Z1925⟩,⟨Z2656,Z6908,Z2656,Z2656⟩⟩,⟨⟨Z452,(R Z4238 u117 117),Z452,Z452⟩,⟨Z1108,Z5338,Z1108,Z1108⟩,⟨(R u121 Z2125 121),Z6272,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7176,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z574,Z4776,Z574,Z574⟩,⟨Z1449,(R (R Z5481 u27 27) u91 91),Z1449,Z1449⟩,⟨(R Z2267 u36 36),Z6620,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3355,Z7475,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z754,Z4943,Z754,Z754⟩,⟨(R Z1787 u36 36),Z5794,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2487,Z6801,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z322 71),Z3840,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5231 u117 117),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1966,Z6058,Z1966,Z1966⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6988,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z480,(R (R Z4333 u27 27) u91 91),Z480,Z480⟩,⟨(R u71 Z1158 71),Z5382,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2183,Z6338,Z2183,Z2183⟩,⟨(R u28 Z3080 28),Z7233,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z615,(R (R Z4802 u27 27) u91 91),Z615,Z615⟩,⟨(R Z1497 u94 94),Z5534,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u100 Z2283 100),(R Z6668 u116 116),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3413,(R (R Z7566 u55 55) u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3696,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z799,Z4969,Z799,Z799⟩,⟨(R u100 Z1849 100),Z5826,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u57 Z2525 57),Z6864,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z342 7),Z3879,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1023,Z5278,Z1023,Z1023⟩,⟨(R u71 Z2007 71),Z6120,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),Z7048,(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64)⟩⟩,⟨⟨Z515,Z4562,Z515,Z515⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z5408 u117 117),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2219,Z6432,Z2219,Z2219⟩,⟨(R u126 Z3201 126),(R Z7291 u55 55),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z646 u69 69),Z4850,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u96 Z1640 96),(R Z5577 u117 117),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2334,Z6713,Z2334,Z2334⟩,⟨Z3458,(R (R Z7687 u55 55) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3739,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z847 65),Z5034,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,(R Z5950 u55 55),Z1879,Z1879⟩,⟨Z2605,Z6884,Z2605,Z2605⟩⟩,⟨⟨(R u1 Z392 1),Z4022,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z5316 u27 27) u91 91),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u100 Z2061 100),Z6200,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2953 121),Z7146,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4714 u117 117),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1291 28),(R (R Z5459 u27 27) u91 91),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2238,Z6510,Z2238,Z2238⟩,⟨Z3318,Z7411,Z3318,Z3318⟩⟩,⟨⟨Z679,(R Z4872 u117 117),Z679,Z679⟩,⟨(R u65 Z1694 65),Z5736,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2394 126),Z6750,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3521,(R Z7829 u55 55),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3534,(R Z7839 u55 55),(R u1 Z5 1)⟩,⟨Z691,Z4881,Z691,Z691⟩,⟨(R u65 Z1703 65),Z5745,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2409 63),Z6757,(R u63 Z2409 63),(R u63 Z2409 63)⟩⟩,⟨⟨Z267,Z3762,Z267,Z267⟩,⟨(R u65 Z856 65),(R Z5047 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z5972,Z1897,Z1897⟩,⟨(R Z2612 u116 116),Z6889,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4042,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1081,(R (R Z5321 u27 27) u91 91),Z1081,Z1081⟩,⟨Z2083,Z6224,Z2083,Z2083⟩,⟨(R u121 Z2958 121),(R Z7156 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z557,Z4742,Z557,Z557⟩,⟨Z1313,(R (R Z5466 u27 27) u91 91),Z1313,Z1313⟩,⟨Z2243,(R Z6532 u55 55),Z2243,Z2243⟩,⟨Z3323,(R Z7432 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z725 7),Z4928,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1751 100),Z5772,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2453 u127 127),Z6775,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3805,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z904 84),(R (R Z5213 u27 27) u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6028 u55 55),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2661 u116 116),(R Z6916 u55 55),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z461,Z4274,Z461,Z461⟩,⟨(R Z1124 u94 94),Z5367,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2145,(R Z6288 u116 116),Z2145,Z2145⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7189,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z585,Z4782,Z585,Z585⟩,⟨Z1464,(R (R Z5488 u27 27) u91 91),Z1464,Z1464⟩,⟨Z2272,Z6642,Z2272,Z2272⟩,⟨Z3375,(R Z7484 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z782 u32 32),Z4950,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u100 Z1792 100),(R Z5803 u117 117),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2500,Z6822,Z2500,Z2500⟩⟩,⟨⟨(R u71 Z331 71),Z3861,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z969 u91 91),Z5261,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1973,Z6080,Z1973,Z1973⟩,⟨(R u126 Z2816 126),Z7027,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z485,(R (R Z4342 u27 27) u91 91),Z485,Z485⟩,⟨(R u71 Z1169 71),Z5390,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2189,Z6368,Z2189,Z2189⟩,⟨(R (R Z3119 u92 92) u116 116),Z7259,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z624,(R (R Z4807 u27 27) u91 91),Z624,Z624⟩,⟨(R u62 Z1518 62),Z5549,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2291,(R Z6684 u116 116),Z2291,Z2291⟩,⟨Z3427,(R Z7631 u55 55),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z141,Z3713,Z141,Z141⟩,⟨(R u96 Z804 96),(R Z5008 u117 117),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1859 100),(R Z5839 u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2548 121),Z6869,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3884,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1038,Z5287,Z1038,Z1038⟩,⟨(R u71 Z2018 71),Z6144,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),Z7064,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z526,Z4590,Z526,Z526⟩,⟨(R u57 Z1242 57),(R (R Z5423 u27 27) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z6460,Z2224,Z2224⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7302,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z652,Z4857,Z652,Z652⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R Z5713 u117 117),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2346,(R Z6729 u116 116),Z2346,Z2346⟩,⟨Z3488,Z7791,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3548,(R Z7846 u116 116),(R u1 Z12 1)⟩,⟨(R Z703 u94 94),Z4887,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1729,Z5755,Z1729,Z1729⟩,⟨Z2428,Z6761,Z2428,Z2428⟩⟩,⟨⟨Z287,Z3778,Z287,Z287⟩,⟨(R Z885 u20 20),Z5194,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1908,Z5986,Z1908,Z1908⟩,⟨Z2629,Z6894,Z2629,Z2629⟩⟩,⟨⟨(R u65 Z427 65),Z4079,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1088,Z5329,Z1088,Z1088⟩,⟨(R u57 Z2102 57),Z6240,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2962 121),Z7164,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4747 u117 117),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1339 u94 94),(R (R Z5471 u27 27) u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2249,Z6588,Z2249,Z2249⟩,⟨Z3333,(R Z7460 u55 55),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3609,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z740 71),Z4932,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,(R Z5779 u117 117),Z1755,Z1755⟩,⟨Z2463,Z6781,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z314 7),Z3826,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z908,(R (R Z5217 u27 27) u91 91),Z908,Z908⟩,⟨Z1952,Z6036,Z1952,Z1952⟩,⟨Z2665,(R Z6945 u55 55),Z2665,Z2665⟩⟩,⟨⟨Z470,Z4306,Z470,Z470⟩,⟨Z1129,Z5373,Z1129,Z1129⟩,⟨(R Z2161 u46 46),Z6304,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7197,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z596 u92 92),Z4790,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1472 u61 61),(R (R Z5494 u27 27) u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u100 Z2276 100),Z6654,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3382,(R Z7510 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z787 96),(R (R Z4957 u27 27) u91 91),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u100 Z1797 100),(R Z5812 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2504,Z6849,Z2504,Z2504⟩⟩,⟨⟨(R u7 Z335 7),Z3868,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1008 84),Z5268,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1977,Z6092,Z1977,Z1977⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7033 u55 55),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z489,(R (R Z4350 u27 27) u91 91),Z489,Z489⟩,⟨(R u71 Z1175 71),Z5395,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2200,Z6392,Z2200,Z2200⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7270 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z631,Z4815,Z631,Z631⟩,⟨Z1553,Z5559,Z1553,Z1553⟩,⟨Z2313,(R Z6700 u55 55),Z2313,Z2313⟩,⟨Z3441,(R Z7659 u55 55),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3722,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u1 Z817 1),Z5015,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5848 u117 117),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2570,(R Z6877 u55 55),Z2570,Z2570⟩⟩,⟨⟨(R u71 Z367 71),Z3986,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1051,Z5296,Z1051,Z1051⟩,⟨(R u71 Z2023 71),(R Z6168 u55 55),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),Z7082,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4614,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u121 Z1271 121),(R (R (R Z5427 u27 27) u91 91) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,Z6476,Z2230,Z2230⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7327,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z657,Z4863,Z657,Z657⟩,⟨Z1659,(R Z5721 u117 117),Z1659,Z1659⟩,⟨(R u126 Z2382 126),Z6735,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3500,Z7809,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R Z7850 u55 55),(R u1 Z16 1)⟩,⟨(R u7 Z710 7),(R Z4894 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1739 100),Z5761,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2434,Z6765,Z2434,Z2434⟩⟩,⟨⟨Z293,Z3784,Z293,Z293⟩,⟨(R u84 Z892 84),Z5200,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6008,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2651,Z6898,Z2651,Z2651⟩⟩,⟨⟨Z436,Z4191,Z436,Z436⟩,⟨(R Z1102 u54 54),Z5333,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u121 Z2119 121),Z6260,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7171 u55 55),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u28 Z566 28),Z4773,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R Z5476 u27 27) u91 91),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32)⟩,⟨Z2258,Z6604,Z2258,Z2258⟩,⟨Z3351,(R Z7466 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z748 71),Z4938,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,Z5790,Z1763,Z1763⟩,⟨(R (R Z2478 u46 46) u64 64),Z6790,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z3830,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z917,Z5226,Z917,Z917⟩,⟨Z1961,Z6048,Z1961,Z1961⟩,⟨(R u56 Z2677 56),Z6978,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z477,(R (R Z4329 u27 27) u91 91),Z477,Z477⟩,⟨(R u7 Z1141 7),Z5377,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,Z6328,Z2171,Z2171⟩,⟨(R u121 Z3058 121),(R Z7201 u55 55),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z602,(R Z4795 u117 117),Z602,Z602⟩,⟨Z1490,(R (R Z5501 u27 27) u91 91),Z1490,Z1490⟩,⟨Z2280,Z6662,Z2280,Z2280⟩,⟨Z3388,Z7558,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3677,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u96 Z796 96),(R (R Z4961 u27 27) u91 91),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u100 Z1845 100),Z5821,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 Z2509 57),Z6857,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z339 7),Z3876,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5273 u117 117),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u7 Z1990 7),Z6108,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7037,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z493,(R (R Z4362 u27 27) u91 91),Z493,Z493⟩,⟨(R (R Z1203 u20 20) u32 32),Z5401,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2213,Z6416,Z2213,Z2213⟩,⟨(R u126 Z3197 126),Z7287,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z638,Z4819,Z638,Z638⟩,⟨(R u96 Z1581 96),Z5567,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6708 u55 55),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3447,(R Z7684 u55 55),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3735,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u65 Z840 65),Z5023,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z5890,Z1871,Z1871⟩,⟨(R Z2585 u54 54),(R Z6881 u116 116),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z386,Z4010,Z386,Z386⟩,⟨(R (R Z1072 u69 69) u117 117),Z5305,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R Z2052 u36 36),Z6184,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2950 121),Z7114,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z548,Z4674,Z548,Z548⟩,⟨Z1288,(R (R Z5456 u27 27) u91 91),Z1288,Z1288⟩,⟨Z2235,Z6500,Z2235,Z2235⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7393 u116 116),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R Z676 u46 46),Z4869,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u1 Z1672 1),(R Z5728 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2390 126),(R Z6746 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3506,(R (R Z7817 u55 55) u116 116),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3583,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z719 7),(R (R Z4922 u27 27) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,Z5766,Z1744,Z1744⟩,⟨Z2449,Z6771,Z2449,Z2449⟩⟩,⟨⟨(R Z297 u69 69),Z3795,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z899,Z5206,Z899,Z899⟩,⟨Z1928,Z6018,Z1928,Z1928⟩,⟨Z2657,Z6909,Z2657,Z2657⟩⟩,⟨⟨Z453,(R (R Z4254 u27 27) u91 91),Z453,Z453⟩,⟨Z1109,Z5363,Z1109,Z1109⟩,⟨(R u121 Z2126 121),Z6276,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7179,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z576,Z4777,Z576,Z576⟩,⟨Z1452,(R (R Z5482 u27 27) u91 91),Z1452,Z1452⟩,⟨(R Z2268 u36 36),(R Z6628 u55 55),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3357,Z7476,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z758,Z4944,Z758,Z758⟩,⟨(R Z1788 u36 36),Z5796,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2489,(R Z6805 u55 55),Z2489,Z2489⟩⟩,⟨⟨(R u71 Z327 71),Z3854,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z942 u20 20) u27 27),Z5233,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1968,Z6060,Z1968,Z1968⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z6990 u116 116),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z481,(R (R Z4334 u27 27) u91 91),Z481,Z481⟩,⟨(R u71 Z1161 71),Z5383,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2185,Z6340,Z2185,Z2185⟩,⟨(R u28 Z3081 28),Z7234,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z618,(R (R Z4803 u27 27) u91 91),Z618,Z618⟩,⟨(R Z1498 u94 94),(R Z5538 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2284,(R Z6672 u55 55),Z2284,Z2284⟩,⟨Z3415,(R Z7622 u55 55),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3707,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u96 Z800 96),Z4973,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1851 100),(R Z5828 u117 117),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2535 121),Z6865,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3880,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1025,Z5279,Z1025,Z1025⟩,⟨(R u71 Z2010 71),Z6124,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),Z7049,(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64)⟩⟩,⟨⟨(R Z517 u27 27),Z4566,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z5413 u117 117),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2220,Z6436,Z2220,Z2220⟩,⟨(R u126 Z3202 126),(R (R Z7292 u55 55) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z647 u69 69),Z4851,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u96 Z1641 96),Z5579,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2336,Z6723,Z2336,Z2336⟩,⟨Z3469,Z7727,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3756,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z849 65),(R Z5038 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,Z5956,Z1885,Z1885⟩,⟨(R Z2607 u116 116),Z6885,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4025,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1076,(R (R Z5317 u27 27) u91 91),Z1076,Z1076⟩,⟨(R u100 Z2067 100),Z6208,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2954 121),Z7147,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z553,Z4734,Z553,Z553⟩,⟨(R u28 Z1299 28),(R (R (R Z5460 u27 27) u91 91) u117 117),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2239,Z6512,Z2239,Z2239⟩,⟨Z3319,Z7414,Z3319,Z3319⟩⟩,⟨⟨Z680,Z4874,Z680,Z680⟩,⟨(R u65 Z1695 65),Z5738,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2401,Z6751,Z2401,Z2401⟩,⟨Z3522,(R Z7831 u55 55),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R Z7840 u116 116),(R u1 Z6 1)⟩,⟨(R Z699 u94 94),Z4883,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5748 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2411 63),Z6758,(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨Z268,Z3763,Z268,Z268⟩,⟨Z859,Z5049,Z859,Z859⟩,⟨Z1898,Z5976,Z1898,Z1898⟩,⟨Z2613,Z6890,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z421 65),Z4058,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1082,(R (R Z5322 u27 27) u91 91),Z1082,Z1082⟩,⟨(R u57 Z2086 57),(R Z6228 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2959 121),Z7158,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u28 Z558 28),Z4744,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1322,(R (R Z5467 u27 27) u91 91),Z1322,Z1322⟩,⟨Z2245,Z6576,Z2245,Z2245⟩,⟨Z3324,Z7454,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3594,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z733 71),Z4929,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1752 100),Z5774,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2454,(R Z6777 u116 116),Z2454,Z2454⟩⟩,⟨⟨(R u7 Z308 7),Z3806,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z905 84),(R (R Z5214 u27 27) u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6029,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2662 u116 116),Z6928,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z462,Z4282,Z462,Z462⟩,⟨(R Z1126 u94 94),Z5368,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2151,(R Z6292 u55 55),Z2151,Z2151⟩,⟨(R u57 Z3020 57),Z7193,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4784 u27 27) u91 91),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1469 u61 61),(R (R Z5489 u27 27) u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u100 Z2273 100),Z6644,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3376,(R Z7486 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z783 u32 32),(R (R Z4952 u27 27) u91 91),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1793 100),Z5805,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2501,Z6823,Z2501,Z2501⟩⟩,⟨⟨(R u71 Z332 71),Z3862,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z997 84),Z5263,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1974,Z6082,Z1974,Z1974⟩,⟨(R u126 Z2818 126),(R Z7030 u55 55),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z486,(R (R Z4345 u27 27) u91 91),Z486,Z486⟩,⟨(R u71 Z1171 71),Z5391,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2194,Z6376,Z2194,Z2194⟩,⟨(R Z3120 u92 92),Z7260,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z625,(R (R Z4808 u27 27) u91 91),Z625,Z625⟩,⟨(R u62 Z1519 62),Z5551,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2295,(R Z6686 u55 55),Z2295,Z2295⟩,⟨Z3428,(R (R Z7632 u55 55) u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3715,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z806,Z5010,Z806,Z806⟩,⟨(R u100 Z1862 100),Z5841,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2556 u117 117),Z6870,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 Z364 71),Z3885,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1044,(R Z5288 u117 117),Z1044,Z1044⟩,⟨(R u71 Z2019 71),Z6148,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),Z7077,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4594,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u57 Z1254 57),(R (R Z5424 u27 27) u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2225,Z6464,Z2225,Z2225⟩,⟨(R u63 Z3230 63),Z7303,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z653,Z4859,Z653,Z653⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z5715,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨Z2347,Z6731,Z2347,Z2347⟩,⟨Z3489,(R Z7792 u116 116),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R Z7847 u55 55),(R u1 Z13 1)⟩,⟨(R Z704 u94 94),Z4889,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1734 u36 36),Z5756,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2429,(R Z6762 u116 116),Z2429,Z2429⟩⟩,⟨⟨Z288,Z3780,Z288,Z288⟩,⟨(R Z886 u20 20),Z5197,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1919 u69 69),Z5988,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2633,Z6895,Z2633,Z2633⟩⟩,⟨⟨(R u65 Z428 65),Z4082,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1090,Z5330,Z1090,Z1090⟩,⟨(R u121 Z2112 121),Z6244,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2963 121),Z7167,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u28 Z563 28),Z4749,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5473 u27 27) u91 91),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2252,Z6592,Z2252,Z2252⟩,⟨Z3335,Z7463,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3610,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z742 71),(R Z4933 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,Z5781,Z1756,Z1756⟩,⟨Z2472,Z6784,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z315 7),Z3827,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z909,(R (R (R Z5218 u27 27) u91 91) u117 117),Z909,Z909⟩,⟨Z1954,Z6040,Z1954,Z1954⟩,⟨(R u56 Z2667 56),Z6955,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z472,(R (R Z4313 u27 27) u91 91),Z472,Z472⟩,⟨(R u7 Z1132 7),Z5374,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2162 u46 46),Z6308,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3032 57),Z7198,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z597 u92 92),Z4791,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1484,(R (R (R Z5495 u27 27) u91 91) u117 117),Z1484,Z1484⟩,⟨(R u100 Z2277 100),Z6656,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3384,Z7518,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z790 96),(R (R Z4958 u27 27) u91 91),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1799 100),Z5817,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2505,Z6851,Z2505,Z2505⟩⟩,⟨⟨(R u7 Z336 7),Z3873,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5270,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1981 7),(R Z6094 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7034 u116 116),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z490,(R (R Z4351 u27 27) u91 91),Z490,Z490⟩,⟨Z1177,Z5397,Z1177,Z1177⟩,⟨Z2204,(R Z6400 u55 55),Z2204,Z2204⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7278,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z632,Z4816,Z632,Z632⟩,⟨(R u63 Z1568 63),Z5561,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6704 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3443,Z7679,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3727,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u1 Z823 1),(R Z5017 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5855,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2576,Z6878,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z3989 u27 27) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1054,(R Z5299 u117 117),Z1054,Z1054⟩,⟨Z2024,Z6172,Z2024,Z2024⟩,⟨(R u57 Z2947 57),Z7091,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4630,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u121 Z1279 121),(R (R Z5429 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2232,Z6480,Z2232,Z2232⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z7340,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z663,(R Z4864 u117 117),Z663,Z663⟩,⟨(R u1 Z1663 1),Z5723,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2384 126),Z6741,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3501,(R Z7811 u55 55),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3568,(R (R Z7851 u55 55) u116 116),(R u1 Z17 1)⟩,⟨(R u7 Z713 7),Z4896,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1740 100),Z5762,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2438,Z6766,Z2438,Z2438⟩⟩,⟨⟨(R Z294 u69 69),Z3787,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z894 84),Z5201,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6010,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2652,(R Z6899 u116 116),Z2652,Z2652⟩⟩,⟨⟨Z440,(R (R Z4194 u27 27) u91 91),Z440,Z440⟩,⟨Z1103,Z5334,Z1103,Z1103⟩,⟨(R u121 Z2121 121),Z6264,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7172 u55 55) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z568,Z4774,Z568,Z568⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R (R Z5477 u27 27) u91 91) u117 117),(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨Z2261,Z6608,Z2261,Z2261⟩,⟨Z3352,(R Z7467 u55 55),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z749 71),Z4941,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,Z5791,Z1765,Z1765⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6791 u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z3831,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z938 u20 20) u27 27),Z5229,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1962,Z6052,Z1962,Z1962⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z6980 u116 116),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨Z478,(R (R Z4330 u27 27) u91 91),Z478,Z478⟩,⟨(R u7 Z1143 7),(R Z5378 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2175,Z6332,Z2175,Z2175⟩,⟨(R (R Z3069 u91 91) u127 127),Z7222,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z606,Z4797,Z606,Z606⟩,⟨(R Z1495 u94 94),(R (R (R Z5504 u27 27) u91 91) u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2281,Z6664,Z2281,Z2281⟩,⟨Z3390,(R Z7562 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3689,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z797,(R (R (R Z4962 u27 27) u91 91) u117 117),Z797,Z797⟩,⟨(R u100 Z1846 100),Z5823,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 Z2512 57),Z6858,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z340 7),Z3877,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5275,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u7 Z1992 7),Z6112,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2897 56),Z7038,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z500,(R (R Z4363 u27 27) u91 91),Z500,Z500⟩,⟨(R u84 Z1209 84),Z5403,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2216,Z6424,Z2216,Z2216⟩,⟨(R u126 Z3198 126),(R Z7288 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z641,Z4820,Z641,Z641⟩,⟨(R u96 Z1582 96),Z5572,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2325,(R (R Z6710 u55 55) u116 116),Z2325,Z2325⟩,⟨Z3452,(R Z7685 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3737,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z843 65),(R Z5025 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1873,Z5926,Z1873,Z1873⟩,⟨(R Z2586 u54 54),(R Z6882 u55 55),(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨Z387,Z4014,Z387,Z387⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5308 u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u100 Z2057 100),Z6188,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2951 121),Z7124,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4694 u117 117),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1289 28),(R (R Z5457 u27 27) u91 91),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2236,Z6506,Z2236,Z2236⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7395 u116 116),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R Z677 u46 46),Z4870,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1689 65),Z5730,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2391 126),Z6748,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3517,(R Z7822 u55 55),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z720 7),Z4923,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,Z5768,Z1746,Z1746⟩,⟨(R Z2450 u127 127),Z6772,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R Z298 u69 69),Z3799,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z901 84),(R (R Z5208 u27 27) u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1931,Z6020,Z1931,Z1931⟩,⟨Z2658,Z6911,Z2658,Z2658⟩⟩,⟨⟨Z455,Z4269,Z455,Z455⟩,⟨Z1114,Z5364,Z1114,Z1114⟩,⟨(R u121 Z2128 121),Z6280,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7183,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z577,Z4778,Z577,Z577⟩,⟨Z1455,(R (R Z5483 u27 27) u91 91),Z1455,Z1455⟩,⟨Z2269,Z6632,Z2269,Z2269⟩,⟨Z3359,(R Z7478 u55 55),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z771,Z4945,Z771,Z771⟩,⟨(R Z1789 u36 36),Z5797,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2493,Z6813,Z2493,Z2493⟩⟩,⟨⟨(R u71 Z328 71),Z3858,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z943 u27 27),Z5258,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1969,Z6068,Z1969,Z1969⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z6991 u55 55),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z482,(R (R Z4335 u27 27) u91 91),Z482,Z482⟩,⟨(R u71 Z1163 71),Z5384,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2186,(R Z6348 u55 55),Z2186,Z2186⟩,⟨(R u28 Z3091 28),Z7243,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z620,(R (R Z4804 u27 27) u91 91),Z620,Z620⟩,⟨(R u62 Z1507 62),Z5540,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u100 Z2285 100),Z6678,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3422,Z7627,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3708,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u96 Z801 96),Z4974,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1853 100),Z5830,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2541 121),Z6866,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3881,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1027,(R Z5281 u117 117),Z1027,Z1027⟩,⟨(R u71 Z2012 71),Z6128,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z7050,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z518 u27 27),Z4570,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u96 Z1222 96),(R (R Z5420 u27 27) u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2221,Z6440,Z2221,Z2221⟩,⟨(R u126 Z3204 126),Z7294,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z649 u69 69),Z4852,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u96 Z1642 96),Z5710,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2342,Z6725,Z2342,Z2342⟩,⟨Z3470,(R Z7728 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z247,Z3758,Z247,Z247⟩,⟨(R u65 Z851 65),Z5040,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1888,Z5960,Z1888,Z1888⟩,⟨(R Z2608 u116 116),Z6886,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u1 Z404 1),Z4026,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1077,(R (R Z5318 u27 27) u91 91),Z1077,Z1077⟩,⟨(R u100 Z2069 100),Z6212,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z2955 121),Z7153,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 Z554 28),Z4735,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1300 28),(R (R Z5462 u27 27) u91 91),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2240,Z6514,Z2240,Z2240⟩,⟨Z3320,Z7418,Z3320,Z3320⟩⟩,⟨⟨Z683,Z4876,Z683,Z683⟩,⟨(R u65 Z1698 65),(R Z5739 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2402,Z6752,Z2402,Z2402⟩,⟨Z3524,(R (R Z7832 u55 55) u116 116),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,(R (R Z7842 u55 55) u116 116),(R u1 Z7 1)⟩,⟨(R Z701 u94 94),Z4884,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1706,Z5753,Z1706,Z1706⟩,⟨(R u63 Z2413 63),Z6759,(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨Z269,Z3775,Z269,Z269⟩,⟨Z864,(R Z5052 u117 117),Z864,Z864⟩,⟨Z1899,Z5980,Z1899,Z1899⟩,⟨Z2616,Z6892,Z2616,Z2616⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4062 u27 27) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1084,(R (R (R Z5323 u27 27) u91 91) u117 117),Z1084,Z1084⟩,⟨(R u57 Z2089 57),(R Z6232 u55 55),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2960 121),Z7160,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u28 Z560 28),Z4745,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5468 u27 27) u91 91),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2246,Z6580,Z2246,Z2246⟩,⟨Z3326,Z7455,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z736 71),Z4930,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1753 100),(R Z5775 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2459,Z6779,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z309 7),Z3808,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z906 84),(R (R Z5215 u27 27) u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6030,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2663 u116 116),Z6942,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z467,Z4285,Z467,Z467⟩,⟨(R Z1127 u94 94),(R Z5369 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2157 u46 46),Z6296,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3021 57),Z7195,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z594,Z4788,Z594,Z594⟩,⟨(R Z1470 u61 61),(R (R (R Z5490 u27 27) u91 91) u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2274,(R Z6646 u116 116),Z2274,Z2274⟩,⟨Z3378,(R (R Z7488 u55 55) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z784 u32 32),(R (R Z4955 u27 27) u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u100 Z1794 100),(R Z5807 u117 117),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2502,(R Z6827 u116 116),Z2502,Z2502⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3863,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z999 84),(R Z5264 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1975,Z6084,Z1975,Z1975⟩,⟨(R (R Z2821 u117 117) u120 120),Z7031,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z487,(R (R Z4346 u27 27) u91 91),Z487,Z487⟩,⟨(R u71 Z1172 71),Z5392,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2196,Z6380,Z2196,Z2196⟩,⟨(R (R Z3121 u92 92) u116 116),Z7266,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z628,(R (R (R Z4809 u27 27) u91 91) u117 117),Z628,Z628⟩,⟨(R u62 Z1520 62),Z5552,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2306,(R Z6688 u55 55),Z2306,Z2306⟩,⟨Z3430,Z7639,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3716,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z811,Z5012,Z811,Z811⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z5843 u117 117),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2560,(R Z6873 u55 55),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z365 71),Z3886,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1047,Z5290,Z1047,Z1047⟩,⟨(R u71 Z2021 71),Z6152,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2941 57),Z7078,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z541,Z4598,Z541,Z541⟩,⟨(R u121 Z1268 121),(R (R Z5425 u27 27) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2226,Z6468,Z2226,Z2226⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z7305 u116 116),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z654,Z4861,Z654,Z654⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5717,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u126 Z2377 126),Z6732,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3493,(R Z7793 u55 55),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3563,(R (R Z7848 u55 55) u116 116),(R u1 Z14 1)⟩,⟨Z705,(R Z4890 u117 117),Z705,Z705⟩,⟨(R Z1735 u36 36),(R Z5757 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2431,(R Z6763 u55 55),Z2431,Z2431⟩⟩,⟨⟨Z291,Z3782,Z291,Z291⟩,⟨(R Z887 u20 20),Z5198,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5996,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R Z2634 u55 55),Z6896,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨(R u65 Z430 65),Z4189,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1098 u54 54),Z5331,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u121 Z2115 121),Z6248,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2964 121),(R Z7168 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z564,Z4768,Z564,Z564⟩,⟨(R u28 Z1410 28),(R (R Z5474 u27 27) u91 91),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2254,(R Z6596 u116 116),Z2254,Z2254⟩,⟨Z3337,Z7464,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3611,Z35,Z35⟩,⟨(R u71 Z745 71),Z4935,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,(R Z5784 u117 117),Z1757,Z1757⟩,⟨(R (R Z2475 u46 46) u64 64),Z6785,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z3828,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z910,(R (R Z5220 u27 27) u91 91),Z910,Z910⟩,⟨Z1957,Z6041,Z1957,Z1957⟩,⟨Z2668,Z6956,Z2668,Z2668⟩⟩,⟨⟨Z473,(R (R Z4314 u27 27) u91 91),Z473,Z473⟩,⟨(R u7 Z1135 7),Z5375,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2164,Z6316,Z2164,Z2164⟩,⟨(R u121 Z3046 121),Z7199,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z598 u92 92),Z4792,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1485,(R (R Z5497 u27 27) u91 91),Z1485,Z1485⟩,⟨Z2278,Z6658,Z2278,Z2278⟩,⟨Z3385,(R Z7520 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3674,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z794 96),(R (R Z4959 u27 27) u91 91),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1805,Z5818,Z1805,Z1805⟩,⟨Z2506,(R Z6854 u116 116),Z2506,Z2506⟩⟩,⟨⟨(R u7 Z337 7),Z3874,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5271,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u7 Z1984 7),(R Z6100 u55 55),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7035 u55 55),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z491,(R (R (R Z4354 u27 27) u91 91) u117 117),Z491,Z491⟩,⟨Z1182,Z5398,Z1182,Z1182⟩,⟨Z2207,Z6404,Z2207,Z2207⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z7282 u55 55),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z635,Z4817,Z635,Z635⟩,⟨(R u63 Z1569 63),(R Z5562 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6705 u55 55),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3445,Z7682,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3732,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u1 Z825 1),Z5019,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z5858 u117 117),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R Z2581 u54 54),(R Z6879 u116 116),(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z3990 u27 27) u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1060,Z5301,Z1060,Z1060⟩,⟨Z2030,Z6176,Z2030,Z2030⟩,⟨(R (R u57 Z2948 57) u61 61),Z7103,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z546,Z4642,Z546,Z546⟩,⟨(R u121 Z1280 121),(R (R Z5454 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,Z6484,Z2233,Z2233⟩,⟨(R u63 (R (R Z3237 u55 55) u61 61) 63),(R Z7375 u116 116),(R u63 (R (R Z3237 u55 55) u61 61) 63),(R u63 (R (R Z3237 u55 55) u61 61) 63)⟩⟩,⟨⟨Z666,Z4866,Z666,Z666⟩,⟨(R u1 Z1666 1),Z5725,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2386 126),Z6743,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3503,Z7812,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,(R (R Z7852 u55 55) u116 116),(R u1 Z18 1)⟩,⟨(R u7 Z714 7),(R Z4899 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1741 100),Z5763,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2440,Z6767,Z2440,Z2440⟩⟩,⟨⟨(R Z295 u69 69),Z3789,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z895,Z5202,Z895,Z895⟩,⟨Z1924,Z6012,Z1924,Z1924⟩,⟨Z2655,(R Z6900 u55 55),Z2655,Z2655⟩⟩,⟨⟨Z444,Z4231,Z444,Z444⟩,⟨Z1105,Z5335,Z1105,Z1105⟩,⟨(R u121 Z2123 121),Z6268,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7173,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z573,Z4775,Z573,Z573⟩,⟨Z1447,(R (R Z5479 u27 27) u91 91),Z1447,Z1447⟩,⟨(R Z2264 u36 36),Z6612,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3353,Z7469,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z751 71),Z4942,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1779,(R Z5792 u117 117),Z1779,Z1779⟩,⟨Z2485,(R Z6792 u55 55),Z2485,Z2485⟩⟩,⟨⟨(R u71 Z321 71),Z3833,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z940 u20 20),Z5230,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1963,Z6056,Z1963,Z1963⟩,⟨Z2738,Z6987,Z2738,Z2738⟩⟩,⟨⟨Z479,(R (R Z4331 u27 27) u91 91),Z479,Z479⟩,⟨(R u7 Z1146 7),Z5380,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,Z6336,Z2177,Z2177⟩,⟨Z3071,(R Z7225 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z609,(R (R Z4799 u27 27) u91 91),Z609,Z609⟩,⟨(R Z1496 u94 94),Z5532,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u100 Z2282 100),(R Z6666 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3412,(R Z7565 u55 55),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3690,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u96 Z798 96),(R (R Z4964 u27 27) u91 91),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u100 Z1848 100),(R Z5824 u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2518 57),(R Z6861 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z341 7),Z3878,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z5277,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u7 Z1995 7),Z6116,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),Z7040,(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64)⟩⟩,⟨⟨(R Z514 u27 27),Z4554,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u96 Z1210 96),Z5406,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2217,Z6428,Z2217,Z2217⟩,⟨(R u126 Z3200 126),(R Z7290 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z644,Z4821,Z644,Z644⟩,⟨(R (R Z1605 u91 91) u127 127),Z5575,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2332,(R (R Z6712 u55 55) u116 116),Z2332,Z2332⟩,⟨Z3456,(R Z7686 u55 55),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3738,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z845 65),Z5027,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1874,Z5934,Z1874,Z1874⟩,⟨Z2593,(R (R Z6883 u55 55) u116 116),Z2593,Z2593⟩⟩,⟨⟨(R u1 Z389 1),Z4018,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5313 u27 27) u91 91),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2058,Z6192,Z2058,Z2058⟩,⟨(R u121 Z2952 121),Z7145,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z551,(R Z4713 u117 117),Z551,Z551⟩,⟨(R u28 Z1290 28),(R (R Z5458 u27 27) u91 91),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2237,Z6508,Z2237,Z2237⟩,⟨Z3317,(R Z7396 u55 55),Z3317,Z3317⟩⟩,⟨⟨(R Z678 u46 46),Z4871,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1692 65),(R Z5734 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2393 126),Z6749,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3519,Z7827,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3586,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z722 7),Z4926,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1749 100),Z5769,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2451 u127 127),Z6773,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3801,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z902 84),(R (R Z5211 u27 27) u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1937,(R Z6022 u116 116),Z1937,Z1937⟩,⟨Z2659,Z6912,Z2659,Z2659⟩⟩,⟨⟨Z456,Z4270,Z456,Z456⟩,⟨Z1118,Z5365,Z1118,Z1118⟩,⟨Z2131,Z6282,Z2131,Z2131⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7184,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z579,Z4779,Z579,Z579⟩,⟨Z1458,(R (R (R Z5484 u27 27) u91 91) u117 117),Z1458,Z1458⟩,⟨(R u100 Z2270 100),Z6634,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3372,(R Z7482 u55 55),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z779 u32 32),Z4946,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1790 u36 36),(R Z5798 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2495,Z6815,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z329 71),Z3859,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z947 84),Z5259,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1971,Z6072,Z1971,Z1971⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7014 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z483,(R (R Z4337 u27 27) u91 91),Z483,Z483⟩,⟨(R u71 Z1165 71),(R Z5386 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2187,Z6356,Z2187,Z2187⟩,⟨(R Z3092 u64 64),Z7244,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z621,(R (R Z4805 u27 27) u91 91),Z621,Z621⟩,⟨(R u62 Z1509 62),Z5544,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u100 Z2286 100),Z6680,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3424,(R Z7628 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3710,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z802,(R Z4975 u117 117),Z802,Z802⟩,⟨(R u100 Z1855 100),(R Z5833 u117 117),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2542 121),(R Z6867 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3882,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1032,Z5283,Z1032,Z1032⟩,⟨(R u71 Z2013 71),Z6136,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2933 57),(R Z7051 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4574 u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R (R Z5421 u27 27) u91 91),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2222,(R Z6448 u55 55),Z2222,Z2222⟩,⟨(R u126 Z3205 126),Z7298,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z650 u69 69),Z4854,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u96 Z1652 96),Z5711,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2344,Z6726,Z2344,Z2344⟩,⟨Z3471,(R Z7729 u55 55),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z259,Z3759,Z259,Z259⟩,⟨(R u65 Z853 65),Z5042,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,Z5964,Z1893,Z1893⟩,⟨(R Z2610 u116 116),Z6887,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u1 Z405 1),Z4029,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1078,(R (R Z5319 u27 27) u91 91),Z1078,Z1078⟩,⟨(R u100 Z2074 100),Z6216,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2956 121),Z7154,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z555,(R (R Z4736 u27 27) u91 91),Z555,Z555⟩,⟨(R u28 Z1302 28),(R (R Z5464 u27 27) u91 91),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2241,Z6516,Z2241,Z2241⟩,⟨Z3321,Z7427,Z3321,Z3321⟩⟩,⟨⟨Z685,Z4878,Z685,Z685⟩,⟨(R u65 Z1700 65),Z5741,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2404 63),Z6755,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3527,Z7834,Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43826 ok43826)
