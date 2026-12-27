import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1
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
private def s30447 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864785690750451723) (lf 57349) (lf 57349)) (node (lf 12953329823) (lf 116554004594740) (lf 12953329823) (lf 12953329823)) (node (lf 56629748359235) (lf 6272586616372495335436) (lf 56629748359235) (lf 56629748359235)) (node (lf 8121147495) (lf 1044957171689521246) (lf 8121147495) (lf 8121147495))) (node (node (lf 3020136461) (lf 954868679756480523) (lf 3020136461) (lf 3020136461)) (node (lf 24741897609229) (lf 9371981919621785370682) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 6125039689778361270292) (lf 1712209) (lf 1712209)) (lf 3227913)) (node (node (lf 12013756563) (lf 774704902646890524) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 855760903269236748) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 6272640667264605274138) (lf 120410684874907) (lf 120410684874907)) (lf 3440955)) (node (node (lf 120409073901723) (lf 7822239236948668891180) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356244535) (lf 7969714090555602108424) (lf 35738356244535) (lf 35738356244535)) (node (lf 66527500755017) (lf 8191147093527231856678) (lf 66527500755017) (lf 66527500755017)) (lf 3211631))) (node (node (node (lf 1335431) (lf 102258474123275) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 8043618185729653817398) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852103) (lf 6272640659568023879692) (lf 48933703852103) (lf 48933703852103)) (node (lf 2039929) (lf 8560262138778398425162) (lf 2039929) (lf 2039929))) (node (node (lf 1187979) (lf 9328836680) (lf 1187979) (lf 1187979)) (node (lf 103915728511141) (lf 9150566950839874437184) (lf 103915728511141) (lf 103915728511141)) (node (lf 981901281160872082) (lf 1044936278552674324) (lf 981901281160872082) (lf 981901281160872082)) (lf 3162391)) (node (node (lf 954848892909928580) (lf 7084369465202851627036) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505339063) (lf 1071944680499691552) (lf 135802505339063) (lf 135802505339063)) (node (lf 8523604047) (lf 7305658338692754096160) (lf 8523604047) (lf 8523604047)) (lf 3211591)) (node (node (lf 88521223397525) (lf 9150449846254446313516) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200686117051) (lf 8191147077034557440008) (lf 140200686117051) (lf 140200686117051)) (node (lf 1957999) (lf 7969930279830390702118) (lf 1957999) (lf 1957999)) (lf 3539321))) (node (node (node (lf 1122437) (lf 837769595309211702) (lf 1122437) (lf 1122437)) (node (lf 819750800901554310) (lf 9150539923744552026166) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698537163) (lf 8781415867995595816972) (lf 14698537163) (lf 14698537163)) (lf 1007725)) (node (node (lf 2214731789) (lf 981901276059746388) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 1144034160575987784) (lf 4228243495) (lf 4228243495)) (node (lf 52232641470535) (lf 828752501456273430) (lf 52232641470535) (lf 52232641470535)) (lf 3490077)) (node (node (lf 10805764233) (lf 9150449837458353291292) (lf 10805764233) (lf 10805764233)) (node (lf 9076653868811560468630) (lf 5903588682303826657288) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520355442768) (lf 8560181050895361425440) (lf 193520355442768) (lf 193520355442768)) (lf 3490125)) (node (node (lf 1302559) (lf 8486484153190006341676) (lf 1302559) (lf 1302559)) (node (lf 9371806279240076607646) (lf 7969930263337716285448) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114718415) (lf 972878686393663536) (lf 17114718415) (lf 17114718415)) (lf 85770966892555))) (node (node (node (lf 1122313) (lf 102259413696519) (lf 1122313) (lf 1122313)) (node (lf 1333122667527831560) (lf 954865381221662778) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 5302214727) (lf 8781541968785162420236) (lf 5302214727) (lf 5302214727)) (lf 140204243271870)) (node (node (lf 11879587985) (lf 139647037456470) (lf 11879587985) (lf 11879587985)) (node (lf 11879702701) (lf 9371981937213971415130) (lf 11879702701) (lf 11879702701)) (node (lf 8120901705) (lf 1044936278686892054) (lf 8120901705) (lf 8120901705)) (lf 3309867)) (node (node (lf 972865490509791368) (lf 9150566931048665137180) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015911276699) (lf 8559955857719852957704) (lf 105015911276699) (lf 105015911276699)) (node (lf 108203214782563847118569510) (lf 891813892295540772) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3539291)) (node (node (lf 10671579287) (lf 981886979388424244) (lf 10671579287) (lf 10671579287)) (node (lf 869299194305052832) (lf 7305577262904345001996) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1007715) (lf 909831590682116158) (lf 1007715) (lf 1007715)) (lf 85766739034123)))) (node (node (node (node (lf 155659) (lf 954857684640038923) (lf 155659) (lf 155659)) (node (lf 864779649745649808) (lf 1144030862041055284) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 47834057990211) (lf 7453178237092054122508) (lf 47834057990211) (lf 47834057990211)) (node (lf 8523800663) (lf 8560181067388035842110) (lf 8523800663) (lf 8523800663))) (node (node (lf 6346382602072256233604) (lf 105558888153099) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926403915789) (lf 981890277923422272) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027440272) (lf 6493992585651732906004) (lf 14027440272) (lf 14027440272)) (lf 3195149)) (node (node (lf 29139004465171) (lf 8486276978811053899804) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387172460461703188) (lf 972854493581082636) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 990912328639266970) (lf 7674611231267590848538) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244351)) (node (node (lf 8043618172539944263818) (lf 9371765739143089799212) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356211743) (lf 7969732104954111623176) (lf 35738356211743) (lf 35738356211743)) (node (lf 1621361843598311496) (lf 936849888703545382) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3309935))) (node (node (node (lf 1335443) (lf 4832264203) (lf 1335443) (lf 1335443)) (node (lf 3557138469) (lf 7822284278442500816950) (lf 3557138469) (lf 3557138469)) (node (lf 48933166964745) (lf 7453232280287582666764) (lf 48933166964745) (lf 48933166964745)) (node (lf 1693419988130267224) (lf 8560289163674697580624) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695889) (lf 126452897726536) (lf 1695889) (lf 1695889)) (node (lf 792728653582860428) (lf 9372062987713613070400) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531287650685304852) (lf 8560181044298291658772) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3293463)) (node (node (lf 47832447049751) (lf 8486322014807327686684) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642841255) (lf 101166210785318) (lf 105015642841255) (lf 105015642841255)) (node (lf 140202699612367) (lf 8560036935707285307424) (lf 140202699612367) (lf 140202699612367)) (lf 3342663)) (node (node (lf 103914386186389) (lf 981879282807144492) (lf 103914386186389) (lf 103914386186389)) (node (lf 140200686117023) (lf 972878683709308936) (lf 140200686117023) (lf 140200686117023)) (node (lf 13503584176538181550126) (lf 8560262118987189125158) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3391869))) (node (node (node (lf 11074183301) (lf 954863185621057590) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 1144014369366655030) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436432397) (lf 891813890684928012) (lf 5436432397) (lf 5436432397)) (lf 1802428)) (node (node (lf 3288473609) (lf 1117009264881107028) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 981901273039814740) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151126) (lf 7305658333195195957270) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211553)) (node (node (lf 14563860617) (lf 981870486714122268) (lf 14563860617) (lf 14563860617)) (node (lf 16711688377) (lf 7674476113383164837896) (lf 16711688377) (lf 16711688377)) (node (lf 193519952724000) (lf 8560289137286418513952) (lf 193519952724000) (lf 193519952724000)) (lf 3473749)) (node (node (lf 6375612447) (lf 9371981911925203976236) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 8560262102494514708488) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040730801) (lf 8560145030894435418160) (lf 16040730801) (lf 16040730801)) (lf 9060401163))) (node (node (node (lf 9731907717) (lf 954865381221548043) (lf 9731907717) (lf 9731907717)) (node (lf 10994520702001000833034) (lf 1116994970222919738) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7449731143) (lf 8560226075896518934540) (lf 7449731143) (lf 7449731143)) (lf 3195139)) (node (node (lf 1204243) (lf 1117012563415990362) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 720650715424620552) (lf 11879686289) (lf 11879686289)) (node (lf 52232909840411) (lf 8560145016600784257046) (lf 52232909840411) (lf 52232909840411)) (lf 3375413)) (node (node (lf 972878685320413320) (lf 819749693805723692) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 855787295844221082) (lf 7305586267904576503816) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 135805324288199) (lf 1044936279626416164) (lf 135805324288199) (lf 135805324288199)) (lf 3375457)) (node (node (lf 14966579351) (lf 105557948629044) (lf 14966579351) (lf 14966579351)) (node (lf 6644359235) (lf 8191020978444014092300) (lf 6644359235) (lf 6644359235)) (node (lf 811059) (lf 1044939579503476798) (lf 811059) (lf 811059)) (lf 85767678558219)))) (node (node (node (node (lf 548883) (lf 1035922481355735084) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 1117012562409111604) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 6051252709085342334988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986667575) (lf 8560289153779092930622) (lf 7986667575) (lf 7986667575))) (node (node (lf 774704907278172292) (lf 1035933474257109003) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11068532857727317475340) (lf 954868679890862144) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107619411) (lf 6494001592850987663380) (lf 6107619411) (lf 6107619411)) (lf 3211535)) (node (node (lf 46732801122309) (lf 85766739230748) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638307581975) (lf 972858891627593748) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803997) (lf 7453340374375221149722) (lf 14832803997) (lf 14832803997)) (lf 3350935)) (node (node (lf 18143888236565) (lf 8486340038001930223660) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576148527) (lf 7674593206973476683784) (lf 34638576148527) (lf 34638576148527)) (node (lf 2040041) (lf 1071957877524906022) (lf 2040041) (lf 2040041)) (lf 3506547))) (node (node (node (lf 872488965) (lf 119855827861556) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 9150449851752004452406) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 8560036924712169029644) (lf 57729796874249) (lf 57729796874249)) (lf 136904835801273)) (node (node (lf 1433735) (lf 136347495497739) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 1117009263874179144) (lf 1433647) (lf 1433647)) (node (lf 14295916693) (lf 8560262109091584475156) (lf 14295916693) (lf 14295916693)) (lf 3244315)) (node (node (lf 84023517546408279781031942) (lf 837755297430192156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 114361558327376) (lf 135802505322663) (lf 135802505322663)) (node (lf 139652943790238) (lf 8560081971703559094304) (lf 139652943790238) (lf 139652943790238)) (lf 3457353)) (node (node (lf 121506840682637) (lf 954857684774584364) (lf 121506840682637) (lf 121506840682637)) (node (lf 140200551866527) (lf 7969849198544423469064) (lf 140200551866527) (lf 140200551866527)) (node (lf 1958095) (lf 8560081977201117233194) (lf 1958095) (lf 1958095)) (lf 3506557))) (node (node (node (lf 73735) (lf 981884783385329718) (lf 73735) (lf 73735)) (node (lf 3288653833) (lf 9371981917422762115126) (lf 3288653833) (lf 3288653833)) (node (lf 1495254455284219916) (lf 999900281742016524) (lf 1495254455284219916) (lf 1495254455284219916)) (lf 14093884496544902529086)) (node (node (lf 5436219409) (lf 1144030862041055243) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 9371981933915436531796) (lf 12819226795) (lf 12819226795)) (node (lf 48934106603593) (lf 8560036930209727168534) (lf 48934106603593) (lf 48934106603593)) (lf 3227943)) (node (node (lf 12416360585) (lf 954848888681562140) (lf 12416360585) (lf 12416360585)) (node (lf 11585104751532957909034) (lf 5903624711100845686792) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 61029942616135) (lf 7969741127546529169444) (lf 61029942616135) (lf 61029942616135)) (lf 3408215)) (node (node (lf 4228112407) (lf 100060390408244) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421857) (lf 5682263784414951669772) (lf 106115691421857) (lf 106115691421857)) (node (lf 15973613744) (lf 8560181059691454447664) (lf 15973613744) (lf 15973613744)) (lf 85770967089180))) (node (node (node (lf 221195) (lf 981886979388424203) (lf 221195) (lf 221195)) (node (lf 11611234467) (lf 9150539925943575281722) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 8781695091172493295628) (lf 14966989007) (lf 14966989007)) (lf 3318163)) (node (node (lf 5570207763) (lf 1117019160485757030) (lf 5570207763) (lf 5570207763)) (node (lf 3691421747) (lf 693631316683603980) (lf 3691421747) (lf 3691421747)) (node (lf 12765696388194831515674) (lf 8560262110191096102934) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3506485)) (node (node (lf 85232590831888008332066826) (lf 94563771777068) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559227) (lf 5903651732698609958920) (lf 12953559227) (lf 12953559227)) (node (lf 131407143297191) (lf 8560226089090658467876) (lf 131407143297191) (lf 131407143297191)) (lf 3490145)) (node (node (lf 2214846493) (lf 1035933474257109044) (lf 2214846493) (lf 2214846493)) (node (lf 13624729795) (lf 6272568601973985820684) (lf 13624729795) (lf 13624729795)) (node (lf 2023603) (lf 1044943977549987910) (lf 2023603) (lf 2023603)) (lf 1116978478555529244)))) (node (node (node (node (lf 1204357) (lf 1144008871808172043) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 1144050653250650164) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 7969714092754625363980) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114783975) (lf 8191327255104513048646) (lf 17114783975) (lf 17114783975))) (node (node (lf 253963) (lf 1144019866924613643) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 981890277923536960) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 8191102047635353419796) (lf 14295916739) (lf 14295916739)) (lf 3326223)) (node (node (lf 117108525670547) (lf 1035913683047710748) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091763) (lf 747685507328426016) (lf 105015777091763) (lf 105015777091763)) (node (lf 8523604059) (lf 7674584212968361459744) (lf 8523604059) (lf 8523604059)) (lf 3506497)) (node (node (lf 1279039888305635348) (lf 7822284272944942678060) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 96114251522628260181950494) (lf 7010555456314998652936) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15973564586) (lf 7674737338654227218470) (lf 15973564586) (lf 15973564586)) (lf 3424633))) (node (node (node (lf 2483200005) (lf 136348502523956) (lf 2483200005) (lf 2483200005)) (node (lf 30239724199971) (lf 1035927976699035702) (lf 30239724199971) (lf 30239724199971)) (node (lf 99135754527527676485877768) (lf 7305676342096147333132) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 136904768684216)) (node (node (lf 1695919) (lf 139647305891912) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 136347495612488) (lf 7449485359) (lf 7449485359)) (node (lf 990910679573217428) (lf 8560009908611962896406) (lf 990910679573217428) (lf 990910679573217428)) (lf 3375389)) (node (node (lf 10805764245) (lf 9371783744745506291740) (lf 10805764245) (lf 10805764245)) (node (lf 9076653869361651925158) (lf 972891876976427088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376071249) (lf 7674701306558673305632) (lf 6376071249) (lf 6376071249)) (lf 3342667)) (node (node (lf 8117414157133615939732) (lf 981879282807259180) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9371810785588751548590) (lf 7969885227341442498568) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 17114718415) (lf 1044936280029069354) (lf 17114718415) (lf 17114718415)) (lf 3408255))) (node (node (node (lf 1122439) (lf 1116992772206690358) (lf 1122439) (lf 1122439)) (node (lf 7046832165) (lf 864793388808405050) (lf 7046832165) (lf 7046832165)) (node (lf 5436465227) (lf 8191210129628363997196) (lf 5436465227) (lf 5436465227)) (lf 140204310388927)) (node (node (lf 14026940557) (lf 126450683002891) (lf 14026940557) (lf 14026940557)) (node (lf 16040583343) (lf 1117019159478976598) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882121) (lf 8560081966206000955414) (lf 66526426882121) (lf 66526426882121)) (lf 3162411)) (node (node (lf 14563942537) (lf 9371900838335818137628) (lf 14563942537) (lf 14563942537)) (node (lf 105016045559979) (lf 7305577260705321746440) (lf 105016045559979) (lf 105016045559979)) (node (lf 61029808136231) (lf 7674638258362913259556) (lf 61029808136231) (lf 61029808136231)) (lf 3391835)) (node (node (lf 10805829787) (lf 1116992771199516724) (lf 10805829787) (lf 10805829787)) (node (lf 106115557105825) (lf 6272559594774731063308) (lf 106115557105825) (lf 106115557105825)) (node (lf 1007735) (lf 8191327243009885143088) (lf 1007735) (lf 1007735)) (lf 837755301658050588))) (node (node (node (lf 1269899) (lf 1144016568994218042) (lf 1269899) (lf 1269899)) (node (lf 6862972516324592599178) (lf 1144016568389910586) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 828747003763834900) (lf 16040714443) (lf 16040714443)) (lf 3547567)) (node (node (lf 12013707411) (lf 1144040757645852683) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 747674512212148236) (lf 12550856883) (lf 12550856883)) (node (lf 121510733373595) (lf 828750302701420570) (lf 121510733373595) (lf 121510733373595)) (lf 3424567)) (node (node (lf 120407194837147) (lf 1144008871808237612) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559197) (lf 6493974564656153624584) (lf 12953559197) (lf 12953559197)) (node (lf 1108013067185733798) (lf 7010555472807673069606) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3424615)) (node (node (lf 4362346513) (lf 5771952180) (lf 4362346513) (lf 4362346513)) (node (lf 1745029) (lf 7453160222693544607756) (lf 1745029) (lf 1745029)) (node (lf 958549) (lf 1044949475108126800) (lf 958549) (lf 958549)) (lf 1144000075715018763))))) (node (node (node (node (node (lf 90117) (lf 94567060275244) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 981901273039798324) (lf 10805813393) (lf 10805813393)) (node (lf 47834058006599) (lf 828747003226963980) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121147479) (lf 1071984267011932264) (lf 8121147479) (lf 8121147479))) (node (node (lf 80999653353768227677749252) (lf 954868683447631936) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964941) (lf 9372062984415078187066) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465225) (lf 828750302298767380) (lf 5436465225) (lf 5436465225)) (lf 3260681)) (node (node (lf 14161240211) (lf 7822194192156302082076) (lf 14161240211) (lf 14161240211)) (node (lf 837769598262853778) (lf 891789699885613068) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 999920078253867210) (lf 828753601236353050) (lf 999920078253867210) (lf 999920078253867210)) (lf 3473723)) (node (node (lf 120409073868947) (lf 8043600165833586163756) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244527) (lf 8560009900915381501960) (lf 35738356244527) (lf 35738356244527)) (node (lf 8121032807) (lf 855785095410728998) (lf 8121032807) (lf 8121032807)) (lf 3244399))) (node (node (node (lf 1597575) (lf 105562176487476) (lf 1597575) (lf 1597575)) (node (lf 801734203301724323) (lf 8486340043499488362550) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 57729796874311) (lf 6494001588452941152268) (lf 57729796874311) (lf 57729796874311)) (node (lf 13872496543863466164312) (lf 8191327260602071187536) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1187975) (lf 119855827861576) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 9371927879724791709760) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 7674737328758622568468) (lf 1744981) (lf 1744981)) (lf 3211543)) (node (node (lf 1237015) (lf 819740898920677404) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 101166076616740) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523603999) (lf 7674593220167616217120) (lf 8523603999) (lf 8523603999)) (lf 3227975)) (node (node (lf 88521223397517) (lf 9371810775139363586092) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691372703) (lf 855785093397463048) (lf 106115691372703) (lf 106115691372703)) (node (lf 69826438291535) (lf 8191291208715307974694) (lf 69826438291535) (lf 69826438291535)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 837769590141796363) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 9371900852629469298742) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698504387) (lf 8191147079233580695564) (lf 14698504387) (lf 14698504387)) (lf 958573)) (node (node (lf 3288473613) (lf 981901273039798283) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 1117019159478976584) (lf 7449468967) (lf 7449468967)) (node (lf 47834326425623) (lf 7674584207470803320854) (lf 47834326425623) (lf 47834326425623)) (lf 3522845)) (node (node (lf 12416458903) (lf 9371810766343270563868) (lf 12416458903) (lf 12416458903)) (node (lf 12953526455) (lf 6124949611188743929864) (lf 12953526455) (lf 12953526455)) (node (lf 193520355442720) (lf 8560226086891635212320) (lf 193520355442720) (lf 193520355442720)) (lf 3375445)) (node (node (lf 2214846491) (lf 9150566939844758159404) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 8191291192222633558024) (lf 1581121) (lf 1581121)) (node (lf 17114718383) (lf 999900284157935664) (lf 17114718383) (lf 17114718383)) (lf 102263641554955))) (node (node (node (lf 4899020805) (lf 102263641669690) (lf 4899020805) (lf 4899020805)) (node (lf 1400875) (lf 102260353335354) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 8191264172823892541452) (lf 6375989323) (lf 6375989323)) (lf 140204243140798)) (node (node (lf 14027071633) (lf 139646433148939) (lf 14027071633) (lf 14027071633)) (node (lf 12953460911) (lf 9372063002007264231514) (lf 12953460911) (lf 12953460911)) (node (lf 16711885013) (lf 7305766419586253045782) (lf 16711885013) (lf 16711885013)) (lf 3326251)) (node (node (lf 972878685320429716) (lf 9371927859933582409756) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015911211163) (lf 6051207670890045292552) (lf 105015911211163) (lf 105015911211163)) (node (lf 135805726957799) (lf 936849888569327652) (lf 135805726957799) (lf 135805726957799)) (lf 3277151)) (node (node (lf 12819095707) (lf 1035930175722176564) (lf 12819095707) (lf 12819095707)) (node (lf 869299194036617376) (lf 7453151215494289850380) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1007699) (lf 936853188446388286) (lf 1007699) (lf 1007699)) (lf 954848891969896476)))) (node (node (node (node (lf 286731) (lf 94563771711499) (lf 286731) (lf 286731)) (node (lf 1335331) (lf 119852807929908) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 7969687071156861091852) (lf 56630687883331) (lf 56630687883331)) (node (lf 8523800631) (lf 8191291221909447508030) (lf 8523800631) (lf 8523800631))) (node (node (lf 702640716170477700) (lf 105562445103168) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11068262641749675245580) (lf 1035933474257174592) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5839167571) (lf 7305649324896429572116) (lf 5839167571) (lf 5839167571)) (lf 3244301)) (node (node (lf 46732801122323) (lf 9150359765465805717532) (lf 46732801122323) (lf 46732801122323)) (node (lf 1387172460461588500) (lf 999876091345354764) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 999919527894007962) (lf 8191120065332397817882) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277119)) (node (node (lf 8043618171440365453450) (lf 7084387488397454164012) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 69823350956087) (lf 828753600028393480) (lf 69823350956087) (lf 69823350956087)) (node (lf 1908967) (lf 972878685722574886) (lf 1908967) (lf 1908967)) (lf 3342703))) (node (node (node (lf 1597587) (lf 116553870114827) (lf 1597587) (lf 1597587)) (node (lf 11611185315) (lf 864791189785149494) (lf 11611185315) (lf 11611185315)) (node (lf 57729259986953) (lf 7674593209172499939340) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905775456473) (lf 8560289168072744091736) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1302667) (lf 126450682888203) (lf 1302667) (lf 1302667)) (node (lf 846773498580123788) (lf 116554004594760) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1531287650886656020) (lf 7969930269934786052116) (lf 1531287650886656020) (lf 1531287650886656020)) (lf 3326231)) (node (node (lf 10256632915856606773254) (lf 9150404801462079504412) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642841239) (lf 101166210834470) (lf 105015642841239) (lf 105015642841239)) (node (lf 140202699612319) (lf 828755800662294560) (lf 140202699612319) (lf 140202699612319)) (lf 3375433)) (node (node (lf 103914386186381) (lf 1035922479140896812) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015911309471) (lf 999900281473581064) (lf 105015911309471) (lf 105015911309471)) (node (lf 13503584176538181550126) (lf 8560289140584953397286) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3416479))) (node (node (node (lf 1220741) (lf 954863182198259723) (lf 1220741) (lf 1220741)) (node (lf 3288653861) (lf 9150566945342316298294) (lf 3288653861) (lf 3288653861)) (node (lf 7315529741) (lf 909828289194442764) (lf 7315529741) (lf 7315529741)) (lf 2089087)) (node (node (lf 5435957257) (lf 1117009263874179083) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 1117009263874195540) (lf 12819243183) (lf 12819243183)) (node (lf 103367511405016791359471638) (lf 7674593214670058078230) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3244321)) (node (node (lf 14564139159) (lf 1035913683047874588) (lf 14564139159) (lf 14564139159)) (node (lf 136352328261814) (lf 8190984947447971807240) (lf 136352328261814) (lf 136352328261814)) (node (lf 1908901) (lf 828753601907441700) (lf 1908901) (lf 1908901)) (lf 3490133)) (node (node (lf 2080595991) (lf 9372062976718496792620) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 8560289124092278980616) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15638077617) (lf 7674737344151785357360) (lf 15638077617) (lf 15638077617)) (lf 126452897726475))) (node (node (node (lf 79174032212100) (lf 102263641784378) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994520702000933650442) (lf 1144016568389795898) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449862223) (lf 8191327223218675843084) (lf 7449862223) (lf 7449862223)) (lf 3227907)) (node (node (lf 1543675923) (lf 1117012562409111563) (lf 1543675923) (lf 1543675923)) (node (lf 12953460881) (lf 101164197568520) (lf 12953460881) (lf 12953460881)) (node (lf 12765696389844703002698) (lf 8191246163922941165590) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3391797)) (node (node (lf 1269787) (lf 864785690750517292) (lf 1269787) (lf 1269787)) (node (lf 855787295844155546) (lf 7674521149379438624776) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 135805324288167) (lf 7674737337554715590692) (lf 135805324288167) (lf 135805324288167)) (lf 3408225)) (node (node (lf 14966841503) (lf 954868679756480564) (lf 14966841503) (lf 14966841503)) (node (lf 1630403) (lf 8559955859918876213260) (lf 1630403) (lf 1630403)) (node (lf 679987) (lf 936857586492899398) (lf 679987) (lf 679987)) (lf 981870486713761803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035922479140667403) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 1144034160575987764) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768226848774) (lf 6125039685380314759180) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17114800375) (lf 7969930297422576746566) (lf 17114800375) (lf 17114800375))) (node (node (lf 139275) (lf 1116998269764829248) (lf 139275) (lf 139275)) (node (lf 11068532859376786243596) (lf 8486457142587358347328) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5839151171) (lf 828753600833699860) (lf 5839151171) (lf 5839151171)) (lf 3244303)) (node (node (lf 10182981046450943836164) (lf 954848888547082268) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512784544503578662) (lf 765696607303057434) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510666338460) (lf 8191327230915257237530) (lf 121510666338460) (lf 121510666338460)) (lf 3375425)) (node (node (lf 18143888236557) (lf 9150422824656682041388) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705591) (lf 7969741112153366380552) (lf 69823216705591) (lf 69823216705591)) (node (lf 16040681643) (lf 7969849215037097885734) (lf 16040681643) (lf 16040681643)) (lf 3252619))) (node (node (node (lf 1409359877) (lf 119852807651339) (lf 1409359877) (lf 1409359877)) (node (lf 3691307043) (lf 954863182198407222) (lf 3691307043) (lf 3691307043)) (node (lf 57730333745161) (lf 8781397853597086302220) (lf 57730333745161) (lf 57730333745161)) (lf 136905708339416)) (node (node (lf 1695879) (lf 139646433034247) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 1144030862041055304) (lf 3288719403) (lf 3288719403)) (node (lf 14832836821) (lf 6272586621870053474326) (lf 14832836821) (lf 14832836821)) (lf 3277083)) (node (node (lf 12282159251) (lf 837755298369716252) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322647) (lf 972881981371777086) (lf 135802505322647) (lf 135802505322647)) (node (lf 1144036915530023070) (lf 891813892027105312) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3490121)) (node (node (lf 121506572181645) (lf 8486457131592242069548) (lf 121506572181645) (lf 121506572181645)) (node (lf 140200551833775) (lf 8191210127429340741640) (lf 140200551833775) (lf 140200551833775)) (node (lf 1958063) (lf 909828291207708714) (lf 1958063) (lf 1958063)) (lf 3539325))) (node (node (node (lf 188423) (lf 981884780365135883) (lf 188423) (lf 188423)) (node (lf 7046832167) (lf 9372062982216054931510) (lf 7046832167) (lf 7046832167)) (node (lf 182526178574348) (lf 1044936278015803404) (lf 182526178574348) (lf 182526178574348)) (lf 14093884496544902398014)) (node (node (lf 9731940489) (lf 119855827861590) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 9372062998708729348180) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882133) (lf 6494019608349008805910) (lf 66526426882133) (lf 66526426882133)) (lf 3260711)) (node (node (lf 14563844233) (lf 8043735265026314502172) (lf 14563844233) (lf 14563844233)) (node (lf 11585104751532957909018) (lf 6124985639985762959368) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 61029942616103) (lf 828755800930730020) (lf 61029942616103) (lf 61029942616103)) (lf 3424599)) (node (node (lf 6375596055) (lf 954863182198259764) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 5903624713299868942348) (lf 106115691389105) (lf 106115691389105)) (node (lf 130857454665904) (lf 7969930285327948841008) (lf 130857454665904) (lf 130857454665904)) (lf 85765396856843))) (node (node (node (lf 352267) (lf 1035930177937129530) (lf 352267) (lf 352267)) (node (lf 12550774955) (lf 9371900854828492554298) (lf 12550774955) (lf 12550774955)) (node (lf 16040730831) (lf 8191029990041315360788) (lf 16040730831) (lf 16040730831)) (lf 3350935)) (node (node (lf 1812127763) (lf 1117019159478976523) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 720652914045222924) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825607806998102042) (lf 6051252716781923729434) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3522869)) (node (node (lf 85232590957989897477251082) (lf 981879282806980652) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685107373) (lf 7674539163777948139528) (lf 12685107373) (lf 12685107373)) (node (lf 1108016365787996358) (lf 8191327236412815376420) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3514795)) (node (node (lf 4362346527) (lf 1116998268757737524) (lf 4362346527) (lf 4362346527)) (node (lf 14161600707) (lf 6493929530858903093260) (lf 14161600707) (lf 14161600707)) (node (lf 1728691) (lf 972888582535184458) (lf 1728691) (lf 1728691)) (lf 1116978477548142603)))) (node (node (node (node (lf 1335429) (lf 100064618266676) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 837769591081353270) (lf 12013838499) (lf 12013838499)) (node (lf 126457193447558) (lf 6125057699778824273932) (lf 126457193447558) (lf 126457193447558)) (node (lf 17114783927) (lf 8560262136579375169606) (lf 17114783927) (lf 17114783927))) (node (node (lf 385035) (lf 116557292929096) (lf 385035) (lf 385035)) (node (lf 103915460059301) (lf 1116998268757917760) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916691) (lf 8560036929110215540756) (lf 14295916691) (lf 14295916691)) (lf 3178773)) (node (node (lf 10537312389) (lf 1116978477548339228) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957927) (lf 101165808181280) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376054863) (lf 7969732118148251156512) (lf 6376054863) (lf 6376054863)) (lf 3522881)) (node (node (lf 1279039888305635340) (lf 864785692227010604) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691405495) (lf 7305703361494888349704) (lf 106115691405495) (lf 106115691405495)) (node (lf 1654954) (lf 7969885243834116915238) (lf 1654954) (lf 1654954)) (lf 3449251))) (node (node (node (lf 9463472261) (lf 136347495333899) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 1116992771199664182) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532535098593320968) (lf 7453250294686092181516) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1040507)) (node (node (lf 7600842271574581133446) (lf 116557292945492) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 139646433149000) (lf 3154468903) (lf 3154468903)) (node (lf 52232775721031) (lf 6125057705276382412822) (lf 52232775721031) (lf 52232775721031)) (lf 3391773)) (node (node (lf 10134659209) (lf 864776895194464284) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651925142) (lf 1071975466825269336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376071201) (lf 7969849211738563002400) (lf 6376071201) (lf 6376071201)) (lf 3391821)) (node (node (lf 8117414157133615939724) (lf 1035922479141011500) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9371810785588751548574) (lf 8191246156226359771144) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 17114718383) (lf 8560226092389193351210) (lf 17114718383) (lf 17114718383)) (lf 3441023))) (node (node (node (lf 1237127) (lf 1116992771199516683) (lf 1237127) (lf 1237127)) (node (lf 7046733833) (lf 8486367067296275890234) (lf 7046733833) (lf 7046733833)) (node (lf 5436465223) (lf 7453376395475658784780) (lf 5436465223) (lf 5436465223)) (lf 140204310257855)) (node (node (lf 10805715081) (lf 136348502523990) (lf 10805715081) (lf 10805715081)) (node (lf 8781505959783715651750) (lf 1144040757645852758) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5973385289) (lf 855785094336987158) (lf 5973385289) (lf 5973385289)) (lf 3195179)) (node (node (lf 14564139169) (lf 981870486714236956) (lf 14564139169) (lf 14564139169)) (node (lf 105016045559963) (lf 7674512142180183867400) (lf 105016045559963) (lf 105016045559963)) (node (lf 108203214782563847118798918) (lf 7969786163542802956324) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440987)) (node (node (lf 10805829783) (lf 1144014369366392884) (lf 10805829783) (lf 10805829783)) (node (lf 106115288670369) (lf 6493920523659648335884) (lf 106115288670369) (lf 106115288670369)) (node (lf 974947) (lf 8560262124484747264048) (lf 974947) (lf 974947)) (lf 837755296490422283))) (node (node (node (lf 1400971) (lf 1144016568389681163) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 9150566947541339553850) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 7305604288900155785236) (lf 14966972615) (lf 14966972615)) (lf 3383707)) (node (node (lf 10403111059) (lf 1144050653854679160) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 765688910721662988) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066955) (lf 7305631313796454940698) (lf 122610245066955) (lf 122610245066955)) (lf 3522871)) (node (node (lf 102814874558611) (lf 6863008545114027376684) (lf 102814874558611) (lf 102814874558611)) (node (lf 12684992669) (lf 828750301493461000) (lf 12684992669) (lf 12684992669)) (node (lf 9076870068535266164902) (lf 7305703377987562766374) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457383)) (node (node (lf 10625612834976808796176) (lf 126450682888244) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14228668548) (lf 8781325796003048243212) (lf 14228668548) (lf 14228668548)) (node (lf 958517) (lf 999917876880851032) (lf 958517) (lf 958517)) (lf 94561490010123))))) (node (node (node (node (node (lf 155653) (lf 94562832187403) (lf 155653) (lf 155653)) (node (lf 12953329821) (lf 1035944469373550644) (lf 12953329821) (lf 12953329821)) (node (lf 56630151028807) (lf 7010456379322219577356) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121147447) (lf 7969885257028256448574) (lf 8121147447) (lf 8121147447))) (node (node (lf 95118293082253) (lf 105558888153095) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 954868679756546112) (lf 26941055082509) (lf 26941055082509)) (node (lf 663625) (lf 7305631310497920057364) (lf 663625) (lf 663625)) (lf 3326217)) (node (node (lf 7748434236364146507923) (lf 774704903586414620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 891789700288266252) (lf 29140480991253) (lf 29140480991253)) (node (lf 999920078253867162) (lf 828755800259641370) (lf 999920078253867162) (lf 999920078253867162)) (lf 3506491)) (node (node (lf 6862900449933387776138) (lf 8486322023603420708908) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823350956091) (lf 828752500516749320) (lf 69823350956091) (lf 69823350956091)) (node (lf 7047274569) (lf 891813892429758502) (lf 7047274569) (lf 7047274569)) (lf 3260783))) (node (node (node (lf 1204363) (lf 105557411659787) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 9150422830154240180278) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 828753600296828940) (lf 44535120453641) (lf 44535120453641)) (node (lf 1693419988264583272) (lf 8560262142076933308496) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302673) (lf 119852807815179) (lf 1302673) (lf 1302673)) (node (lf 103915728511117) (lf 9150620994035402981440) (lf 103915728511117) (lf 103915728511117)) (node (lf 1531287650886656082) (lf 7969885233938512265236) (lf 1531287650886656082) (lf 1531287650886656082)) (lf 3227927)) (node (node (lf 47830836371475) (lf 7822239228152575868956) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669479) (lf 936838890701586468) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364451415) (lf 7969741125347505913888) (lf 69825364451415) (lf 69825364451415)) (lf 3260743)) (node (node (lf 103914654638235) (lf 954857684640268332) (lf 103914654638235) (lf 103914654638235)) (node (lf 140200686117047) (lf 891813890416492552) (lf 140200686117047) (lf 140200686117047)) (node (lf 1648378493358686254) (lf 8560226090190170095654) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3219847))) (node (node (node (lf 11074117765) (lf 864791188308672523) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981061849222) (lf 1035927976699150390) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982089117834) (lf 8560081960708442816524) (lf 981897982089117834) (lf 981897982089117834)) (lf 208915397509228)) (node (node (lf 5435957261) (lf 1035944471588290644) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 1144040757645852744) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 6494001593950499291158) (lf 52232641372183) (lf 52232641372183)) (lf 3490079)) (node (node (lf 14563942551) (lf 954848888547246108) (lf 14563942551) (lf 14563942551)) (node (lf 136902151184567) (lf 6493884492663606050824) (lf 136902151184567) (lf 136902151184567)) (node (lf 193520355377184) (lf 8191327234213792120864) (lf 193520355377184) (lf 193520355377184)) (lf 3391829)) (node (node (lf 2214846487) (lf 9371927868729675431980) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 8560226073697495678984) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040927441) (lf 1044936280431722544) (lf 16040927441) (lf 16040927441)) (lf 105562176487435))) (node (node (node (lf 4899086345) (lf 102259413696523) (lf 4899086345) (lf 4899086345)) (node (lf 90067113590792198824411146) (lf 981886979388538938) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 8560199054298754662412) (lf 7449731147) (lf 7449731147)) (lf 140203706269886)) (node (node (lf 14027202705) (lf 1035947770123173978) (lf 14027202705) (lf 14027202705)) (node (lf 106114751766673) (lf 9372063008604333998182) (lf 106114751766673) (lf 106114751766673)) (node (lf 16644776148) (lf 7969849206241004863510) (lf 16644776148) (lf 16644776148)) (lf 3391789)) (node (node (lf 972878684649324680) (lf 9150620974244193681436) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 102816351084699) (lf 6124994647185017716744) (lf 102816351084699) (lf 102816351084699)) (node (lf 131407277777095) (lf 972878685588357156) (lf 131407277777095) (lf 131407277777095)) (lf 3318163)) (node (node (lf 14966579355) (lf 1116994970222805044) (lf 14966579355) (lf 14966579355)) (node (lf 869298094524989600) (lf 7674512144379207122956) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1007667) (lf 972881985465417790) (lf 1007667) (lf 1007667)) (lf 954848888546885643)))) (node (node (node (node (lf 548875) (lf 981879285827190828) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 136347495612468) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 8191048000041778364428) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986798679) (lf 8191327250706466537534) (lf 7986798679) (lf 7986798679))) (node (node (lf 774698310208405636) (lf 981890277923356683) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11068532859376786292772) (lf 1116998268757803072) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107603027) (lf 7674584206371291693076) (lf 6107603027) (lf 6107603027)) (lf 3260685)) (node (node (lf 29139004465157) (lf 9371720694350722990108) (lf 29139004465157) (lf 29139004465157)) (node (lf 1499191) (lf 1071933685383413772) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 909828290133966874) (lf 14832853205) (lf 14832853205)) (lf 3309887)) (node (node (lf 8043618172539877081226) (lf 837764093523214380) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823350956079) (lf 7010510420318724866056) (lf 69823350956079) (lf 69823350956079)) (node (lf 16712016103) (lf 999900283486847014) (lf 16712016103) (lf 16712016103)) (lf 3482023))) (node (node (node (lf 1597603) (lf 9060401204) (lf 1597603) (lf 1597603)) (node (lf 11611185285) (lf 8043645207327418089526) (lf 11611185285) (lf 11611185285)) (node (lf 57730333810761) (lf 7969741114352389636108) (lf 57730333810761) (lf 57730333810761)) (node (lf 136905775456441) (lf 8781695136252470034526) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1433739) (lf 136347495497735) (lf 1433739) (lf 1433739)) (node (lf 846771849111306380) (lf 981901273039798344) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14564368595) (lf 8560226080294565445652) (lf 14564368595) (lf 14564368595)) (lf 3162395)) (node (node (lf 10256777031044682629126) (lf 9371765730346996776988) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 100617327796375) (lf 972868787232243750) (lf 100617327796375) (lf 100617327796375)) (node (lf 139652943790286) (lf 828759099197227040) (lf 139652943790286) (lf 139652943790286)) (lf 3408201)) (node (node (lf 121506572230797) (lf 1116987273641525292) (lf 121506572230797) (lf 121506572230797)) (node (lf 140200551866551) (lf 1044936277747367944) (lf 140200551866551) (lf 140200551866551)) (node (lf 1958119) (lf 8781650069469870669862) (lf 1958119) (lf 1958119)) (lf 3441021))) (node (node (node (lf 1351813) (lf 100064618528822) (lf 1351813) (lf 1351813)) (node (lf 2617548809) (lf 9371927874227233570870) (lf 2617548809) (lf 2617548809)) (node (lf 182526178623562) (lf 936849886958714892) (lf 182526178623562) (lf 182526178623562)) (lf 69826438225983)) (node (node (lf 3288604689) (lf 1117009265149542484) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 1144030862041071700) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 7969741119849947774998) (lf 1777753) (lf 1777753)) (lf 3277089)) (node (node (lf 12416458901) (lf 1116978477548503068) (lf 12416458901) (lf 12416458901)) (node (lf 1531963) (lf 8559919828922833928200) (lf 1531963) (lf 1531963)) (node (lf 1900708) (lf 7305658340891777351716) (lf 1900708) (lf 1900708)) (lf 3539285)) (node (node (lf 4228112411) (lf 837769590141796404) (lf 4228112411) (lf 4228112411)) (node (lf 175926222913568) (lf 8781650052977196253192) (lf 175926222913568) (lf 175926222913568)) (node (lf 15973810384) (lf 7969885249331675054128) (lf 15973810384) (lf 15973810384)) (lf 774704906874748956))) (node (node (node (lf 1138699) (lf 102260353220619) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 954865381355978810) (lf 11745468587) (lf 11745468587)) (node (lf 14027448523) (lf 8560262104693537964044) (lf 14027448523) (lf 14027448523)) (lf 3260675)) (node (node (lf 1812111379) (lf 1144034161180262490) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 972852294557827080) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765696389844703002650) (lf 8560226081394077073430) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3424565)) (node (node (lf 50031738724379) (lf 94562832252972) (lf 50031738724379) (lf 50031738724379)) (node (lf 846779546229620890) (lf 7969669054559328321544) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 128108608413863) (lf 7969885242734605287460) (lf 128108608413863) (lf 128108608413863)) (lf 3440993)) (node (node (lf 8191210140627843104918) (lf 105558888153140) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663171) (lf 8781316788803793485836) (lf 1663171) (lf 1663171)) (node (lf 111830139851395718072385586) (lf 972886383511928902) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1035913685262712860)))) (node (node (node (node (lf 1106053) (lf 1116987273641295883) (lf 1106053) (lf 1106053)) (node (lf 6644097059) (lf 1117019159478976564) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821735768159698950) (lf 828750301761896460) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712130791) (lf 8191291226307494019142) (lf 16712130791) (lf 16712130791))) (node (node (lf 253969) (lf 1116998268757737483) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 9150539929242110165056) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151123) (lf 7305658332095684329492) (lf 5839151123) (lf 5839151123)) (lf 3260687)) (node (node (lf 10537312403) (lf 85767678754844) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503578646) (lf 909811795379175450) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 6125057710773940551712) (lf 1826911) (lf 1826911)) (lf 3408193)) (node (node (lf 15944730714125) (lf 9371783753541599313964) (lf 15944730714125) (lf 15944730714125)) (node (lf 96111964126363120197550110) (lf 8191102041038283653128) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1949898) (lf 8191210143922015158310) (lf 1949898) (lf 1949898)) (lf 3375481))) (node (node (node (lf 2483101701) (lf 126452897726516) (lf 2483101701) (lf 2483101701)) (node (lf 3691372583) (lf 100061330079798) (lf 3691372583) (lf 3691372583)) (node (lf 12101532535098593321030) (lf 828755799320117260) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 136905708339384)) (node (node (lf 1433759) (lf 139647037456456) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 119852807929928) (lf 3288719399) (lf 3288719399)) (node (lf 14564368533) (lf 6125039690877872898070) (lf 14564368533) (lf 14564368533)) (lf 3293467)) (node (node (lf 12282224791) (lf 8043618171436002656284) (lf 12282224791) (lf 12282224791)) (node (lf 135801968320663) (lf 972886379418288198) (lf 135801968320663) (lf 135801968320663)) (node (lf 139652943691934) (lf 999900283084193824) (lf 139652943691934) (lf 139652943691934)) (lf 3162443)) (node (node (lf 6936696433977169445004) (lf 9150539918246993887276) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 140200551833759) (lf 8560145008904202862600) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114718439) (lf 936849888971980842) (lf 17114718439) (lf 17114718439)) (lf 3359103))) (node (node (node (lf 319495) (lf 1035927978913873974) (lf 319495) (lf 319495)) (node (lf 7046750217) (lf 864793387868880954) (lf 7046750217) (lf 7046750217)) (node (lf 182526178623500) (lf 7305766414088694906892) (lf 182526178623500) (lf 182526178623500)) (lf 14093884496544365527102)) (node (node (lf 10805715085) (lf 119852807929867) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 1117012562409111638) (lf 12819226791) (lf 12819226791)) (node (lf 5973401673) (lf 828755799991205910) (lf 5973401673) (lf 5973401673)) (lf 3309863)) (node (node (lf 14564139157) (lf 8486457122796149047324) (lf 14564139157) (lf 14564139157)) (node (lf 11585104751532957843482) (lf 6493920521460625080328) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 57731273252903) (lf 828759099465662500) (lf 57731273252903) (lf 57731273252903)) (lf 3490135)) (node (node (lf 6375858207) (lf 981884780365135924) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 6051198665889813790732) (lf 106115691323553) (lf 106115691323553)) (node (lf 15570960560) (lf 8191291214212866113584) (lf 15570960560) (lf 15570960560)) (lf 819740903148535836))) (node (node (node (lf 614411) (lf 1035930175722176523) (lf 614411) (lf 614411)) (node (lf 12550791339) (lf 981886979388653626) (lf 12550791339) (lf 12550791339)) (node (lf 13893198023) (lf 6051225691885624573972) (lf 13893198023) (lf 13893198023)) (lf 3449251)) (node (node (lf 10134659219) (lf 1117019160754192486) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 720652914447876108) (lf 3557187603) (lf 3557187603)) (node (lf 122610379350219) (lf 6125039693076896153626) (lf 122610379350219) (lf 122610379350219)) (lf 3359031)) (node (node (lf 85232590957989897410068490) (lf 1035922479140732972) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107357) (lf 6051252706886319079432) (lf 12685107357) (lf 12685107357)) (node (lf 1108016365787996326) (lf 828755801064947750) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3539297)) (node (node (lf 2214830097) (lf 1144019866924613684) (lf 2214830097) (lf 2214830097)) (node (lf 14161633475) (lf 828744804203675660) (lf 14161633475) (lf 14161633475)) (node (lf 16510501042) (lf 1044946176573243466) (lf 16510501042) (lf 16510501042)) (lf 1116978478823964700)))) (node (node (node (node (lf 1597573) (lf 100059182432267) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 7822257256844736544822) (lf 11476983971) (lf 11476983971)) (node (lf 126457663250566) (lf 828752500785184780) (lf 126457663250566) (lf 126457663250566)) (node (lf 16577781943) (lf 8560289158177139441734) (lf 16577781943) (lf 16577781943))) (node (node (lf 647215) (lf 116553870278667) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 1144019866924793920) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 8560081965106489327636) (lf 14698569923) (lf 14698569923)) (lf 3227925)) (node (node (lf 14295474325) (lf 1144000075715215388) (lf 14295474325) (lf 14295474325)) (node (lf 105015777091751) (lf 891800695404544032) (lf 105015777091751) (lf 105015777091751)) (node (lf 8523604055) (lf 6494001599448057430048) (lf 8523604055) (lf 8523604055)) (lf 3547567)) (node (node (lf 1279038238836817932) (lf 8043645201829859950636) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691405487) (lf 7674638242969750470664) (lf 106115691405487) (lf 106115691405487)) (node (lf 15973564586) (lf 8191246172719034187814) (lf 15973564586) (lf 15973564586)) (lf 3473785))) (node (node (node (lf 10000343173) (lf 139647037456436) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360931) (lf 1144014369366540342) (lf 100617059360931) (lf 100617059360931)) (node (lf 1663051) (lf 8191120057635816423436) (lf 1663051) (lf 1663051)) (lf 1007707)) (node (node (lf 1187857) (lf 116554004594699) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 1035947767908483144) (lf 4228243499) (lf 4228243499)) (node (lf 52232775720983) (lf 6272631657866327261206) (lf 52232775720983) (lf 52232775720983)) (lf 3440925)) (node (node (lf 12416376981) (lf 7822284264148849655836) (lf 12416376981) (lf 12416376981)) (node (lf 9076626847213796245654) (lf 5460866824533992112136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376005665) (lf 8191210140623480274976) (lf 6376005665) (lf 6376005665)) (lf 3440973)) (node (node (lf 8117414155484147122316) (lf 1116987273641639980) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9371810785588751483038) (lf 8560181037701221892104) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17114718439) (lf 855785096081817648) (lf 17114718439) (lf 17114718439)) (lf 3506559))) (node (node (node (lf 1368199) (lf 1144014369366392843) (lf 1368199) (lf 1368199)) (node (lf 7046832137) (lf 9150449853951027707962) (lf 7046832137) (lf 7046832137)) (node (lf 6376005711) (lf 8191246158425383026700) (lf 6376005711) (lf 6376005711)) (lf 140203773386943)) (node (node (lf 11879456905) (lf 136347495612427) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 1144050653250650198) (lf 1450033) (lf 1450033)) (node (lf 8120901717) (lf 891813891356016662) (lf 8120901717) (lf 8120901717)) (lf 3244331)) (node (node (lf 14564139145) (lf 1116978477548617756) (lf 14564139145) (lf 14564139145)) (node (lf 103916399583387) (lf 7969660047360073564168) (lf 103916399583387) (lf 103916399583387)) (node (lf 108203214782563847118798886) (lf 8191147092427720228900) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473755)) (node (node (lf 12819112095) (lf 102259413696564) (lf 12819112095) (lf 12819112095)) (node (lf 869299194305118384) (lf 828743704692031500) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 974931) (lf 8560289146082511536176) (lf 974931) (lf 974931)) (lf 864776894657298443))) (node (node (node (lf 1663115) (lf 105562176553024) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 9371927876426256826426) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 7969687075554907602964) (lf 16040714439) (lf 16040714439)) (lf 3178761)) (node (node (lf 12013723795) (lf 1144050653250650123) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 101164465954828) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 7453205266386399789082) (lf 122610245066907) (lf 122610245066907)) (lf 3359035)) (node (node (lf 120407060603027) (lf 7084369473998944649260) (lf 120407060603027) (lf 120407060603027)) (node (lf 864795044787617948) (lf 7305631303900850290696) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1108016365720617126) (lf 7674638259462424887334) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342697)) (node (node (lf 10805829789) (lf 136347495497780) (lf 10805829789) (lf 10805829789)) (node (lf 1630279) (lf 6051225687487578062860) (lf 1630279) (lf 1630279)) (node (lf 2023543) (lf 1044953873154637912) (lf 2023543) (lf 2023543)) (lf 819749693805658123))))) (node (node (node (node (node (lf 548869) (lf 954857688062918700) (lf 548869) (lf 548869)) (node (lf 12953329809) (lf 1117009263874179124) (lf 12953329809) (lf 12953329809)) (node (lf 56630687899719) (lf 7305604284502109274124) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523800679) (lf 8191246185913173721150) (lf 8523800679) (lf 8523800679))) (node (node (lf 95118293049477) (lf 105562176667712) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926672416805) (lf 105558888218688) (lf 59926672416805) (lf 59926672416805)) (node (lf 663569) (lf 7969714097152671875092) (lf 663569) (lf 663569)) (lf 3178765)) (node (node (lf 1220629) (lf 8043555121041219354652) (lf 1220629) (lf 1220629)) (node (lf 1387172460461703204) (lf 936825696159399948) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 999920078253801626) (lf 7010528444612839030810) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522875)) (node (node (lf 8043492070650799079562) (lf 9150404810258172526636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356211759) (lf 7305649318299359805448) (lf 35738356211759) (lf 35738356211759)) (node (lf 8121032777) (lf 909828290939273254) (lf 8121032777) (lf 8121032777)) (lf 3285391))) (node (node (node (lf 1335435) (lf 9060286516) (lf 1335435) (lf 1335435)) (node (lf 3557072931) (lf 864791188845625398) (lf 3557072931) (lf 3557072931)) (node (lf 57730333745223) (lf 7305658327697637818380) (lf 57730333745223) (lf 57730333745223)) (node (lf 1693419988264583256) (lf 8781623070961850581072) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433745) (lf 119856096297032) (lf 1433745) (lf 1433745)) (node (lf 846773498580123812) (lf 9371981922920320254016) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12544308436063486623764) (lf 8191246162823429537812) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3277079)) (node (node (lf 47832446984211) (lf 8043600157037493141532) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802102669463) (lf 972867687720615972) (lf 135802102669463) (lf 135802102669463)) (node (lf 105785658223678075989245982) (lf 8191102054232423186464) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3293511)) (node (node (lf 121506840682651) (lf 94563771940908) (lf 121506840682651) (lf 121506840682651)) (node (lf 140200686117039) (lf 936849886690279432) (lf 140200686117039) (lf 140200686117039)) (node (lf 1648386740299874350) (lf 8191327237512327004198) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3375485))) (node (node (node (lf 1155205) (lf 100064618414134) (lf 1155205) (lf 1155205)) (node (lf 1035927981531652230) (lf 1116992771199778870) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7315529803) (lf 855785093665898508) (lf 7315529803) (lf 7315529803)) (lf 1810621)) (node (node (lf 2214731785) (lf 1035944469373550603) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 1144050653250650184) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151174) (lf 828753600967917590) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178785)) (node (node (lf 12416376969) (lf 85767678918684) (lf 12416376969) (lf 12416376969)) (node (lf 16711622839) (lf 828739306377019400) (lf 16711622839) (lf 16711622839)) (node (lf 1585318751787155488) (lf 8560262115688654241824) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3424597)) (node (node (lf 4228128799) (lf 9150620983040286703660) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 8191327221019652587528) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040927409) (lf 7969849220534656024624) (lf 16040927409) (lf 16040927409)) (lf 9060286475))) (node (node (node (lf 9740205138888510980100) (lf 102263910105146) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994466657705893576714) (lf 1035930175722291258) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989319) (lf 8781559983183671934988) (lf 6375989319) (lf 6375989319)) (lf 3162371)) (node (node (lf 7674638256168252833928) (lf 1035947767908483083) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953460909) (lf 675614719150833672) (lf 12953460909) (lf 12953460909)) (node (lf 1794139) (lf 8191210135125922136086) (lf 1794139) (lf 1794139)) (lf 3457325)) (node (node (lf 972878685320429704) (lf 9372062967922403770396) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 855787295844221098) (lf 6493929528659879837704) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 131407277777063) (lf 999900283352629284) (lf 131407277777063) (lf 131407277777063)) (lf 3342687)) (node (node (lf 12819095703) (lf 1144016568389681204) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 7969660049559096819724) (lf 5033746499) (lf 5033746499)) (node (lf 811091) (lf 999903583229689918) (lf 811091) (lf 811091)) (lf 85770967367708)))) (node (node (node (node (lf 286739) (lf 981879282806915083) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 139646433148980) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 8781343810401557757964) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798647) (lf 8560262132181328658494) (lf 7986798647) (lf 7986798647))) (node (node (lf 774704907479523466) (lf 1035933476472012864) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11068532859376786292748) (lf 1144019866924679232) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5704933443) (lf 8191093040436098662420) (lf 5704933443) (lf 5704933443)) (lf 3162383)) (node (node (lf 46732801187861) (lf 819740897712701468) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239992635415) (lf 101165002874900) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853149) (lf 999900282681540634) (lf 14832853149) (lf 14832853149)) (lf 3326271)) (node (node (lf 1286173) (lf 837764094462738476) (lf 1286173) (lf 1286173)) (node (lf 69823350956063) (lf 7305658325498614562824) (lf 69823350956063) (lf 69823350956063)) (node (lf 16712016103) (lf 1044936279760633894) (lf 16712016103) (lf 16712016103)) (lf 3359091))) (node (node (node (lf 7158066364012550996100) (lf 5771788299) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 8486367065097252634678) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852041) (lf 8191102043237306908684) (lf 48933703852041) (lf 48933703852041)) (lf 136905775325369)) (node (node (lf 1302663) (lf 136348502523976) (lf 1302663) (lf 1302663)) (node (lf 846773498580074636) (lf 1035944469373550664) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832804051) (lf 8191327227616722354196) (lf 14832804051) (lf 14832804051)) (lf 3195163)) (node (node (lf 10256777044239291965446) (lf 7084387479601361141788) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015642742935) (lf 108864000188486) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610177917086) (lf 7969786161343779700768) (lf 122610177917086) (lf 122610177917086)) (lf 3424585)) (node (node (lf 103914654638221) (lf 1144008871808401452) (lf 103914654638221) (lf 103914654638221)) (node (lf 140200551866543) (lf 7305766411889671651336) (lf 140200551866543) (lf 140200551866543)) (node (lf 2089199) (lf 828759099868315690) (lf 2089199) (lf 2089199)) (lf 3473789))) (node (node (node (lf 1105927) (lf 100061329932299) (lf 1105927) (lf 1105927)) (node (lf 7046750245) (lf 9150620988537844842550) (lf 7046750245) (lf 7046750245)) (node (lf 182524299526156) (lf 972878683977744396) (lf 182524299526156) (lf 182524299526156)) (lf 14093884496544902529118)) (node (node (lf 5436088337) (lf 1144030862645379156) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 9150621005030519259220) (lf 11745452199) (lf 11745452199)) (node (lf 5973401685) (lf 8191102048734865047574) (lf 5973401685) (lf 5973401685)) (lf 3211559)) (node (node (lf 14563942549) (lf 1144000075715379228) (lf 14563942549) (lf 14563942549)) (node (lf 34638576050203) (lf 5682263782215928414216) (lf 34638576050203) (lf 34638576050203)) (node (lf 1892455) (lf 7674593222366639472676) (lf 1892455) (lf 1892455)) (lf 3359063)) (node (node (lf 6375596059) (lf 864791188308672564) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421873) (lf 5534689831825006821388) (lf 106115691421873) (lf 106115691421873)) (node (lf 15973810352) (lf 8191246178216592326704) (lf 15973810352) (lf 15973810352)) (lf 774704900767711243))) (node (node (node (lf 106507) (lf 981886982408585274) (lf 106507) (lf 106507)) (node (lf 102815948431523) (lf 8486457139288823463994) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 8781650055176219508748) (lf 14027448519) (lf 14027448519)) (lf 3285391)) (node (node (lf 3422724115) (lf 1144034160575987723) (lf 3422724115) (lf 3422724115)) (node (lf 1466419) (lf 675616918174089228) (lf 1466419) (lf 1466419)) (node (lf 12765696389844702937114) (lf 8191327228716233981974) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3473717)) (node (node (lf 85231410240267290920763402) (lf 954857684640104492) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855786745484361882) (lf 8191029983444245594120) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 135805726941351) (lf 7969930278730879074340) (lf 135805726941351) (lf 135805726941351)) (lf 3473761)) (node (node (lf 1318945) (lf 981890277923356724) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 6051207673089068548108) (lf 1728707) (lf 1728707)) (node (lf 2023635) (lf 999907981276201030) (lf 2023635) (lf 2023635)) (lf 1035913683047514123)))) (node (node (node (node (lf 1138821) (lf 1144008872412823596) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 1144040757645852724) (lf 11208532131) (lf 11208532131)) (node (lf 113263053914246) (lf 7305631306099873546252) (lf 113263053914246) (lf 113263053914246)) (node (lf 16712130743) (lf 8560226107782356140102) (lf 16712130743) (lf 16712130743))) (node (node (lf 385041) (lf 1144019867529101376) (lf 385041) (lf 385041)) (node (lf 103915728511147) (lf 9371900858127027437632) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698586323) (lf 7674593213570546450452) (lf 14698586323) (lf 14698586323)) (lf 3293455)) (node (node (lf 14295408787) (lf 981870486713958428) (lf 14295408787) (lf 14295408787)) (node (lf 11437512780695877238806) (lf 972862190162477082) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376087639) (lf 6493992592248802672672) (lf 6376087639) (lf 6376087639)) (lf 3440961)) (node (node (lf 18143888187405) (lf 864785691287486508) (lf 18143888187405) (lf 18143888187405)) (node (lf 96114251527134608856825886) (lf 828759097586614280) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1949866) (lf 8560145025396877279270) (lf 1949866) (lf 1949866)) (lf 3408249))) (node (node (node (lf 1409392645) (lf 126450682724363) (lf 1409392645) (lf 1409392645)) (node (lf 6912663591) (lf 981884780365283382) (lf 6912663591) (lf 6912663591)) (node (lf 12101532535098123534344) (lf 7010528436916257636364) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 136905708208312)) (node (node (lf 1695903) (lf 139646433034251) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 126450683002952) (lf 4228259887) (lf 4228259887)) (node (lf 14832803989) (lf 8191075027137100775446) (lf 14832803989) (lf 14832803989)) (lf 3326235)) (node (node (lf 819742003734659206) (lf 9150422815860589019164) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 972888578441543754) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1144036915530023070) (lf 1044936279357980704) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3195211)) (node (node (lf 8117288054694580748428) (lf 9371900847131911159852) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7084410014100092207262) (lf 7674737322161552801800) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16040911055) (lf 999900283755282474) (lf 16040911055) (lf 16040911055)) (lf 3383707))) (node (node (node (lf 581639) (lf 1035927976698888203) (lf 581639) (lf 581639)) (node (lf 3288637449) (lf 7822284280641524072506) (lf 3288637449) (lf 3288637449)) (node (lf 1695823) (lf 7453340366678639755276) (lf 1695823) (lf 1695823)) (lf 140204310388959)) (node (node (lf 11879456909) (lf 126452897726550) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 1144034160575987798) (lf 16040452263) (lf 16040452263)) (node (lf 8120901719) (lf 7969786155846221561878) (lf 8120901719) (lf 8120901719)) (lf 3457321)) (node (node (lf 12416458889) (lf 9150539909450900865052) (lf 12416458889) (lf 12416458889)) (node (lf 11585104749883086422042) (lf 828743704423596040) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 61029808365639) (lf 7305703376888051138596) (lf 61029808365639) (lf 61029808365639)) (lf 3359067)) (node (node (lf 86441664369572614550798358) (lf 1035927976698888244) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115557171377) (lf 6124985642184786214924) (lf 106115557171377) (lf 106115557171377)) (node (lf 958547) (lf 8560226095687728234544) (lf 958547) (lf 958547)) (lf 819740897712504843))) (node (node (node (lf 1155211) (lf 1116994970222805003) (lf 1155211) (lf 1155211)) (node (lf 12550758563) (lf 1116994970223034426) (lf 12550758563) (lf 12550758563)) (node (lf 14966972619) (lf 6125012668180596998164) (lf 14966972619) (lf 14966972619)) (lf 3514795)) (node (node (lf 10403094675) (lf 1144040758250029158) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 738667312957390860) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350171) (lf 6272613645666841002010) (lf 122610379350171) (lf 122610379350171)) (lf 3408183)) (node (node (lf 102815008792731) (lf 1116987273641361452) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953559213) (lf 6125039683181291503624) (lf 12953559213) (lf 12953559213)) (node (lf 1071984270166769830) (lf 828759099599880230) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3408231)) (node (node (lf 4362346525) (lf 116553870278708) (lf 4362346525) (lf 4362346525)) (node (lf 1745091) (lf 7010438364923710062604) (lf 1745091) (lf 1745091)) (node (lf 991349) (lf 972891881070067792) (lf 991349) (lf 991349)) (lf 1144000076319801372)))) (node (node (node (node (lf 1204359) (lf 102263641554996) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 837769592020877366) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 7674584201973245181964) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1144050661371723958) (lf 8781650087062056714310) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 81605370723245044590002182) (lf 9060401224) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460059277) (lf 8486484164185122619456) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569875) (lf 936849887495585812) (lf 14698569875) (lf 14698569875)) (lf 3277077)) (node (node (lf 14295408773) (lf 6863008536317934354460) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091735) (lf 936836691275677728) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376054815) (lf 828753601639006240) (lf 6376054815) (lf 6376054815)) (lf 3162439)) (node (node (lf 1279039888305586188) (lf 8486367059599694495788) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691405471) (lf 7969786148149640167432) (lf 106115691405471) (lf 106115691405471)) (node (lf 892973) (lf 8560181054193896308774) (lf 892973) (lf 892973)) (lf 3506553))) (node (node (node (lf 11074084997) (lf 139646432870411) (lf 11074084997) (lf 11074084997)) (node (lf 127005875298467) (lf 8486457137089800208438) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175256455500754599946) (lf 8560054939110678544396) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1007675)) (node (node (lf 1140957193) (lf 116557561380948) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 1117012562409111624) (lf 7449468971) (lf 7449468971)) (node (lf 48934106488855) (lf 6493992586751244533782) (lf 48934106488855) (lf 48934106488855)) (lf 3473693)) (node (node (lf 14563860629) (lf 864776896133988380) (lf 14563860629) (lf 14563860629)) (node (lf 9076653869361651826838) (lf 5682227753418909384712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973352481) (lf 8191246169420499304480) (lf 5973352481) (lf 5973352481)) (lf 3457357)) (node (node (lf 8117414157133615890572) (lf 1144008871808516140) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9371810785588483047582) (lf 7674755336560062316552) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16040911055) (lf 891813893100847152) (lf 16040911055) (lf 16040911055)) (lf 3539327))) (node (node (node (lf 1630343) (lf 864793387331960843) (lf 1630343) (lf 1630343)) (node (lf 1333122667527847972) (lf 9371810782835944980538) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 7449747535) (lf 8560181039900245147660) (lf 7449747535) (lf 7449747535)) (lf 140204243271902)) (node (node (lf 14026940553) (lf 136348770959446) (lf 14026940553) (lf 14026940553)) (node (lf 4362477613) (lf 9150621008329054142554) (lf 4362477613) (lf 4362477613)) (node (lf 66526426865737) (lf 999900282413105174) (lf 66526426865737) (lf 66526426865737)) (lf 3260715)) (node (node (lf 828750302433935496) (lf 1144000075715493916) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015911276715) (lf 8191020976244990836744) (lf 105015911276715) (lf 105015911276715)) (node (lf 108203214755541699262988326) (lf 855785095276511268) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3490139)) (node (node (lf 14966595743) (lf 102260353220660) (lf 14966595743) (lf 14966595743)) (node (lf 869299194305118368) (lf 7010429357724455305228) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 974899) (lf 891817192172601406) (lf 974899) (lf 974899)) (lf 85770967253020))) (node (node (node (lf 1155085) (lf 105557948629003) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 9150620990736868098106) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 6051252713483388846100) (lf 16040845519) (lf 16040845519)) (lf 3211529)) (node (node (lf 14161207443) (lf 6715389547731715719196) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 101164466003980) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 7969714100451206758426) (lf 122610245001371) (lf 122610245001371)) (lf 3391803)) (node (node (lf 120409073885339) (lf 819749695013699628) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 7674566185375712411656) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 7969786164642314584102) (lf 1908841) (lf 1908841)) (lf 3162479)) (node (node (lf 106113677910173) (lf 139646433034292) (lf 106113677910173) (lf 106113677910173)) (node (lf 47833655337027) (lf 6125012663782550487052) (lf 47833655337027) (lf 47833655337027)) (node (lf 8523817079) (lf 1071975470918910040) (lf 8523817079) (lf 8523817079)) (lf 837764092583575563))))))
set_option maxRecDepth 524288 in
private def p30447 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x61e03c8186830b01e40c2418b80f2062a20dc05f08353a7e30a8e9e9cdb0fc4736406b807e01aa7cbc0df1e0938e602e8e389f2b09ec1174f9380e203b40c8816e9f231bbc373c78d0dcd06de1bb82a6836b06dc32381b4807700ec0698e5c883f017c20f47099dfa1c227c7c1df0a693e361b9836a8dbf16bc33246b38dbe1aca386c7650e193e2e32383dc9f1314744dc47398e221ce2356c7a30d593e1e075812a9f0b01e40f2892e9f07076c05d4f818266041236dc0a5015214da34ac6db04d5027e34a809e9ec7039423780ba925f039448fc47101751a9648f838b125d1a7e3c3869e8d27014404f80510d261e4c3528f6302553dfe0398f169efb1c7c33e467380a201d43398f6a9ef71abc390441d80ba15b420e4f7987ce10fa7bbc0e51ee91cde3d287369eeb01ec16380ba85d30ba405d4efb8c9a149a391c09f1df604b2347c09f0d1e1a4c3d187930cfa1c8c0338007081d3dce02e82c901753dbe0e680711edd3da60288f689ee30f1449d4f6f81e60c4478b4697813e1a5c3b287890b513dae22c805107ce3daa7b6c0511ed710942084f69800e019a34cc699013d3d9e32683989ecb01440964f63861a09027b0c68f013d3d7e28b8a489ebb0b9c1f0470b8f0e1c2a7adc27b05d93bd6009809f1dea19a2370c7650dc11ca638887289eb3011414e8f57843208ba348c691013d3d5616685cc9ea73cf41e64f5181ae0bb27a7c2e705553be610b8ef89e9b014405f808300ce1a043454265869e09927a5c4910a2e13b2775c05d1dd53d260f18f4785960ef2799c5f71e653d1616f83cc9e870e141e34f418f721bfe3d586fe8dbf1e1c36f4f3f83c60b541de441780be11bc1f584169e7b1e6438b4f3b8592090279cc6251e6f19143cb87ab0f511b5e3c686d68cef19dc3a54eeb85923baa79ace8d0a853cce2ff86249e631ee43acc7ab0eb13cbe30286250626094c1e34ebf9dfa1b7237ecebf0df91e663cd87989e5b1a5c04f47458f561d12795c5fb05e60c22761c3c71d861bf2329c6090a3a194a794c2f3060d3c9e0f183c09e4b0bdc1c983528f6b1edc3da8ed29e4717dc17983530dfa1edc3ca86249e4311cc05d4f1f88fe14ca78ac5fb05e63c5278ec2670db7027c77a86da8db31e8c36c4f1b8422156411d46d18f261b4278cc6cb0d031e4c3404f1780a6027c77d81309e2b0c1c75983529e271edc37e408d80ee0232344c7a50d113c4633d86529e1f1e9436d46738e52027c33986989e1b1a4c04f4f0b8f261c8a784c3e7098a1052783c0f30cdd3c1601f8e5c9e0701f4780c46d01753bfe77d809e8cdf19bc04f4efd8f261a9277dc6a50f261a4a337c66f0d291a863d186a09df30b5402e831d04811a9e3c386b28cdf19bc353812a811701dc0454ef7839604aa357c7a50d5d1c7e3d1871e9deb1e943484ef387aa0ef20c4c07903113bc605282ec8da71a9c3c386d28dab1a843d1867c8ce319c436a418d80f203ec0c64eef814a029c1e04eed80ba0b54775c21704813ba62ff86511dcf39143114ee580be0fac20d4ee3803a3b86016822e9dbf010472b467b8f6a19ec3d3c7a70c89391e03c818c877717fc72343b9877602d41dc46fb8b6a198233cc6790df53b7612783129d673acc37e4edb843e17d276cc6131daf138c76ac3490c6d19de33b879e8b0318042c086229da717fc75b4ea19d421bf2768c7970dd71eac37546758f3219d438b83c69d9f0b741e34ecd81c60822765c60d080e131a764c617068e18da763c7710cee1c641e44ec59cde00ba761c67b0e253b0630586529d7f19ec38983c89d7b0f2418a87130deb1edc37a4ebb8a821d143d5876a9d7307dc1e44eb78c76194a376c6ed079219d438b4eb58f6a3ace3db86e89d630c24738c6451ce21bb2313c5f70c4d3abe24285409d5b0bc4755c23706253aa635e87478f361d1a3abc7570f6e1ae2753c6130cc13a963a18ea38f6e1d5a750c7b70f293a7e2c786329d3b0384176474f8f6e1d3a74dc6bd1d331e6c3764e9785d60b8c05d4e9586f21922749c2d104f13a463118e8f8a823a363cc879b0ed93a2e305838b06253a262fc84d109161292743c01900560fea742c21b04320db214dc219053609e2741c3a106d1396e1f88e5a9d033a045e0842317713a062168bc5084e2eda73fc37306d939f605280a90a5d39ee1bb8648885b10b42108bbc9cf3017c20b4001800e0014000845b084212fc207812d1cef1c9473ac7870d4d106620c8e738ad217d2738c79b0f5939be10d85f49cdb017c23a84169cd7184c2964e6988fe02ea657c4711ccd31ce6578c73097e329a733c1df0a5d399601581209cc7028c05782089cc3184c31b4e5f816a0822035c05901ba01aa72ec05900d5396e03e84750889395603e83ed1ca93966237853180be0fac20c452d8a6202dc2964e5780b2037c0354e5588da1112729c46f082d394632283c70f521eac38a4e4f86f61922726c6450eae1edc3d34e4b843a09e2146c63d0b3e0a34724c6450dce1e343d74e478c4a1944722c7951c871edc3da4e418bee161c27086289c7f17dc30286268933126424d802e9c7b17dc31385df060d38ee31f82f707020d4271cc21d059e092271bc63d0a2e12442754e3589aa121421a4e3389ae13845434e3189ae138451a4e2f9536135454646238bee188a21ac4070869) (ReplayFast.packedGroup 6 0x403c463504586fe0f2281fd013205540d681f8875206a1fbc03880732082204c73d883711220bcc80e835720873c4c35c50418b3e114281fd0130c9216bc2cb83590cc140e61398596a06b1144324837b203f167c409445188a240e4448903510ea407c324503d8c8a1764313501f80de01cc80f83730d7e204c41b86e704520a4281ad0350c7e01c4039903ca07301c4039903910ea18fc41b85fb207540f641b903b8f4e0bcc7898356a073404c81750379e6e188a81ac5fb106d40ce1ba8874a06309cc1b345d786aa21d2228c07100ea01bc2eb87ef0a22143c46388e7201e1d7439f84508baf175c448901d0d7e1cfc03a806f08a3114424288aa8baf404c2eb8875205f0e84815502d85ce17422ebc63f202601c403985d706aa0dfc815c5af0cc1175e03880750e0a1c1c3af86450bf2175c46384f10a1a239a814c875204f20dc812c2f306ad408e79b8626a023404435e50218cb60da280ec07100de406a809c8d90c2623cc26b861b10ae01c403a806f00e6404c4488e3f0f2e1aec37f87591c7638dc43a88e7203e1924287901ca03f01c40378375203b1fbc80dc1f70335404e46c861311e6135c30d85fd0be201c480988e720333d2c808875aa027215c46c901310ea0dc4741864902fe14343f788c70916189c3cb8745094e405e0878836a02701c403982f720260d5a80ac1ef07bd404e38090118f32189a807c48d09e13c9e16883631e4d403639f86bea01701dc06a80baa013006411746c983f61b240415007808e022a1ccc34f073140160e581cf039a339a48fc1df01c6247a73bc053098a1ec473b8130a00700dc02980c120021e943508686a003065c0414fff856e0f141ca4ffd856e0f14796870d07293fee7be80669ff3078407d81849fef15442d24ff581ba3fce0208e5c9fe30744188812a9fdf011c0464fed89ce14ba7f5c4710a690a9615286489fd314443244fe78c36197a1f9c3f30be93f9603982bd069e1a527f1c6d302550f661ec86489fc33afc1354fdf859603841ea82ec9fbb12342754fdb87ae19227ecc5c10cbd3f5e2d785989f970ef41df83751f953e0e02d8f829fab0afc7864fd3817212227e8c0e109113f3e0f583b69f8b035c0228fc49f9b0efc7e5c2f906d93f261cf80ba9f8f0b2c0f5892e9f8b0a8c0464e6983d639a27e1c5b1017503d607a81368d931a243644fc186660cac2fa4fbf88f6107a734c2d91cd13ef623d85308d171a743454fbb87d63ee623d8e789f6f0bcc1a84fb58f1e1cfc2294fb398b615546324fb1860e1bac38a83c69f5f159420f4fad8da608ea7d5c12d002739d40094fa988de12227d3c3eb1cf13e96186834a9f470fac1fd4fa1898a04c27bccf79076d3e7e010822e9f3b0d341db4f87808a022a7bcc2d90cbd3dbe32e82d9077d3db606a808c9ecb06cc3244f6388e212227b0c0d9091117b63aa85ec8d1b03cc0e1868b0d0e1a3477e86ad0d9a04ac0b781fb061a0d341e183b69e9b03640464f2580860242791c6451e371c6c1e44f1587de17d20d7c1af03621922788c7a91e131dc42a04efb81c61222774c7410f510cfe24684a4866f0cdc2f8833e8d2701743494ec18c763c42740c6051e45106602f84189ccb012c732467388c219ca132c07304c938ce03a8f789c5f11ac77d47b785823dba3d9c0571e351ec62318f088f5f01bc7a643bb8c760eea3d6c57f1d011eae7198e2e8f4b07147c347a380be3d8a3cdc1c51ec91e4e22d8f6c8f2318fc78a478d8c7e3c923c5c049045d1e2631d8ee88f0f18ec760442d885e10b2033c05100cd13ce31e84f289df18f427744eb8c7a13aa0b7c07102dd099e039826682e301c40b8417580e205d2208c0570821020e0378082881f015c207441580ae1052209c057082505ce03881728477015411d413180a604c2096c053025904be029812e8257014c09543098bf60c22185c5fb061512ae2fc84aa895317e425444a78bf2129a183c5fb060d09ae039826a887f01d421f46258bee1892327c63b0c9d0d4631f835089e318f427844ed8c7a13b21abc63f06ad0d5631f835486a718fc1a946298bee18a2252c5f90949194631d86508cab18ec32a426980e609a23bcc79b0ef11d4e3cd87528e5f1e6c39746f98f361be23bfc7ab0f211cee3d5873a8dcb1eac37246bb8f561aea335c7930cd51a763c9869c8ee71e8c7b046678f46199a39ac7a30efd1c763d187348e371c7438d47078e3a1c1a379c71d0de51b0e38e86c283af1dcc0eb47718ee61dc23afc7730ebd1d563b987548e971dcc3a547418ee61d02399c7730e651b063b986c08ef71e343bd473f8f1a1cfa398c78d0e6119b63db866c8e231c443c5477d8e221df23b3c7110ecd1d963b287888ec71e1c3b146cd8f0e1b32334c7a50cd119163d986448f531ec432247918f5219123c7c7af0c891b163d686448bdb1e442f6466d8f1e17b20ebc6c503ad004e33680128cd719ac00946698cd2004a333c66700253e6e1a781cd057a0e5277bc0f300a63bda7c9c1c31f253e66237841c9e77017479d4f298bf63ca27a5c63d1e95194e31d86529d2701ec749429b80f60a6a729c05f1ca5111603e8444812301dc048424180ba0902124c05d0491091602e824484870174121424780ba091a13cc07b04f1392e03d8e4a826f016c09b408980ee0222047c077011d)) (q (ReplayFast.packedGroup 6 0x37ba8aac5fd22a73adc784cf090f7945461c585351bcd453e30b8634a29b0f1c8a5c71b0f7d4526287817f0371451e10691470ee5451674c876ca2872ddc1298b78a27b095412e8d1c9aab0a541764c9d86e20f825aacc9d16aa09546484d2980ba016c1d682f906813346128824d1aa920de11b88a88af720dc2718613099a017c02e863106920d1c0aa815b227a15ec202c405118a450c46b440580be017402d9145113e1f244268887105a161430782f11a5233446cf8c9b0a8207e40f980eb080a1db439186f9228f0e1c1895145a28a226c8a1d1430a81451602f805d0b0a101c6cf514389161dac8a0c745094944f689e913b227f08dc89ac847109a44d4424513d80be01742bdc5b50af544ee4628855111e20d417885410ed61db43ba86eb0ea61c6c183824b078e235c24586110622132289cc05f00ba15e289bc24d1ac120de3098836a26b122c76585410e9e1da2899c05d00b60e9419b51318166028c244512f8d061c942128f69081d44b62c985729fff071c7ff4ebd8396073475e512b8be6088a894c47d083d34c669882511a51449e1f68444a24b186c330512389fa391a890c4e902e93d9e0ea82c51ecd447e0e580f30261447602981d31e59446e15d823aa23303fc09b46e384ce1b8c38885a4a22f05ac1a9501586e2405288ac05d0486009c05d51138eae066a888c3710c91443e2da86190cbd44362cf844ca1a717742ef90d2a217186c1d28662a213077483f51078bfe188a14dc59b0536165246cc54d009a2362882c26d0b2d440e2cf808122031e3c39f8454a1ff0e2c1e450fd808e024287dc5fb21b143e62718636a1ef14542a250f58bee13848114db99b72314c13f8dc4a1e71d3c26450f186fe1bee30c86faa1df0a1461a50ed8c2a18d2875d0810a8543a61bc8fe8a1cf16843284c838b5a173a63ccc8318f2064c5ee50e58f2e1bac79550e3821e438618490df8de61e8431350dd85e20c2286dcc7f03262f5286cce711e51435e3cb86eb1e51435624684a6a19b01f403c850d2199434e25390d18612433e379874ca19b125c2844017802e009c1174f4f9e9e39ea865d0c70c493d3e323807700f63d3a7ebc07d00f63f5a864c605219142de37990b6a1930c5431390c78cf21e82862c07d00f6166a861c2f31d61430628c84eca17f08141ef50bd8cee129a827d04f0d8942ee80984a4a17316bc2e850b78f42189260cc195183142d6167821d0485179e16490ae8bb7176c2f384c6a16708842fa50b180e60acc79650af842e090a856c1ab053e0242106c055041a199a855c0e107b60bb2854c46507ce156420a50a78ab2104a852c0f30e45428e03a84630ee5428612e8d8ea13f14ec29f8bc2a13b035c14c808ca137078c1b18184a133181c328509781c242560ee80baa12703840ef80baa12311f4298508f858e0a54846c21904f1422e629803719411ed63da87949ff73fec20750899e6213b2843c4450b39421607180d517c905be0e580f302dd420e16582eca1031dc43d4507f80f60b4405d507d9caa2f8a83dc0eb01e62f4283cc1b1041141de0808e46a0eb19a433f472380a61c8a839c04d005d41c630e85f4a0df0acc107827d04cd41a623485510821418e0f080fb026d1f2e23a87ca9dff071477f812ea0ab078c1b182d1076d40fe1b18e92a04f1d14255500d81021154806819ca03f035c04650179d321c5a80ac39b05f20d9a47cc37f202923ce11b8d82918f122c26784a69157185c41bc5910c69114607b818485d30ba483188f309c61142409c50f0c911fbe112885685370b4c14d47cb87e2107a39ec5910c65114603780750fde0ba439e84530e7e114447c863b106e17ec3c7473d8096418c47987cb00da167c409885707ee08ac08b802e85d322ac03a806f118e1cf481f84530b3e204c174864891cf011c46cc3ed07f5215e2c8854c8fdf22ac47388c70e7a19243f7901f05d301c403782e906f6215a3f7c8ab11ce231c39e86490bf2236424584d120aa129c2fc845111f218ec3228707204e405c3f7505588a223e431d90138e961ea239ec07500de136c82a90130fde1214227873d0e8e405c255505580ea01bc3ae873f20d1239e22888f900e201d4037903311ce121427790550eb941b628c8542a067143424b84b889e714942795027a04e40ca835c38506a9418e83187970e7601d403788ab20d3121422750678a3a135c2a1506388a223e42ff88ab20c6189a832c54d009a0fbc1fd506389b22362830c7011d323caa82fc2731cfd41462699051094d41761ba8648a04f01c40399026a0af143c82b505b8e8a147482cc76b0a81415e0bf8504a0ab1cfc22750538b421732277c51909dd41463a5879f0c4d413e3a384a6a09b17ac1ab504b8bfe189a824c2d10779411e18485df0c4d40a624b850285d301c4039837320510b8617082e8851f167c147504186e6192281fc73d0e8e3a2446c50358b7602ea76ec5af0cbd3a06301862711233cf41e44875823a12e242bc705106e1fbc36085d7821e0672228c451206a175c382875f20261fbc03786c100e2066c0f7901d11221c0437c8e990c8e190481f837f07420e9443a885720820bdc40982e707ca0d2441b88f31d020c1c3028edca02701c403a85110a1e411a2ebc451202601c4039859f102616bc330859706fe09cc2eb504791ce) (ReplayFast.packedGroup 6 0x329602e8429084a36841288dd296bb189476883088f17017c02c878b195632945ac8b5d084e172c5b04ca58f1632ac652842b0852172c6584ca59956017c65284330b9632a2655c05f19f632ac652842f194532ae2148425195533ee02f805919f62d623c5cc9f00b20084324913122d21e2c0a68d6d16fa2e0421091778a762dfa6b6c05d1ada427c214842522b935b602f8d6d1b5945a602f916922ee10a48bcc4251bed45de6f69175885e37aa8b9c05f00b2427c3d6917508422f1284fc42922e52e0602c8b810a7a2f025bec51500be01645be909f177145d602f80590f5a2f228b9c425085638928b8cda904a2376a3c5c2a10f1545be1268d56a2db0b741288dd4a2d7098c71d516980be01645d28ba908422e9a8b3c373030945961258b9aa2c7184c319516182fe457e17c83689a53186c694515b80be017421284311be244de6c2854b226d437e86f8f2a9ac709346b150279c2e152c6b6c24d1ad936b602f805d1b3636b46cc4d6d9ada10bc6b54e179c2e10bc2188e1a9c2f384c2198e169917152c1268c8a842b409c3cb4213842a084c3364cfb96ba10845ad4c9f8166028c02c8485193e33ec8a8c48916b544fe3928f0b1cea3c34004812c99f702cc0518c9f091233ea399c7330f3d224e3f881f7112533ee242812700b233ec89f8bc099f701642428155174d327e67d915102aa327a39bc7370d9d45468ad842922a2121402e854b22bb457412682571b42172c6bf515d9aa235bc12885cb1ab5456e093913f22a2121402f805d1c26366c2e5915984a237328a8ccfb193e121405980a300be45448ac843302aa12247095159824e44fc02f81551c354546214842b19f6327c24280b3014605542448e2499f7121405980a319f645448abc42b091232b28aac6eb0615454667d805f00ba325412a8ca899f71214898805d192e152c646c24d1919327e24280b3014633ec2448c9e99f733ec0a784850166028c8a88127227d33ee02d805919f6059a8a8c4891bed33ee09384b509c9305e08984a309c9301e6038cfb032a305a603c1970322301a8a7c5eb0bbe131a8a4c5ff0c9d44fe27084d511b544ee1c28ed2a27312b427250e586ea0ef2852c1cb21492dc63cb8b4f8dd60c1a5a0d0e50c512cfe59f8b51167a064c5a74b3f967e2d040ca8b70967f065c0c88b3e8d171a2c08947c98f921c8a093c591024d23de02f805916c2108c5ac430f8e8a1dac2a14127861e121447b80b3016202bc0938ec9229e0efc45a884722a221f2764c6130c691cf60f7815e824f23dc39e830f0c5e138c1a3887d108e227c413889b0916184417887c7099a013c25291390e861d343a288a90dea1d3c379876b046e131c26483070612150c189845b081604a40938039044e033c1c38ef49c470dd48a448f786920c3c2c886350c2a23dc71188a922ae01747648d8ca26b122c76550ed86ee0b9c1f24fb19136043c3ef4ec98aaa3802716c617068a18d2711c05f00b232d470e8431177532d6212842317951cf639e8cb49c3f122c2524cb5996a017402c8bc71b4e09542c88e2a996b3b2465a830f00be01642c8842d108e08dc4548615227132d641b8cb4997712fc65d4dd580be017402c8b8f1b9f353412b8d7a996b0c3c6d680b3015e017c02e889b0a7e32d46c28d9d1b9e348265ac0b3015e017402d889f097e331c6678cb51b9f14bc0a690329b5b017c02e8059084210bc5c74d4f80ba01645c88d4f1afb095c6be4837899e136c44f4405906e3a7c26a8de6861f0c3c202873c9b47092c1268b9e8e7b23dc39e4b6f918a08dc42448f7816602bc47b430f880a2dbc02e8da71c460c3c3f6825504a238ac2e58dd896df101418787ed1b5a017c02e805b16de333c6758429068e20de4238e9f106d2dbe02f830f097e385420287ed00ba017c6ce825504a238742e58dce8fdb017c02d8059178e2dbc25f8bba861f36b405880af1b4637541878349068e0efc3f6884c861f10146d68da31baa0c3c1a2884d046e3a7c46b430f80b6368c4708dad016202bc443830f068e0efc426838b19cd0c3e4438dad1b4637541a3884d105a09441268311061e3ec26eac8e1016202bc02e8349068e221c1df884d071636526d1c40500ba184c32f86331baa17146d14dd5880a184c70f86330cbe09442e38613080a18cc32f85c51ba9387e30984050c66197c02c85c5178536b620280591b5a2eac2028dad00b6017c6fd8def19be10a425f889e9bcf235c11b884c9b5b02cc057863711ef184c29a483584761b4c09847ed80b601645b78311176515ee2bd8dab1b3a15446d6457b8af638742a98e1e8af715542ac8e2c880b164426684e30af60d24317834702aa056c3f69139227610123f6c54f227e10122bdc4e3099a453c876857b226a21522bdc57b21da453c05780b30a6a133405891570fda0efc6f3883511ee183c203915891ef22d41c5887c906b223c1c588f68fdb02bc2bd80b30a6a455c27184cd0c6a17f430a91551bce45648ad840711ee23141c988730a820dc43b583df0e8a081446387ed021e20d28adc0af0af602cc29a8de709c6133445a889b0726218c2a083710ed60f7c3a28205118e1f7c0878826a2b302bc059853500ba238446b85410ed2390c32785590aa236aa8aac37f22b2456c203915511c1456e8aa88f6a2b3455445a515780be))) (q (q (ReplayFast.packedGroup 6 0x184c331509781ee0482840c4db09ba133c55c507983b2082281dcf410ca1409e25385eb0611403631f903aa00318ec2ff90229e6f3cdc3144ff789b613744fe42a583ee0a927f3c1e9026d3f960e68fe4880b03342024fd1819644ba698d13d1a613e962cf900c9cef074c73b4399857a0e627cfc4691fed19ce06586729f2b073c8904f6f88d2429a77ac1df20f13b9e16590969d0700dc80044f3892213ca132c2bd04c9392e2308e329c5f075471747b3857e1eca3d8c0570f611ebe01887ae877717dc1dd4d19843e34625b5c1e516d52d6e0f28b5a9c2f0e2c3c34dd783d63dba3d2c0530f4937561b88e82992f079464b4dcf859e392a6e6c17f1b9714142f9836c9b5b01c403990249b4b11fc16980ba8f1f18ec3c74d998c7618f44774d71842e09026b7c2f9067135b62788491105d353e1d291249a470b24123468f8d1e000c0068ffa9a330c6c1224cff842e091266bc4450b35332e2f9833c8dab1b5403340f581ea05a2661c0d9011d32c623f81eb0cba14ca655c2112235306602481208f171e2c60c8cfe99471834301860915c92f1630e85728f5b328c3d6442d99462f142168bc89947427c70b4c978206448a5dfc4970a092e762ff8ee70c9d2e461e083bf06e20db25c0c1030a02391a5bfcdcf04a245ba5b9c3bd1fce0eda5b5c47709fe14ca5a8c21704912d2613982a691ef0b2412147c980e203cc0e58ef48e67137426b88ba885f094466b408980b6016404487330166028c217848509122daa217c05b00ba1094215913119da332c2a5824d198510160cb8ca284731e5c24691408467193c7228626811310bc3998c97080a08cc3e4848502b603ac02e8059009e008c00a808900de00dc8988bbf17222dfc23083e7038a065c06083fb0946138c08988f70d361a8433382390f490a968408548811344c40ad805916fe2d240448b9d17020a92044c059177e118403a805d172203ac15a8b51098a2f0c5c080b3015e14bc09384e5095a142404486488f9308cc2028c9702b610bc0758733020e02cc051805d00b2008c00a913107f6111425184b3090a2e445bf81c519562e745b982b5019a2d24046808b06f606e427f8bc308ce13143e44cab802a008c20283fb090a12cc8988233192e016465582a5169132ae00a8023016610141fd84a3088a44c41198c9702b61ccc2178059090a2dca60bc5ad0aed2dce01b84e701d62dfc0e2819702261a6c35086ad16b205c45e184ff16e5302e14b82ec96b713fc0c34b51838a033439148f781d61dcc34d8c168d93065c201c0c10d910ffe2d483d311ed08ce8988733085610942178405192e056c02e8cab196208cc1ff8da5054a302a1ffc42504a20ffc12682a51ab10ffe12884250856152c6eb82a316a108ce212842b16b608cc2a58c68846710ac212805d0466152c6d24233832e01bc0638033009e005401082330d461a247ca808284670714063803301d61e943cd823504660ffc2018ef496b710ac212805d1a322d6c6d2824d1ae13466212805d1856093460f4b5b8c62109468c8b5b1a9d34663188425049a09446ac8b5b8c920f5c5a8827b16b532c6212842b00ba348c6a1854b049a3462655cb810809302e2a58d4e978312842fa478b832e064460544058166028c2448733080a1094214805d1b421e2c8b944058e66017402c8bc1084212fc8988b9109c2325c46d834708092f0602c9131090a2f0264fc3cd0a921dc438c4c97992e01648988485174d325e399842b084a01748988cab1b11323602d816496b3074c262812c8e671ccc02f8b590166028c6468df1086212246f54c8d80be2d64399805d226d322e259864896b3322c399842f00be323464f8c971b9a10cc6e8854b16b1325e64f842f0e66017c02e8cb1192e10cc6b5c2511b3d325e02f805d192d32c665882511b5932c60838023002a0fec2e29033195339542ca4ca3850a020a64fc15b1915325e1288d9a991b017c08380b3191a056c7e88e16991b171c0ad80b3004600541fd9033088a1652645cc8b085e041c02d805902c22e043244c8ba2621ccc242805d00be3664645825116ae0a846e54c8b80be01746cc824d1ad52ede02d805902bd022605780a3003e00540d5916701112d6e7d2900296b345b402f916f1ba92d5e00a8f9e96a302c40518fdb05d923de32583be8d3b044c34e86b08e6702cc051848900b2017c2428bb6886f188c3998436885f10bc05980a3004600545ac83fb096a2d4447b842522ad23de02c8023002a0fec25a80b3014623dc8a84b51885e008c00a83fb096a2d645ab8c9f0166028c02c854b02b612246458b510a7a2d6a645c05d084a323464b42a58162028c7ed82a505d92d6602f91311962328c02f805916b210c4654805d1916325267dc1a3011532c65ab8155085d3296379830a96af44c402c805d194a2d5c5d38d89085632ae6fc854b1ac52d5e64f8ca500b210bc2128b57029e14f45bd4ca580be37ac02c805f22b62e925c0c023002a12cc1fd4b7d8c06189a217d131085e327c02f9169195605345c08b7d204e36b25c0c14d170220dc25d84b711752e068b9805d170210946d0878b8a9609346b7442f993e1e2c8989169195610bc652814d170132966528059084205348bb4ca580be01645db8539177110be02f8ca51b5a32c421782511b9532c602f91591b59) (ReplayFast.packedGroup 6 0x2ea1cec39d1f914b662878e7aa5af0dec04282e505551e9e24687a6a5ab418c0b052d382fe1422968c60715b14b3e05380a5077d4b3616583bea5970e2c1e352c9891a122c54c529585be356a3d3d2950f4d4b1e8a58650a58b0e2c78d91aaa5873a5c1f250198c0637540b59018a30717fc8c152c182d64a6a95fc4d709ba26c2879d0f30f294a6e26b929aa57b194c56a52bb8b6a443c2e78fc70b994ae67519278a56f18542c78634a56b0dfc844c609092214948448eb6a5670d2485f428d84520b7c1465243a4860da2958c2ef06d14abe2ee84eca55b3c6c3294f898a323e2275aceb523e94aae08e84e30971491628c9244a553181c76052a7a02e0c22952c2370ab94a8e753847f213d4a8623b852ea367122c8d9529f87e6107a94ec04d045d47ee38d91fa9c8b189c7228650a537180c80c5299816e1222800c5f720014a5e3bf90538ed61ee48295059a0b213aa94acea309d9416e26d905b1d114a4e24284db1d773aec19f50538c12147482952918bd648fa947c515024d4a3611482df1ab106f67b6804703794a2e2a69289809a3b8677083faa50f0d1c31a5285863a0d9a92cd2590a114a0e3038ab6a50302a429a527f8efe1ee4327527d85e23ac293dc73f0e913a3e7478626a4f312342764f6d83723db40de5277803600b41fd52758bba42ea939d03d0de60c1c2f285df2045430624690c0a4e3160c938499d8a322672938c587155d28fe3028601147d49be2708ab2a4db136c51d526b85e21814189526985be0f1a7fbcff713fa136c5034ff79fee47fa933c4e11509499654e8a8f1d962a9a930c61b06954646840919124c1498e9298366a4c32b2c26a8ab0a4bf17fc302860114a1497626b89f8a4b711dc23c91f6a4b311dc29a517fa2fe1db292bd2571426145c50752578a3a146450552558bee3cda705c36906d601ec9294d3d80f201ec1b54d399a72382c29f8d3c9a7314ec29c8d389ba714f46e9525385fe0c0401752519a360f146ad4eb18bf63ac28e7d1cf2499493e1d083dea07b1e8481e524d8742198a925c5ff21c13ba6774910ca493138c1a48638a48f135c2708aba9e0f014c78352458a3a2a62921c2ef060d49062f784ad0c6545368a68650a47f08a4183523d8af215d491dc47d1cf148e6737822e969f0bc43288b4f0f7148de17c83ad06d148d617c83ad06cd48ce11491f4a41b18f4906430f899e0c3a8b6d16d0bb217948705231899a40ca917c107245b138c819522b8716194a914c2c90b9d489e5258aa107162b8a8b6c5f722d948962fb9022a44718043018adaa06f17dc81b518983ee46228b6d1cb0d8a177c8b652219cda15da90fc107206548760fb90fea4370b7c728521985f2185c2fa46758cea189290bc5a1242b0b742e852139d1e441a908c2f906dd483e3b28726a0a7193c8298540a41b123485d4fcd830e3f341b5520b97c248262628be8a1a3434425552078a3a193a902c1ef2089480e30089d69d9f0dfc76752018c7617fc8e551ff89ae28027aacf550ba947f617c861d067945de8bb88c691570d1c45550bb8bf242ea5b8cb711c7d47ee0f783cca3f3137c71f51f78c26197a829c48120a502460228090a3eb0bc41834dcd8a1e0dd46e651f38916129a8f8c3f50be932966528644a3df16442e651ed844a474a8f5c51d12e1114e0408452a3d3039417651e785ba12042ea51e586e20be41cd8368a3c739241484fb581023ed28f0c4dd23bf043c8cd51dd8112211a8edc4d712a13c8e0fb8f22a3b313748cdd0d32335465e1c5919687971b0c38d81f706e639fc1b3816b06fe406c1e5807f05ba0aaa8ebc37f0cc947567688622a3a7162c2a6518788da461a8e8c49f030614128e7c5f11ba912a637886f30e9619142f184a8a39b0eb430d8662a39717ec811430f8a3a0c3c46350eb8a3a43aa78dcf1b0f7d3f360c38fcca39339fc1b381e3030d471e1a5815e96e30bc45b851c59d52231a8e1c1f71a89470614b85d0a2ab455431351bf822e3e028dec0b7077d46ee2a18e8d0c4546e604488b4a36f0224457487d811221f28dac1e3077941663ac9058a367450438a51b18052391a8d7c37f1d6d3d4e7a98626a35b17ac18351ab8c160e2c32851a983fa02ea759ceb31f6d430e31f85fb21853a861c28f331d423eda8d3cf2b1da23cca726ce4d201d469630c857ca34708642a6516fa2de1eea8d0ceb50ca1467e19d919d83c203ec0c3519b8c4e409e3cb86eb0e8a409a8cccb710c51465e37690dca2b318ec8ac51958b1a4652809d0130951465630a8572a32708041a483de9593146428e8ac8a323135c2708aaaa2ab45543cb47ad8c263f62216c7ad0859463e246900f1d4a12928c6cae315ca2b1c56e84070a2e38628c5d0dd202e0f328c4c3cd1e7a18928c3c4790ba14146245905081eb03d40b35185a04a3acc79451838f6a189a2adc4070ab5460628e8542a2ff1d4c263517d821e231a8bdc123099141463019050a2ef1d3437990dca2e7224471f516f8f323cca8b6ce99061145a62fb85f9140d459e0ec80baa2b73a6486e51598efe1e5c7994eff80a63bfa5cec5551739455e1a183368f230e143c851518c761dfc3cb9106a27b0224413513789ba133c46d47df81121f7a897c4ab219e0c2a891c089113544860fb8198a237136c2678a86a14f136c26789f8a13f)) (q (ReplayFast.packedGroup 6 0xa3c2c585b726064c222dbc28f0b16474c042822b0546174c2db84890ba928c630e900d0be9174e2c585d3091202e42378577178a0902512ca251461288650c912f15a50a3e510827b26060a3c2ea8f551ea14c561c28a1aa6133fbc06b85d4a4cb167c1494ac58b062b1280fca09067e284a147ca2104f60a3c4738fef0152449c24b827b1fde02a405293149ebf08a48c24cd19c6a27c25cbd31b0b292e165cb8b8519a2352a147d01f144209ec7f780a5015214d4895857f00fe0a3c2cd82630b2a1684146926526122a6c5468aa51ebe38d497ac72f0f7549961468ddb1ebe1efc38d87b90dca4cac934838513c90a365548a1915c617ec146428f944215fc03f8fcb0f2e1b9414792650f550a3e80f8a2104f60a3c6e7859aa257125c97a428f944209ec7f780a50152144429a828f0b3615fc13185950b42192411981ab0a0e376c922428f8afe3f2c3ca874f0f2e1b9413d8fef0146152c023828f0bc61774710c59f206d0a3e03b807f265a125c24c8e212256098c147532da5ea3884932c28f04c6166a710ce2124c90a3e16f828ea65708a416f828aa65308a412f532789c22982992c2291e514c7654a838514e142b605380a50779407e510827b008e3fbc1fd80a7005a09e42cd4a21808e288480f90ac9c53161c98e4e1d9c3a32d47145323884610c45d2532189ca05a2856ca21260642b42ea531f935a4c762c289c6a637166c2d98278a62f166c7ab854ca15b288485688e71fde02a48938fef014a02a424b93158a2214d428281ab0c914c2e3cb879d0dfe1cc483592e3931a264471a898e9a934b8c6a453078bee497c811500d85f64032911c05d0162488a981c0471e994bce4d684db13694ba60f48166a4e304cc0b050ad8afe28842ca859b0b4217142d885b30a6209e40168263008e3fbc1fd80a50a22192485685110a6a141c9748d4924e245244de84d513594ba67c492e3938a145c4df52719a9208cc4d0899312ee0bcc9854d49935e26fc4e4848525c52e5e6a48b96a2374bcc2cb500d85fa00ba6e4d00d0ba936066e48bb504a2365a5d0cba11b0209745ca4ba184a609545d050a785ae090a806c48908e6173a722c5ff1c893d7e32786550c0e29fc1c28aa4846717fc1194dc39b1a2eac1288dc2946329741c98a309e8312142a44e3d8a3a2b52712c3851d6e3d041aa4e21953a145c5514e11891217426edc5190a3a495c56a8ea114e936a62fb86290f3e1dc42a08447090a29ac80689fe944328841bd85951fd2239a6a4c25704962e2a510c37b1026021a501c8ed0a2e2382292cedf0ba9021e1bd85b10b5a4bcc2c9827104da098c2d08dcb010e192442b85910a220894847829d20ca17541218e871dbe122405280e3209214cc72381b5020e4a1c18185f50bfa35246d48e1114421ee43dd86eb0e8a1d4c1858525214e280426a89f68a4b12ac50089f7140a280c24885251d9536a66ed8aa70b0a2a3a6a4c5fd04c608543178da91c423524708ce1106164b82708c6e91c8649143274d4994421ee4375830b24ae377470883c51a9128863288a210c9d38866ed911b152d376e96f830b0dd21bc4789874b25d24c1c71d8f5f260508565d68dc504a2363a043c37b1fd2021a08cc511093200bc08c84b8810f16c42d692f30b2609c41368dcb010e153414e824309ca464484782251d0e098c6d48ddb0baa122405280e31c8e06d408382150b0238845038a1113fa4c549494e219d6644bc53842158bfe08526f9cc4f1be611246fb4ddb9bb62b1c2c28ae49bb749c46ed833f0b062b826edc74d0e961bcc3cf8e3d1c8227fa6d4cda918da376c71084491c4a3b7c1288bc8842b189c10a9270810f16c4979826d06f6171c32484e5010e152c157526fa62e1374937408780f60214043803b036606c41fd8023017605a41a5813502c14b9e508851925cd28868d583850a32288284cc6552132146456f43398be60ce281dc38520760d5250fc3850716287a936d26d14814c669338a8d09b62a52933c4dd24cd4c5e56384db15a54ba65268e3b14f9160698492e884732aa45538a8f152e2a8c11c8580a62b28442928a0ca6270e141a84b979aee33445cb531186063c52347c0570d1d4c3e52b8393145128961c5838514494c365388a7b252629a2985c38506a23d0432a53098a322a82983ca6b14f23a245395305949629049498a3aa60728f4521929314994c068a492e8a5ff1be43dd52fd867e29ea2c6c58d0c2a15e2101c2031cb946a610191a8a5f707741de52f99f9235dc12a8b96a5bf4b7c5094df59bea314c2248df8a5ef391c0da52878c2e4a1a97ac50f0a053ace79483851d654bce1bd859b08f20fb497652f1870a147443552efa1ae3cca75aceb523554bb6324850f08893a2e11b8e8aa5d71bb479452e995422a549498a8ca5cf4b9c8a489fd140e4a4c50852e793fe284c9498a08a5cb187c2fa52e3880e38527f2c2111fc94b864f489ef13d6146494952df93fe282492b9292a447016c05783bd066d3f2e3128f3324452b6e3008ada9f93094c12e8b8a939b278c11b89cc9b970dec13985971f924b740bf850f1b960dac16c865d03d63f2a96ec27322df165c2cd8479224d45268b79148a5b7079c96b52d987161e2296bc4e502c13f2696c82730b36165c23c807d088a008c139837b25ae0e741b581770b66) (ReplayFast.packedGroup 6 0x17dc2cf9158a5fb4c9c97345b78366046c10185b720961e642fb863b1b9b167c362499fa2de423c97e45b78b6e412c3ce873107f2267c982854d1eae4c9c2cb85a10466391428a8dcd26014c16825879d0e6216dc4cf854b0c920dd498b92e7092e4c1298bd04b0f3a1cc42ca85a126023912982c37520961e74398899f25ce4c04982530b84c63eda982c37520961e547218e451da6168428a85970a0a098c0b5930aa6030e1497152e7a68a4542906c07d04ee494c24c811924a212d4906499f932e267c71a899aa5c3474c2c585ad2656165c6e79220a5bf098c99c52d980f201ec1b650ef845227ca6d7cdaf21de354a8d8d1b104f14b5628e8a9aa593046c82e525180fa4b52299c53316d646660f583689c53161c4d745b79c5216da8aec1ef036925ee1c5838512f53d961c283528a63457421d4203a516046c10183ed0a61080e08d82030a6319241ba8f64840746641018045252a0dd4893807d07f6006c00a8041009649442e285b30a624ac68d481b48a6305e40d28530a52b046c32451998406461a8afc0a1015a0bb284cc0b92681080e08d82029e370b1c1668596933b474c2d6908f0b2d080e3248375267e3d942a683ed0b8e0fec2cb801b03fb0b1c13c411b8a224644101811b034e06cc288850f0c8e4b9c0f792d7190607f477d85d10b4235242c0899d06fe457c982499d9e364262101c5110a1e06cc10193471a91080e08d81a70a22143c32381b322de09d474e92d7224e16540bb85a10afe320c31487a10e3607bc85a899d0406089494a83cd07924cbc1bf92b123314a5631487a10e364b643c4837f06d20bbc17c91991e8a25a2101c6290f421c6c3cf877103de080c94a8f452533152424289aea52b1e241bf836905f2490e1a58b8484070104101499d8c521e5c375823926024b843c4899d06fe490a928c5d10b2e122405382789be7029494c411b8a22046c973850f1a934b5c8938f64823714448c892e70a1e4b5c89381770a2216542e2811b008a13946f94a0b9aca313c1428dc0937336f462382851abd046e97392d70a1e449c08d81778a9a013498b411b8a1e4b9c96b91270b2a1714973850f22de09d49a592d70a22011429681771372464408d49b9a2de01ec9938015007e14c607380ba82374d2c17c92e725ae143c641916f0ba214b42d0857f03661444022853113720c841b18f15036a046c1fd49b989ca26e411c92df1a9208a494a49b99372160471e93089373412c11983bb0f2e2b243a2833f094a4b242459251141608a44dc534b83660d2a641c58b1905374e6e98d2ea69302d47785347a67e4d1297bc01902364bda973c1b30a1e4b9c9a241fd93962b4c0fe8ae2a68b15349a1c5c70b2a165c1f682c7088a4d0605482ec83670de47f483790366192297ed15126554a7610d929c836708140d952d78b62461c2ca41b38366011497e92d706f20b9c15583e105a243b41a183c1014a152c6e44e11814e02e4708533fa11e4cac2cb85c711b14cb60f18e46a5af143c0d992d702364c9e7ab916ea5af143c97e81b3008a06d48048e47014a3c140f092d6a01300a480452fd9b96143c0d992e7a2de4b6e0268f5683670de40d98648a5ab0fb4017515187da407e8c38444836708140d94f5989ba4c9a74ac5f722a106ce287804506f206b40d983df07ca3d6474a8f659eca16527acc50f22de15341b185c70b2a06d41f6804b07f506ce0228379035a143c0d98e951eb23d9693b931a9eb301141bc81ad0a1e06cc2ca8e9587da45bc1fd8445003602e413c41b3808a0de42a6834303660f847fa85c70b2a0fb41fd804b036a139496a470f872e0d7e2d387110e1d07b6075812c8367143c8b791d3008a0d8c1af81b500963d641fd41ad85ce0aba022c1b323a601140f69111035a47941bc81b11d2a144402388e707f6166c1f7835f25c93d6630f8f149d2b0f84173839f81ae3fba0d9c04503da44440d691e5036206cc288837900763d641b6836b073e4b5c1808136808b07b41bc8fe903da0de402291d31d2a143c0d8804711ce0fec743802d00460fbc2a6857f172e021417382a707c2098c2ca837f0b4216c483f83a323220c0c2fa85fd1eca4d0437f8745267e3edc80f4f658776194497387b90dfe1d147db92fd14e101160f683791eca07b41bc803b1d2a143c0d88045010a0b9c1f0932d21da0d0c96d83c0a6831bdc3cb8623150628645728a5305e63aaa99fca73067e29f2996c0b905b2122481643f587ea1112022cf59008a08bc016932d0b354cf61ba8fe88ba713842e953058b02489c1c5851926091bb63768306a4e349c40b0805b005d4cee0d68648a67316842cb51698bf645a2968cca325a145c616a8242979345c45e450a5898a429299bca830702294a4cec229133938f628c8e3ca66b0e141e4475d8eba1b9c1455333a4d225da998d269202e3ca2997c2df12f14cb604680a908894cae2ca859b04324c6a986c4430b294c266a28e0d078a3762981d30d070a38328c6c1790a090a3e296918c83db0a3c1ba8fe903d948361ba817b020a05140dc41ed91ce07b4897c5ad0b29174e51984dd147516de2c189aa83db0a3c1ba88e70b3642d4023803b1eb219240d981b107f607b427291911b162ea41268d6483fb167c90641ed86960be42728f15064e05820bbc177075607f409a81ec851f)))) (q (q (q (ReplayFast.packedGroup 6 0x17f42f7911120ae143439986270f2e1e7c37587450ee21f0c70f884d10221f9a3e1c543002a028c045805d00b21f8c42490dd032e2dc4617824d16950e5e89e92c9072e4b4428d85fd0c32135c31387970e8a145c28a87c311ca4aec70f88c49023043c86e47c3811217f430d84d70c4e1e5c262851703a614543e188112576226a408c08911451f0e3a284d7118e043c40888548f831f046d690570f8521564288d210fa9204604483c300be01744088237192a366a408c237254d146e044889e89970bcc1a944c18a1a44421f4c05b00b2233c4638107021e057c10287f6872f4b4489e92c90bfa186430d8397109a235c1788de70b06432c18b43978c3618643258515227a4b242fb85fd09ae147c28b851b0982215447282f116fa43243cb87950dd61bd418b839709164aec462439787862b9c160874f0112016c02c84cb0cda0fa420887250e160e5c7949325049a092c40882e716cd2b9e02d805915ce093418344c1a592135c89e85fd0982189c3ca86f519920bc411b8316999317f426b861b0c4e1e543a784cb080e211a5b7c61b0bde0bcc420837120ae1f54324850d22fa2122260c5170c36186428a805f00ba016c24584c119924bf495d8b6ea5fb017c02d805d1992186c11b8850a57717bc95d52f785ee0c4a97ac5a104652e762ac8b9ca1e7460c18890f316f94b9e02d831119bd3c6628e883c9a430de44094c9580be016402e8b8f02aa056c64a8d21021e044406381fb1e32019a970d2d3024d280e501851d0a32234a969c61325a3022495852c9811246dc093861325614aee28692aba5561412958c89f0a3a22d247dc8fb0a3a236a955c0af003e4444406c64906f20612011c0b3004621bc4068273210d4a9e02f805d252b3614946c4c51b1942f685e8622a4db13143cd524f85ee0e04189520d8b5e16528fdc2e70b9d40c61b990308b1b017c02e858ca2670d0c89951a189ea1652464c733099e232289fc571214d101601b8404873307341cc4ffd8a1e4b4a77ac51125552d261b98b489d07035477a40c181823a0a774c63b1dd13cbe2fb8f2e8cdf014c3374ebd83863af27fdc1c71ff93f46029913e8f373f442128e750f3600440028ffaa30f443c2da86fb0b163f1c2e7512ba5761bea886c10f1e553c860718f20a06b1abc0b74e9b9d363caa448c8910c4916e62dc9034a20f0f74877c2cd212543661d483a7017541761b8924ea0474a9c99a4e4783ee150a3dac7b5220d38a628c87869bb7165c6e7857c9ab30c842fa4d498bde17c40824ca3870a3b02510c13502cd174e357867e8b0306d4831815e8adf17fc968428f8ade17d211cc1eb077906ce2e9926c8237125c24d8e46808b01142888dda810f08ac2a64045808a162c46c912e808b376c022811b06f60a3c1578225055601ec11c91b70366143c6a4826d194638a496b8087005623648d485d11be6391c0da81071442160427291911ab128869378a209bb7393c08d428f82360a3c14a911a851f046c1bd86490a9a35240d9850f023601141bd82ad04c608e42bf8e290f960fb422280b708ee41242729191051e16046ed9302a03f4cdc5544ba39b0609345d1423982360dec11c86489e6f00bc0bd8e0a9ab3143c296857f0366046c88d826d010e38a4131908f230e17448d48df32092376c9844ca38a1e446c714908f203d08e60d9850f0236011411c8d491ab249bc79b837b07f608b415782dd1c521534222857f016e328c3144d598366143c08d8f371a9208e40d9850f02360dec02283fb045a0abc16e8e290a9a11142bf80b71e66328e97b91fb0f412b6e6518ada847306cc287811b008a4c6411c904b0f3e1dc46a48d591e6f0fb4714c0870b2935661fd80870b2a111405b92f703de49142a14d499b96046a545c51d1e21267e1c291a11e51080e2d98f1b0ba106962c18a8a82370694101811b099a047481941a5a59206cc08d8045252a45bc4cf807b268a4b9c6a492d70b2a2e5c1fc85b3004200a40d2811d2561069626681a9034a391c05281e11cba05823c8c2f31ec90a362038adc850f08a4998411b84060a3408d828723720fe41fb85ad25c210d49068594851b0a1c101811b20ba0a343c88d5914322a0c2fd82290b3e18fc86c4d598f22125c6ac857f0a9a089494e85f50bfa17dc2cf9273204636a631f89e69ab3125c6ac843d0b3644ac28482630a2a05ac6d44d598c521e5c39d85f70b3e3cdc226863f090a29aa3c8c9cb1c5227244d786290f3a1cc43c8428d8366046c101828720ba0fe48b7932704c615342bf8ee91ab20a344e54d598bee18a43cc8dcd1ab13ba631e863f14f935663ce8731139226bc3c8ce35137d0a1e10182870cab474c1fc8f57086916de2cf877e886b16b42cb42878b6e18ec10181b302364174877865502ee166c2ca932b04c6171c2e282870869195631d905d21de10f497e8497086a18ec6ac83851dd208a41c28eb30f223ca4131816b0dd2165c2828e430b42145432a4ee993fa4ccc24287150e7644326acca6913ca12142fd859f1dd10a1e31d928d070a356414387150e261bfc7218fb70ca62832143d333078e17ec7db82870e0e19126acceb313fa0b7c2428d58a51b29a44f28485251910d64d689c7263e264c2428385137a194c97a8434a5fb0fe497e50ef93e629744d090ef0bf63ca42cf8e70a603) (ReplayFast.packedGroup 6 0x1f5417c8873068108360938497020e008c41688db072e1f9c106838f05e6492a1cbc5ff092e20b4286850502d6041c057805d00b6007c0c781852222221c0fb9121232e0e5c35c884d05de390c8d78340892740448904397a0460c2410686f10d824482011d2e100450e2696881268047008c3f18388871f133440687328713008c1cb85ef071e0e24449438f872e008c266805b00b20e3c731816724c2121e46d80b3015e017c02d88fb0a6a32dc25f8d3e871f008c2f783898712236a1c6d14b26690e26266880d1191013e2f885ef02fe415c1ba90208047008c02781d7824e46da027c023009e4b4c46d404fa5a6008c47d861b072e186447885ef0696216428b88e90a2a02c4057805f00ba016c0278cdd1b0a0c441c483b720ae224c7318d32809f017402d84c5046e331a011c39710fa008c02785170a35013e027802303ae0e342fe86270f421c6c3cb86eb0c420e5c42882f123ea438411281070696017402d805902be07bc1e682dd17090e3630d8a02809f075c0118397009e14342878e63003e005409085fd0c4e1e5c375862100b601641c691e102be22ec28e9261119d0e3600f80150242145402d805902be1f9c28e838d0695013e01181d70bfa0e5c027838f05e24384083830d03de188402d8059238d0e3e044838e809f008c0eb8397009d0e3630d838d0fed0e3e958861b108d08363f3905710d5013e2fe86270f421c6c1e6879f0ee21524068804f07920adc0ea845d0bde14543cb86bb0dfe08343b9867d0a0a05ac0448059090e398c1c7901b224200dc225806715d2472a243c5fd0c4e1e8438d83c906fe145436f85fd0c4e1e8438d83c90f2e1bac2f7851520ae4bc41c6438f86fe145436f87f70a3a1f9a106d01d0f81075e01185150bde075c40d8e3f0f2e1e8437f871b041a20f4416851710620e3c1bf86de871f0e3c82b850f103e141417b9116871f3ae43e8438980be016c66d84c51bbd083628e882c83af186c78c882c80470e5c2fe80b3015e013c31387970f3e1bac37f87710a36075c186861d0c3614d401188230f8a223c44b91830466168416285a30b2e098c2a08543090e071c04f86cd0e1607ec1ca8f2b03224092011c61b0bfa189c3d0871b00ba0164106802307120f1c16e8dc3064236541288bb28713186c2fe86270f3e1dc472387f703f20c343ca874f0f2e1bac1c688ed09224a6c26481cb1dee0e24351838320690e362f790570a1e21e49928e4f102d008e2fe86270c3608340fc879f0ee2391c18680890162028c00a8021230608cc1c78385071a16841c48023092a1f6481c84930f9912562f7905710c5008e05880a3002a008443780232072124e16f822905da08bc6ae43898c4e1e7c3b887950e9e1e5c3ac8491253638dc2a084c900e21164783420d8bfa189c3cf87711c8e17c42f7883d0fa2460c1c2837f103e0dd482b8369258220c20ebc089108e23040eb86190bfa189c3ca8e430112385c45a41d78bfa189c3cf87711182391c28d87950e9e1bd43cb86eb0112188402d8059227a211c45487c705e247d48708107081a075c0fc820d0946150c27281ef02c107e63d0871b0f3e1dc40fc854701a20f320ebc1f302520e2475e81d6881b03ac24a84c8841b00e4044805f00ba016402781130d361a7c3418067081a131c5c7849304191036206840b228d23061cb887c90eb221c1c5884c8f870dd41b443e9887a16521cbc87507d21f0c1cb92c90a3602cc05785350c4217f402e805b00b246e404486270466460c45187970f2a1e7c162837f09224a6c3ac874f0ee21f248028e370992131c2a0861f108e153c1888673172921d63f192c8901b144443a43e9a5921f8c1f4480780ba016c6d3831119dd0fa6403850d222202bc28683e9003e2032439c37f2305215637f84ca909302bc02d8059003e0d0c3e4839b030a081408e815e900f4b24891851b0bfa189c3dac7970ed31d1470f43e9816602bc3e18535072e44f496486210bfa17c42f7805f00ba141428586470a1a143c39983e906d20db48f2837f0b26187c2bb857f0c461ed43cb88e1119e1fdc3a2917c87d34b241cb80b3015e1f0c29a85ef0a0a14342878733003e0054090913d0162016c02c880706fe0f041a1815f03de150c3b587690e8a390c76983e911c1201e31087c90c3e16b439985fd0162017c02e80210b2e09e42bb857f0c461e7c3b88541090240b23e4c05d00b6455a3e1c397227a4b243f187c30cae17f430d86270f3e1dc42a084810f922dc481680890452200a3e4c485108d1f0e964913d0fc60e5c2f787c30f92201c28792aa900f1f242f780af0146007c00a81850a0a191c286808b0bfa186c31387970e8a201c4268b6f0faa438c424480785e22dc48708225045206b4403810f0f9921060b68f4a8f9317f430c861b0c4e1e7c3b887950dea1e5c36f837f0cb215042a180cf10aa1f243ac86ff109a210471b8fb7087a098c2ce47c98c7a1d3c37a87590dfe1bac2fb804f05e20c4c18a823711ae21cc2488e371e963cac7948fb7098e084c1f3846100720aec3e4489b80be01645dd8559179921564288ead11c91f8e26b851a8f8718641cb92c90bfa17c4057801f239e05ac3e181870fc6444428887331182406445d47e389ba189c3cb87950eb21d3c93c88d311ca122c76588a28f87186c1cb913d2592)) (q (ReplayFast.packedGroup 6 0xe2431985f10b9a16c42ea88551cd614d427a88cf0b36423c2a64cef8b9a16c41c486330bde21543238e6b0a6a079446c850899d718ec31f8a6a9817182494143898b9a16c42ea838910aa431460581e505c22dac0bb4c0b8b9a16c47aa85d510aa138c29a80a503d623646058647232615346aa859a9817173442a852d09c623642d88f550baa302c3244cdf83d614d266ec04d0a99336e7fa85d48d3b1a740b84c0b8a1214d42f780a50c6a166c1a48c0a999f13d440f4bc3978610ac70a4389871221567eb85af10aa4a3c8fb48bf89ba135c45f486f80fa01ec03c836b06de191c2f985088f171e2c437487390e6385a664c5171e2132de15e866e9923095412e8c9099130a0413f8c88994f0dc496c4c7f8102115263ac2f32045304e86d8c7498233044679819518fd301e0ca8c1290d7301c4354c9587263b02643c07b00f23e323d8c7b11ef63e52642c5af23820832640c6190be909be1b98c7d04de498a63ec02f0306382a63dc02b04e60c0481c859b1cfe11e40c1844498ef09cc1b98b4918e70ab45ffc0d701152f361c292c726690bd617a810906112efe85a859697670e141099334973b0b642cb4b9589fe399a5b7c605216e47d25b4c5af22492ba67be83e895cf09cc80a4aa78c1e4a9242ac5af10a928be2c88855a3de21542e74a038f8e348c2e748fb9b1e33841888de891e30e84951909f1d4e0dc4883905c91db18fc72848e986f63fa2472c37f06a116d62da858b230e1732470c47f21dd236e2de91f691af0e4c30285831192431c79948d388fe11dc2ca48cf83ca4662464c23725ed2316028805300ae2da2460c49705f2060c8df45b98d9a0e9489283e3040e16e244dc50d0c9121568fb8fc71d4d214644d885110a922ee03d82d31e41226e0cb8854912f065c0c88bfe9127377c2aa8d82867317bc19c488f954e296c1c98a2e910f183c11b924e90f338ec1c08ec290eb14647218ea3255e193a439d14b21fd21ae4358be090b321645eb486f97ce31f40c98c8690d732140c98c7a90b331dc0c98c8090ab30540c88c0290a3065467c484d807e48e2424c251186120f601a80669073091c12183251db520de018808290633c6c497482d86f206ea411d0b304f1207e23b91269037139c0c34817a1663a4a403c3cf0c911fde01880668fdb0bdc1a947e783ca06123f1c04d07ee00ba3ecc07300e230023eac02d00564c423e8c21d059e09023e6d20f0b490c5e235845f0a8104b623585aa80270c5c096805300251f1e16b82468f8b0b5c5a847c1894e19de33b8b7c8f4b08fc117412d86260c5c0e8812c8e1711dc22247098b421e2236ac5b10b2d1b3610083a307c51a7e1bb8f5c8cdb0bdc80d83810d723c4c1a945d3809a49422d1c05b1c1603ec017454783b201e40718f008a4707640c244c383ba3bca24acedb0489124e01980ed0322031c0b885d300cd121e68c841f253e00b4192824487d311841f3840e87a303b40e18170872f0f44324439583a63e821c7c0df1ec50cf676785d0846b16bc2e7421390aa1c52106c5af0b2d075e2868bbe834308dc2b041559e56433c46340b38c06437a00ad13d004600540d0851b011202cc45a84cd0112147411985a1041902ce10980150342146c0eb84cd016602bc29a815502b646e428e92f50112017402d80590a3a08cc19e8ccf1a4e2e5411a8c98867b017c02d8559113634fc6758ca7046b031c3d280330da9084e01180150342146c2668b7d0f2a390c04486030bee02cc057853500be016c17891b90c76147432982330b42083410983110ab233aa109c05f00ba016c6ce8ccf0aae130c336420d80be01742be88a883af13345be87951c86022405980af0a6a08340eb88b4841b133404488b516fa1e54721808900ba016c329837f066e211a0ebc05d0a3a0e3c3294015802a02cc057853500be017402d91b90c7606842fb85ff03ae412c3ca8e430a3614743298e191b4e33bc63988070582130c5ce80eb03a204ac1098fac83af1f8c0d0d1b90a3614740eb4015a37202cc057853500ba007c00a8021041a04840c781a10a3a1fb409388c91b4e0224128824d1bb235cc117827b05461ebc63541a1803e00541068121020e02cc0578535004620b445d8397072a148c29091d911f620dc76a80b1015e017c02e805903420d1c0a68089109a0efc43a8d3b1c0a364c5d88235018e1a3a0d0c50f016202bc02e805b00b2059c0d085050be60cf41df88751bc90e5e5018395824e44dc8cd88da841b083428d438fa5ce3632106c20d1406049c05980af0a6a0e3c1ca88e9016602bc29a83970c12049c083811d090e216486e86e91c863a8c3278e370b420fa21cbc05f00b60e5c66f4487824e02cc0578535029a0d0c44984871a890e5e6fd84bf1bdd0e561c787ed0c12041c02e84d71b4e09348aa438f8c12049c02e88391062135c2488da721e6206c1c7811d0fa10e3e41880af003e063c0c38d1302da207c8f28394841b02cc057853500be017402d84970a1a14149688127041a18241c7883909ae38646d38cef098643cc40d880d0fa221241cace632386208a1c7c02303ae182424b850d0a0a05ac08380af00be017402d801f09ae38646d38cef098643cc1c7818f092606141a690e123060bd416081d11fe21c241ca438f80ba125c2868505015e016c00f880d030a) (ReplayFast.packedGroup 6 0x35ce0558beb016a090410b8bd517ba35cc2c7834a9ae72cf45ee825717b60f6c1e98c2384b22f4a032cbe1098a2fb42a781c1061a04bc355872908261054032800d002219bc16282bf1cc62f7a055cb3d016a096c12e8bd517ba2f6c6b890af06460c745e780ab17a6308c8554d4597aa096c12b8f7c8ec71d8c3924c81890e2f6a341c46908ca35ca209c4c5082509660558beb167a031c5ef81c1016a014412c830d1ae21f441238bd517b215b42b3825717c22fb45ed84691e321a0441e8425090f172c5f2425981562fac59e80c717be02dc12c8bd504ae2f6c5ee85c717da1a0c5f0856d090d1a0e0e082c508d21a0c2628be903ca2f4483d869380e219ba341cfd11dfe01cc1d5c00d17b210542a790b484b302ac079c54b17d502ae59e80c717be02d405780ab01e62fb4347825b17aa2f7410b8d710bce0eac192831b061a153c5f085f5085609645f481e517a23bdc3558e750e521a0c7618067093e001c3c9841117ca118483e468f967a172612e8bda883f095c5ea40f3967a031c0798bd1016a02bc055825b17aa2f7410b8d71064a0c6c2fa81031d850eae05a8571215d096606381c108561314233868f0f360b1415b8be517da04962e48bda81e7049459e825917c211a41d580f284b32cf412c83ab842e408212cc125167a03cc2328be307e202dc73c40f381e601c40e080b50d25049659e82bf058a0ae45ec8bdf17b60494810421d861a0902092ceeb0756423a013c21d17b201cc10b8bd5179e40d416a84c517d207ac105854f00c20964013841f17c60494334cbe501ca095c5ed441f815208fc10e821f05aa07ac016841f19021b6c27f8b90883f13ec843402797aa2f3c25f8be7098a2fa41058027004202ec238847717ca2f8c0928d95167904961f38057006a3dac3398721024a19a212cc21717aa009c010841f0ae209646a28be0883f08745ec821717aa00b4013802122522f842628be908fe39a432e81eb083e3e3c78380e6a06b08745ec821717aa00b40138021057e2fb481a8e6917d213145f0905d8ae244a281ac2bf17da0acc5ed8259083d408e0f38136a043096c5ea4e639cc62f6280dc2b7058a406a80fc2b3057e406e5ed8bed01ca11cc7b95019897e04ac5f381c502b62f4a80bc2c90bce091c7678bd49f0703847c1501180ba0cb42fa8f1501fe12642504f7d9efa2f6a7ffc54f059e2f641648bdb05ae2fb402982b121621d942d480b9016a192c326853517d1003e0e88053062220d47868f170da2003c11d48358012002c41a4f5d84761b4c88f4f01878a1dcc3638f2d0e1a0c341918fff1f362f3c1a68bd10cde2fcc0748f5c865f07140e38bcf065e2f7a12cc56717d602a405280a701423c0459e8f7b04b22f6a780c56704b62faa20fc0e517ca401406e8b3d049a2f5c0538f0117c2107c1214f0181c22f4c06e8b3d038a01cc02880e517ca02f405480a5084a1e6c262883d17d219f434087731e320afc5ef8f0117d9107e01680a9083d401622c845b1fe32f8c3e58be09f5b0f4c6eb4fa183d63c027cfcf0517a93e362e58bea9efb171c5f54f7b80b2037405d4f77869a3d760c781849e43071c15b87729e3301cc15e8f0c9e230ad415d8bdb1eee2f62783c4731e03197429a4d739ae62f82779c25117ad3b4e1288bda9d9f09345ee832317ad3b0e78a90729d7b171c5f64ead8842370a73fce79015239726a2ce6924111e0e2128421167a05645f3451f9bce2f5c10b80d10f063c2c3b2846900ae147c2a790b5215e2f6416a90b117be07445e782451a770c8c5ee451f884a11a43c98f6b082635145f1851f1a762fa2371c2bf0dc5398e3e88e19863a2f7270bc15717b93856125825117aa2cf4705cde71f2e2f926f3c251167a2f746efc15d02ae2f9c29f8bd29b872f9c6cac15d17b9364e2e28bea9ae739b45f14d3b9a762fac40f84ff17a2152c0e681cb17aa2f7c5e78d7304962f5a6b9c32f1abb349c5ee4d45801a34ec5f582b901a2116c02b86991e5a1c4437085a50a9e15645eb854b17aa41bc69fd0b517b134ee15c80d108b6015c211825d04a6096459e8bdd17ae2f540ab8ef917a62f7c0e38d3b20d2003434c87111f3d34ee15c87270eca3e7a698c7650b4934ae0a3814b167a10a45f34d2782862f4c0e1906317a134660a38bdc98f30d641bd8e9294a3158c2fa4a2386f602140df49a3a4d2405c91f498b8972203422849898a7a34aa428c85118f1223e4478a81070229424bec88f07160e14511497b92f625f44c58393134525ee4bd898907022652512ca25203d2fce06381fa97df2fbc140827d17e52fbe5f7827f197d344e54a8941021e27ca67cc2f70b3e18fc7584cf38a1e463265bc47d227e15c4016841e993703ac3374c4580e632da090c04b0241308e14a843496c342d42f382ac8aeb16b42ba4b4d8e463f445a2c011081d21264248b4d168a094c5a14b4d84aa09746114849988a21245a64215a5f208525aacd3122862e0a5a9cb5516a62d841288c9a992304040c24b539922094c5a94cef91b2166a539c38b2629290e5218a7307022a5a467ca7914920e0454e43898b2605da176c2ed10aa0e22148c59f05210f5e2d985ce871311c46f9853485db21542ea85cd1eaa16c41c486330c72233c1eb8cef0a6a02942a682a105d90f5e1eb8cef913639aa467ccef0c92))) (q (q (ReplayFast.packedGroup 6 0x3fc12e8beb17ba0c8c122856b0be9079e1258e0b17a9051e05580b901f62f4400f8025038607345e98bdf1c2e3b9c16a8b3d1de62f6a055c025028e079c5eb80ff01fa00ac1728beb015610645f040ab804a007c0328147017602f40558bdf03ce2f5c02a80fb17a201c404b85ab17da156470a846917b63b9c5e981c317ba3cb418f83d30eca16a496745ab804a079c5eb814705ca2fac2e385c517b6379c5f24147828e079c5eb824f17ca38545ed8e53098709547c6414781562f7c0a38bdd063e349a0a3c45703ce2f5c02a80fb17a201c404b8f2d0d321d9439c814717da16ac23a84c28b5703ec5e88071012e115c0f38bd700aa1a6439c81470b29130e5f085590b49051e22b847d08fe11e45f08be909862f8a055c1e717ae015407d8bd100e2025c0e680ab025a051c22b847d08fe11e434c8be117d22f8c39c84c389d238ca0a3c0ab03ce2f5c07f80fd004a051c52882e517d51196787826a85cb0194129825517b63dec59e4147815604b407d8bd103ce2f5c015814705ca11945f142e5805602ac172912917c204b407d8bd100e2025c0e681e717ae015407e80ff028e1a6439c83e700ca10fc27385f50cae14da172c0ab025a03ec5e88071012e07340f38bd700aa00ac0a386990e722fa42618be309d210fc1f382e489872f44232c0550b263f945ec4147828e2fa423382e5a2522f820a3c0650b5e14d2096c01f004a019405e824f017611cc5f240ab81f62f440e681e717ae025c074801f004a01945f680ab017a093c05d8be508de11c42368be117d22f8c2ac864d09d2051c25d8be705ca1e1409642e5849e2f942388be908da2f8c27486a702e207d40a28bd2828f42a43b18e2e81572fb417280fb17a201c404b81cd03ce2f5c02a84131e5a1d9401580ab17d2051c2ac841b17c1051e3268097025902ae209802b1f7e2f845ee81e717ae156402a80fb17a201c404b81cd1e1a1a0478581471a5602ac59e441388d211947f842e597da079c5eb805501f600ac17286190826117c2348d9517c9104e2a78bed17a2073403880971e5a1d942d5864d17d2234c032853485cb03fc07e85f483cf34ec1724097856200a404b81e704810a3e5f280e501be1a3a0f3c4c317da079c5f08097013a03a40128065061a0bf435b854f0ace16f42df828f17d603fc24f8bcf0a6e2fa41ca8e770d562f8c394859308262f642118ebd17c91ade04b82b10052090a261c097056200a412082c50d6e2f7a0f3c0970986079c04b802b058a41745f646b79c32025a261c09705620b96014824085833e545f141dd884a3ab459e409797ae0b045ef81dd05862fb404b8fa117d1025e5eb82bb17b20b0c5f6859317c60b045ef809706c62f441a6809d01d200ac2748f950d6e1ce421f83e724762f8204bcbd7056a2f6c0328025056207747bd8b3d05822f7c00f8ee717a602ec7678be505762f641618bed013a025c01580291d260b941db904905fa197432c85bd17d203fc8948bcf24da2f820eec01f17ae3b3c5f282b517b60b045ef82c317da0ac423f8be91e0e3d7426181dc9ebb0b0c5f6847917c611f45f083e708fe2fa415d8bd905822f7c04e80e9069a0d8c5e884e91f2a3c4635b8739087d3c1e16185c117d93b3e1618bed00ca11cc7884ebda03e0aec5eb46598cb217d2731c02d0835370e126854b17a934fe1df85a98c9616a265bc2c3098a15647ae401197b60b5c12e8beb0ace001e857841e80070744029824f0006001433e86810e3e1a8409580090022370c5f68cb717c2116c3c98f190a9e34fa002c24f1e2a019c212843117c22fac2b6841a80070744029824f0006001c002803502562f543558efd0bce1ca42a7879317c215c45f68dc388be0b14786457797be07445e781c70287050c5e943fd87fa16842e585769ae735cc0e981c9179e2f4c0a2853917cd35ce212824f08d2015c15f8073013e1a6473a87291b8635cc2ac8bd71a460c3480b8bcf098a2d141ca4d7380e60afc2348057049e1a6439487730cfa10946b94dc380ae093c34c87290ee619f4212854f1ae73da43c947b7857e099a349c671195501960328be1016e3e9a12ccbdb1d7a2faa127c0cb019e09620eec53d17a502ae0338007082101960558be500ca2f3c0ed8bd303d2070629e8be880cb02ac5f2845b00ca2f5c0e081dd17a6033c12784c517d207ac0f28bdf17a241ec16083110d25093e0558be503ba2f4c22d80cf0f362cf41278dc283bb02ac5f2845b00ca2f5c70b81d903be077459e8bd117d22f7c06584c50f6d093e0558be508b601945eb84bf049e2f4c70b81d903ba2cf45e88bdf01961eda127c0ab0a7e2f92055c06517ae02946b98b3d01562fac1278f9e9ca7346459e4d959ca62f82055c06517ae35cc59e8f9717aa092c0554d7380ca2f5c6b98beb04a202aa6b9c0651a8b09545eb4c238b262f8a064c0cd019209665e98e171679079e70c8bde80cb01940528ff28157172c5ed4065838202d459e80ab17d6019485790b5048e2f546a28bd9061a095c7678bed00e60afc5ed8bcf17ba0c742e5825917ca2f4c80280cb03b241ec337406581562fac59e80510382153c2b3856d17da2f842348065179e079c0f081e903b62f7c5e88be917a60b143268071018e1a5a032c0ab17d6159c5f6856d17c211a459e8d7300ca2fa40f581df1845) (ReplayFast.packedGroup 6 0x24c5eb812d05aa01545e781d302862f8426280ab17a2040c080809701d200a41ca86ab0e52051c78b800d082a153c12483310be9051e0148264825b024c5eb802917be04b40a380c917b60b24132c2650a9e090a0a3cbdf028e050c5f080e900aa2f3c09683950d561ca477e809317ae074c26280ab17a20404029809700523c5c78c800d17b21054167854f03ce09245f6833b0c361934471414782862f840748055179e04b41ca86ab0e523bf40498bd703a613140298097028e3c5c78c83aa828f02ac5e8810301922f6c16488390a9e0992096c09317ae104c5ed80c9061a01545e781d3005209147ff8240812701545e7812d0622024c5ef412d9c2a2f6c0a18be1025a2fb42ac828f00aa2f3c0e984c5012e03a413288351e2d024e0498bd31c2a2f6c0a18be101562f4402a8bcf012e03a400c830d17ba0f4c82a8bd900e6051c05e80c71cba2cf20a3c1d3098a1c8a049ce1517b6050c5f0812d17da15641478055179e074c26280ab17a2025c032814700e6024c41a8bd9001e0c345ef8bdd07a60d8c1db428f82862f8402a8bcf01d20b1c1658bd917be0c4420c8394828f385c59e8e1517b6051c12784c317c904b670a8bdb00aa2f3c0e9814317c2131404b80e9059a04b439181e780e601d46118bd8828f01545e7809703a6050c5f084c501d21c8a055c147015507760ae8b3c828f079c5f6814717ae01545e781cb00e2050c5f0809701d2007c0128065059a04b40ee80bb01ca2f9422d8bdd214a19bc5f4830d06223eb45ef41dd83ce2fb402a8bcf039601c40a18be100a6025c22b847908fe11cc34c8be317d22f9439481dc8157079c5f68055179e072c038814317c2014c04b8bdb01920ffc34c8729015611e423f847317c62fa45f281dd87ce13140ee840e81572f6c0648055179e072c04b807100a60ffc34c8767028e2f5c147831117be0c3405581e717da05ac0158019003e00940328fa117d20b041fe814317c201545e784c5039600ac325852709ce13a42228be28583050c5f08055179e079c5f68bdb01560a3c186814717ae0c445ef8fa117d2131406481cb012e01c402983ff0d321d9c34886af01d20b04325852709d2308a160c0650782164c1a682c087ff01545e7814717ae0a3c1888bdf061a2f6c05581e717da05ac0a18be10056006400f802500ca119c2308be917c619742c983fd8782494c5c8428f97b602ac064814717ae0ff40a18be1003e0094032845708b602ec5f280df0d6902ae06481e717da051c5eb8055179e072c0a18be101d2019405c82d905a62f7c5ec8311069e02ac1fe817508ce139c5f485c30a6d079e0a38bd700aa2f3c14783ff17b603240f38465167a0c443478bde87ff0a3c05c814317c2051c5eb8055179e072c0748065058e0b2c5ec8bdf04220d3c1888cb70f662fa436786af1fda05d2147c14317c2051c5eb855900aa2f3c074801f004a019414783ff017a093c064826501762f945ed831108e211b45ef8bdd17d22f8c1e98f9d0f610ffe0a38bd707fe15ce70a8bda87ff01545e7814717ae11945ee831117be050c5f084690396025c03880531e5a1d94147855900ca0ffa232c14308ca2f82147c14317c211a40a38bd70ab201545e781cb00e2025c074830d0cde09960a18be100aa2f3c074801f004a019405e824f01762f94238846d17d239dc5f141478052051c13280c911ee2f6a132c147051e00a413283fc851f050c5f0801f004a019422b846908ce116c5f68be917ca0b5c49780bb01be004459e41478052051c16a8e190481051e0a38beb051e093c0648c80851f2f7c0a38beb0ace0a3c0a18be117da119623483fd80aa2f3c03881cb073303a404b866e851f050c5f08bed08d201545e781cb00e2014c04b80e9005600a4186841317b6032412087d10d2202e45ec86af069e05d42739086828f2f7c0b5814317c2015400f802500ca15fc0a382d70732115c22d828f01750e6602a814302d615fc0a382d7025a153c5e781cb00e22f84029809701d200ac00c801f004a00a40328f2d0d32027c38687291cea0ff41ca8be908fe02ec147842308220f9c5f183990c9614dc24f8a3104810e661cc859317b1051e6a48572828701545e7802b0286074c7dc8be8828701545e781430b922f5c5ee831117be16fc59e814708ca153c1868053012e00ac00c801f004a019434786b717b61e8c1e98be5077e0edc127864b0c32494c12a8beb0aca17d45f6810317a201c434b46b78b7e1ad61288b3c8d1f0b2c76945c98b7e2cf42328143061a00a42b68f3b0b922faa2dfc02b003239fa2d5c0a91cf116a602a8bcf003e00940328fc701ca2f7c7b9831117ad1196015841a8287050c23d8be900aa2f3c22b81d308de2f9412780e9012e11d45f180750cdd10663698caa88270b241fec029043909961868244828f115c0a1c02b1cf102ae35a870d0dc20844188826505be3e6a02ac0ab00aa2fb41668bdb05ae2f5c1288e5280ab051c05580fb17a201c407f80fd012e10645ed82c917ae11940a18d19167a09545f580551ce62f8202acbd700aa11a4348824f07fa2f920a1c465015610645ed82c917ae015407d8bd1028e01c404b84130d2234645ee8b3d018e050a232c0fb17a202ac20c8bdb05962f7c1638bd9069e0b245eb8211012e119220cce1517ae346459e802901fa)) (q (ReplayFast.packedGroup 6 0x74400180bd01562cf402887731e1a1b1c77e8053000e2f3c0e88003017a02ac59e8051001a01945f2908501ca2f4c5ed8ef7078a3fec5e88f7717e5014e0558b3d0006028c050800d00a62f6c5ee831b064a107c10b8ec280a702ac02a8b3c800f001c5eb802581562cf400fc24d17aa09540794007801a019469d81368007000c04a8003000e0b5c90a800301562cf400f825d17d5007e00f8f9917c1007e0558b3d003e000c0128cff083d00960558b3d003e001c16b8bed059e2f6416a8bdf0006025c5e9825717aa2f740ad8052803f001c1678434800f017400180c901562cf40288065000e2f947818be300ea007c5f0846107ce097412b8beb1b262f545ee8bed215e3be46b8832306360c9415c854f17be2f3c2fa81d11e1a3c2c208842917ce18c489c401f800e2f9402e806508de431405d4007800e2fac0558b3d04ba000a003c00301562cf400f8be108b6001c2a7856717da0ae412b8bd50a3e1692003c0030156001c59e400397b604a45f58003004a2f5c2b68ee4804b02ac59e824d17aa2f6c09480f2800704a45f585cb000604a45f580ab167a01940128bd900f63dcc6e18bd6804b2f8409680ab167a2f940988be31ed61c9c33881c1004a2f5c15d8cab028619cc1868d5d179d00961318131000604a45f5806500490706131813117c62f845f2800302522fac03281c117ae0096012859c838304b40558b3d1ed61c84787812917d6084415d86730b8e2f745f685770f6e0b2c7ad414388b602ac59e824f00a22f741e98bdf0aee0c4478c86d1195504c6001806500fa3dcc5eb80ab167a09345ea813105ce2d5c74b413181562cf40948beb0b8e09345ea8597058e3552001cbe1025a04a45f581310c8e000c2e38bed02862f5c2c58b60828709ec22b80ab167a09345ea829517b208443714003825204b45f585c717da02ac59e85cb17ca1094127909908ae01440e08bd702862f545ee83db07a62f4c5ef8003038e1f445ec883d0d023c620e0c0ab167a0b0c5ee83db07a62f4c5ef81c70ce62f8c23b81c08287162c2f34131828604c484c414384f604a4096845717d6171c5f68649052e0a845ec8bd5041e1b8a098cfdb17b904b60948beb0b8e2fb40968bd70ab22f842a78ee4825b04a45f584870a9e04a45f590b517b201942e38bed059244547728be101562cf46b98be908ee166a094c0ab167a04a402e8d44825343140558b3d001a095412d8bd717aa2f747758217064a0c6c761412585723c32055cbdd1dbe377c5f2409797ba025c5ed82c9057a01cc19780c7061a0174032832300062f3c5f280ab1dfe311483d80791f0a1e8c90540ab81ca019422b90c51ee5025e15e8073065e031c02e8051001a019412e825717ba2fac5ea8f01042e115c0269251083a2f8c2308be08127348c0728be500ab2f74001c30d06460c74192831b179e000c5ef405388d20ae4064805317b201cc04a8be708523be467f8bdf06462f3c25f81d11699014e85a8094804b0b5c2b39114803f15b4731824280230724851400f967a003c0088124801f4314032800f059a24ba008c05d1de5003e59e8bdb04a200445eb400d8056050c5f080ab17a2003422b846708c22fa40968be2801b04a45f6826517ae00345f4801f004a003c5e98e1711c23b4c59e400f801e04a45f681e7001a2fa4049805300aa2f3c04b80e9038a1c8a094c00d17d2003c049805301562f440a18be100aa2f3c04b80e9003e0094032812917b63e145f2813117a607143cd8b3d1ef611dc5f180750e4504c6007800d17d2007c0558bd102522f6c7c28be500a609945eb809702862f842ac87830f9a3dba094c265012b38545eb400f80a609945eb814317c201545e78097012a04a45f68559001e07745ef40958172014c1328bd7001a2fa40a18be100aa2f3c0748095049e03245f28bdb0b520b34163813117da2f6435485590d2504a6029826517ae01545e7809701d20b641698bdf17b207441888f7e80a709945eb800d17d2050c5f0806500a6093c064809317ca2f6c05c85a9059a0b1c2978bed17b215646558737051d014e0a18be100aa2f3c1328bd7001a2fa40558bd101d2007c0128053038a07440948bd317be385c1248b3d043a2fb45f1855907ce0b0448f8be50f261c9473a901917b90b0605380b91f1e399c1d3817d20f1014e1328bd707322f7c02981dd859615ca029c05303ce0e545f6405380aa2f3c1328bd705822f74186839917be050c5f084bf17ce00345f48053012e019434c8711046e07745ed8fad07a634fc5f641dd84a20772160c055179e025c07482c0873301545e7826517ae025c074831105830b045f681e70cdd0b061608055179e025c074866f072b050c5f0826517ae15642d0800d17d202ac5e8801f004a019403a82e917c611dc27f80bb234a1b6a160c26517ae00345f480ab17a2050c5f0806501720b04039807517b22f8c16984ff17da14dc2ac91a505d10b0602a8399179d09960068be904ca0b3c5ec8073012e0b245ed80c900aa2f3c02982d517be074434c8739051e02e4032852e851f02ac5e8814317c2139c27f8e4b17c509960558bd1020600ac00c801f004a00a41208a310485092623f865d1f1d087623b8b94828f11dc096c4ff0889024e00f802500ca02f412780bb08e22f92006c02901262f5c09682d5043a) (q (ReplayFast.packedGroup 6 0x1d26039806f18711cb625d84bd19c51c462e3859680ab234c297405386f60154029872d1299014e1b980530e211cb62bf837b00a6255c4ae8e890e921cc471a896485fb0894376405386ee0dec4a08373126e246c3f887f512ba014c38a87130dfe390c1ca89670b5e08341fc859504c609c48128e3b093249440b5892b022e0bf47c0405380a601561bd8373126e246c4ae894d09aa01543b58eaf0a2a147488789668e5710f482c405386f62594029837b12360dcc49b8f2b0dde1cc44ae894d0b0a38d2029c37b12ba20b41bd81072066253426684e7090a0ddc1bd894106e624dc48d895d0b0a38d4396872b0e621bac37f86f50ede3ca4443854100a624ac28a89670c363b72416c9610922145c4a684d51d961d4c3b68eae901b181c28c8eb688bb05b422e910d0a764ae437444ed8b5e47da1a9c6ff0eb20d4c2f584ec8dfb0e0437e87648fef29cc53547ed8a2a391a3ecc0db1e091f3630085830c491ede1c287928f6735946e0824b1b15084e10983c88f63166c3d3c59708f211123d1d0dd13b91e6e16c83bc8f270f2479e8f3288bb05b4087845c8f0718841a546a58d4a1d8e3b1878312851e1674381208f070e4c490476787921c5438b86eb0f32411a3b2c3810fd91d8e1c283811259014e1c280528e7307dc99a47378bf217ec4f5472783ee2f3222ece9b08b91c36087870c8e4b456c35e40538f223d0c99a81c300a51c860c893348e23153446c829a8e1b07dc63a4545833e112c2a246e381fa408a167c2cf0a111b86080818a8da70e4c32946d18c0a17fc52446cf9c7a2b8a366c117023e00ba243c0e3090d124e0e184928d8f182490346b784a2428235ac0bf0fed06de17381b687a306441e846b386861b322b7c64b0add19c631086708d531434814469980de1f620c6c1e103191a5e06c90068a6711dc299469386ea3cda347c5fb24e51a0e2fb903c895317e42544673819a3fea338c5ff15b506b61bb81ac8cdf2ad428e8ac08cd3035480346638bee17ec508461181aa33ea094c4ff025101260248ec48bb709fc41b45c986ea0dec0fe45bf86c60294053932d236203dc51145a983c641fa2cec5ef199515de0ea864d0d2d15ce16a82468593443c16486fa8adb07dc64f456b8a3a454a0d0c5850341159e28e84ea89fb17cc2f7924d09fa37522afc60f119114de2c88e2c8a4f147464a45219e6a2df228fc34921d90b0e1bc82c289d707dc43941a18c22101c0d044c38bee4562243c473001d120e2c282371b3d03261bb80c888cb043c255445d821e0662144c2830512354a22cc5291fb10a4e0408e490525111e1ba850f02fe3db220fc375102510760398f1c859b0b345f78bf08833402460c422384ee088a20ac491088e13ac7528e1e882717e482742e585ca198a207c60507ff17dc79c430587420b949264053860a3d940768fb71eca014c83743fda1ae412a1f9c7bf1d6d0fc6270904a8733135c5be4395870a194a010c47f05b219741ca81eb07320fc41bc802100f24b0c78f817f06860f02010c2d903d619741ca839907e219740f5847f0a6e00841bc865d03d60b6427f817f07820d0c1f282e726350fc616c81eb0cba0e541cc847f077a05fc29b43db811246dc1dd88b48757116c3cd4399837620b487243958a1e32c2197c4d519910c8e27084830a42484a18ec5670f8d0b961ef83dd11c2198216bc60d0bb6157a167c1850316079428142cd80fe2fbc65e828519a50b2e1f98e7885930b547e742c3868642fa160c59125b6153215dc5af1a9d0ab67bc8662851f0e041c98a8e837311b422240438376010c0dc426586e609cc63d8dcb2391096e1bb889a84b3287c515424f8b3e270a124c58f22550906120824916f2093468e424984ae092c5bb42419a2e2dd41288d14843f14b40f586fa843b09cc1b982ac8423013442b41e78bf639420eed12f086a396c89641c18b5a40e20a1c2e70ba904c62d98fc2825b0dc41ef412983ca4a82092d0a70b2d03ce203856081930b9c1ee40ab8b3e3ed2051c59f0102478a04ec28b1f220c1a04bcf132615024e266880c80cb39c491940558dd647b479440538d6605c201ac38b24d1009e139859a804b18f42fc87a6803f38f4327400f85b24252006c0cd0249001e1bc83e0800b011c9284003801a000c05480a7014200145eb82b505860b9412c4005801a027400180a101562cf4032800717be0adc80d8bdb17ca01540024007801a0274003400d801a003c5f080030152029c050801f17ae009422f845917da2f8c1f882e51f5e2faa012c00301562cf45f280e51da5007e00180ab167a007c5ea8669001e2f8422e845f17d22fb42b88fbc803f000c053800f17c2085c12185710d062fb2007c0ab08b611a42338be517da003c5f4400d801a00945eb80079c32001c5e78003017a029c0558b3d0482091c7768bd504ae096c5ed8beb01ca03842b68be517a62f84013879a801b02ac59e800d003e2f5a006c05317b600345ef800581562cf47758bd5006a000c0498007179e03945f281d1017a014412d8f3b0fa22fac10f8bd90ad63c64340800480a700340558b3d04ae09440298bd5042e2f5a04ac0a70481014e00180a701562cf4128824117ad00365ef802517ae00340388bd100ea2f8c0398bd9000602a485a8bdd0c3a0c6c2fa850107e900361868007179e) (ReplayFast.packedGroup 6 0x33ac31f805d14aa18f45328867057616bc0898619041a16545338e39088239b404486df21b20bac2e88efb163a2c842ac8b188113005431e863f14ca33ac2d785950882017452a8a6310ce14ac0444113802a18fc675805d14aa18f45328a630b5e219c81584590cbe0ea4044ce97011215fc11a40898bb2145426b91ba80bb18fc4ee863f022629842f280890dd60c1c184810f126208a431e863f14ca143c02e8648811318fc675808914d21c543b58127099a053428a8541090216bc19e8ea6829b18fc675808909da29a2093c7770c7e044c5308ceb011229a430983c30c7a29942f086370c660d1c2bf8a1b14c6133c093814d23ee236c2d08aa714cd05363b587510bc6176431f863d0a2a325c27d8e47098e13242a08b17166e116c0b783e71e21049e31f8a63099e33ac3098637068e1dac3a8863d14ca178c2ec81271622043c498850f029a14542a184c903de048c0b0803b037e0dec02e884d04522c9a0a6c61319e60ab2093c63f0bca041c18486f10e96231c5314113802a18f431f8a65092e33ac0448a690c26219c08987151dea24bc27189310c6e40cc0fb8151029a1f5408b86cd079a012476d82dd0481044e31e863f14ca022453486eb125e138c50d9033020e1e8a044c0890c7e178c2ec84a31eb2189c8a08796811318fc320808922da135c53140898c7a18fc5328a6110c221942f185d90c82041c8198a63099a0e64341868f0f2e1e543cf871b0cf200e439d874f0ee2022428a85411c8e150c26384c9081a07e40f9845b02261a6c350877302560e1c1e382b524d5022631e863f14ca33ac32086a9087a113424085af067a1b7a02ec37506f6263202dcec70a9101661bf836322ba0f22011c3630311005602e851b0692017428d805b00b2049c28a8023002a022476b909f074244f4891889f10c605540838fb1040a057a33bc2f1020e2d7233ac5d90bc642f2209c48b082516362ac8dfe8a3746dc28d805d09ae02242c688470f9244cc1bf88b52562460a2c6c3990f2e1bac044913d002a48cc40191310b19183e28a84811d1d163602e83db8b5e40b21dfc24d19890d065aa81971091067e1ba91608163139c22240af898a333202fc37b054d017602f8b750b160efc0cf8347236e022402f8b750afe21f402e8059115218040578319016219d412b824b171902c60cf8089077e02bc17c8863063217c443e8385205622d2057c3bf00ba016c057837f00460d02057c19f077e0d1c8db808910fa22a43e687970dfe180489e805f16ea15fc1148803016202bc02e80590cea095c1258b8d0c1e0ef42c683da8c1f0224694886305e60d44131820c8b1b168481c405f833e0efc1a3805f00ba163430e85ad0af9163689e8089236e22a43e687970dd63ca44318d2900290efe04483bf115e16442a68089108e44f4178887d044a47d42c686e911521bd430782371d160c4c45a837f251e427a25ec4bd19cd148626b85208b3b122c31d90ba89a7134c33b8bd2877f1e0c0cfc87d077e167439e81ef00b6017419b837f236e01640cf87c102ca041c89e87330ecd1f0689181ef10fa022426683c92366227a0cfc87d077e167439e81ef00b6017419b837f236e022444f819f17221334740419f83de022443e8107023a44f43ef83c90e2a1aec375819f03323cac184808102d6218c177905f10051cf68db805b00b22edc0b3873d096a448a39ec4cd020e022444f848b0f81167602d80590b3a059c044884703de016c02c8165020e0efc8db860510fa017402c913d05e22d747e4918a8b3b02241df91b7108e181443e84cd0c4e1e54721873d03de053c44f922b0b3a22d429088278a2a1b7a39ec3bf236e02244238605099a189c3cb86eb176e041c86e913c8b3b0efc8db8089108e21f402d805906fe1cf48b943bf90fa0efc02d805d0b3a486491180891cc20cdc1bf882710c6138c093889f2246145c0aa828711463ec440186358a1e393a1dfc87d016202bc31a8893077e47742c788f3071646e2479c08900ba23cc4544893824e14542764635816202bc76483bf10fa3b2402f805d0112211c45a838b11f618d430a8893115123ee02e805b11f516f62de91a497a7134c70f4bd184ae2e4a5e7c4bd19c92e762fa836510450c161b883a11a7a0c125cad0d905c92e4602c8c8c85a716542cd82d3104512a625483090bca17ac8094b7d81b63fca5b0c61b16c12de610b854c91930e0446490c70f992dde3758f2916eb08942a64b61875a40aa5a6cb4d18252d5e03c9166969b30440cb819117f92cf66a18c69200632b22d5c97b1a7102561f585aa807f00fc72e80a91f4e00fc72e80a7215e16b404a432d865a127c8084095807e397405390af042e02545e2803f1cba029c2c590ae95b701bc03a8c0894a313ec23b83f4949334d462881931a1d250e075894294570dcc1b346d18c061b4225eca2b098a12f47024a2b9c0e12fc7064a23997233a41e28cd8893f17d424ec49f093a00ba4a1c1d1188924be1a3861721f124b601384792071248631d863f150521ae203886a91ef09c42cb48e184e60aaa469c183110f127c082487380f636923b1c1e306c23242352c6a50ec624e2007c6471f160f94103800e907b146428b8aba812b025472e483785a22e72416cc8900051fd68068d588fe306d40df850f26591dbe03982b31e19)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cce17c839b233e4792149c59f052504b61cd812c8e1f0eb40cf46f982fa221a341c3a50d0508ce28e84d704651b360fb869b8a3a148234ad1ab242e4b2a1a9c3931c5214640b683530f710da63e89220851f0da45138369051e29521b4c7f7070229cc51e417582ea165202ec5af00ba40aa10fc1e303ad049e2d7902b0dbe17c4093836880ab443c10f80548d27444c278405d80ba0832341c61b06860b9233cc0a71cbd0a065fa8cc10502335233ac2b31ae918ce26b89a6865b135c55b408f81ae023a00ac015065918c600a88728bc300545ab45dd802a2e5224fc015093d127600a849c860b0054182400f802a003a024c0150091174e00a86cc8b7300543fa45b5802a23c2243c015090d16a600a85a885cb00541724131802a04c22bec0151e05001600a80048a8f00542e9426f802a09ba2a1c0151461146e00a8c7c898f00542dc4499802a16d2226c015145d102e00a883087eb00543f143c7802a22ea1d8c01524c50ebe00a90d8874f00542a3439d802a1a4a1ccc01523510e1e00a925086df00541ce4119802a04621adc01520190cf600a92c2862f00549294301802a4422170c0151ee90ad600a9092855b00547734287802a0b82124c015201508d600a891e83f3005473441f3802a3a5a05dc015017500be00a802e83ab005424c41bf8b5e40e20c0c4cf217505d6736857c82a316bc36f865f0bde186c28290550419053685d85dd244904861d282c282270e04143410d86923b2202ec59500ba205a084c2350b9a005430d91251f8e197a02ec5ef07ea29447ec4059802a18ec31e863f00ba016445988b9116e2b0408683f9021205fc0c18181129e044c220844309fe494c017820b04ee39e42cb8131017a048451589af21fa02045858afb16022c140ea82bd08ce1a52090c63b00b2017431e8ac102120434286835b0c91044e2cd835d1135042600a863b00b2017431e8ac1117204342869111092e0fe40eb85092082110c4d7925302120dbc2cb836d1bae0dd43fa894f21fa044a084c0150c7618f402c8ac100ba22e4086850d092e1424220844307f239e482089af0c7e09dc2c981090d2600bc4a790fd01d202045788b0d16022c1423482c50b4e07343c086af02e9043602c863b156618f4560814d0a1e253c0909065157604342bf8591099e19d4563412180b218ec31e8ac1029a143c4a7805d024213e42cd912f004e09d41b189af21fa020458081bf10ae48645a88a3d20c605420dfc63b00b249bc2728b0882a32bbc1888af88243016431d863d15820534287894f1566048446c8591158e49bc8ef89fe8243016431d863d15820534287894f0c8e2acc02e8595004e142c2d889af010243f47d0836913fe0c0408781210005053602c863b156605348328abb0b2201145639051021a253a0a6c63b00b20174559863d158217942ec815102fe253c0df88d9021a15fc2c8814d158d06fe02e859b06ba19220a8c63b00b2017431e8ac10bca176428488d90afe164456386250f2e1bac82089af247e27fa084c50d021105365ae89fe821b18ec02c810f13fd016600a80590b5e3f5c517405980b2464400a90c500b217642d785b5041a16542728e6d11b22cec59a857f216a2cb42ac8ac3156e2abc3da862282130d64324408984521a3a02cc15100b2053481984cd0bb2189c00a805d01120164866814d2066138c1fb849707f2494c2fa861b06961864772804f151a22c44568ab9158625344fe8b2f161e07dc205810d02122c6c0a281590cd2234c5758aff005e1ad4105907482a306fc0448151150d06fe00a87a10e361e7c3b8805d00b2053424b90cd07f20fdc92985f5009e40cc2668151128e3ae4723837f104d054600a87950e9e0164866850d029a0fe402e83f724a640cc26685e30bb2083413b802f23a2234c28a917a829b054402c850d092e01740a6850906ba166a0a6c01500ba0164866814c82a3226c02c414d88861b3413b820c80b318f42d78089151206fc38b876d02a20b742e8848100b20dfc1e290f70dbd01660df87170c7a16bc0448a8900ba0f240fb8949267a2ab402c8ea709ca42045994059802a18f402e933d155a16bc0df871702a20b742e8814d0afe022454483af076207cc55f84dd0cea041c2ca8f030b2e036402c41f38b2205320dfc015029a15fc31e85af114e01742f285d90f321be43128abf1d4e09241bf83ad157a3aac51b41518c7a16bc0448a8900ba0f1c1e6837f03ee40ac36f89490be2049c3e1414d8c7a16bc0448a890bb2190411a85cd10aa0b742408abf156a135c3418e8f0e3614548eb83c68227020457f40898112017408985f10cae3754093c1290b29044e817805c811301741d086de80bb33ac31f805d14aa18f4532886714c6044c53484d7024e186453385830c7e33ac433863d14ca017452a811314d2298c26b81270c32299c15d8a1b011217942ec85e10c76188c3ce87950f3e1dec37a8771046e2a9c18982c5062e071c3874127802a16bc2ec84592056197c1d485151d2e174411a84810afe3a42089c0150c7e017452a8ceb0576286c2d788670c2621541248ea70226299c1d38237048e2cb43188b2a8227133476a4089802a18f431f8a6519d6017452a808914d2184c22c8867057616bc124902b143647dc53383a721b208dc12382eb1632247c2e84089802a) (ReplayFast.packedGroup 6 0x8342d78b21092e143444d889f02a20df41ae851504ee0c5c2e99033166605140a48851109a40dc5918b2b049a2baa426c89f15f63a3a2e1c84d0efd006e93b8e871636170c00d8279123d2cce13b835d020a00ba4bdc3b921fa313c6f2897b01021a92597c4ad25c92cb62a6894504452c9e30f8ab4945f42d494249b7a4ee28ba384c7090b2d256654b89b711462562590c5950316174484c91268f4f2ea46b2824d04ae362c6e085c7177d062e2e28ca88313062c0c48029016a09e43d3490d8b3e2432388c1fd0e212c765d18d5e9637165c2ca82790172449a4cac6270f2e1cec1ff90010c7e24e422989949633096426c828e962f2e7c12a8d7e962309c48b74b0f9a4a346c6a3824b0b8e34ba30ccb7f22ca2e3a0bac5af0c3205d249ecb0d24d224f2586c903120a3a244804b0b8b5e01ea582c7cb2252166249ec93b127a3a2449f495394e2133c53b46fd84c610f42cd445988b2254424889528bbb16bc8d086de88b31234245895a875307dc37e410985ca0ea422c81090bb92c0604089bc95f316bc2cb859515e2110457c4afb890a12c23f6d03303ae13343f64af9814e12241014af1a4ee09e2241c40709052bbe09b816095b7056c0ae8340906f255c267895c85b3241471b8906851b0a34563423985b208e22f7c5ef106e08e23d3c7a7172d2b1656c84cf159d2af641883ed0b3517061388a42803b06e42e6401b803a006c2e185c104f2335a55acf1517812336222881f11992abe0988596955b07a47fc81d6847346d411c8504954f00bc221859a80f7165c03d930d005d2a2638584450cca02dc5b94a738c7618f45714a25a66a2f3438a85a10dfe45ac2cb436786ce078c1b644d3943a09642698a2494cf0e0452647c9a12239642e645238f923e3c29181d7224d03d697480f490d71a94147825910d6223a50fc49d0a09233e05c91bc84b3233c12c8393143e2962532c63b24fd10c65e18431196a2eea522c0591356028c4a54a4398e60a9a50eca43261e0e141c58a1c946f43140ea4a3195ca147456c4a2f870e2e5a015c02b0a1a110c16748cd8b82199245fc8bf119a133c46f4a2ba4b21412367ce3d0d9e145c56e425f8f2e1e7437286d704be262c4ccc08124c9262e4d5823712fd216642c8b3e92fb350c2128d4086830d045a943698b5a44bc1b4843492ab16b46ed494984ba09546ec8f3b1b4d21665a6824d10b1242647d890886370c6c87649458fa20c742cb483d907a2e2a48fc3870b3524266f69179175123ce6b38bab049a363241ecd85084a36222b2ce6d0aca16522b4c5691b462e241288d5a8ad335fc5e88d5086373d3c18d42cb8ad20b2a337c83d0cdd00c601980310005218e43188f291f723ec5d38421174923ee214917491e72eb46fc84251be11e461268d888e431e443908f2a91e313847a08e8d1c81236e1128b6e91a725444aa84071289232601d8ff5055d22ee26e91fe91734d248af90991d3a3dec07a48b58a3a3aba3e3cd23048e1f1c70844c78686131a459c6011191176e05f85da906b026c41a43ab818e0eaa011c1e300451b8e0388ada86570cac371432f8c7a0cba437c47f1f4120d604c8834819b0334790411b8236262a28dc86f0a35168e69e85a2916318fc87d48afa57e4bca137cc8704dd102e862840a876334f41d848ad89ba476a44bcde31bc2112462342e386ee0b8c0db488f92fa223a42cc859112e301c67a48a98c0a480a44fc601113d15de2358576914707dc7a2489f8c061814522489385c60a9a443c10f21a121f611489a690e703541554867884e2eba431d323174e10ac6f5414d909a0532430c7d507f52156040810f000521362f184a4908f0f041f04109840e0cf200ac109002920c62cb859b0b8211122ddc3b30b76449233dc67b0d8d1be609981150df1209e24e8502900718044e447f58b3e2662092d0b502491f7e12190a724511e6e12190a722091dde2cf8970826b0d0c1d18135066d1b560fb8f408963167c480422f8b3e25b20d2c59f121100fe25685f4802b00543108045007e08bc25885ff0c4e161c3cf81a50ee2160c55b823f129514960f1879a8963161c2c1832c890f37cc76642e39f0e0aaa117c0150c420114862857f0686121c292822f0fc601347ab84b10fbe05a41038dc905c61b547c144b18c42011400a8525045e1ddc3f18343090e01347ab8135096204e47e090c507c61b540f947778afe0d0c243928a845f0d0c2bf87f50a9a01343bb822f096e0cdc1cb8807007a17523fac57f0686121c2a684190eed14962bf8015068618842728525026a05142568fc1090e43142bf83e305c60bac3fa87f7826217323fac57f0afa05da3f1c57f0a9914961a1854d096612d4026822f066e0e5c403852502bd08be5bc90a723f608ba3efcedf00d617523bbc1650fb2058a243d0ed218a15fc18dd1fb0286121c064423f8a3a391a01fc58715890056310804523a6013430e90c50afe00541fb923d047e1dda00ac04d0c3a43142bf927707f6419427283eb0af200fc8388e65002a0c6c0b247c9815202dc104473d820e1cf2084d0c50afe16bc084473d8e7a067a3e1c263014507fe0ff83de807b058c0b3803d1cad1f067f9815e8f6b191c16747a3814a4a023c1c4970be91e060b0831f02d11dde0ea85428ecf0b742e7475183ee24c239ed2051c45)) (q (ReplayFast.packedGroup 6 0x89c3e78012836f0ddc173821d035a06dc13690070d2e19a405290b9108d018e8e9812324ee09140b4862123220f0c3f1862100c60b9c0d6803b09ca15a2031c6950c0a188c3cb86eb1022240434a806285a70e84466425f86fe1a7a0a6c14d1d2a2822091c25f02d20ddc3f18401035a0b9c01d83030cd20f841bf8e31099a181417886250f2a1bd418a81230cee0582031c6290f3e1dc43ce87310f2e1cec47884851d5e10ec22a81c900c60b4c201440f807218a43cf87710f3a1cc447884851d5e10ec0e4824d0d9230aa200c2c9060705a412f8377035a06dc173803b0fa2322c2b442d38c0a18943cf87710f2e1bac86e86a5032e3d0212fc2d308020b743f191d309c2135c181840f096215342e3859704c621f42fb825f0f9a2912181c5bd0606167c31942d38802023c0b487e30c1e0b4c4bf88ff0c5212143ce87311fea14c425984b5053d0b4e3f1852308020b4c36d86a485a71f8c30286230f2a1bd43cb86eb0a46183c200808f02d2188486290dd020e474c17586db0962262c2a6926b07ee0fe47f985c706fe165414f850d095e0b4c46692e48db7474c69181690fc6181431187970dd647d43ce8731090a1b6c2a684b30b9610ec7ed87908da3167c04446958c0a4754919429fa2223f6c1ec829e8a4710040b487e30c1e25b431484850f3a1cc434a85228c1f1f8c20086290f3a1cc40b4859f0d4a1214291d2550a9a14c42e584b31fb62cc2200c7e323a6100430786d1081f103c37085d90c02148a370c6250f2e1bac91f85e507fd1b46307840123a61f8c18186338c020b3c1ff460f88021f8c35287e30c521e7439884850a6217dc0b484010fc618a43cb879f0ee21e7439884851d5e14543bf85650da22c92200c4010b3e13843194561a4663b443e64401a3a6167c30786db131615344a290fd0ad230b476f844b1b41068611b87950dea1e743bd85610342100400946db8fc618a43ce8731090a14c62a689450a61183e0b487e30c521a542cf87950dea474c36d897f131626ac302926b09660dfc888898d11ae26bc85c85af0c1e199236dc7e30c521e74398869502d2167c3cf877123a612147a08eaf0a2a1b6c4c288ff0c0243f42b286d122aa065c60f46db8fc618a43cf87710f3a1cc434a81690f2e1bac7578515090a47d4368c54d128a159421d824d1af91a563f186290f3a1cc48e9859f12da25d471a8970881f138402c840f12fd16f6270896c8acb37cc2a692d7031612cc2e2848903ae44442cb80a7030a00a413c412787420dc40934563a4f6114a291c40f09c228e2181c4e113f50b3e27080588593138492e41b38366016214fc8511ff2057a0d9caed166a109459c41698a9a2514310834b05920a7c0b4821d16320ee458e8ff503650a7e3108169059208741dc87e30da20a7c1a586230f2e1d1416784e51bc90b3e50e8e1f04b10a7e164829f0c4205a410e854d218a0fe41fb84970a1a0d2c8e98ee50c3e1e0c18184b5059e03f408081d714561e8c0ef87c0859f00bc16785c511ed0c0e1dc8de51bda09641478407111d0b3e10e83b9005e09c426982cf1bca37b45d48df7084a0a3a167c50d092e0b3c25a85230605134e01d8ff505510c0e0af8ff91fce075a14fc2c902d208747748621077215343f186d1053e49dc7438303156a2c9c2b1834b0b2a134c72a88e7188e378c2259036853f0fdc3d881690c420b2410e83b9053e14b41a58de51bf6096428b851d1546299c53e429f82d20fe4862827103aa0b24310821d0a9a12d425991d303160d2c4a28ee50c3e17d4370864907720a7c14b9151170a2df4435889685930b2434a84598c424642164c1690592087663b804704390b262a684590aca0b242de44598d2a49dc74386db0a9a1884585834b08b11b6e0b48abd04e605a455e826d0b5716bc2d583ed0b291a560b4854d0c421a54286834b128a08343248c85052e3b7c5c246a580b2495234ac16907f231dc1fb883104da16ae2d78a890b2905a68e981688367357c6c1824b1b79061e4898903246624920b4c6210fc605a40c392bf03663fdc1148b6e830f05a40c384cd206614341fc83f7218a19241be85d3062e2cb20c3c3f907ee05a487e854d128a18841a590c526860b4c1b28b851fe6036c05292cf0db6247c2a6818b00522cb40c3837d0c9212dc2d588510d4a26e21b2c5af164105a6310834b0fc6213493b878502d2497c31187970f421d1438d8365086f053474a895886cb0d94310854d0696213493b8e87086e01ec22cc04109ca1e9a21bc54d0c4221343f1834b24ee1e140b4925f0c461e8438d87951c861e7439889450b8a171c5c28061086e11642588afb087511668ef859f12da25ac0fb88f0886f25643fa86950b3e26021b2c6210696213493b878502d243f43f1889f109a49dc2a68b210b62449c5cb859b0b8e18843f1834b0f0a05a492f86230f2e1d1474390fd128a2c9c1b28b8500c23fcc06d8851096210dc4698459094905a674385af0b2a0e1c272804102d205940ed8136909b43141fb83f912f6213418b8aeb86fa226a4bdc3f907ee4314169884c913f4c1c74a863d15fe2714040896285a717cc2f8831705a6111405c80a9016e208c557484d8c4221341fc90c5113e2cb448fc1d525c9227e310884d06962cbc4bd484d87f20fdc87e854d128a18841a590c50fc6) (ReplayFast.packedGroup 6 0x1f8c311879f0ee228bc11181d5005e174c4608133020a05ac0d0879d0e621e5c3ac859f1e9626a471a89c08343055c2cf8165937e24147c48e4682af167c4cd414d8bee05343cb86230bb249d20a6c7450b85018e0098063029a006c310821d0c3649dc2dd85af205616ac2ca865f1d0e1e145858a5109ca01042fa8fc106320592031c6212322018c33887e3003618943ca8e430f3a1cc40a6821d02ae06840d2839515a238d455941a594de38d453041a18f421c6c3cb86ff0dd60694566415795222a4c71a8a8480c719c43f186250f2e1d1437f814d00361f8c10e84a51c3e17ac0318157034206ce989838504c61c220d2ca0112a21c8453641a192be477c50741618a9a165c2e382a880c724cc03189de82af27b4031893e829b153400d801302ae05341d68af906c905360ab801b0fc60dfc31091910c521e5c3d087450e36053421b893d03423ae43fa415780262da431092771d0e04940ab89b7008246440db4157a4ee0494310801b0a9a1f8c8c884e50ce2188c3cb87a10e8a1c6c0a6843703421fd44ac8161268614b456485690f66055c98441618fc6006c310801324ee049417c91910ce2188c3cb87450f421c6c21b84e51d0e05847f98ff51dbe010406d87a300f616843f1801b029a2c3c0d087f512b24c2472283c51ba5068670f91df0b3e24120b0c7e3003618848c886710c461e5c3a2814d09ca49dc0928ee502c219e42438e9d036638840d041618fc619c431091910c461e5c3a284e50f0a3b9487e854d0036004c99081a502c23c6c8f485c7064e06cc2ca85f5206e14043c5859f161906963f186710c461e5c3a29277024a3b940a686d103432c3423289a5136226cc203818996fe18645c3414d829a167c4b78e1f12e1061e80a91e5216a467419b41518ba600bc0ea8f80826b3a544019036803715342c58013026a0fdc86283f906b605441a184cd003615347fa818703123b940c585c7177e14b447d866f11e5061e1a1850d030e0f64510401b8a9a162c310801b002604d41fb90c507f20d6c0a88343099a1acc0c381890ce20b3c2a687e303164b5c2e881a1001e06942d090fd2222046c1f1837f07760ffc296890d149213843374187892e1e0c28681870c36046c5154151a3a605420c4c3a50c36353c8858831067639f40f4863082a30b94009813507f215343f186210576006c33881511fea171c5ff8595177e10f40c486230f2e1d6417a84b3096a0b9c14f82d90b3e265217ac0130a9a0aec1728ee502a23fd41a1818b0a5a37ec6f68df71752109433741898a9a171c2cb83f707f20dc41cd82770b46455a0a8c621026a006c00982e507f20fdc862815106ee0abc58881a10cd228dc2dc869e82a34b5c00990c502a21acc0d241518026153431081350576006c1fb867105ca062c2e885a122a2166c85a82f502a2062487e82630fc60f8c1bf87890c461e5c3ce87b30dfe1cc425a82451f6e214449c42f5802604d41b8839b19160f841ee81570ad10b9609a83f7218a004c1fc835b092e41c40c3850d0a9a188400d864905ca0f3c7ed85c70b2a2efc2208337155a07ca172c621026a0fdc862801307f20d6c24b907125ae096c00d87830c3617f40c3850d0fc60d0c35981a5145614d41f1816b023615941bf85d10b421e2431182d38f2e1e7437f8731048a132c53c826d94d638d4540424593fe285c71a8a0e826b116409a418786e20e6c80a82770a3504d60098621030e188400d854d0b161e140a88e8724ee43142a680130c4204941229111136e1c4402092d7026a4c840d2cefb040e0692122c54d24ee004c28982450b8e1c442ca84f923c90916310801324ee04940a88e871f160e6c4db8041036f13940db41878036061a0dbc54d0e2215a20d2c1310ba106861bb82af0cd20f920c3c1ad0cd2011c876869f07f60c641908f1482d30e9430d82e482a30d0c009412396823ca48128fb7007203b40e6869c823b1884022411185ee0d5a009c0130c420444288804521d223a41a5854d128a16bc106920d07f20d940a8812902463c6c74e909d023a06d2091cb851dbe1742088c0130c4204441bd91d324ee091400d8dcb119201141a58b8510263c6c2d54111802618842a6801b008a0d9420f8af8803743a41bc854d008a204c2d7818b0b2a40b41f682d30035004e09180130222274c49291d3147e05a40db90fd146626042cf822901022bdc87a41118026048c0b481b70222061c17891d3147e1f8c31086250f2e1bac91f88ae830f048c45d41118fc6474c0918013147e188c3cb86eb02d206dc93b82450e7643f4772811121ba47d401c82f1030e1a5411382f51366269440481a10b42165421e848511e2065c2274111940a244c4fb896f046e167c0408c7f184a30b4613815d084a2d0a031c10f21a6409c311401380c6048c00991d302d21f8c3c281b721fa044426f892310aa25fa088c1110f2e188c2ef8601110e24a2088c6eb0e8a1194252929111fd018e8e9801313ae180448781690fc606dc4e8896909be167c31187970e76121463f40138fc6181403186250f2e1d140098169036e08bc74487768217167c4ba40638246004c30287e31176188c3cb8745094a178c92a40138c0a474c0b487e305e2018c5ae86250222043c08587970f2a1bac3a286f523ea137470f84a5091e06dc0d282372466))) (q (q (ReplayFast.packedGroup 6 0x293c51d84070b0a0ddc1a5837b1be2152c6b0824b1b0a0aa434b83b0849709341258ba51fea36fa1dfc5fb1949049669b842b002a15341df8d2d079e162412a854f024a347a1e7cd37085615343be86851f8a1ad460a43bf84ba34da1b0c36120ed0e1e350871f098a119c5a28b5884af0e1c12b83bf0496186425f8b64877f2e1c25f8b6284af2dfc12b825119750e1e1c384bf197e0efc5b343bb898a2f1a1dac72d09790ec6691831d0ba10e9673e8f6285531f4469182a8874737cc0c28feb0a150e760538fd2870f18646ab435d8c2e18da19dcfbd2122197a19ac50f14550cc600a83ba865f41247a382aa865b0b7c1494323a2e2429c7534315967a33b2181c87311250bd62cf85631d110b961c2893685c7186c2d7902b041a197c2ca83b5075a205c23b82db89f614ba16cc61d0b16474c2ba804d0f49059e25a816685a7423455741b3821e06cc75290d4859f186c815820d075a3a4a166c4d50b3e121411f42c981c6057a14fc4311c390a3624b804d2471049610b812485131e0c01583f906b50a06220859484e31efc329426d959e043c4b24187830e1874399426b936a043c485416986ee05a2133c51d0c1218ec87588f91d81098631d90ea83ff0de41d181fe847f18ec545423d85f240c2118c48520b505f630d817c844f0be41d6903084470a3457241f593e61b5448d41f195862b7c56c8485065d048e091912e83a313841964151a1da081c0a8417d875a35ba08ac01902fa04547b6419183220e720dbd2d7075d06ce0b690c0834b30c42ac8c5e834338242ac8d96832309dc1d8417595ea056c57f4165886a1f440ba40b5816a0b44557402b892e00aa0b0c6090a4d024e049919082af0b142bb415185ce0b8a0a6c6090ad5008e2df8022826b167c458412f804e24b4222412d868604b2091ce6d12a904762cf83fe822f1384757410b91f241b2003c205000d04161b881f306de0f72059c07900fa141a047c08f19861752044c4df0299018e1ba923480bb474c0094039870e209a00dce7d0c61004e00980390036186c2dd820d0b5e40ac2ca865f075a333c5288e4f104500e608e801b8026006c30d8063218a0fe41fb835b0bea1e0c0ea8abd04ee09c402e401b8ce2006c3f186210112087401c92470f5618943ca87a11c861c6c26b80f309c2298a01cc01b0026018c86283f707f20d6c33887e30c461e7c3b8879d0e621e5c37f86eb0112087413d8ee50a9a02cc082810b04da36b47948f2b020e00e408b859702c2290c8b784d30b8e19a48038647092e1e0c05280bd145605ac7fc818505a64094462815f01d2083c15e832504ce090430c86dd1e1e071c33584090d21045e1ad826304e240940ea802f02d63e02085ca9d15761b544af41058fc6006c044821d016619c4311879f0ee21e5472187970dfe1bac13d81050216165c2d086c682171f8c00d8063002643141fb83f906b6022413d821d0ce2188c3cb86eb0dfe1e7c3b880b3020a1e74398826304e2075401785d31f0205ac812810b022e08fc49841178c461e7c3b888b48217296c71a8a54820b04147948f2b05e606cc442893f150e089c7a0832303e207d40c8902509960af420e41059266298c36a8a58816719c431187a10e361e54721879d0e6209140598105072a33444f4410593ba38d44f140b393be27b439c8914811319c400d87e30c42022405992470f5618943ce87950f421cc4721871b26024b8c079d13b0a764cd2059c08900c6133400990c507ee0fe41ad867100361f8c31086250f2e1e743d086eb0dae1c6c3d582c901660b7c1148f4526520c2c13081ef0462041c030822324e102ce009854d0592491c266801b0fc602cc59085a11f124522059d0c507ee0fe41ad86710fc618943ce877b118240cc0178107044609dc5ae82310b2e17a42d0855d01e626ea044c0630a9a006c3f1810501660df444d8088816743f42518aeb031645bc2cf86710c461e7c3b8879d0e62045c08581350ce2188c3cb86ff04c6373c81280b302a205b448640b38ce2188c3cf87710f3a1cc43cb86ff0dd604bc0858135024640940a880b303224a620a8d1a71d420ff42078996826b263471a8990821708bc71a810a825f055c3bb89bf1d42263a082c01300c604d4082834d218a0fdc1fc835b0ce21f8c31190fd0a9a0c3404488c10f0600bc105822304ee08c419a83310b2e16842e3812f01e6282c16689b91b5e12d40e8882d057a03ac1358ebf025504be009830d02a20b344dc8daf03a204bc15e8fe082a325c490089be826b04140098063218a0fdc1fc87e3034a022633886230f3a1cc409a8e950112091209ac135200218f44e2411782ca266a082c01300c619c43f186230036068408290c507ee0fe41ad854d02a21e7c3b890fd218a0fdc1fc835b1dca23043c1802f044609dc11883350662166c2cb921116b6168408b80f305120a0462484c518a103ce3ca8e430f3a1dec36389c901e626ba08bc1570b3e269c36a8904820b43141fb83f906b6226c0db80290936045c0998125020a0cdc81f916e836f0d6c017822304ee08f41b38fcc8343431403183f700260fe41ad854d003606840d28151a68645442cd827706ba05420d2c35b092e1e0c0d285b9064a16cc78d827505b506961ad8497118220e4111802e8343006c0098063218a0fdc1fc835b0ce2) (ReplayFast.packedGroup 6 0x9744d3822901c6251c12b8a8703ea2adc1b8827d157214dc2c88a35140608dc1418287134e251c04780810006106460d4287934e251c44d808f0cde14b40408c2e8507095c543810f24922aaa13ec25d134e2aec0fa8ab70b064c0212ec257150e09f451a825d15ce298a12ecabb04ba2ae40fa8ab70b064bbc112801284fb2aec12e8ab904ae2a1c0fa8ab70b060b9c46b8b6f14c608945a4425d84ae2a1c2c8825c81c7095c54380450b22038c12ec3490635038e12b8a87008a0de4409885701c645ba12bc257157616bc12e426f8b5e113212ec59704c6095c55d81f5156e22842268ab904ba298c17987cd11661e5c51a86ff11ca449212ec8a1089a2ae42cb81f5156e40e413b89a7059e158451a425783ea2adc325825714c609742d085972072098c4d3826f157201144a382290f9a0b7c3cb87a10dca1bac38d828b0616065c7a2426fa0720b042cb425d84ae298c12e8eb5146a0be4137837f04fa2ae400a84c30b3e40c44d3427d84ba3ad44558a3484df0cc44558ab884bb095c53181f51816089412e914d05ba2d2443e425d871628d411288ab00ba2ae212bc1f518160bcc1c28257133e194411287b90f7e1bfc38d816726263d0c4a3826305ba09f402f89a684af16842cb82631d6608942a688570afe3a8455c424586fe08f20fac5ad225e10d4736858b24422f143e841f3a25e39b48ca4199897613146784031884a00c20b3c71b0de61c1c390414b93fe3ca4535413d958e2a341c28a6881ef0d2c103869e80d701f407b83ed00d6111405480b70fed01ae07b85d507da01f40f985010a9a01ac02685431dd616b49104125845a08ac017406b80d62362018c03100cd01ae2a68fc5044a07cc27c8501000e2dac0b582dd07da03dc03e843d009a01ac18b91d120ae09bc888802f0bea08647fa8b051e36165c74e85a103ea0494083813d027e18e4216819904ad049621e84b90296138c30f8863050e17ec0b382c703ee34cc0928b7a83eb17f482b825d0972133415e829f0506138c0fa88630c4e0d2c3ce80150e620914800851d0eed07d627184cd12ee27cc48d81f5143207dc3b5863b090a2c7c2db4283899a17f42fd88630c5e0d2c1938315050607dc485895d059a259a141c30d05050c56186833705070054347853d1b7631a41418314864f0c9c19b801512fa2e0a19bd2d515510c9e2fd8f53079a1c5438c86eb0ee20c1c2f2877f0b3e1b5448542bd899a17f414385fb02ce0b1c0fb82bd1ea6138c4d642c780b212c44a7867b128d059e0b3893a857b0f3438a85fb00b216da143c4e304ad097608384b5085a066412b89e9122227fc90c81f7258a27420ccc0590bf60c2c37886f30d821914258819903ee059e02c8293132d01ae2a681f309f21404003825d00d60a1c6908fdb07b23fe40b3815e850f0a841be8ef5008909760f984f90c9107ce0f981d711b1085e456883683e7294427a854d01ee001c2e686490542164c21a85e703e607a410b8fdb066e4a742fa82ed0c3d085e27a854d01ee3d5432482a11de207ce23b80070a69072684785ce82372ec4707825d1b8d03de2a6846d224e0a1c46c839d1df6122424b81d701be0b1c08d82170a8e03dc07d8d71064a057a08dc54d050e11b489388d90802125c0eb82c70c2e0fb400380451cf2305c24480e501be036405e850d1df637cc24084090816192430b81d7009a08541ff832708ce015c424806f16aa07240f9830d02d6143408d834d04de19cc207903307c2041c15e801508063e944de42bd9b62336415e8efe881f085418684b515b62d4c2018db112863362201c015146216144a6411b842a0d0c4248b55061a046c228837d15b62d4c13d8053006e400c00a8a230805102e236848901ca102a1a0cb5506822d4c42480370d160302205c5930b9d102623682870912039406f840888030fb4236854d224e236424b828703ae0b1c73c8c170912039406f8efb000e187c200840997422f2c6d582511bb910062718b550a762f2458b825304ba2e4a1ffc3ff08022ef41298b8e880309746b543ff9ba22e6c12a8d7a87c312ec2628ccd085e2db2163c5f51cde04042a342879be6001c7f5425780b227f4488896d0bee02aa0f9cd8103e6097412a8d7883e72e641298b8c800f1b7c2d78477000e17342e791270a56102a003c54b0b5e0f5c8158613041a1bec30d8e390dbe11dc3e5807d00ba449c66784ff0a56001c14381f305c20b1c7a8834b01c203d427284b50b020f82003d02b0c261bec30d8e3921720e7477d848901b22e141a58e39000e1a7c8888279005249dc09b83e1020e12d42b48257148e26f453b8cf914190f8642c892b1216246c4ae894d12ca08a420382371a990f5e76f8ff50ba10d8e34f83770605084602b807508c23c320ddc58f06d1007600e920c81c7086410880e31d2631e402286490b5e0e842ca850f1dc606e422290992171038e10880e30b5e0112071c1bb042208641b1850f008a192433285c92172038c7b14363842201142ca881f0cc906ee108821903764cf41b1401d8b2600721b1ce870a8e483402242118b2206ec99e82111dc106ee10c8279211e0f5a071c591014e4234071817f06c60e9436f804481c7029c846837501b2038c2e281bb0a1e165477181b8879f162c1b443b18f7e0e52154c5fb04523292125cee5148e)) (q (ReplayFast.packedGroup 6 0x340c0808004819b01840248d1f1f76361407380d71aee01440508cc7038a09b46c4845b01f21a040668d83001a21bc6c840f980c203e2066c0610092347c7dd8d8501ce035c6bb826d1b12116c02880cd0cfa03e65c2854b02e5028603080510092347c04f809504da362405e80a5065603f409b8d8305f6028464980331f76019c6c2867d08b6039c06b80051aee361c03a80cc8143012468f813f03f5012605080a9014e0ad46bb80a50492309406d8b8b013e17c42f9809504da362435a867d0db211246c383ed028e340c10d87af032a324c07c804b005e01241108d4b20de35d210dc09f014e028413d828504fe352c6ba821b009a0c5c13c4239813e17c42f980a704f609fc5ce8d7482e72e2c04a86b50596309204fc09f1b1608e461280d502e6347a11cc0a101520384053825f1a3e0ad46bb8287171601bc0288515012a09b46c480bd165211242258d8707da051c68182391b22117c15c86b50cfa1cd43b985a70b4a0734954423981c209b46c484491b0e0fb40a38d03103e294466780a10152029c12f8d1f056a35dc1438b8b012a164c6ba85f5056609fc32b8239060609a211cc34d069e360c1cb8238850f036c68f825f813e07ee6c5817384da14fc6c4413b897e04ec663409f82e6036c68f80dd1aee0c9c612806f04da362412f8d8508b6015c07080bd015201042248d8707da207c0a383fb09ce340c25a81c319260f4414386a71b22027c2c9867482e70384193826d014202a4053825f1b0a039c68f82b521723e3a073cc25171609b404a81ef0626039c35886cb05ba1ad433e806f04da362422d8057017a2ca473e84e70892112c6c384ff1a06064c0e181fb02e61dcc1c188ec864f034c06b821501ae034c18a42c786fe0f1406683e310fd097e07080a904be0b1c61280d30597035c10a425f85963ef2070c26d1b12363429e8d1f01b62e2c070825f1aed0c562a58b8486070c0c36e4313812a0c0e34086b485d711246c342c784da3624160c4491cda361a04ac26d1b1202a404a8d8b08423e9c6c24095812a09b46c480bd107a361406e80d301b6015c22d84231aee309468f8d8f00de0a0434482c11b220ae416342c181ba35dc1368d8901b6347c0698c2505021a1c36c82c0858f1a440e28149198d0b061368d890892361c2c98d750a9641bc6a54281808211246c383ed05020fec25a8c92850310142a58d4a84db03946bb80df1716097e5c2854b0d6d084e0718f28840308943f1416b89a244d20b3d10d0dd23a8c789900f0dfa409204bca1502d6059c53f827304ae0834112822b045a2b940b5816714fe025c55288f5207216841398c7b1d6a2a9c52782f904c905ae4e3816b12ca025c55288a3138e28541148097154a0b7c0b589650e2a1b944cc41f1996214cc2cc416b82ce29fc20f8a150bf6372c4e3859f03e1059e0b5825f0a1e2b7c2888acf091a025c552816715ca28541008213149e0e0402f85af15b22b142ca8517082a1caa12fc2011c9e05ae04b8aa50426293c1c08a1512ca07dc1d483c902d605b438a871915be1bac3b88f2b020e1fb4136405f8bf618fc3228707116208940f38fb705ba098c02f42138426059c572861b0402059c57285af11d2197c56785150c6a2b7c9498ac28427097c1bf816715ca186c50a8097154a25942d7865f03ee14541e482130e2a1c640b686eb0ee22b7c7958e47020e48c4136425f82ce2da45724201938e059c5728a1505e6025c552923f0dd216bc1068f1304c63edc71d837f224a293a0b3c64b008a025c5528385142a25940b382c0824317e42544097812e29fc14090390502025c53f82010b4228540908a4f07422b94305837f05ce0ddc13982a7044a2d3a103c2e706ee050c8fd847306de0364470420185021a7c1738201040e097c2e888f50261097e140869f040a080412f809714fe171481c425f85020b9c1bb814323f60f1c181418383062a9a04bc097050225941bb8a1505d62b3c44d8adf02da0b1c382875f04bd0b1e1739025058e132a175c097142a2594087815515b1097e4208ad8812f2854140820504be0a041678ae521d22b3c31a8adf1586136c19f820d012e1d0a167c64b00890b1e1bf826306c50a0650a82810c7618fc572812714fd0a062fd89c70b3e39c44e381212466293a0ffc59f0bf61b12090c10514fe0b1c50a82f302422b94102834306f223d40ff83e505ce0cf417589c7247e1ba4751813121d20a042ca8acf15be10f428c8fdc858f041453f8a150bf60b1c4e3859f0c7e39c416389c7020a29fc9928a14858f041453f8a1505e623d41738343098e05440648ae504c60dfc1a8870705831efc3298ad8857b24ac0878a40853f0ed45e7428b8a3a3c243634287832a03b4038805708d20ae404f86a7016205c2141c0731fa909f6273852c84d709ac4bb41d9840e17820d3c2c508d63d9c326835e830f0e6c1a18186820b0d0c1b8864905f2329c8f2839b1f160f7c17581d9034e04c408285950882061a12ed0430bad095e6e5821c821b182c18992ff0f0d03de1c68394800727e412b8a87000603dc15d8a3481ef03dc0018257150e164408640f7957207d455b858311b60172071c22500b9023e07b80c8800709744d38abb04ae2a1c0fa8ab70452000c5318f290dd21bcc37a87a1011e28d429b87cd1571023e1c9855e8007) (ReplayFast.packedGroup 6 0x55c6c14005816e0f547ef82970532443c19791fd119d00060068d1f000205040068d1f171600146c284290042362a002c011000a01f46c38d85001a347c04f81af1849004600280011b0a003468f807d1b0e012c64980111b1205045c5883d0066032c01b4011800a003468f800100fa361c6c28141171605146c580a501f100160068d1f0002076c6c2807d0096001400880311b1612ec6c68209007a36242388caf1fd640cc73088bf042e0ebc020813302fa1a0c19c87b48083003468f81db0096324c002813720c6006468181950116309201ec00d1a3e004403e8d87089219a46124031801a347c010c145000100460068d1f000205140088b8b1b0a362c21484bb1b1a00c401080e0806336146c584bb1b1a00445c58d851b1610a40068d1f0002076c0189119000203fc0258c930066003468f81db00fa361c6c283e700ae01d419c8021184a01dc0d180411a06362407680cb00ce19f41f78667041600ba018cd8b001a347c0498e61007a14b4018833503463092020cfeb076608d2010c00d1a3e01f46c38d8507ce118401886b5195e19f4273871d087d00460068d1f0282000666380011b1236140028011184a00845c58f631b1a074c02080c31fea35da020c00d1a3e00845c581591b1612fc0258c9301d601f46c3846100ea07b439186ab0e520fa42138060804302fc0258c9301d601f46c3846100ea00147b180fd1b1a027c0e9842b00c21c8a008ccc70002362400680408003012c64980eb00fa361c6c283e700ae003468f8075000a112461280470cd23fbc308818f0362340c0e58011019603445c58d7702b20a641518d8b1aea352c25f8001041e3eaa008c1cb0096324c0758d85001a347c03e8d8700221a8c77e86af042205c415884e91b1a077c124847f1b220ae415f8d77053235d2008c1cb0902012c64980eb00fa361c6c2846100ae003468f807503da2d6425f8d8d1b16077c0ac8b8b107a00cc0338083014e19f2006c00d00220082030cd8f0b961714050401180223b7c5c580f508560252008c0611b1603146818079019a078403f807d1b0e0034231804b192600140288033018e019c33e871f0e3a004415880bb08de36141f383e90a2e10fa066c00d0096324c66380cd171600cc06380670cfa0e1c04a40cd8272000a062c0611b16003403e8d870096324c07684e909260f445c586b11dfa05246638b590129018629d800d801a362c6c680050a7e3d8c6c4400d9b1a3eec00680c50062018441e40c59b1a00147b1406180763092006cd8d000a3d8c0258c931b1a04a45c58033018e019c33e86ad0d421a0403e8d871f763614230805700ea00c4612804700c2331c07581c502561dcc00681e503d6340c6c183911f2501866c68031184a011c03b80031f76361403e8d8708c20f9c0258c9302522e2c01980c700ce19f438f84110c1a1a0402b84cd00ea00145948b2b03d200340e18061038e340c6c180fb20c607e41998d911e2a155c017820b0cce03bc07885ed0819003603b807d1b0e118402b8075000a1dcc158800d017635dc23f8d91050642746ba407f82922e2a03ec07d184a039c018407d808e00140458fef07da23a41fd40419a3e06bc34b403795d2019a018cd8905d639b401b8d8b1b120314025807f1b0a11246c3807d07da14fc68f80d3199e051c528881f1a0612e4273804117160334018404187da01041fd40d39b12034c6c54037806e04a60028ff2806f36240258c93171604ec35a867d08921ab46c3807d1cda361401b8d8d0252207c68184e707a2033468f40378a7a0e1c01b8d1e82773624160883c819b012c649819501da19f433f86ad0d1205c40258c93032a00140e781cd1b1a360c23b8301055a033209cccc7082e36141c7928c81fb00147d48f63252903e634b8c2481eb035c6c740e788da001424440e1808e3092066cd750bb635da053c1cb0d421ab43b98ef702de0ac41c8830d069a0edc6c140a19b220ae46bb400d800a003415b8d9103f2360a025c005009603346c280e11b1602846c684bb014d028607080a11b1646440668d85007a36242108003027612fc663813906ba03d201ece6108e23fac7c781e9007903860a98b8b0142053c68f813f198e13940668d8501c236241d584c51b1a164417640e1800a3d8c2c88d8d1b1e1314215800281af172c18a40a7800610a405340cd8142012c7d140a1896a362c0668d89014236147dd80d38a723632050c4b51b1603346c48421000612fc6638139014103360028df3073a12242be84730b29029e72e8b8a814b10a404fcae90d69025620b8d8481070f64024c315042900de0a28cc6800b001407040218a7a3622002c09f0092347c030809504da362405e80051716037406980411aee309403780cd1b163eec6c2805708b6035c0528153192606d401b823901061a1c16387731b060ae40108d90814b012468f8005171601040698c25019a362c06b8fbb01ba35dc04f85f1012a09b46c480bd014a029c073832b0ec6331c681868d0502363c2bc894b0b060bb44a640e79aee347c6c183e31ee1035e0c78193032e340c64984b5212d03361368d890092028629f8d1e80c3071c0e28d830656331a002c0491a3e028466381c500c2014404f826d1b1202f47dd8d8508b6039c06b8d7701f21a043b78d750442033403a80711b0e)))) (q (q (q (ReplayFast.packedGroup 6 0x18d46e58167254239ac3719077192e17d20b5c06f00e60d1c61a41699112238c1c2886c82cf446c14e885682b3217c6d6882482af01c40398f1302ae2234477906b10e1055e7898ea300e201d403984ef09e2413443d41518e0e09c2096cc2f18de156462e4109a01e1d5c2eb404f809e042446e804f021201d403888eb025a232c807875b029f1d1c2678e1e828f36b441d412d809e0424475807100ea01bc87487f3025a1a4c24888dc825b013c08488eb00ea07bc0968e3711b904b60278109028e23f441d875b0ec23a643838dad10ee0e84096885b24661a7c40a4147809e042441d88eb00e201d427785190eb61d843af8e990e0e1ef46d68877020a216c305864f0b4240e49198814826749ec227410ba0c236b2084c12b00da0d2427181091066235445288c3021616d44388dad0e021d1c744410b8256138c46188a511aa08c447741098256138c1a484cd00e201d4084810b231e22f2085c06d069204ac27180cd0ec21c1c6d681330b6a0dc43ac876b099a01c40a388d1021642220a3c517092201b41a4812b09c603343b087071b5a04cc2da83710d861d6c3a984cd00e201bc2eb92b705d23b2c3f088b7256a4aca084c0cd0eb61d4c4178829021220aa099c0cd0eb61d4c434886d10ca042628b816b256e0ba2066c07100ea403c71b88bc809f013c06681090266444469081470ff21fa411887e0828f143c28687e482670dc444d81330bf6051c46888bd113a0b3405a8808828f04ac266807100de043c2eb86bd0e8e12aa099c83f105620bc118882881770ba403780730176051c6108c270b26154461940bb85d204cc0378073187e164c05d414780de154c2aa8c610b261d22099c07500de3ecc6144109823a14dc2c888570b660bb4068932b00d6236410f83c0819b033469087f2819b20ec02788fd0c7617ec066881502661ea43a081088267167c40a40cd819a096c46540cd80e201bc2eb86b91e2636b405a8876809f01c403780cd1076013c43b8dad0e061c1439f86c11a421fcc2eb88cb0212143473d8814821301d4078404f86e20e8427e88dd02121fcc0bf8ffd009e0dac2c98660821320ec038806f1136232c08791c50bad03360368613021234843e981330ff6033440e814f028e20820a7c07100de01cc17b83570e0a1b040cd81ef0a3d04ce69087d30c2601d476b882f10560bd44144109821234840a78151028a184c76b807100de21a408785d71d5204ca0a8c613028d053e30981450fb6051e1a48304828b36b417987011d3248fa084c61300da34840a281090f9d051676c807100de051c0ce81450d79051e309806d021e2024084c34906ee04220a2c7471d3204ac266806d21ba0c242f584a71096033440441338c260d24182886510d204cc43641439c6e10f40134125a03a1f4a017d0c5024a170401741418c760032057c141028602bc0cc8e2a82870eec5b640af84aa02bc4a441419c36366c12a8bb8827f30bc5a58251188504ee11b8d9c82570d2409541298252010209cce131c4e15646d0413389a247ca095c5910c7104a62b98d2307b9006e30d8373246e0eb491a91cd03ca006c33041219ac62e9a08fc4d5047d04762c880648237177c07fc0150c4903f63028e990f3247d4100862481f711740d940f98bf6079c458864505ba0894383930b054d03d63a6874b0e8a1b0c3d4876b0a8900ae08f802b06b61e0a062d1451e5102d686280c4815b02b405a40f18b3e114a041c601010503be0f1836081db182c5124039816600e2075c5c5074a197a070c2f900920992067c0cf0b2201fc51d40cf947a033c07581bb000614743048a270bf6016451c8a030f920384491854d05da08942bd85a10cf6267c2cf8a1b1b9625fa070c003144e07dc07b8a1b0bf601642a68225014603844bf40eb944e28f451d8045069617fc491854d06d207dc51c8cff0b0600048c48d3704a21f645d640cf947a03ac51d85ff06d228ec02c8a39019e160c08e897e81d749240018a33099e1da482940e7802a3cca032c0650a990386043802718f6151a069c54b200e06b2068d1fb028611cc7a7839d1be63bec34f85af040e0f02067d1fb05ce3d3c6e4808f040e16bc77740cd868a05a2030c1c100c1032e17785f4818f18342c2855a8147028c37e80aa81534cac1f68445017202a405b82d2818b012412b40c38696000205fca77153631d456e40bb834a31c2053cb0112b902962d681f2814325dc4da826b0241027e2c88044812b125c8324093821e0482045c2bd13b101f614f811b00fa000a041c6070c1a2b7203fc54b00b900ce019818880fb01f421984291c1101f64338bb480ef05b40b34067a1324b5a032c1c90b2d01864ce8c8280a32aa40fb89668097182428e848b099e18ec2fc90eb082608fc3d48a651d82071c067875508be0b1464d84c88093009c115822d18f6110c0174041846e000201ec7671e8500de76f8cda80672574203894c8063323c64c824d16bd0086131815080230e14198400d8bf60192002c50f2081000600083eb082e39e46c4847b1b1a001429c8d8a800b00041f58e7924763b940068d1f028a000423d8d8d0252105c6c484570a9e331c0088005009100460948b8b0196364403e8d8700ea35d415f8d31223900166c8800108f636340948b8b0196153c028800d1a3e01f46c38075000a) (ReplayFast.packedGroup 6 0x11c021804f0132217c434901d021e1af43a388c710d90266023804f06e6410404c88451096407408786bd0e8e231c4274047808600143ed83731136011a04cd23709ee4732023c00500ea01bc3f287e90fc23a2424281328087001402187d31b5a1c0402387e5010b053c3f4407b91560022023c00500861f4c0858107245a0022021c02d00860024038806f00e6407433686b91e2636b41aa837f008e20ac41f8067a03a1b0c3ba909f0a2a20bc2678e46808f0024497881c80870024002804f00e201bc3ee88251b5a1c1436085d7033a48bc440402d809e001401687dd004a01c4037889b110202d442f882504ba36b2016c043016a00b2021c0b5000a010a012c00506e6009401680438fb6002c3f48707076100b6004804f00e201cc80e86b90d86390c789877520d621b428e86532456391c08184cf125e21a2012c009000a013c038806f0fba209442f88891b5a1c1438386c10f7e175c32986d3110224bc081400b800a013c03880730fb641ac3ee4009809e225400287f300e2407435c8ea3001200944754009800a1fcc0278895203a1ae4789814710ee1afc39f80050fe601d405a80f110290016004883b001623ac01687610e0e00146d68876800b00240028dcb102900b603880259e962372005c50f0012063c002881500a61922002c0091076002400588eb009e2254002885b00e201d40378073028a21dc5b088fd09de0b7c114875c8017002403880731076002c7af88768017002441d85fb009e2254002885b0e1e067c47e837f0b3e18ec90d4005801220ec004800b102a00240128877009e225400288eb00c606fc47e40258012063c029804f112a0c34038807310f2461416e8225055e02142a689451fe6490a005c04f00122254005811310ed002e1ba80090bf601c403a859f001623ac31e87a90ebe403c7f488ca801709ec1ba806d00e201d4039850f02fe002c58a8b130882164c13a827707320454021807a8017167c13d82f11d62041c0de4009809e002c00440198b3e0032005c06d04dd0026004802d00ce00640238d99001601c403a933d004a018c40c883f11a217ec2cf8e4c808f203c4298833008e0bc44d14063871601c403a84ef1e6238a2012c07110ba1ff442585190b3e0092023c853071623ba00cc0670016185c17c8063003202648f88046813301d40378099068e312a04cc00b01320dd499d409980e201d404c801900160be430b91f100c6019c023c4a1243100660058047001201c403a806f003205ec1a38d0d1806164c7a680b880c74cf4005404780160024033834705f20dd41b6806300ea01bc0398db3186a14cc0d18db7008e01cc0378c351e9a0472033c41f001500b60058375005a204c446402d915621140048801001601c403a8825267a2204807875b1d3248ca005c067005a0d1c038807500de312c0058d0c81330d1c6864067805a0264038807500de0ee403380b710f6210c1c5809a816f02640168067077201c403a806f016e21741c0809a816f02640168067077201c403a806f070a026e688800b18ad019e038885f113221143c687070f7e1b4c444402d81de026400480e5001201c4039802d100204b442f402d813200b45b5807100e6019c04d83b910860e2c683409b80e201cc04d40678a2a01c40398e25070a181c30586091a0e0ee40f583bd05aa3414680831f106a32ca016c073005a019c05b806f001630f20b1c3471b6d04b67af882480cf00b4033843505d104764c48db4820721141c2884281cb206443d807100e63d7c41f40678a9e00b405b80990f96019c07288e300161d2420388b681cb01c4039851d0c0e21b481d888880cf00b405b80990a9e1f2c005806f00e61d242ac8c2100ce3cfc61b406782d6193444c887b07022172016c0b700ce11b40048593005a173c6f98b81073a122477d827923622e7406f80291026185c31581a915dd00b623681fd01ca00b417081790371019e05b80090b26080c2e685d104f200a4016806726923a749768b81035242cc30b862b0c5a04dc0b140b7816e03be2c9811c817317441018f50816f165c03880731a1611e434c807100e606bc67b853d1ec2342204cc4ed0c260264815409b868e341204cd20d0012026432e85968133496c30985931d4e07ac16d8816801706ac99d400982ce18d46e5816f016e1b8c004909f23ee4cb407781030cb1002605c8167016e1b8c037807500e630ec6e5800918ae42b42d4400980ea02dc03781670012319c31a8dcb02de05c4631400982ce01bc03a80b71b961b8c2928c570c6a06345fc816f18c605a42628c5b212201bc03a800b0012026404d854f0ae230a41888fe3047502e631a8dcb02ce02dc0b787ad00de01d405c86e3031a2fe463191b518ae04b423e81a518b504b603a806f18c605c463340b782de372c31a816700de064c05c80b724b611e423a83bd033206540c69077170217d430b861502e60ba471c817d0259069626281688333059c34c816f1b960dec8fb81991e920aaa0ccc06f02ce01cc620816f23ee30f46e5863502e230da0cac16f23ee372c31a816700e201bc6068c0f02e230120c9c635224d05f60b4806f02e231842628bfa82e701bc62c8c5517ee1314471851911a905c632681690a2e23ba0b7c63502ce01c4037807302de07940f586e31802164c753852c82df)) (q (ReplayFast.packedGroup 6 0x8c004c00b0f2e0014016803d0c0a18942c388b7000a00240058797007a18143128587004a1ee438a91ab006a168481c8804807b00b4005879700ce2172016c00500161e5c3e6816505d1009600587970e2a1bdc0028009004a00b443d884310420bc43e68f2f21e20ba2016c00b0f2e1bdc002800900e600b4302924f10f2094c312402d80161e5c002803d005a189201ec81d00e601c41009184804b002c3cb8005004a3ccc2bf807100e6002400285ff207616840058715007900960058797000a00244218f330afe1ee48d585a10e2a16542cb8cdd07da468c012921d0fb500960058797000a38fc266806d023221a48fc88648047039c01180fe80370fdc097400b8036002c002806100c5006e372801b0132002c37580050ff647d4183811b0ff9008e30188e280170094011800b0d76002499e8124804b0094011c0230dfe36b4004800500161e543a7879d0ef61d6437583c300da01c403a803f0ffe006c185830723ea041c2f485eb05de210c00a886d00ba0fe411581d50bea41c430d82e90f3621ec27988710a1a40cc2f7854b1dca13344328ecb018e069c0d0403f8dca0014071809880470124002800b00ba001437586e500da0894026830b060e47d408382ef07ee013c04d88051016136401f808d012203542888375088e06f40c880230f6100fe00280150a9601d4037807b18ca31b46298e6d178a02ec192803e81371b9404c404f81321ff2024c6eb008f095c112830705de02d413240258dfe00240388073104241ac3b28355107e20741bf8b6880171e8438d80050136002c02e807500e21d6480786ff0dd61b9435d800900de089404c880f0ff647d46d685d706161ff43ff873d0f9d002e00582250dfe1bac35d8047004a47d46d6804f1b96210a012c7590dfe00240368073103a009471d80491041011e02387590dfe0024036807100e60094116822b01c21274410906b107e0d5c30d80ca808f026c03886ff0dd61aec0378dad0bae0c1c17780050c4201b4116822b01c2011c3ed86f91616011204dc6ff0dd61b94002806d00ba089404c8809105647d46d6884b01c221a204cc06f00e60a42033c0050bfe039c04c402d8c06213a004c02d000a019c07380091c8222da033c005013618142ff8066813700b404cc0050c4a1f342bf836905d1002615d8008810b0d0c18d407b80ea01bc0398c650b2630fa033c02d000a01b442e849900c71f34174402d805a0022023c7590dfe01c403a802500c636b402340638eb21bfc4348dad004900b6016810500c602d43cb875900f6001402e822500cd01ee03880751ada20ca033c7590dd601c403a91f510a646b42784063800a1884021911100e201bc03990fd00c60fb403387b109f23002033c063000a017413b90090a8d018e0028621008643f409385950b361b8c2d985b11e4e05dc2e381d91939013e038806f0fae175c4254043824e0112016c7970eb21aec038807500de010c027882100c60ddc15d887b09de21c4690889b0059018e002805d0ffe1b940378073044a0a42027c79700860aec00287970dfe36b431f87590d761e642fb807100ea01bc039883f09de20cc69087d303360d540f7837f0d3e37343fd402d805a21a2023d00f10e1009603880750049010e37f807100e6010c40e81111041010e37f8dad0dd6001442180e323e900b62eb87da804b20ac807883280370894005c05d00090026002805d044a002c3cb88250012135c4444009800a2dc4004400b800a0174112806f00e61b9437586ff00160a44400400b800a0174112806d104a05648fa80e110890026314801510890016002804f104a01ec422800b100201bc039923304521bbc3738290800b002c00d87fb000a002c00d901d0d7a1d1c00480250ffa24bc404917d10150096002901d0d7a3a6400487ef23e9006e002807100de006c0cd86c10e323d1200dc1f7000b0024002801b11561f5a00dc0050fa6013c3ee800b0f9e0bc4037807305be08a404e400b8016002400d84e30b22458a00dc02d000a013c038807500de006c41988250fa620ac24681f70d25006e012800b005a013c023801b00c6043c021810b10e1011e012802d009e011c031c8c3110203343ab901c808f01c403785d700861af44298e991021010e038807500de0422012c02d000a01c403a87eb0fca403c042875a801700b40048005009e01c403a807300861f743fc87eb004a13bc28c80630ec21f5c383800b05f209cc81881f102c5010e027802d00e201d4037804311de22640fb86930922238a021c02d00e201d40278043203a1ae475184ef1066055c35e8e99005a0014036821d044a47d40708852808700b4027807100ea209444684ef0ec21c1c6d692dd10bd00b60168047107e011c0218009000a013c3e98821104a0dcc80e81f711361b044158719208a019a023c043009e01c403780470132026c42f8373113622042eb810f0e49026e023800901360264021804f00e201d480e81f70d7a1b0c3608e990eea1c6486e91f510220f341e48107044a0b741bf909f0a2a391c266903310d20dcc82082af09ee13d47418cfc81370264023802d0012013c44c901d0d7a3a6486e8811020e48b44684099805a0264021887b06e6013c44c8047203a226c35e88d10e8e043c46388e28133002402180990a1a410449788428133) (ReplayFast.packedGroup 6 0x164401385cf000e4a1c1c4859b00d600bc0958009a59e0022017c4e311b1009e00f8087001e153466e801b004e191c150802f006e01e403a8039093a0404281849f0c2617bc03540758baa01d42a64037805e007c2a6802705421754323801b19ba021c01b80759caa0a6a01bc0b3143d00be00f82ec804f22ac017802700ea006c00f8cdd0a9a025446c8e8707f61f5430983a30baa423c2cd402f804e01d42898648804f192400f84b31d3e01d42a68cdd003600dc25b80870fbe007c007889b07ee128c13d802f22de03a4847829d0baa121c1a0401ba082009c286801a80eb372c00f8cdd250e01d403d861310c101ee00f8075250e204c03d801f010e3a7c3ef800f077214b466e854d006e3a1c7d1911b211e17546f9813700fa096450e84cf015d01ee00f928700ea153466e8087037600dc1fd87df0faa18bc88d908f042901d69208ef4804f007c013406789aa3b2a027c04f000629ac3a89066809f138408b86d51266147449c40418c0e4b7c4cf401f8a96007a008c02b0f2a390c363801113d9007e2c8858b001e017404b8041003e0dec7f480450c6a49dc8c884e50c3616ec113833b01d6090c46485690b8e449409c865f06fe013c28a8a8d13fa000c5348ab100ce105402f404f92123a1c18c8ab4803f01040278b690b16164402e80970afe003c00f896715522b1c56e84d5011a1b5200fc00f0b2201742c5809700ea023c03d8085090a07dc02d83c9003e4642047c00f0b220174048808f04ae04f2048c05d0b22003c54d838504ae29da047c5910b16017404b857f09aa1474757808d8eda1cbc71a407580ba25344a0895d090a13540a6821d05c9013e007859100ba0dfc03a807b009e259c4ae848509aa0532027c00f0b2201741bf807500f602140fb804e810b2aa43d58a9b090a0532027c00f0b2201741bf807500f6013c2c580970792007e38c87710e26390c007808515ba283436a880d003e02fc266921f15a9021638c877109aa3d0203dca8d129a2b1c00181f7255901d60278041075a186c862920d0b5e0a2440f865e809f010403a858b24ee45c42c884e523221e142dd861b218a48342d783ed07ae197c3858569009e1e0203ac59109ca01040078785043a42b47f980ad25f61e02020c591001e0d2c2c5807b0b22017404b807511920104125407b863a091c6918e1080eb01742c8858b0002025c11b80d714761214090400f810a0b9c03a85d100f63d3c1bb86490686003a042c2e700ea16c42e8407580ea021403dc08d01a101d603a809f0a9601ea046c54b00ea027c2c880d3011e08747774083819e274203ace7b010617741d0807481070b9c85c82bb0316034203dc697035901d67a782e707b6018c0db80d90a9606b201ec8e9000d009e1398cee803b009c01e8a93003a01d4514803d15260d2c3e3804080eb009c01e8a93000e00740138a9500561e5c37589eb044e084c52b4027952e01d40138a95007a2a4c3e6879f0ee2009c54a92671d5e2a12013c027152e01d628e8a90804f009c4558a28804f215c11289eb0e6e164454b863b007a2a4c18682f1046e47d408686f306fe2874322806b004e1fd2039c06b02ed00f64f580a5152a474c112805524ce2dc4514401d8a9e2a144418591089a007494390911452120c548401d96f20c8a004d0831b91001e2d7801d024e0f5c15d800921d2483410680071d2600a41109023213600f48a881d70cb61e0a01ec3d507a6201c25b815e803b002490683ed041a0b8c01e8365003900f6106920d000e4154168850d03ae00f47e7400980e600240938063041a01d485c92770e2101d61ce8af080e743142d7844d09c9002617190c50b5e11341a5820d093238e4000920d0f9601cc04b9191001101ce86285af089a464410690c509320b8c71c8621069600040398f1b117101ce2d78dc107ae09445d4405580ba18742c58cdd225e10d40ee8575218a01ac10c8329093d012e0158797002a17dc3bf84c30c7a015a015c0150c5218848c880150c52012c7eb8b61099a03fc30085fd03a2048c02a88e9005640ca025c0150c523ccc9234005800a012a038c96d02964bbc4c6403f8076085200fc257038240e40df8225012e168456e8083007e291c8fa86e91c8602d400f403f84ae08ac1168dcb12ba06fc46f82f9007e2b7436782f9038204142b7802d153501be52384d5147501b631d910323ce0a4a034c1511f6d019e453826f157d018e2d7806480af2b040318ae30b0e015c31487970dd6019c034822523ea284a034c06300ba2b8a033c06315c601740318ae30b0e015c31487970dd6284c1128f2914fa29343cf8771020a2a8c02286d512c5018e0528ae10b224a1c5018a4d15ae1f24241405789aa2b5a01dcff300ae037c01d8e6d1be9015e6f88ff301be37e406d8d3700ae14fc6fe4057800a3fcc03480df1bf2116c02b80db1a6e03746e280bd0076314c0a4815319c232840e2853d1c02019c031900301820f0c1e2830d0d0e37a43b98dd70572380a033cdc518a609ec1428db91eae35a2031c03b02a6314c84586c91941013e29482b4807f09cc0c1905e807b1924106920d06b2001a01ac107077d00b6818827306fe0f2c1f940258c760cb2011c91b010225da005c5fb015500262c68dec800b01b4002800b0f2e002407f860105d21264002800b0f2e))) (q (q (ReplayFast.packedGroup 6 0x13600089408097000449b40498002259a023c001137900ee00089768073000448d402f80022572015c0011255005600089568023125c01040078a3a004a000c063005e006c039801100020174112800700561e5c3758f290f3e1dc43ca874f005e000c18385eb009e003c0098a5f0a3a019a008c00100ba0894003802b0f2e1bac794879f0ee200bc0fa8073001e013c52d4001805e003c01790c50002007c2a680e1005e007c0008015007208cc00889de8073168403240158002005403981f5142e18044fa891d03ee22441bf802f003e00ac3cb87590e8a0164507802109ae387c2908a090a2a01ac3544001800207d402e8cff005e00ec01c807313b6285c459800f13e900ee00d802e807307d431089e7139a01e4061400183ea017467f802f0c4200e400d8000807300e401081f5005e00ec48c835313ad00e60fa88a9005e02d401c803b1232003c00f806513e21684393403b8f9a235c3d0890f0e36003c39c89ce807300bc05a81f500ba33fc3108001939a0004007834a805f00e4017807303ea3f2c3cf87710006138401d897923d63aba01dc00703ea000c01c802f00e63f2c3cf87710f2e4c04270891d0b3e022436a804b0092282426089f4807300bc0fa85f70b0625d448c805d00e608940238a16805f001c017822900561e5c37583070bca1e642fb8dcc805f07d4017805d00724a2402e4039844a07d40398fcb0f2e1bac18581071dc643140018007083601a414684970a1a01342a58f570b3601ac2cb844100720c847e0813100ea00ec16440699dc61ec41fc8f5680c718840424059941e050c48e89e71082283a02bc503004101560eb8020809317dc3bf84c31b51011e31d80a2807f05d4584403d890a000a009c02711162a6c2fb89ed000e00ac3cb86eb00ba0894794830714b217942db80e11335002601e8044800f1884003805d009a152c1fd88d90b2a166c89787c51dc6003c14a834b007d001e03f83cf008e004c003817719ba01ac7ab916f0a1a002440391111dde3722004c177001201aa023c621001e007c1a580730a9a0f3c00d87c7077201ac2cd8295007f00fc00185850006161c04b403999be078c2824021804e01641678027004200e4550802113de01cc02b805d00060894270904b16e21e5c3ca8a2d0dd61d3c1838a9900aa49142f58ecb153d00e60398047007229ec001804900e6015c4b081f700c60f243898e432579018e039802106fe489c11e824e8093015c4b081f70cc62b5426a8260808f00e40398057008e24d40fb800309c20fc43cf8771230229d2023c07300ae0124331800307e21e5c3cf86eb0ee2011c27086d5120e0b344ad4049922e07dc01c89e100922754039805724ae13aa024c02b002a2d843d080570e361e4c1e6837f047a0b7c4b940398072245c50881f7069a018c02b87b701da00544ea403985e601241128f290dd61c5401c8f290dd61c543748e43069a018c02b80f307f900e64b081f70e721bb402b837f070200e4815404980ba2584024805980e6015a024c1f701ee2b5201cc61b149500860078039004e008408290c501520172010c0390576012401c8a1100b229ec02b834301920dfc56a802100d101660248ae70071012601c818714f6270c5088229049e22c201cc0490072009c525800f1386093c0038a73001900e602480270cc601e402b805d044a003c01c8b7109c2000a01cc9270072260a024c0270cc6003c4b9807900ae245c01cc0030c761214881402d884a000a012c54f0251000e01380250bee0164016802b0f323734012802d00561e8438d801500e60114001896d13fe244400789e903ee1ce43c9824513b9000e0398045004a00b401587970dd6005401c89af120201741128071020a265c3668002807301cc0228025005a00ac3cb86eb001e007c2a682251e52000c024803914a901260168025005601243cb403982961d4434d402d804a01cc0228083005a0174112806d078601f417880fd23ea1c5c37486f300721bd43d0801b051e3cba03ec073010601144b689ff1222006c0fb80ed13b901b6016806d13d2003c4b6406d804a0174112802d00e6020c30280fd16de1eec2bf806d001e006c547828f21ce0192036c57f06d200ba016c02500e6011413d8073010617dc02c805d044a00b403680fd1b9901b64ff806d122100b62bf8b6f13fe08bc2614025810e0234012839b0586021c046802500fa061a012ca8d011e25340128087011a0be403e8abf044e0704563856f0a3200b2012c9ad151a023c01289fc811f02340438b610089023651d808700b2006c4d6801913f9021e04389ad14d201f455f89fd001e2a34042894d02da07dc5d98073158d021e53489fd04f601f455f8007158e01144a68229264a05b4374887525be461203ec9fd00fa0216039804480fb021451d807d135a17ec02c859f1ce20bc491f89ac810b25342fd807d135a08a40428a8d010e04d4534408780fa26b402c87c32029021603e89ad004b001c1148ac7129a17ec012407d93fa18d405a8a6905e6253400f8063001e1534546813d03ee0bf2031c007003e018a03dc4b309c901e6007800680eb00ec4314073800e007c0df8062807325fc480921d135d00be2c185871355009e01785912492009c94540378c764a5a017c591250e164401780272692001c9668072805f) (ReplayFast.packedGroup 6 0xe1404a401d8c1203348bf80ce8033002c03a808d00f213ac0274017807a02d200ac00b00b202241c28086802303340a6400f8c7602d405391008017002c002800f0ca9002e0078005010a0fdc20d800b020e01cc06f80971e4a004404880470452167c1df401181720334008803b00ea003401e85410ed61db43758753229e0c22008c59f0552000401e8b0315160162005c073000a037c04b8017013e00641fb841b004a032400880d522220fe400a8fdb02ba0d0c30f87c70bea06240198021017210f4048800b008d005600290fd012e007402a801500463fe401580291cae0e741d3815e8057307457e8c4901560344006401d8f463d8c72e801d005231240168c4c8053029c05c803d1bd500765a3801d17490096012800500e609f4069801707ee106c04f809721fa008c1a180970f8e00a46358c2f046e01ba014c0a7005602e409d4025800a01cc13e80d3002e00641fb841b013e025c87e807b095a008c0ae834302b6187c24a8fdb006200cc09f81970481008e6f78c51003b02e405340198a96005e2a68017000a01cc04283f907ee40241fa8f57003205dc2cb85b100d602c466f805503c6061200cc371222200a406440158022015a006c51d008d00160428015000a00341a18015001e01cc011801d0032020c073807e803b018c04c80908033231c267874d08261bcc31d85e500b248fc03a400d802a003c0028073015e03741a1808b0c7600540078023001a0064048848b01c9001601a8037000a08948b480730046007401a8037002a0dc4007810500ce00941e78096806b00dc0028225002a003c039802306f2402402180a5040a0f7c1f2839f006a1fc201bc0150082001400a800f007601cc02c9169004601149958039087a1e3c39f80f0800b01cc01b80590106008c0268087000a0242026c015006e0106039805922d2008c1b88ff704ce024201bc015001e01cc011804d0452036c03a863b006e02bc93e8040806f0054007807300ea45a4011809f008e22bc01b404d810a00540078b2322d2008c36283bf1d3201340579233020a02b2026c0231162038a002c5f90009007605286450de603aa00ac073003a00540429169004600e40fb80e0802b021400e8073009a008c00a8093009200bc10b859c802b019400a80ef01350136026801d22d201cc01180a100ba0194029801480bb0c3404980e90091013600e9169004601740268073003602943bf87b900ee01b2026c08500ba013400e405d80e6006c052801d22d2008c032805d013a017c05b401d80e601c431d801d0046004c245818080bf01cc03283850046017a002c161000901de04a922b0009014e31d877f00a5018e31d806880a71c54451404d80460304861807300360294060802301ba043c1c2805301f101060398075000a011a011c0230b3e01cc03a807d0c82190c05f80c3011a02bc020804722ee231c28e804f01ea041405d40418046167c05f80c3015e01f40318155008d008e039800f0036008c02080770179010607b8225009a01040c78073001e006c05f82f3060e1bc4375874b0e2a03b48be873900c90136020818f001e007405f80a302aa004a020c00f0046010403b804c808303dc03982250152012405f80611d66010404b40a9804601de0658e4e8047003c00d802300e601b428c805d0152025420a8eba804701cc0118065017e01dc0428048804703cc00d809d004602fa079c0f3017d03de00f854c81e703ec0118385010a0132011c01f0046018404b40bd8096006c04a806d011e01740fb80bc81df159c03f40ed812a00bc04d80690e1a004a05ec0bd017d03ae79480e30615026693e809881d3001401740e780fa05040324067811601cc033863b009e07fc74c80e70615037606e806481bf18f405280c9222100ae06f802a805300a417f8e8504320d9c40d40e78452013a072c083017e3fdc85d40e38096043c02e40e180b202447fb8260816311e405840df8102013a06ec059021e012206dc083045201f2010c057004204043f340578192015a06cc5fb007200040fb8af281af033414540d58022032425c40d38a32145c0344019810601fc00c807c81a308a42cf8059000218ec01e9100819f14740668e46800710e400140cd89aa000a010c5090041032e2878020819314340104043804e010a061c0730185031e0138008813f01cc04f40c3804e0112060c0730167006c0609169017e003c04480b301210306007808700b20224004803903ee031a05fc0c1017e022403980590036030c0fb8087018f03dc04840c380e6011401c40c1801e02fe2cf803a817b043c18740bb811a07dc03c40b9880e000a05bc01d1e46005205ac11f000502ce02c80870c1214746514023901a2ddc3dc40018002008a045c001011501be000806e814f000405340a180020282057c00104d500ce000803280a3000402840ad80020af204bc001012d02ae0008222815300044a940a580022482029c00100a5028e0008d12813b000498e409b80022b2a04cc001148d02560008a7681230004506408f80022972046c0011215022600089f2810f00044f240838002281a03fc001148101f600089b480f300044d040758002272a038c001155101b60008a8280d3000456e40678002294a032c00115a5018e000899280bb0004538405980022862027c001130d)) (q (ReplayFast.packedGroup 3 0x192c059801b0012008404a81f725d5002600080030c9602cc05c80090dd60c1c28e85eb00390026001876b019d000e00280090016000401e8073003601c4034805100da03342a4805b0ed600543758f29044a03da000c00b000202242fd80790026167c039801700e1000604290fd00e6002c0008059004601d40348051009217ec066803d010200fc1524001810a43f40058003017e0244000803d002e03642438b068007021403985fb007a003c2cf8047011a003401280cd01ae053400c876d0ada16841bf82d90e5e1d4c3bc8595012e01ac05c857f05ae09440014025808e033c046402380e6167c03a402180d2) (q (ReplayFast.packedGroup 1 0xc32580b30036001400f80c70a9a01841128097000e0024017804b007a0e14008400780160004001801b0f56001c047803d018a1502004c0010006) (ReplayFast.packedGroup 0 0x270002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30447 : (runProg 6 (evenMask 217) (s30447,get4 s30447 0) p30447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h48 h64 h76 h84 h90 h98 h100 h102 h107 h114 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u48 (R u38 Z2362 38) 48) 62)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30447 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4203,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z790 76),(R (R Z5373 u90 90) u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1768,Z6920,Z1768,Z1768⟩,⟨(R u57 Z3020 57),(R Z7766 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u38 Z267 38),Z4431,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1082,Z5580,Z1082,Z1082⟩,⟨Z2030,Z7069,Z2030,Z2030⟩,Z3353⟩,⟨⟨(R u65 Z430 65),(R Z4925 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z6067,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2339,Z7320,Z2339,Z2339⟩,Z3593⟩,⟨⟨Z641,Z5212,Z641,Z641⟩,⟨Z1554,Z6789,Z1554,Z1554⟩,⟨Z2674,Z7585,Z2674,Z2674⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4259 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),Z5423,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1823,Z6959,Z1823,Z1823⟩,⟨Z3071,Z7838,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4480 u100 100) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1113,Z5630,Z1113,Z1113⟩,⟨(R Z2131 u107 107),(R Z7135 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3422⟩,⟨⟨(R Z491 u90 90),Z4953,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1374,Z6347,Z1374,Z1374⟩,⟨(R u48 Z2409 48),Z7416,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3644⟩,⟨⟨Z679,Z5245,Z679,Z679⟩,⟨Z1583,Z6836,Z1583,Z1583⟩,⟨Z2825,Z7623,Z2825,Z2825⟩,Z3864⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4314,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z964 u84 84),Z5471,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u117 Z1911 117),Z6981,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u7 Z336 7),Z4558,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R Z5686 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2200,(R Z7205 u28 28),Z2200,Z2200⟩,Z3456⟩,⟨⟨(R u76 Z577 76),Z4989,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1393,Z6716,Z1393,Z1393⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z7472,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,Z3677⟩,⟨⟨Z705,Z5287,Z705,Z705⟩,⟨Z1605,Z6874,Z1605,Z1605⟩,⟨(R u117 Z2865 117),(R Z7693 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3899⟩⟩,⟨⟨⟨Z141,(R Z4373 u100 100),Z141,Z141⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5522 u100 100),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u7 Z1990 7),Z7021,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z368 71),(R Z4618 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 Z1212 120),Z5831,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u48 Z2259 48),(R Z7255 u28 28),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3524⟩,⟨⟨(R u76 Z594 76),Z5034,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1485,Z6746,Z1485,Z1485⟩,⟨Z2638,(R Z7524 u28 28),Z2638,Z2638⟩,Z3741⟩,⟨⟨(R u71 Z742 71),(R Z5332 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1656 u128 128),Z6894,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u57 Z2942 57),(R Z7735 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4075 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4215,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z808 u112 112),(R Z5381 u90 90),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1776,Z6926,Z1776,Z1776⟩,⟨(R u57 Z3030 57),Z7780,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z294,(R Z4435 u107 107),Z294,Z294⟩,⟨Z1095,(R Z5590 u100 100),Z1095,Z1095⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z7084,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,Z3373⟩,⟨⟨Z446,Z4932,Z446,Z446⟩,⟨(R (R Z1311 u28 28) u30 30),Z6087,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2346 u125 125),Z7338,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3609⟩,⟨⟨Z649,Z5221,Z649,Z649⟩,⟨Z1559,Z6802,Z1559,Z1559⟩,⟨(R (R Z2687 u50 50) u56 56),(R Z7592 u28 28),(R (R Z2687 u50 50) u56 56),(R (R Z2687 u50 50) u56 56)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4267 u90 90) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z875 20),Z5433,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1827,Z6965,Z1827,Z1827⟩,⟨(R (R Z3097 u28 28) u64 64),Z7846,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4494 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1125 u118 118),Z5652,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2161 u34 34) u46 46),Z7156,(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,Z3428⟩,⟨⟨Z512,Z4961,Z512,Z512⟩,⟨Z1378,(R Z6409 u28 28),Z1378,Z1378⟩,⟨Z2441,Z7421,Z2441,Z2441⟩,Z3651⟩,⟨⟨Z684,(R Z5250 u100 100),Z684,Z684⟩,⟨Z1589,(R Z6844 u28 28),Z1589,Z1589⟩,⟨(R Z2850 u56 56),Z7628,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4330,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,(R Z5480 u107 107),Z969,Z969⟩,⟨(R u38 Z1928 38),(R Z6994 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z340 7),Z4582,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R Z5753 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2212,Z7220,Z2212,Z2212⟩,Z3470⟩,⟨⟨(R u76 Z581 76),(R Z4994 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u76 Z1439 76),Z6726,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z7486,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,Z3712⟩,⟨⟨(R u7 Z714 7),Z5306,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6879,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2914 120),Z7703,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4383,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1047 u53 53),(R Z5530 u100 100),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1996 7),Z7029,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3319⟩,⟨⟨Z387,Z4642,Z387,Z387⟩,⟨(R u120 Z1224 120),Z5971,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2310,Z7263,Z2310,Z2310⟩,Z3563⟩,⟨⟨(R u76 Z598 76),(R Z5193 u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1496 u125 125),Z6757,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2647,(R Z7529 u28 28),Z2647,Z2647⟩,Z3758⟩,⟨⟨(R u71 Z749 71),(R (R Z5340 u90 90) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1675 1),Z6898,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2946 57),(R Z7739 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4234,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z5395 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,Z6932,Z1788,Z1788⟩,⟨(R u57 Z3034 57),Z7794,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4451,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1101 u30 30),(R Z5608 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2095 57),Z7096,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3384⟩,⟨⟨Z460,(R (R Z4940 u90 90) u100 100),Z460,Z460⟩,⟨Z1358,Z6155,Z1358,Z1358⟩,⟨(R u126 Z2393 126),Z7364,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3613⟩,⟨⟨Z653,Z5230,Z653,Z653⟩,⟨Z1564,Z6813,Z1564,Z1564⟩,⟨(R u120 (R u114 Z2703 114) 120),(R Z7596 u28 28),(R u120 (R u114 Z2703 114) 120),(R u120 (R u114 Z2703 114) 120)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4282 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,Z5441,Z917,Z917⟩,⟨Z1837,Z6969,Z1837,Z1837⟩,Z3117⟩,⟨⟨(R u71 Z328 71),(R Z4507 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,(R Z5670 u100 100),Z1129,Z1129⟩,⟨(R u98 Z2171 98),Z7168,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3445⟩,⟨⟨Z519,(R Z4967 u100 100),Z519,Z519⟩,⟨Z1385,(R Z6551 u28 28),Z1385,Z1385⟩,⟨(R (R Z2450 u107 107) u112 112),Z7442,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,Z3656⟩,⟨⟨Z693,(R Z5268 u107 107),Z693,Z693⟩,⟨Z1595,Z6852,Z1595,Z1595⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7641,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4338,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z976 20),Z5502,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z6998 u28 28),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z344 7),Z4587,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),Z5782,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2244,Z7225,Z2244,Z2244⟩,Z3501⟩,⟨⟨(R u76 Z586 76),(R Z5012 u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1469 u30 30),Z6733,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2619,Z7497,Z2619,Z2619⟩,Z3718⟩,⟨⟨(R u7 Z722 7),(R (R Z5315 u90 90) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1635,Z6885,Z1635,Z1635⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7716,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4391,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1056 117),Z5549,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2012 71),Z7036,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3326⟩,⟨⟨(R u1 Z396 1),Z4702,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1239 57),Z6039,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2320 u46 46),Z7288,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3569⟩,⟨⟨Z621,(R (R Z5199 u90 90) u107 107),Z621,Z621⟩,⟨(R u126 Z1530 126),Z6764,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2658,Z7559,Z2658,Z2658⟩,Z3762⟩,⟨⟨(R u48 Z762 48),(R Z5347 u90 90),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u65 Z1698 65),Z6905,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2957 121),(R Z7752 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4251,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R Z5417 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1814 u100 100),Z6942,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z3055 121),Z7827,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4467,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,(R Z5617 u107 107),Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z7104,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3390⟩,⟨⟨Z473,(R Z4947 u90 90),Z473,Z473⟩,⟨Z1368,Z6299,Z1368,Z1368⟩,⟨(R u48 Z2404 48),Z7406,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3618⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5237,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1579,Z6830,Z1579,Z1579⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7613,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4306 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z928,(R Z5449 u100 100),Z928,Z928⟩,⟨Z1843,Z6975,Z1843,Z1843⟩,(R (R Z3123 u122 122) u128 128)⟩,⟨⟨(R u71 Z332 71),(R Z4512 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R (R Z5678 u100 100) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2185 u122 122),Z7200,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3451⟩,⟨⟨(R u76 Z573 76),Z4978,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1389,Z6675,Z1389,Z1389⟩,⟨(R u48 Z2459 48),Z7456,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3670⟩,⟨⟨Z701,(R Z5277 u107 107),Z701,Z701⟩,⟨Z1601,Z6865,Z1601,Z1601⟩,⟨(R u120 Z2859 120),(R Z7650 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4362,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z983 20),(R Z5512 u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1981 7),Z7006,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3255⟩,⟨⟨(R u71 Z364 71),(R Z4603 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),(R Z5809 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2250,Z7246,Z2250,Z2250⟩,Z3517⟩,⟨⟨(R u76 Z590 76),Z5020,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1475,Z6741,Z1475,Z1475⟩,⟨Z2632,Z7517,Z2632,Z2632⟩,Z3735⟩,⟨⟨(R u71 Z733 71),(R Z5325 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1646,Z6889,Z1646,Z1646⟩,⟨(R u57 Z2938 57),Z7727,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4066⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4418,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,(R Z5558 u107 107),Z1070,Z1070⟩,⟨(R u71 Z2019 71),(R Z7058 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3339⟩,⟨⟨(R u65 Z421 65),Z4707,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),Z6051,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2330,(R Z7297 u28 28),Z2330,Z2330⟩,Z3575⟩,⟨⟨Z629,(R Z5207 u90 90),Z629,Z629⟩,⟨(R u126 Z1542 126),Z6782,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2663 u113 113),Z7579,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3787⟩,⟨⟨(R u48 Z778 48),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u114 (R u98 Z1758 98) 114),Z6911,(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7761 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4206 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z795 76),(R Z5374 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1770,(R Z6922 u28 28),Z1770,Z1770⟩,⟨(R u57 Z3021 57),(R Z7768 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z268,Z4432,Z268,Z268⟩,⟨Z1086,Z5586,Z1086,Z1086⟩,⟨(R u48 Z2035 48),(R Z7072 u28 28),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3355⟩,⟨⟨(R u65 Z431 65),Z4927,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1282 u90 90),Z6073,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2342 u125 125),(R Z7322 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3594⟩,⟨⟨Z644,Z5214,Z644,Z644⟩,⟨Z1555,Z6791,Z1555,Z1555⟩,⟨(R u20 Z2675 20),(R Z7588 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4262 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z859 u113 113),Z5426,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1824,Z6960,Z1824,Z1824⟩,⟨(R Z3092 u64 64),Z7843,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4482 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,Z5631,Z1114,Z1114⟩,⟨Z2136,Z7153,Z2136,Z2136⟩,Z3424⟩,⟨⟨Z493,(R Z4954 u100 100),Z493,Z493⟩,⟨Z1375,(R Z6363 u28 28),Z1375,Z1375⟩,⟨(R u48 Z2411 48),Z7418,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3645⟩,⟨⟨Z680,Z5246,Z680,Z680⟩,⟨Z1585,(R Z6839 u28 28),Z1585,Z1585⟩,⟨Z2842,Z7624,Z2842,Z2842⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4315,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),Z5472,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1914 117),Z6989,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u62 Z3188 62)⟩,⟨⟨(R u7 Z337 7),Z4559,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R Z5700 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2204,Z7210,Z2204,Z2204⟩,Z3458⟩,⟨⟨(R u76 Z578 76),Z4990,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u76 Z1426 76),Z6718,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z7481,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,Z3707⟩,⟨⟨(R u7 Z707 7),Z5290,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,Z6875,Z1606,Z1606⟩,⟨(R u117 Z2866 117),(R Z7694 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z3919⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4374 u100 100),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1023,(R (R Z5523 u100 100) u107 107),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z7024,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z369 71),(R Z4619 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 Z1217 120),Z5837,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u76 Z2284 76),Z7258,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3525⟩,⟨⟨(R u76 Z595 76),Z5035,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1487,Z6750,Z1487,Z1487⟩,⟨Z2644,(R Z7526 u28 28),Z2644,Z2644⟩,Z3754⟩,⟨⟨(R u71 Z745 71),(R Z5335 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1657 u128 128),Z6895,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 Z2943 57),(R Z7736 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4219 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z811,(R (R Z5382 u90 90) u107 107),Z811,Z811⟩,⟨Z1779,Z6928,Z1779,Z1779⟩,⟨(R u57 Z3031 57),Z7788,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4436 u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1097 u30 30),(R Z5593 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2086 57),Z7088,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3375⟩,⟨⟨Z450,Z4935,Z450,Z450⟩,⟨(R (R Z1314 u28 28) u30 30),Z6091,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2347 u125 125),Z7340,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3610⟩,⟨⟨Z650,Z5222,Z650,Z650⟩,⟨Z1560,(R Z6808 u28 28),Z1560,Z1560⟩,⟨(R u120 (R u114 Z2693 114) 120),(R Z7593 u28 28),(R u120 (R u114 Z2693 114) 120),(R u120 (R u114 Z2693 114) 120)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4275 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z897 114),(R Z5434 u107 107),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1828,Z6966,Z1828,Z1828⟩,⟨Z3105,Z7849,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z324 71),(R Z4495 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1126 u118 118),(R (R Z5663 u100 100) u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2162 u34 34) u46 46),Z7163,(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,Z3430⟩,⟨⟨(R Z514 u12 12),Z4964,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1379,(R Z6411 u28 28),Z1379,Z1379⟩,⟨Z2443,(R Z7424 u28 28),Z2443,Z2443⟩,Z3652⟩,⟨⟨Z686,(R Z5253 u100 100),Z686,Z686⟩,⟨Z1591,(R Z6845 u28 28),Z1591,Z1591⟩,⟨(R Z2851 u53 53),Z7630,(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4331,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u20 Z971 20),Z5486,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u38 Z1940 38),(R Z6995 u28 28),(R u38 Z1940 38),(R u38 Z1940 38)⟩,Z3211⟩,⟨⟨(R u7 Z341 7),Z4583,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R Z5759 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2213,Z7222,Z2213,Z2213⟩,Z3471⟩,⟨⟨(R u76 Z582 76),(R Z4997 u100 100),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6728,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u114 (R u98 Z2602 98) 114),(R Z7491 u28 28),(R u114 (R u98 Z2602 98) 114),(R u114 (R u98 Z2602 98) 114)⟩,Z3713⟩,⟨⟨(R u7 Z716 7),Z5312,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6881,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u120 Z2923 120),Z7713,(R u120 Z2923 120),(R u120 Z2923 120)⟩,Z3955⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4386 u107 107),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1049 u53 53),(R Z5531 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1997 7),Z7031,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3321⟩,⟨⟨(R u1 Z389 1),Z4643,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1228 120),(R Z5991 u28 28),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2316 u46 46),Z7275,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3564⟩,⟨⟨Z599,(R Z5195 u90 90),Z599,Z599⟩,⟨(R Z1497 u125 125),Z6759,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2648,Z7547,Z2648,Z2648⟩,Z3759⟩,⟨⟨(R u71 Z751 71),(R Z5342 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z6899,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u57 Z2947 57),(R Z7749 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4235,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z825 1),(R Z5396 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1790,Z6933,Z1790,Z1790⟩,⟨(R u121 Z3045 121),Z7823,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4462,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1102 u30 30),Z5612,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2097 57),(R Z7097 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3385⟩,⟨⟨(R Z462 u12 12),(R Z4942 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1363 u28 28),Z6247,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2396 u102 102) u112 112),Z7392,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3614⟩,⟨⟨Z654,Z5233,Z654,Z654⟩,⟨Z1566,Z6814,Z1566,Z1566⟩,⟨(R u117 Z2761 117),Z7601,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4283 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z919 20),(R Z5444 u100 100),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1838,Z6970,Z1838,Z1838⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨(R u71 Z329 71),(R Z4509 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),(R Z5671 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u98 Z2173 98),Z7176,(R u98 Z2173 98),(R u98 Z2173 98)⟩,Z3446⟩,⟨⟨(R u76 Z522 76),(R Z4970 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1386,Z6587,Z1386,Z1386⟩,⟨(R Z2451 u112 112),(R Z7446 u28 28),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3658⟩,⟨⟨Z696,Z5272,Z696,Z696⟩,⟨Z1597,Z6853,Z1597,Z1597⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7646 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4339,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z977 20),Z5508,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R u38 (R Z1949 u34 34) 38) u46 46),(R Z6999 u28 28),(R (R u38 (R Z1949 u34 34) 38) u46 46),(R (R u38 (R Z1949 u34 34) 38) u46 46)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z361 71),(R Z4590 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z5788,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2245,Z7227,Z2245,Z2245⟩,Z3503⟩,⟨⟨(R u76 Z587 76),Z5013,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1470 u30 30),Z6735,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2620,(R Z7502 u28 28),Z2620,Z2620⟩,Z3719⟩,⟨⟨(R u7 Z723 7),(R Z5317 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,Z6886,Z1637,Z1637⟩,⟨(R (R u120 Z2929 120) u128 128),Z7723,(R (R u120 Z2929 120) u128 128),(R (R u120 Z2929 120) u128 128)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4402,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1058 117),Z5550,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2013 71),Z7050,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3328⟩,⟨⟨(R u1 Z398 1),Z4703,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),Z6041,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2321,Z7293,Z2321,Z2321⟩,Z3570⟩,⟨⟨Z623,(R Z5200 u90 90),Z623,Z623⟩,⟨(R u126 Z1535 126),Z6774,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2660 u113 113),Z7561,(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3763⟩,⟨⟨(R u48 Z768 48),(R Z5350 u90 90),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u65 Z1700 65),Z6906,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2963 121),(R Z7755 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4254 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R Z5419 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6946,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z3057 121),Z7828,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4474 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1107,(R Z5623 u107 107),Z1107,Z1107⟩,⟨(R u121 Z2119 121),Z7105,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3412⟩,⟨⟨(R u76 Z477 76),(R Z4950 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1369,(R Z6311 u28 28),Z1369,Z1369⟩,⟨(R u48 Z2406 48),Z7407,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3619⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5238 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1580,Z6832,Z1580,Z1580⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z7614,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4307 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z943,(R Z5452 u100 100),Z943,Z943⟩,⟨(R Z1844 u34 34),Z6976,(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z333 71),(R Z4554 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R (R Z5679 u100 100) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2194,Z7202,Z2194,Z2194⟩,Z3452⟩,⟨⟨(R u76 Z574 76),(R Z4979 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1390,Z6699,Z1390,Z1390⟩,⟨(R u48 Z2461 48),Z7457,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3672⟩,⟨⟨Z702,(R Z5280 u107 107),Z702,Z702⟩,⟨Z1602,Z6866,Z1602,Z1602⟩,⟨(R u120 Z2860 120),Z7680,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4363,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z986 20),Z5516,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1984 7),Z7016,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3256⟩,⟨⟨(R u71 Z365 71),(R Z4614 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1177,(R Z5810 u107 107),Z1177,Z1177⟩,⟨(R u48 Z2253 48),(R Z7248 u28 28),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3519⟩,⟨⟨(R u76 Z591 76),(R Z5021 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1476,Z6743,Z1476,Z1476⟩,⟨Z2634,Z7518,Z2634,Z2634⟩,Z3737⟩,⟨⟨(R u71 Z736 71),(R Z5326 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1649,Z6890,Z1649,Z1649⟩,⟨(R u57 Z2939 57),Z7728,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4067⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4419,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,Z5564,Z1076,Z1076⟩,⟨(R u71 Z2021 71),Z7061,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3341⟩,⟨⟨(R u65 Z424 65),Z4730,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z6055,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2332,Z7300,Z2332,Z2332⟩,Z3579⟩,⟨⟨Z631,Z5208,Z631,Z631⟩,⟨(R u126 Z1546 126),(R Z6783 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2664,Z7581,Z2664,Z2664⟩,Z3789⟩,⟨⟨(R Z779 u12 12),(R (R Z5358 u90 90) u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R u98 Z1760 98) u100 100) u102 102),Z6916,(R (R (R u98 Z1760 98) u100 100) u102 102),(R (R (R u98 Z1760 98) u100 100) u102 102)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7763 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4191 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4207 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z796 76),(R Z5377 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1771,Z6923,Z1771,Z1771⟩,⟨(R u57 Z3022 57),Z7778,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z287,(R Z4433 u107 107),Z287,Z287⟩,⟨Z1088,(R Z5588 u100 100),Z1088,Z1088⟩,⟨(R u48 (R u38 Z2041 38) 48),Z7075,(R u48 (R u38 Z2041 38) 48),(R u48 (R u38 Z2041 38) 48)⟩,Z3359⟩,⟨⟨Z436,(R Z4928 u107 107),Z436,Z436⟩,⟨Z1296,Z6075,Z1296,Z1296⟩,⟨(R Z2344 u125 125),(R Z7333 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3595⟩,⟨⟨Z646,Z5217,Z646,Z646⟩,⟨Z1557,(R Z6796 u28 28),Z1557,Z1557⟩,⟨(R u20 Z2676 20),(R Z7590 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4263 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,Z5429,Z864,Z864⟩,⟨Z1825,(R Z6961 u28 28),Z1825,Z1825⟩,⟨(R (R Z3093 u28 28) u64 64),Z7844,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4483 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1116,Z5645,Z1116,Z1116⟩,⟨(R (R Z2157 u34 34) u46 46),Z7154,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,Z3425⟩,⟨⟨Z506,Z4956,Z506,Z506⟩,⟨Z1376,Z6383,Z1376,Z1376⟩,⟨Z2413,Z7419,Z2413,Z2413⟩,Z3647⟩,⟨⟨Z681,(R Z5248 u100 100),Z681,Z681⟩,⟨Z1586,(R Z6841 u28 28),Z1586,Z1586⟩,⟨(R (R Z2848 u53 53) u56 56),Z7625,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4319,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),(R Z5476 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1919 u102 102),Z6990,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R u7 Z338 7),Z4570,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R Z5701 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,Z7216,Z2207,Z2207⟩,Z3465⟩,⟨⟨(R u76 Z579 76),(R Z4992 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1427,Z6720,Z1427,Z1427⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z7483,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,Z3708⟩,⟨⟨(R u7 Z710 7),Z5291,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,Z6876,Z1614,Z1614⟩,⟨(R u120 Z2910 120),(R Z7695 u28 28),(R u120 Z2910 120),(R u120 Z2910 120)⟩,Z3923⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4375 u100 100),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1044,(R Z5524 u100 100),Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z7025,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z370 71),Z4630,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1222,Z5868,Z1222,Z1222⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z7261,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,Z3528⟩,⟨⟨(R u76 Z596 76),Z5049,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1490,Z6751,Z1490,Z1490⟩,⟨Z2645,(R Z7527 u28 28),Z2645,Z2645⟩,Z3756⟩,⟨⟨(R u71 Z746 71),(R Z5338 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1658 u128 128),Z6896,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u57 Z2944 57),(R Z7737 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4222,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R (R Z5388 u90 90) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,Z6929,Z1782,Z1782⟩,⟨(R u57 Z3032 57),Z7791,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4439,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1098 u30 30),(R Z5596 u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2089 57),Z7090,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3376⟩,⟨⟨Z457,Z4936,Z457,Z457⟩,⟨Z1341,Z6099,Z1341,Z1341⟩,⟨(R u126 Z2380 126),(R Z7356 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3611⟩,⟨⟨Z651,(R Z5223 u100 100),Z651,Z651⟩,⟨Z1562,Z6809,Z1562,Z1562⟩,⟨(R u114 Z2694 114),(R Z7594 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4278 u90 90) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 Z909 114),Z5435,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1835,Z6967,Z1835,Z1835⟩,⟨Z3106,Z7852,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z325 71),(R Z4505 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1127 u118 118),(R Z5664 u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u98 Z2164 98),Z7165,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3441⟩,⟨⟨(R Z515 u12 12),Z4965,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1381,Z6435,Z1381,Z1381⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z7434 u28 28),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,Z3653⟩,⟨⟨Z687,(R Z5256 u100 100),Z687,Z687⟩,⟨Z1592,(R Z6846 u28 28),Z1592,Z1592⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7631,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4334 u107 107),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u20 Z973 20),Z5487,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R u38 (R Z1945 u34 34) 38) u46 46),(R Z6996 u28 28),(R (R u38 (R Z1945 u34 34) 38) u46 46),(R (R u38 (R Z1945 u34 34) 38) u46 46)⟩,Z3231⟩,⟨⟨(R u7 Z342 7),Z4584,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R Z5760 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,Z7223,Z2242,Z2242⟩,Z3472⟩,⟨⟨(R u76 Z584 76),(R Z5000 u100 100),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1447,Z6729,Z1447,Z1447⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z7494,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3715⟩,⟨⟨(R u7 Z719 7),(R Z5313 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6882,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R u120 (R Z2925 u118 118) 120) u128 128),Z7714,(R (R u120 (R Z2925 u118 118) 120) u128 128),(R (R u120 (R Z2925 u118 118) 120) u128 128)⟩,Z4054⟩⟩,⟨⟨⟨Z194,(R Z4387 u107 107),Z194,Z194⟩,⟨(R u117 Z1053 117),(R Z5542 u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2007 71),Z7032,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3323⟩,⟨⟨(R u1 Z392 1),Z4646,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),Z6015,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2318 u46 46),Z7285,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3566⟩,⟨⟨Z609,(R (R Z5196 u90 90) u100 100),Z609,Z609⟩,⟨(R Z1498 u125 125),Z6760,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2649,Z7548,Z2649,Z2649⟩,Z3760⟩,⟨⟨Z754,(R (R Z5343 u90 90) u107 107),Z754,Z754⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6900,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u57 Z2948 57),(R Z7750 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4247,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z827 1),(R Z5410 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1791,(R Z6936 u28 28),Z1791,Z1791⟩,⟨(R u121 Z3046 121),Z7824,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4463,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,Z5615,Z1103,Z1103⟩,⟨(R u57 Z2099 57),Z7100,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3386⟩,⟨⟨(R u76 Z467 76),(R (R Z4943 u90 90) u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1364 u28 28),Z6271,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,Z7398,Z2401,Z2401⟩,Z3615⟩,⟨⟨Z657,Z5234,Z657,Z657⟩,⟨Z1574,Z6815,Z1574,Z1574⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z7602,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4294 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z922 20),(R (R Z5445 u100 100) u107 107),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1839 u34 34),(R Z6972 u28 28),(R Z1839 u34 34),(R Z1839 u34 34)⟩,(R (R Z3119 u122 122) u128 128)⟩,⟨⟨(R u71 Z330 71),(R Z4510 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R (R Z5672 u100 100) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u98 Z2177 98),Z7189,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3447⟩,⟨⟨(R u76 Z525 76),Z4971,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1387,Z6639,Z1387,Z1387⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z7450 u28 28),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3661⟩,⟨⟨Z699,Z5275,Z699,Z699⟩,⟨Z1598,Z6854,Z1598,Z1598⟩,⟨(R u120 Z2856 120),(R Z7647 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4350,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z980 20),(R Z5509 u100 100),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R u38 (R Z1950 u34 34) 38) u46 46),Z7002,(R (R u38 (R Z1950 u34 34) 38) u46 46),(R (R u38 (R Z1950 u34 34) 38) u46 46)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u71 Z362 71),(R Z4591 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R Z5794 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u48 Z2247 48),(R Z7228 u28 28),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3505⟩,⟨⟨(R u76 Z588 76),Z5016,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1471 u30 30),Z6737,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2623,(R Z7512 u28 28),Z2623,Z2623⟩,Z3722⟩,⟨⟨(R u7 Z725 7),(R Z5319 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,Z6887,Z1640,Z1640⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),Z7724,(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩,Z4062⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4403,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1064 117),(R Z5551 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2016 71),Z7054,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3333⟩,⟨⟨(R u65 Z415 65),Z4704,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),Z6043,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2323,Z7294,Z2323,Z2323⟩,Z3572⟩,⟨⟨Z625,(R Z5203 u90 90),Z625,Z625⟩,⟨(R u126 Z1536 126),Z6779,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2661 u113 113),(R Z7568 u28 28),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3764⟩,⟨⟨(R u48 Z773 48),(R Z5351 u90 90),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u65 Z1703 65),(R Z6907 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z7757 u28 28),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4255 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z5421,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6949 u28 28),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z3059 121),Z7830,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4475 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,(R Z5624 u107 107),Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z7126,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3415⟩,⟨⟨(R u76 Z479 76),(R Z4951 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1372,Z6323,Z1372,Z1372⟩,⟨(R u48 Z2407 48),Z7412,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3620⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5239,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1581,Z6834,Z1581,Z1581⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),Z7615,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4310 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z954,(R Z5453 u100 100),Z954,Z954⟩,⟨Z1871,Z6979,Z1871,Z1871⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z334,(R Z4555 u107 107),Z334,Z334⟩,⟨(R u7 Z1143 7),(R Z5682 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2196,Z7203,Z2196,Z2196⟩,Z3454⟩,⟨⟨(R u76 Z575 76),Z4981,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1391,Z6713,Z1391,Z1391⟩,⟨(R u48 Z2463 48),Z7458,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3674⟩,⟨⟨Z703,(R Z5283 u107 107),Z703,Z703⟩,⟨Z1603,Z6867,Z1603,Z1603⟩,⟨(R u117 Z2862 117),(R Z7688 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4367,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z989 20),Z5519,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1986 7),Z7019,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3257⟩,⟨⟨(R u71 Z366 71),(R Z4615 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,(R Z5816 u107 107),Z1182,Z1182⟩,⟨(R u48 Z2254 48),(R Z7250 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3521⟩,⟨⟨(R u76 Z592 76),(R Z5027 u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1481,Z6744,Z1481,Z1481⟩,⟨Z2635,Z7519,Z2635,Z2635⟩,Z3738⟩,⟨⟨(R u71 Z739 71),(R (R Z5328 u90 90) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1654 u128 128),(R Z6891 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2940 57),Z7730,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4071⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4422 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,Z5565,Z1077,Z1077⟩,⟨(R u71 Z2022 71),Z7064,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3351⟩,⟨⟨(R u65 Z427 65),Z4731,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R Z6061 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,Z7301,Z2334,Z2334⟩,Z3589⟩,⟨⟨Z632,Z5209,Z632,Z632⟩,⟨(R Z1547 u90 90),Z6786,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2665 u113 113),Z7583,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3800⟩,⟨⟨(R u76 Z785 76),(R (R Z5361 u90 90) u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1765,Z6918,Z1765,Z1765⟩,⟨Z3018,(R Z7764 u28 28),Z3018,Z3018⟩,Z4195⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4214,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z801 76),(R Z5380 u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1773,Z6925,Z1773,Z1773⟩,⟨(R u57 Z3029 57),Z7779,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z290,(R Z4434 u107 107),Z290,Z290⟩,⟨Z1089,(R (R Z5589 u100 100) u107 107),Z1089,Z1089⟩,⟨(R u48 (R u38 Z2045 38) 48),Z7078,(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,Z3372⟩,⟨⟨Z440,Z4929,Z440,Z440⟩,⟨(R (R Z1310 u28 28) u30 30),Z6081,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2345 u125 125),Z7334,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3596⟩,⟨⟨Z647,Z5220,Z647,Z647⟩,⟨Z1558,Z6799,Z1558,Z1558⟩,⟨(R u20 Z2686 20),(R Z7591 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4266 u90 90) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z866 20),(R Z5431 u100 100),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1826,Z6964,Z1826,Z1826⟩,⟨(R (R Z3094 u28 28) u64 64),Z7845,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4484 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1124 u118 118),Z5646,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2159 u46 46),Z7155,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3427⟩,⟨⟨Z509,Z4958,Z509,Z509⟩,⟨Z1377,Z6387,Z1377,Z1377⟩,⟨Z2427,Z7420,Z2427,Z2427⟩,Z3649⟩,⟨⟨Z682,(R (R Z5249 u100 100) u107 107),Z682,Z682⟩,⟨Z1588,(R Z6843 u28 28),Z1588,Z1588⟩,⟨(R (R Z2849 u53 53) u56 56),Z7627,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,Z3873⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4322 u100 100),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z968 u84 84),(R Z5479 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u38 Z1927 38),(R Z6992 u28 28),(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z339 7),Z4571,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R Z5707 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2210,(R Z7217 u28 28),Z2210,Z2210⟩,Z3469⟩,⟨⟨(R u76 Z580 76),(R (R Z4993 u100 100) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1430 76),(R Z6721 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R u48 Z2479 48) u64 64),Z7484,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3710⟩,⟨⟨(R u7 Z713 7),Z5305,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6878,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2911 120),Z7701,(R u120 Z2911 120),(R u120 Z2911 120)⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4376 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1046 u53 53),(R Z5527 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1995 7),Z7026,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3317⟩,⟨⟨Z386,Z4631,Z386,Z386⟩,⟨(R u120 Z1223 120),Z5963,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2295,Z7262,Z2295,Z2295⟩,Z3531⟩,⟨⟨(R u76 Z597 76),Z5056,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1495 u125 125),Z6753,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2646,(R Z7528 u28 28),Z2646,Z2646⟩,Z3757⟩,⟨⟨(R u71 Z748 71),(R Z5339 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),Z6897,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2945 57),(R Z7738 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4223,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R (R Z5389 u90 90) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,Z6931,Z1787,Z1787⟩,⟨(R u57 Z3033 57),Z7792,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4450,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1100 u30 30),(R Z5597 u100 100),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2091 57),Z7092,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3382⟩,⟨⟨Z459,(R Z4937 u90 90),Z459,Z459⟩,⟨Z1355,(R Z6131 u28 28),Z1355,Z1355⟩,⟨(R u126 Z2384 126),(R Z7359 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3612⟩,⟨⟨Z652,(R Z5226 u107 107),Z652,Z652⟩,⟨Z1563,Z6811,Z1563,Z1563⟩,⟨(R u120 Z2697 120),(R Z7595 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4279 u90 90) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5438,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1836,Z6968,Z1836,Z1836⟩,Z3107⟩,⟨⟨(R u71 Z327 71),(R Z4506 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1128 u118 118),(R Z5667 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u98 Z2167 98),Z7167,(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3443⟩,⟨⟨(R Z518 u12 12),Z4966,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1384,(R Z6543 u28 28),Z1384,Z1384⟩,⟨(R (R Z2449 u107 107) u112 112),Z7440,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3654⟩,⟨⟨Z692,(R Z5257 u100 100),Z692,Z692⟩,⟨Z1594,Z6849,Z1594,Z1594⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7633 u28 28),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z3877⟩⟩,⟨⟨⟨Z88,(R Z4335 u107 107),Z88,Z88⟩,⟨(R u20 Z974 20),Z5501,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R u38 (R Z1946 u34 34) 38) u46 46),(R Z6997 u28 28),(R (R u38 (R Z1946 u34 34) 38) u46 46),(R (R u38 (R Z1946 u34 34) 38) u46 46)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z343 7),Z4586,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),Z5781,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u48 Z2243 48),Z7224,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3500⟩,⟨⟨(R u76 Z585 76),(R Z5001 u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1461,Z6732,Z1461,Z1461⟩,⟨Z2613,Z7496,Z2613,Z2613⟩,Z3716⟩,⟨⟨(R u7 Z720 7),(R Z5314 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1634,Z6884,Z1634,Z1634⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7715,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4390,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,Z5546,Z1054,Z1054⟩,⟨(R u71 Z2010 71),Z7035,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3324⟩,⟨⟨(R u1 Z395 1),Z4647,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1235,Z6035,Z1235,Z1235⟩,⟨(R Z2319 u46 46),Z7287,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3568⟩,⟨⟨Z620,(R Z5198 u90 90),Z620,Z620⟩,⟨(R Z1499 u125 125),Z6761,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2657,Z7557,Z2657,Z2657⟩,Z3761⟩,⟨⟨Z758,(R Z5344 u90 90),Z758,Z758⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6903,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u121 Z2956 121),(R Z7751 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4250,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R Z5411 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6939,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z3048 121),Z7825,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4466,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1104,Z5616,Z1104,Z1104⟩,⟨(R u121 Z2115 121),Z7102,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3388⟩,⟨⟨(R u76 Z470 76),(R Z4944 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1365 u28 28),Z6279,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u48 Z2402 48),Z7400,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3616⟩,⟨⟨Z663,(R Z5235 u100 100),Z663,Z663⟩,⟨Z1577,(R Z6829 u28 28),Z1577,Z1577⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z7603,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4295 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z926 20),(R Z5446 u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1842 u34 34),Z6973,(R Z1842 u34 34),(R Z1842 u34 34)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u71 Z331 71),(R Z4511 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R (R Z5675 u100 100) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u98 Z2180 98),Z7199,(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3449⟩,⟨⟨(R Z545 u107 107),Z4977,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1388,Z6659,Z1388,Z1388⟩,⟨(R Z2453 u107 107),(R Z7451 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3663⟩,⟨⟨Z700,Z5276,Z700,Z700⟩,⟨Z1600,Z6864,Z1600,Z1600⟩,⟨(R u120 Z2857 120),(R Z7649 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4351,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z982 20),Z5511,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1977,Z7003,Z1977,Z1977⟩,Z3254⟩,⟨⟨(R u71 Z363 71),(R Z4602 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),(R Z5795 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u48 Z2248 48),Z7244,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3512⟩,⟨⟨(R u76 Z589 76),Z5019,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1472 u30 30),(R Z6738 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2625,Z7515,Z2625,Z2625⟩,Z3733⟩,⟨⟨Z728,(R Z5322 u90 90),Z728,Z728⟩,⟨Z1643,Z6888,Z1643,Z1643⟩,⟨(R u57 Z2936 57),Z7725,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4063⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4415,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1067 117),(R Z5557 u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2018 71),Z7055,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3337⟩,⟨⟨(R u65 Z418 65),Z4706,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),Z6047,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2325,Z7295,Z2325,Z2325⟩,Z3574⟩,⟨⟨Z628,(R Z5206 u90 90),Z628,Z628⟩,⟨(R u126 Z1541 126),Z6780,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2662 u113 113),(R Z7578 u28 28),(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3786⟩,⟨⟨(R u48 Z774 48),(R (R Z5353 u90 90) u100 100),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u114 (R u98 Z1746 98) 114),Z6908,(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7759 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4258 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R Z5422 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1817 u107 107),Z6954,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z3069 u107 107),Z7831,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4478 u100 100) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1110,Z5627,Z1110,Z1110⟩,⟨(R u121 Z2128 121),(R Z7132 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3417⟩,⟨⟨(R u76 Z481 76),Z4952,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1373,Z6329,Z1373,Z1373⟩,⟨(R u48 Z2408 48),(R Z7413 u28 28),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3642⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5242,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1582,Z6835,Z1582,Z1582⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7616,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4311 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,Z5468,Z958,Z958⟩,⟨(R Z1897 u53 53),Z6980,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z335 7),(R Z4556 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R Z5685 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2198,Z7204,Z2198,Z2198⟩,Z3455⟩,⟨⟨(R u76 Z576 76),(R Z4982 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1392,Z6715,Z1392,Z1392⟩,⟨(R u48 Z2472 48),Z7471,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3675⟩,⟨⟨Z704,(R Z5284 u107 107),Z704,Z704⟩,⟨Z1604,Z6869,Z1604,Z1604⟩,⟨(R u117 Z2863 117),(R Z7690 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4371,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u20 Z992 20) u28 28),Z5520,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u7 Z1987 7),Z7020,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z367 71),(R Z4616 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u20 Z1193 20),Z5830,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2256,(R Z7254 u28 28),Z2256,Z2256⟩,Z3522⟩,⟨⟨(R u76 Z593 76),(R Z5028 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1484,Z6745,Z1484,Z1484⟩,⟨Z2637,(R Z7522 u28 28),Z2637,Z2637⟩,Z3739⟩,⟨⟨(R u71 Z740 71),(R (R Z5331 u90 90) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1655 u128 128),Z6892,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u57 Z2941 57),(R Z7734 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨Z247,(R Z4423 u100 100),Z247,Z247⟩,⟨Z1079,Z5579,Z1079,Z1079⟩,⟨(R u71 Z2023 71),Z7068,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3352⟩,⟨⟨(R u65 Z428 65),Z4922,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R Z6063 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,Z7303,Z2336,Z2336⟩,Z3591⟩,⟨⟨Z635,(R Z5210 u100 100),Z635,Z635⟩,⟨Z1553,Z6788,Z1553,Z1553⟩,⟨Z2666,Z7584,Z2666,Z2666⟩,Z3818⟩,⟨⟨Z787,(R (R Z5362 u90 90) u100 100),Z787,Z787⟩,⟨Z1767,Z6919,Z1767,Z1767⟩,⟨(R u57 Z3019 57),(R Z7765 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4199⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30447 ok30447)
