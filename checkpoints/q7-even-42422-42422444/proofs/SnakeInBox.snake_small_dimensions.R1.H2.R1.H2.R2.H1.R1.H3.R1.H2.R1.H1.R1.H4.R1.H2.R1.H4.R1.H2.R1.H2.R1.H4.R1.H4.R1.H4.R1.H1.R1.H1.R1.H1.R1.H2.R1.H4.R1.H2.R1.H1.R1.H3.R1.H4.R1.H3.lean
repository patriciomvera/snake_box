import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s18062 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7305586267904576503816) (lf 57349) (lf 57349)) (node (lf 97318390292621) (lf 882809986475393086) (lf 97318390292621) (lf 97318390292621)) (lf 120410684874907) (lf 3252619)) (node (node (lf 1155211) (lf 7305658327697637818380) (lf 1155211) (lf 1155211)) (lf 105565532897432) (lf 7315497005) (lf 119855827861576)) (node (node (lf 5704458261) (lf 882787996242837526) (lf 5704458261) (lf 5704458261)) (lf 12027736546106405347334) (lf 3187075) (lf 119854821228584)) (node (node (lf 4228112407) (lf 792724799788285990) (lf 4228112407) (lf 4228112407)) (lf 53331750395977) (lf 3391797) (lf 1008922871206674504))) (node (node (node (lf 1335431) (lf 828752500516749320) (lf 1335431) (lf 1335431)) (node (lf 3154468903) (lf 999907975236354118) (lf 3154468903) (lf 3154468903)) (lf 15101305037) (lf 3359103)) (node (node (lf 385041) (lf 1071933684510818316) (lf 385041) (lf 385041)) (lf 140200686117047) (lf 2105521) (lf 139647037456504)) (node (node (lf 12282159251) (lf 936839987327189024) (lf 12282159251) (lf 12282159251)) (lf 99739700883462732043010058) (lf 3178765) (lf 94566053642284)) (node (node (lf 2617548835) (lf 909818390100131878) (lf 2617548835) (lf 2617548835)) (lf 14295916739) (lf 3547567) (lf 1008918473562914892))) (node (node (node (lf 9463472261) (lf 7305703361494888349704) (lf 9463472261) (lf 9463472261)) (lf 35737416605737) (lf 17114587343) (lf 954846692946640920)) (node (node (lf 1695919) (lf 101165002588180) (lf 1695919) (lf 1695919)) (lf 106115691421881) (lf 2089207) (lf 1143997876692516888)) (node (node (lf 101715094446217) (lf 936856480001851424) (lf 101715094446217) (lf 101715094446217)) (lf 100344827939109294114897932) (lf 3162391) (lf 7822284278442500816950)) (node (node (lf 88858040197222780681601030) (lf 101166881636400) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 117112082825364) (lf 3490125) (lf 1144037459111116896))) (node (node (node (lf 1237127) (lf 7674737322161552801800) (lf 1237127) (lf 1237127)) (lf 20669825044) (lf 140752589668572) (lf 94567060668460)) (node (node (lf 11879456905) (lf 828752501456273430) (lf 11879456905) (lf 11879456905)) (lf 14161600707) (lf 1720444884563640382) (lf 981890277923356712)) (node (node (lf 12684796045) (lf 7674638258362913259556) (lf 12684796045) (lf 12684796045)) (lf 5302214727) (lf 3195173) (lf 1144014369366786102)) (node (node (lf 11745468587) (lf 104465953390654) (lf 11745468587) (lf 11745468587)) (lf 53332287332377) (lf 3440987) (lf 6493920521460625080328)))) (node (node (node (node (lf 548869) (lf 8781325793804024987656) (lf 548869) (lf 548869)) (node (lf 97318390243469) (lf 8191291221909447508030) (lf 97318390243469) (lf 97318390243469)) (lf 1810525) (lf 3449251)) (node (node (lf 1155085) (lf 7305703363693911605260) (lf 1155085) (lf 1155085)) (lf 21072691242) (lf 13503584176538181550126) (lf 9060679752)) (node (node (lf 10268876933) (lf 936831191771381782) (lf 10268876933) (lf 10268876933)) (lf 48933166964805) (lf 3318163) (lf 8053899304)) (node (node (lf 12819095707) (lf 909828290939273254) (lf 12819095707) (lf 12819095707)) (lf 12396644407632502292496) (lf 3359031) (lf 1144034160575987784))) (node (node (node (lf 1335443) (lf 8781388844198808289288) (lf 1335443) (lf 1335443)) (node (lf 7449468967) (lf 1071971067906162768) (lf 7449468967) (lf 7449468967)) (lf 1810637) (lf 3539327)) (node (node (lf 81605370723245044590002182) (lf 7674539170375017906196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 140200551833759) (lf 203417570787410) (lf 774702703623634968)) (node (node (lf 18143619768341) (lf 101166881308704) (lf 18143619768341) (lf 18143619768341)) (lf 13758980291) (lf 3293453) (lf 9371864818334892130348)) (node (node (lf 11476967587) (lf 828759099868315690) (lf 11476967587) (lf 11476967587)) (lf 1728659) (lf 3211591) (lf 981901275053113428))) (node (node (node (lf 10000375941) (lf 891813890416492552) (lf 10000375941) (lf 10000375941)) (lf 11215908654132681310224) (lf 53332690018385) (lf 83571944390680)) (node (node (lf 2214731789) (lf 882786896731209748) (lf 2214731789) (lf 2214731789)) (lf 869299194305118384) (lf 25233924214) (lf 1008900880973791272)) (node (node (lf 101165338640520) (lf 108857557303328) (lf 101165338640520) (lf 101165338640520)) (lf 112713566560397) (lf 3293463) (lf 100063611781174)) (node (node (lf 95668720124038) (lf 855780692129726512) (lf 95668720124038) (lf 95668720124038)) (lf 14967005335) (lf 3260753) (lf 6051162634893771505672))) (node (node (node (lf 79790579942186610048679940) (lf 999873890375893000) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1396180759832092694) (lf 6913024067) (lf 1008906381149601846)) (node (node (lf 1543675923) (lf 747680007421476886) (lf 1543675923) (lf 1543675923)) (lf 46734143692867) (lf 140204310257855) (lf 116553870278696)) (node (node (lf 120958896783508) (lf 101166076330020) (lf 120958896783508) (lf 120958896783508)) (lf 7449731143) (lf 3227943) (lf 1144019866924679232)) (node (node (lf 1417261) (lf 1071964475802632260) (lf 1417261) (lf 1417261)) (lf 66526963769417) (lf 3277151) (lf 7453151213295266594824)))) (node (node (node (node (lf 286739) (lf 8191047997842755108872) (lf 286739) (lf 286739)) (node (lf 792728653582860428) (lf 8191246189211708604484) (lf 792728653582860428) (lf 792728653582860428)) (lf 6510321749) (lf 3187075)) (node (node (lf 9887797121270329483274) (lf 891813890684928012) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1581245) (lf 17114718415) (lf 116557293224020)) (node (node (lf 1237015) (lf 101165405241370) (lf 1237015) (lf 1237015)) (lf 48933166964745) (lf 3547567) (lf 7527136367765052981292)) (node (node (lf 14966841503) (lf 1071957877524906022) (lf 14966841503) (lf 14966841503)) (lf 14027432081) (lf 3391803) (lf 8043735291414593568844))) (node (node (node (lf 872488965) (lf 7231871349203642138632) (lf 872488965) (lf 872488965)) (lf 16040468655) (lf 12913288357932668928030) (lf 123154362793995)) (node (node (lf 1433745) (lf 7674584206371291693076) (lf 1433745) (lf 1433745)) (lf 1144019871287591070) (lf 16510501042) (lf 8265006119719660945432)) (node (node (lf 48930482233367) (lf 107764488110112) (lf 48930482233367) (lf 48930482233367)) (lf 1679437) (lf 3244303) (lf 9371900847131911159852)) (node (node (lf 1351717) (lf 101166478983210) (lf 1351717) (lf 1351717)) (lf 12544200349672429731908) (lf 3408201) (lf 9371954912317672259668))) (node (node (node (lf 13221666949) (lf 7305766411889671651336) (lf 13221666949) (lf 13221666949)) (lf 12953460881) (lf 12986944728738600517712) (lf 9060286504)) (node (node (lf 3288473609) (lf 891794095985967124) (lf 3288473609) (lf 3288473609)) (lf 1597507) (lf 25502253148) (lf 100060390408232)) (node (node (lf 10671579283) (lf 7305658340891777351716) (lf 10671579283) (lf 10671579283)) (lf 936861435992506508) (lf 3244315) (lf 954863184614424630)) (node (node (lf 26940786663433) (lf 7674737344151785357360) (lf 26940786663433) (lf 26940786663433)) (lf 135254830104774) (lf 3424597) (lf 7231754255613330292744))) (node (node (node (lf 684626317392527492) (lf 7305577262904345001996) (lf 684626317392527492) (lf 684626317392527492)) (lf 135802505322647) (lf 61029808365639) (lf 105557948628999)) (node (node (lf 10134659219) (lf 792716003695263766) (lf 10134659219) (lf 10134659219)) (lf 14295802051) (lf 1153061708849987774) (lf 139646433034280)) (node (node (lf 1302559) (lf 891802892078989348) (lf 1302559) (lf 1302559)) (lf 13893198023) (lf 3309867) (lf 954868682172563520)) (node (node (lf 24741897609229) (lf 1071965575314260038) (lf 24741897609229) (lf 24741897609229)) (lf 12691792317210304249880) (lf 3440993) (lf 8781316786604770230280)))) (node (node (node (node (lf 1204357) (lf 891787497707929608) (lf 1204357) (lf 1204357)) (node (lf 3288719403) (lf 999906875724726340) (lf 3288719403) (lf 3288719403)) (lf 14832853205) (lf 3416479)) (node (node (lf 11610988677) (lf 7674737324360576057356) (lf 11610988677) (lf 11610988677)) (lf 8523358271) (lf 1958097) (lf 123154362990688)) (node (node (lf 10256632915856606773254) (lf 101166075904032) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 48933703852041) (lf 3227913) (lf 864785694508711980)) (node (node (lf 10625756950164884619280) (lf 7305793449980110340134) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 6107603027) (lf 3375425) (lf 9371900864724097204300))) (node (node (node (lf 1409392645) (lf 8191102041038283653128) (lf 1409392645) (lf 1409392645)) (lf 16040583343) (lf 17114603743) (lf 774702707851493400)) (node (node (lf 1433735) (lf 7674593213570546450452) (lf 1433735) (lf 1433735)) (lf 35738356162593) (lf 8121147447) (lf 1143997876692123672)) (node (node (lf 48929945329673) (lf 936853181466918944) (lf 48929945329673) (lf 48929945329673)) (lf 51132458688525) (lf 3178773) (lf 1008900882584829996)) (node (node (lf 11611185315) (lf 891806190613872682) (lf 11611185315) (lf 11611185315)) (lf 12544200349672429617172) (lf 3293515) (lf 119854821326938))) (node (node (node (lf 188423) (lf 7674728314962298044424) (lf 188423) (lf 188423)) (lf 100067571941522) (lf 123710025212113) (lf 123154362794024)) (node (node (lf 5436219409) (lf 7305604289999667413014) (lf 5436219409) (lf 5436219409)) (lf 13356277955) (lf 17181671612) (lf 1144014369366392872)) (node (node (lf 10403094669) (lf 765702102512386084) (lf 10403094669) (lf 10403094669)) (lf 5436465227) (lf 3211553) (lf 9371927874227233570870)) (node (node (lf 1333091880732491784) (lf 1071953475720118320) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 135254830006422) (lf 3227993) (lf 5682263782215928414216))) (node (node (node (lf 106507) (lf 7010501415318493364236) (lf 106507) (lf 106507)) (lf 9076653869361651826838) (lf 1949898) (lf 105562176946240)) (node (node (lf 10403111059) (lf 999900282413105174) (lf 10403111059) (lf 10403111059)) (lf 14295801989) (lf 2105569) (lf 1008922871206674472)) (node (node (lf 6375612447) (lf 828755801064947750) (lf 6375612447) (lf 6375612447)) (lf 16040714439) (lf 3211569) (lf 1008911877701107776)) (node (node (lf 59926403915789) (lf 122058139484248) (lf 59926403915789) (lf 59926403915789)) (lf 12765570287955625000986) (lf 3285391) (lf 6124994647185017716744))))) (node (node (node (node (node (lf 90117) (lf 7674521149379438624776) (lf 90117) (lf 90117)) (node (lf 103915460059301) (lf 7674737351848366751806) (lf 103915460059301) (lf 103915460059301)) (lf 999920078253867210) (lf 3375481)) (node (node (lf 1269899) (lf 828755799320117260) (lf 1269899) (lf 1269899)) (lf 12416630936) (lf 1957999) (lf 123151745351687)) (node (node (lf 10182981044251920580612) (lf 7674737329858134196246) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12027736546106338197510) (lf 3195139) (lf 123152148201512)) (node (node (lf 6375596055) (lf 855785095410728998) (lf 6375596055) (lf 6375596055)) (lf 53331750363153) (lf 3473717) (lf 116556286296136))) (node (node (node (lf 1597575) (lf 7305649318299359805448) (lf 1597575) (lf 1597575)) (node (lf 4228243499) (lf 1071965570348023878) (lf 4228243499) (lf 4228243499)) (lf 1843421) (lf 3383707)) (node (node (lf 647185) (lf 828744804740546580) (lf 647185) (lf 647185)) (lf 140200686117039) (lf 1712305) (lf 774702701744554008)) (node (node (lf 12282224791) (lf 91265370996768) (lf 12282224791) (lf 12282224791)) (lf 12175202411205714526218) (lf 3195149) (lf 1144008871808401452)) (node (node (lf 2885984291) (lf 936839987864404006) (lf 2885984291) (lf 2885984291)) (lf 14295916691) (lf 3195205) (lf 1008918474770874444))) (node (node (node (lf 10000343173) (lf 792708307113869320) (lf 10000343173) (lf 10000343173)) (lf 35737416605713) (lf 17114587295) (lf 981868290710913048)) (node (node (lf 7600842271574581133446) (lf 7305793440084505690132) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 106115691389105) (lf 17114783927) (lf 864785690750451752)) (node (node (lf 828746454143238280) (lf 107758045659168) (lf 828746454143238280) (lf 828746454143238280)) (lf 114912724082885) (lf 3211543) (lf 8043645207327418089526)) (node (node (lf 88859811084653856798556166) (lf 999900284157935664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 990909030104334484) (lf 3178833) (lf 5460866824533992112136))) (node (node (node (lf 1368199) (lf 891787498916200456) (lf 1368199) (lf 1368199)) (lf 1499191) (lf 1153045214564942032) (lf 864791193073483830)) (node (node (lf 14026940553) (lf 738672808166719510) (lf 14026940553) (lf 14026940553)) (lf 14161633475) (lf 1720444884563509310) (lf 1008911876090232872)) (node (node (lf 14832279693) (lf 792723700276658212) (lf 14832279693) (lf 14832279693)) (lf 6375989323) (lf 3227941) (lf 954868679756546112)) (node (node (lf 11611234467) (lf 999903583229689918) (lf 11611234467) (lf 11611234467)) (lf 66526426865737) (lf 3162463) (lf 828743704423596040)))) (node (node (node (node (lf 155655) (lf 693629111553441800) (lf 155655) (lf 155655)) (node (lf 103915728511117) (lf 999903577189843006) (lf 103915728511117) (lf 103915728511117)) (lf 6510321755) (lf 3473785)) (node (node (lf 9887652990688889487364) (lf 792710506137124876) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 21072691226) (lf 2089199) (lf 139647037456456)) (node (node (lf 14295441557) (lf 7305649328194964455450) (lf 14295441557) (lf 14295441557)) (lf 40136939708425) (lf 3350935) (lf 139646433427496)) (node (node (lf 14966579355) (lf 936849888703545382) (lf 14966579355) (lf 14966579355)) (lf 12396644407632502259728) (lf 3408183) (lf 123153356161096))) (node (node (node (lf 1597587) (lf 6494001586253917896712) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 1826911) (lf 83571943604235)) (node (node (lf 1187979) (lf 101165002129428) (lf 1187979) (lf 1187979)) (lf 864796144030826654) (lf 2023635) (lf 7822194189957278826520)) (node (node (lf 13745439023113) (lf 891809487940616224) (lf 13745439023113) (lf 13745439023113)) (lf 14698520779) (lf 3326221) (lf 8043735273822407524396)) (node (node (lf 12013838499) (lf 7010555475006696325162) (lf 12013838499) (lf 12013838499)) (lf 14698569875) (lf 3227975) (lf 9371927890719907987540))) (node (node (node (lf 11074117765) (lf 101164197281800) (lf 11074117765) (lf 11074117765)) (lf 11879702701) (lf 53332690018337) (lf 1143997877296545816)) (node (node (lf 3288473613) (lf 8781532965983954173972) (lf 3288473613) (lf 3288473613)) (lf 1153027620231151792) (lf 206716307161176) (lf 94566053412904)) (node (node (lf 101165338624136) (lf 122052099637280) (lf 101165338624136) (lf 101165338624136)) (lf 121510062301381) (lf 3326231) (lf 918834387595395126)) (node (node (lf 100067236438150) (lf 7305793455477668479024) (lf 100067236438150) (lf 100067236438150)) (lf 16577716423) (lf 3342673) (lf 6124949611188743929864))) (node (node (node (lf 79791760533807327459983364) (lf 1071931485487562760) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 105015777091763) (lf 6913024035) (lf 100064618659894)) (node (node (lf 1812111379) (lf 7305676347593705472022) (lf 1812111379) (lf 1812111379)) (lf 46734412161093) (lf 140203773386943) (lf 123151745351720)) (node (node (lf 120958896783500) (lf 999900283352629284) (lf 120958896783500) (lf 120958896783500)) (lf 14027448523) (lf 3309863) (lf 918839885153534016)) (node (node (lf 26941055131685) (lf 936857586492899398) (lf 26941055131685) (lf 26941055131685)) (lf 53332287234073) (lf 3318163) (lf 7674512142180183867400)))) (node (node (node (node (lf 548883) (lf 747672307484590088) (lf 548883) (lf 548883)) (node (lf 846773498580123788) (lf 8781541999571487998020) (lf 846773498580123788) (lf 846773498580123788)) (lf 6510321741) (lf 3219847)) (node (node (lf 11611021453) (lf 101164465717260) (lf 11611021453) (lf 11611021453)) (lf 1548461) (lf 17114718383) (lf 1144030862645379156)) (node (node (lf 84022336846697872777953286) (lf 999900282681540634) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 48933703852101) (lf 3383707) (lf 7822284272944942678060)) (node (node (lf 999903581552459926) (lf 7231979452087373643814) (lf 999903581552459926) (lf 999903581552459926)) (lf 15101206673) (lf 3440955) (lf 8265096220299510841420))) (node (node (node (lf 1409359877) (lf 7305658325498614562824) (lf 1409359877) (lf 1409359877)) (lf 11745452199) (lf 15101321435) (lf 9060532235)) (node (node (lf 1695889) (lf 828753600833699860) (lf 1695889) (lf 1695889)) (lf 9371810785588483047582) (lf 2023543) (lf 954846689523990552)) (node (node (lf 48929945346057) (lf 108863999754272) (lf 48929945346057) (lf 48929945346057)) (lf 44535388921925) (lf 3260687) (lf 8265123224305089069100)) (node (node (lf 3020202019) (lf 999900283755282474) (lf 3020202019) (lf 3020202019)) (lf 12544200349672429731860) (lf 3457353) (lf 1144030862041350228))) (node (node (node (lf 13221798021) (lf 855758701897170952) (lf 13221798021) (lf 13221798021)) (lf 864788446912544912) (lf 12986944728738600517664) (lf 112159246352424)) (node (node (lf 5435957257) (lf 8191246162823429537812) (lf 5435957257) (lf 5435957257)) (lf 4765294659) (lf 2105565) (lf 954863182198259752)) (node (node (lf 14698143899) (lf 747687704002871332) (lf 14698143899) (lf 14698143899)) (lf 990906280989769868) (lf 3277083) (lf 9371900852629469298742)) (node (node (lf 26940786647049) (lf 891809489148756016) (lf 26940786647049) (lf 26940786647049)) (lf 122059885166742) (lf 3490133) (lf 7305541231908302716936))) (node (node (node (lf 684626317392527492) (lf 7305586270103599759372) (lf 684626317392527492) (lf 684626317392527492)) (lf 7010591510958326464662) (lf 65428391780423) (lf 105562176553024)) (node (node (lf 10403094675) (lf 882806692101259286) (lf 10403094675) (lf 10403094675)) (lf 14295867589) (lf 2105599) (lf 112158239719464)) (node (node (lf 2214846491) (lf 936838888352776228) (lf 2214846491) (lf 2214846491)) (lf 14966972619) (lf 3326251) (lf 9371900858127027437632)) (node (node (lf 59926403964965) (lf 114361558040656) (lf 59926403964965) (lf 59926403964965)) (lf 1794139) (lf 3490145) (lf 5682272789415183171592)))) (node (node (node (node (lf 1335429) (lf 74772696530952) (lf 1335429) (lf 1335429)) (node (lf 3288719399) (lf 1071964470836396100) (lf 3288719399) (lf 3288719399)) (lf 14832853197) (lf 3473789)) (node (node (lf 13758472325) (lf 891789697939456012) (lf 13758472325) (lf 13758472325)) (lf 69823350956087) (lf 1958065) (lf 1144037459715145824)) (node (node (lf 100615985504407) (lf 891802890870751264) (lf 100615985504407) (lf 100615985504407)) (lf 12101460473106039095364) (lf 3260681) (lf 9371810775139363586092)) (node (node (lf 10625756967207516225552) (lf 882796792335859750) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 6107586627) (lf 3408193) (lf 8265123241897275113548))) (node (node (node (lf 2483134469) (lf 8781397851398063046664) (lf 2483134469) (lf 2483134469)) (lf 1450033) (lf 15101321375) (lf 819738704125280280)) (node (node (lf 1695879) (lf 7231889370199221420052) (lf 1695879) (lf 1695879)) (lf 175926223028272) (lf 8523800679) (lf 8265096191712208519192)) (node (node (lf 48930482233353) (lf 104459510726688) (lf 48930482233353) (lf 48930482233353)) (lf 59928551710733) (lf 3195157) (lf 9371954890327439704108)) (node (node (lf 11611185285) (lf 855785096081817648) (lf 11611185285) (lf 11611185285)) (lf 121510330671253) (lf 3342667) (lf 1144034160576233562))) (node (node (node (lf 319495) (lf 882780299661443080) (lf 319495) (lf 319495)) (lf 2523172) (lf 141302345490641) (lf 9060532264)) (node (node (lf 9731940489) (lf 101165136347158) (lf 9731940489) (lf 9731940489)) (lf 13624713411) (lf 2089087) (lf 105557948629032)) (node (node (lf 12684845205) (lf 828759099465662500) (lf 12684845205) (lf 12684845205)) (lf 5436465223) (lf 3244321) (lf 1008906380142968886)) (node (node (lf 1400875) (lf 882809992917844030) (lf 1400875) (lf 1400875)) (lf 1108007568218308758) (lf 3277145) (lf 666607513789169672))) (node (node (node (lf 221195) (lf 7305649320498383061004) (lf 221195) (lf 221195)) (lf 9076653868811560468630) (lf 1949866) (lf 1144019867529101376)) (node (node (lf 12013723795) (lf 7305766419586253045782) (lf 12013723795) (lf 12013723795)) (lf 954875284410613892) (lf 2105537) (lf 116555078336552)) (node (node (lf 2080595991) (lf 7305676356389798494246) (lf 2080595991) (lf 2080595991)) (lf 16040845519) (lf 3244337) (lf 105561170165824)) (node (node (lf 11068532859376786292772) (lf 130854232637528) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 12765561280206010400794) (lf 3309935) (lf 6493929528659879837704))))) (node (node (node (node (node (lf 155653) (lf 675614716802023432) (lf 155653) (lf 155653)) (node (lf 95119232770189) (lf 891817185730150462) (lf 95119232770189) (lf 95119232770189)) (lf 999920078253867162) (lf 3408249)) (node (node (lf 1400971) (lf 765688908372852748) (lf 1400971) (lf 1400971)) (lf 12886417560) (lf 69826438291503) (lf 123154362794056)) (node (node (lf 10268876947) (lf 891795195497594902) (lf 10268876947) (lf 10268876947)) (lf 113263053914246) (lf 3252619) (lf 123153356161064)) (node (node (lf 6375858207) (lf 882806693175001126) (lf 6375858207) (lf 6375858207)) (lf 101553310987325458780586000) (lf 3506485) (lf 1144030862041055304))) (node (node (node (lf 1204363) (lf 7674584199774221926408) (lf 1204363) (lf 1204363)) (node (lf 7449468971) (lf 999910174259609674) (lf 7449468971) (lf 7449468971)) (lf 14832804045) (lf 3408255)) (node (node (lf 385055) (lf 7305586274501646270484) (lf 385055) (lf 385055)) (lf 140200686117023) (lf 140753461969072) (lf 83570937102360)) (node (node (lf 6715326495144419672198) (lf 855777391849848864) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12175256455500754599946) (lf 3244301) (lf 7822338316140471222316)) (node (node (lf 2886000675) (lf 999890383050309670) (lf 2886000675) (lf 2886000675)) (lf 1794259) (lf 3342661) (lf 1144026463994839116))) (node (node (node (lf 11074084997) (lf 8781442887394336833544) (lf 11074084997) (lf 11074084997)) (lf 11215841098488869093392) (lf 9371954918371161129118) (lf 1008889888475185176)) (node (node (lf 1187857) (lf 7453367392674450538516) (lf 1187857) (lf 1187857)) (lf 106115557171377) (lf 2023607) (lf 94562832187432)) (node (node (lf 84122707067016) (lf 909835981346619424) (lf 84122707067016) (lf 84122707067016)) (lf 121510062301387) (lf 3227927) (lf 8265006136212335362102)) (node (node (lf 88859811120685952419553286) (lf 1071957878195994672) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 120960574849172) (lf 3211601) (lf 5534653800828964536328))) (node (node (node (lf 1630343) (lf 909801897425715208) (lf 1630343) (lf 1630343)) (lf 34638307581975) (lf 140752589668560) (lf 100064618414134)) (node (node (lf 14027202705) (lf 828753600967917590) (lf 14027202705) (lf 14027202705)) (lf 1613893) (lf 1720444884026638398) (lf 105561169854504)) (node (node (lf 103364428988556) (lf 855785095276511268) (lf 103364428988556) (lf 103364428988556)) (lf 7449731147) (lf 3162407) (lf 1008911876090298432)) (node (node (lf 11745452195) (lf 107764488273988) (lf 11745452195) (lf 11745452195)) (lf 48933972287513) (lf 3211615) (lf 7231790284410349322248)))) (node (node (node (node (lf 155659) (lf 828747002958528520) (lf 155659) (lf 155659)) (node (lf 103915460010125) (lf 7674737355146901635140) (lf 103915460010125) (lf 103915460010125)) (lf 6241869909) (lf 3506553)) (node (node (lf 9887797105876965343236) (lf 855785093665898508) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 21072527386) (lf 1958095) (lf 1008922873824018516)) (node (node (lf 14295408773) (lf 828753601236353050) (lf 14295408773) (lf 14295408773)) (lf 48933703852103) (lf 3449251) (lf 819749698234925100)) (node (node (lf 12819095703) (lf 101166210547750) (lf 12819095703) (lf 12819095703)) (lf 14027448525) (lf 3522871) (lf 1144037459110920264))) (node (node (node (lf 1597603) (lf 828753600028393480) (lf 1597603) (lf 1597603)) (lf 11879702699) (lf 69825498701915) (lf 9060024331)) (node (node (lf 1187975) (lf 891794094777696276) (lf 1187975) (lf 1187975)) (lf 1144019871287656622) (lf 2023603) (lf 9371720692151699734552)) (node (node (lf 48929945346069) (lf 96762929217568) (lf 48929945346069) (lf 48929945346069)) (lf 14698537163) (lf 3162383) (lf 8265096202707324796972)) (node (node (lf 11476983971) (lf 792726998811541546) (lf 11476983971) (lf 11476983971)) (lf 1744981) (lf 3260743) (lf 1008922871609426004))) (node (node (node (lf 13221601413) (lf 999900281473581064) (lf 13221601413) (lf 13221601413)) (lf 12953460909) (lf 53332689952801) (lf 94567060045864)) (node (node (lf 5435957261) (lf 7453376399873705295892) (lf 5435957261) (lf 5435957261)) (lf 1153027620231119024) (lf 25233924184) (lf 1144008871808172072)) (node (node (lf 1269787) (lf 130849266401312) (lf 1269787) (lf 1269787)) (lf 114912724033677) (lf 3162395) (lf 8043735279319965663286)) (node (node (lf 26940786663461) (lf 882802289893998640) (lf 26940786663461) (lf 26940786663461)) (lf 14966907031) (lf 3375445) (lf 6493884492663606050824))) (node (node (node (lf 79791760605864921497911300) (lf 8781650052977196253192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 135802505339063) (lf 1613989) (lf 100064618807350)) (node (node (lf 1812127763) (lf 828759098526138390) (lf 1812127763) (lf 1812127763)) (lf 97926090784102505085681668) (lf 1153061708850118878) (lf 6845693992)) (node (node (lf 990895282450497676) (lf 7305766427282834440228) (lf 990895282450497676) (lf 990895282450497676)) (lf 14027448519) (lf 3457321) (lf 8043735284817523802176)) (node (node (lf 26941055131661) (lf 108863999901766) (lf 26941055131661) (lf 26941055131661)) (lf 66526963769369) (lf 3342687) (lf 666607517547266056)))) (node (node (node (node (lf 77978150488493595035746308) (lf 101164196823048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846773498580074636) (lf 909834882774548548) (lf 846773498580074636) (lf 846773498580074636)) (lf 6241820749) (lf 3375485)) (node (node (lf 13758505101) (lf 7305766414088694906892) (lf 13758505101) (lf 13758505101)) (lf 1564735) (lf 17114718415) (lf 1008926172358901850)) (node (node (lf 10256524826167014998022) (lf 855768597501820954) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 44535120437257) (lf 3178761) (lf 8043645201829859950636)) (node (node (lf 53330676293657) (lf 7305766428382346068006) (lf 53330676293657) (lf 53330676293657)) (lf 1008921229322190992) (lf 3522875) (lf 954875278034370636))) (node (node (node (lf 2483101701) (lf 7453232278088559411208) (lf 2483101701) (lf 2483101701)) (lf 12819226795) (lf 140202833862875) (lf 9060679691)) (node (node (lf 1695883) (lf 7231871355800711905300) (lf 1695883) (lf 1695883)) (lf 1144019320927797406) (lf 8523817079) (lf 1008889885857742872)) (node (node (lf 18143619751945) (lf 12348751904) (lf 18143619751945) (lf 18143619751945)) (lf 44535388921869) (lf 3293455) (lf 981879284820557868)) (node (node (lf 3020234789) (lf 7674701312056231444522) (lf 3020234789) (lf 3020234789)) (lf 12544182333624451366932) (lf 3162443) (lf 1008926171352268890))) (node (node (node (lf 1105927) (lf 8191210127429340741640) (lf 1105927) (lf 1105927)) (lf 12282388643) (lf 12986944728738332016672) (lf 116557292929064)) (node (node (lf 3288604689) (lf 8781541973183208931348) (lf 3288604689) (lf 3288604689)) (lf 5033730115) (lf 2105533) (lf 1008906378532012072)) (node (node (lf 14698111123) (lf 828755800930730020) (lf 14698111123) (lf 14698111123)) (lf 990904631520952460) (lf 3326235) (lf 8265123229802647207990)) (node (node (lf 1333091880732508196) (lf 8781541988576371720240) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 135254830104726) (lf 3539285) (lf 630578720528236552))) (node (node (node (lf 79174032212100) (lf 675616915825278988) (lf 79174032212100) (lf 79174032212100)) (lf 9076653869361651925158) (lf 61029808136231) (lf 954868683179196480)) (node (node (lf 12013707411) (lf 891813891356016662) (lf 12013707411) (lf 12013707411)) (lf 117111747289221) (lf 17249067233) (lf 1144026463994478632)) (node (node (lf 2214846487) (lf 999889283538681892) (lf 2214846487) (lf 2214846487)) (lf 16040714443) (lf 3457325) (lf 8265123235300205346880)) (node (node (lf 26941055082509) (lf 999913478834339920) (lf 26941055082509) (lf 26941055082509)) (lf 52232909840411) (lf 3514795) (lf 675614713043927048)))) (node (node (node (node (lf 1597573) (lf 1071931485487104008) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 936857580050448454) (lf 4228259887) (lf 4228259887)) (lf 1810651) (lf 3506557)) (node (node (lf 13758734477) (lf 936825694213242892) (lf 13758734477) (lf 13758734477)) (lf 8523341879) (lf 16040730801) (lf 9060679782)) (node (node (lf 10671562903) (lf 101166210138144) (lf 10671562903) (lf 10671562903)) (lf 12101460473106039078920) (lf 3293449) (lf 954857684640268332)) (node (node (lf 87046201075363972919787536) (lf 7674737338654227218470) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 1745107) (lf 3440961) (lf 981896877006602316))) (node (node (node (lf 4630618117) (lf 828759097586614280) (lf 4630618117) (lf 4630618117)) (lf 35737416622125) (lf 17114587355) (lf 864774700399067160)) (node (node (lf 1433759) (lf 7231916391796985692180) (lf 1433759) (lf 1433759)) (lf 175926223028256) (lf 8523800631) (lf 954846691940007960)) (node (node (lf 84122774184073) (lf 999903577189629984) (lf 84122774184073) (lf 84122774184073)) (lf 44535388872717) (lf 3227925) (lf 94566053888044)) (node (node (lf 94569074278532) (lf 882806693846089776) (lf 94569074278532) (lf 94569074278532)) (lf 120960574963908) (lf 3391821) (lf 123153356210272))) (node (node (node (lf 581639) (lf 8781532959386884407304) (lf 581639) (lf 581639)) (lf 2523156) (lf 1153045214564942032) (lf 9060679720)) (node (node (lf 11879456909) (lf 891795194289324054) (lf 11879456909) (lf 11879456909)) (lf 14161584323) (lf 69826438225983) (lf 918839882200645672)) (node (node (lf 12684845197) (lf 7010555471708161441828) (lf 12684845197) (lf 12684845197)) (lf 6376005711) (lf 3277089) (lf 9371954895824997842998)) (node (node (lf 25841543503907) (lf 891817192172601406) (lf 25841543503907) (lf 25841543503907)) (lf 53332287332425) (lf 3359067) (lf 6051198663690790535176))) (node (node (node (lf 352267) (lf 738667310608580620) (lf 352267) (lf 352267)) (lf 106115288719513) (lf 15973564586) (lf 112159246352456)) (node (node (lf 12013756563) (lf 855766398478565398) (lf 12013756563) (lf 12013756563)) (lf 56630151028807) (lf 17248821441) (lf 116556286296104)) (node (node (lf 4228112411) (lf 828759099599880230) (lf 4228112411) (lf 4228112411)) (lf 1712209) (lf 3309873) (lf 1144019866924924992)) (node (node (lf 11068532859376786243596) (lf 1071978769453793374) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 122610245066955) (lf 3482023) (lf 828744803935240200))))) (node (node (node (node (node (lf 286725) (lf 8191029983444245594120) (lf 286725) (lf 286725)) (node (lf 103915728511141) (lf 936853182003937342) (lf 103915728511141) (lf 103915728511141)) (lf 990912328639266970) (lf 3424633)) (node (node (lf 1663115) (lf 7010555458514021908492) (lf 1663115) (lf 1663115)) (lf 4228210715) (lf 1648378493358686254) (lf 9060532296)) (node (node (lf 14295408787) (lf 8191246163922941165590) (lf 14295408787) (lf 14295408787)) (lf 44535120453701) (lf 3260675) (lf 1144037459110920232)) (node (node (lf 10671579287) (lf 891813892429758502) (lf 10671579287) (lf 10671579287)) (lf 12396576851988690042896) (lf 3522869) (lf 119854821228616))) (node (node (node (lf 1335435) (lf 738665111585325064) (lf 1335435) (lf 1335435)) (node (lf 4228243495) (lf 999913472794493008) (lf 4228243495) (lf 4228243495)) (lf 1810645) (lf 3441023)) (node (node (lf 647199) (lf 7674521155976508391444) (lf 647199) (lf 647199)) (lf 140200551833775) (lf 974931) (lf 7084324427007554584600)) (node (node (lf 1253401) (lf 891806189405683744) (lf 1253401) (lf 1253401)) (lf 13893214411) (lf 3260685) (lf 8265060173910305767468)) (node (node (lf 11208532131) (lf 1071947978161979430) (lf 11208532131) (lf 11208532131)) (lf 1728707) (lf 3162439) (lf 8265123246295321624660))) (node (node (node (lf 13221568645) (lf 855785093397463048) (lf 13221568645) (lf 13221568645)) (lf 11215908654132681342992) (lf 1843297) (lf 83571944243224)) (node (node (lf 1140957193) (lf 7674728321559367811092) (lf 1140957193) (lf 1140957193)) (lf 141300197695665) (lf 206716307161176) (lf 981879282806915112)) (node (node (lf 101165338640532) (lf 936857579513495584) (lf 101165338640532) (lf 101165338640532)) (lf 114912724082829) (lf 3277079) (lf 864791192066850870)) (node (node (lf 88859811120685952352403462) (lf 7305766433879904206896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14967005383) (lf 3244369) (lf 630578716770140168))) (node (node (node (lf 40134926082057) (lf 936823495189987336) (lf 40134926082057) (lf 40134926082057)) (lf 1396180759832092710) (lf 140752589652176) (lf 954863185621057590)) (node (node (lf 936845489248239752) (lf 7305658333195195957270) (lf 936845489248239752) (lf 936845489248239752)) (lf 42336097181763) (lf 140204310388959) (lf 1144019866924613672)) (node (node (lf 120956615032972) (lf 891813892295540772) (lf 120956615032972) (lf 120956615032972)) (lf 6375989319) (lf 3211559) (lf 105561169920064)) (node (node (lf 783720904639398026) (lf 999906881764573252) (lf 783720904639398026) (lf 783720904639398026)) (lf 66526426865689) (lf 3244383) (lf 7305577260705321746440)))) (node (node (node (node (lf 548875) (lf 693629115311538184) (lf 548875) (lf 548875)) (node (lf 846773498580123812) (lf 891820484265033796) (lf 846773498580123812) (lf 846773498580123812)) (lf 6241869901) (lf 3539321)) (node (node (lf 81000834017446539126980612) (lf 882806691430170636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12953559213) (lf 1958063) (lf 116557293076564)) (node (node (lf 954846693886673028) (lf 828759098794573850) (lf 954846693886673028) (lf 954846693886673028)) (lf 44535120453641) (lf 3514795) (lf 864785691287486508)) (node (node (lf 14966579351) (lf 999900283486847014) (lf 14966579351) (lf 14966579351)) (lf 15101206733) (lf 3359035) (lf 139646433427528))) (node (node (node (lf 7158066364012550996100) (lf 7010510420318724866056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12819243183) (lf 12913153249393756454942) (lf 112159246352395)) (node (node (lf 1302673) (lf 936830091722489876) (lf 1302673) (lf 1302673)) (lf 1144019871287656606) (lf 1728691) (lf 7822284261949826400280)) (node (node (lf 18143619768329) (lf 104465953177632) (lf 18143619768329) (lf 18143619768329)) (lf 8043708269824413548682) (lf 3211535) (lf 954857687056285740)) (node (node (lf 12013887651) (lf 855785095679164458) (lf 12013887651) (lf 12013887651)) (lf 48933972254741) (lf 3342663) (lf 1008922872817385556))) (node (node (node (lf 11074183301) (lf 1071957875511640072) (lf 11074183301) (lf 11074183301)) (lf 11879686289) (lf 53332287299617) (lf 100064618266664)) (node (node (lf 2214731785) (lf 7674737328758622568468) (lf 2214731785) (lf 2214731785)) (lf 1153027620096901296) (lf 893021) (lf 864791188308672552)) (node (node (lf 10404368998033136959498) (lf 828753601907441700) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 121510062301325) (lf 3195163) (lf 8265096208204882935862)) (node (node (lf 22542605918217) (lf 7453376415266868084784) (lf 22542605918217) (lf 22542605918217)) (lf 16577716375) (lf 3391829) (lf 828739306377019400))) (node (node (node (lf 79791760605869320014209030) (lf 7231790286609372577804) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 105015642841239) (lf 1605796) (lf 1144014369970962486)) (node (node (lf 5570224147) (lf 7305703369191469744150) (lf 5570224147) (lf 5570224147)) (lf 13758931139) (lf 1153061708850118846) (lf 8053653544)) (node (node (lf 120958896734348) (lf 7674737337554715590692) (lf 120958896734348) (lf 120958896734348)) (lf 14966989007) (lf 3162411) (lf 8265096213702441074752)) (node (node (lf 59926672416811) (lf 999907981276201030) (lf 59926672416811) (lf 59926672416811)) (lf 66526426767385) (lf 3408225) (lf 8191020976244990836744)))) (node (node (node (node (lf 1106053) (lf 882780298318970888) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 936856480538820676) (lf 1433647) (lf 1433647)) (lf 15101305051) (lf 3391869)) (node (node (lf 112711552868493) (lf 882782498684698636) (lf 112711552868493) (lf 112711552868493)) (lf 4362592311) (lf 2105583) (lf 123154362843232)) (node (node (lf 10256632915856673923078) (lf 7674737332057157451802) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 48933166948361) (lf 3211529) (lf 8265006130714777223212)) (node (node (lf 10625612834976808763408) (lf 855775194571587622) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 1728595) (lf 3350935) (lf 954875279242330188))) (node (node (node (lf 4630585349) (lf 747672310840082440) (lf 4630585349) (lf 4630585349)) (lf 16040452267) (lf 123710025195679) (lf 83571943735320)) (node (node (lf 1302663) (lf 7305658332095684329492) (lf 1302663) (lf 1302663)) (lf 1581121) (lf 8121147495) (lf 83570937364504)) (node (node (lf 48930482233365) (lf 122058139484192) (lf 48930482233365) (lf 48930482233365)) (lf 42336231399437) (lf 3326223) (lf 9371927868729675431980)) (node (node (lf 10773096719422698307588) (lf 7674737340853250474026) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 12544200348022960848916) (lf 3195211) (lf 9371954915616207143002))) (node (node (node (lf 73735) (lf 7305793433487435923464) (lf 73735) (lf 73735)) (lf 12282388627) (lf 12986944727638820388896) (lf 119855827861544)) (node (node (lf 5436088337) (lf 999880487445659668) (lf 5436088337) (lf 5436088337)) (lf 5033746499) (lf 1810621) (lf 100063611633704)) (node (node (lf 981871590588432522) (lf 7305676355290286866468) (lf 981871590588432522) (lf 981871590588432522)) (lf 990906280989720716) (lf 3178785) (lf 981884782378696758)) (node (node (lf 1333088032240467976) (lf 999895880608448560) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 135254024700054) (lf 3178841) (lf 8781280757807751200776))) (node (node (node (lf 83572078723204) (lf 891789696731185164) (lf 83572078723204) (lf 83572078723204)) (lf 9076626847213796245654) (lf 16040681643) (lf 105562176798784)) (node (node (lf 14161191059) (lf 101165136805910) (lf 14161191059) (lf 14161191059)) (lf 13758931077) (lf 17249067201) (lf 981901273039798312)) (node (node (lf 4228128799) (lf 1071946878650351652) (lf 4228128799) (lf 4228128799)) (lf 14966972615) (lf 3178801) (lf 981890279936835648)) (node (node (lf 59926672416805) (lf 1071971072872398928) (lf 59926672416805) (lf 59926672416805)) (lf 12765570287955625001034) (lf 3162479) (lf 6051207670890045292552)))) (node (node (node (node (lf 1204359) (lf 6125057697579801018376) (lf 1204359) (lf 1204359)) (node (lf 7449485359) (lf 8191291226307494019142) (lf 7449485359) (lf 7449485359)) (lf 15101305045) (lf 3539325)) (node (node (lf 7527046280383705464964) (lf 999876089399148556) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 106115691372703) (lf 2105553) (lf 139647037456486)) (node (node (lf 12282175639) (lf 891803990382395424) (lf 12282175639) (lf 12282175639)) (lf 1663051) (lf 3326217) (lf 1008900880974020652)) (node (node (lf 1335331) (lf 891803991590617126) (lf 1335331) (lf 1335331)) (lf 14698586323) (lf 3522881) (lf 9371927886321861476428))) (node (node (node (lf 4630683653) (lf 7231916385199915925512) (lf 4630683653) (lf 4630683653)) (lf 35737416622121) (lf 14967070879) (lf 83571943997464)) (node (node (lf 1695903) (lf 7305703368091958116372) (lf 1695903) (lf 1695903)) (lf 1441187619047604256) (lf 7986798647) (lf 1008889887468552216)) (node (node (lf 101715094462613) (lf 891820483057057824) (lf 101715094462613) (lf 101715094462613)) (lf 100344827939109294114947140) (lf 3277077) (lf 1144008871808794668)) (node (node (lf 56628540153895) (lf 891813893100847152) (lf 56628540153895) (lf 56628540153895)) (lf 120960574963860) (lf 3457357) (lf 1144037459110969440))) (node (node (node (lf 1122439) (lf 7453376393276635529224) (lf 1122439) (lf 1122439)) (lf 20669825044) (lf 123709958095056) (lf 1008900883591462956)) (node (node (lf 14026940557) (lf 82469277925398) (lf 14026940557) (lf 14026940557)) (lf 13624729795) (lf 1720444884563640414) (lf 954868679756480552)) (node (node (lf 14832328845) (lf 7305703376888051138596) (lf 14832328845) (lf 14832328845)) (lf 7449747535) (lf 3326241) (lf 100063612026934)) (node (node (lf 10994466657705893576714) (lf 936853188446388286) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 66526963769429) (lf 3391835) (lf 6124985639985762959368))) (node (node (node (lf 614411) (lf 828753600296828940) (lf 614411) (lf 614411)) (lf 12886417590) (lf 1654954) (lf 116557292929096)) (node (node (lf 1220629) (lf 7305793441184017317910) (lf 1220629) (lf 1220629)) (lf 12027628456416746422278) (lf 3162371) (lf 1008926169741606952)) (node (node (lf 6375596059) (lf 7305703377987562766374) (lf 6375596059) (lf 6375596059)) (lf 53331750412361) (lf 3375413) (lf 1144019866925072448)) (node (node (lf 97318390292645) (lf 7305793463174249873470) (lf 97318390292645) (lf 97318390292645)) (lf 122610245001371) (lf 3359091) (lf 7231799291609604079624))))))
set_option maxRecDepth 524288 in
private def p18062 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x53a045c07901150c8e03f832285ff017417f430380ba0c0a180c05d0601071e02d81c68387016c0e141c580b6071208bc059022d044e02c8112864301fc190408d80f20232048c07901210c9603f832480e3018403845658c3215922dec6190b79176630085d88ac718042b1453d8c0214f2296c6110a5913fe30884fe8b6b18442fb45a18c2216d22cfc5a10b3d16562d085948b0f16842c345ed8bea17ca2e9c5f50ba517062fa85c08b7f17f42df45b38bfa16ca254c6230951165e2cb85ec8b97165c2e545a58b2e16922f5c5eb0bf5176e2fc85da8abb17e42ae45038c26140a2d1c6130b451586309856089a3187c268456f8c3a13422b2c61709a1141e30d84d0895317fc25440158a0e0052281c503002913fe27f80148a9b033c02b8aec8a77015c0b980d1026a07440198aec8a3303b402c8aa4897f021452d4203810a080a197c087065d027e040809e8393018c0e441cb80c6072a0f3c08503cd11a60428a36860b0194182412580c204921cdc0e3155907be0e880d502e6069403d821b00b603ac09a80331572145428b85190c22184c30084ff0a9a15942b7853b0ab600540a78ab11516077c081819908d20e6c25f81ef08221852576caed00d115d62fe85749617034455c4167892e13620b2c16709ae0592581c0d516050b361d2840685930b3426a82c88b77165c2dd4a53808a294a038c04300e12c26308854c8bd301e406581f50076022a299c0e90252044a054c0a90a6617e42f4842e80e7011c0394b078a6602a2582c0e506de030a038c13d00e114fe2fc853e96070ae40cb4b018b4e145257fc13b03312bf62d485b78c2616da2a0c085045a030a127c24f01851406280854095f70c541c2417d9586067208cc17d00f60462008c26500210466076826502312be6018808e8a6b02a429a85eb0bf61222546ca8d015114de29b80a8822b015c097811494971134525456b9582171a296c52d015114a6294856a95ef015c0e7803500d12abe09780cf03a2086c0084a97857209222a4c44d0715004602b85490bd615ac0e08011000e2a5a2a4c0570a3a15245574af580ae04bc08b4a9d81522a740ce4af38a8a15422d7c5970b5d2bc6025820515df06a40de452f8a5e02a2525c0a90716292c2964aed9586065a575c24d04252b760978adc9593013c5644ae980ae031c045806b15cf2b042924ae5855e2b8e30285818c321602570c29905752b7e31285918c32164256ec057019e05d40cb811315b715142ad4ad98b96165c29545718ae214a62f5852895af037410482528b3b181c2ce4ad585322af2569c44506ee0f5a568c4d10c0a186430b456d8bfa15b2567c25d0b0e168430782ae8c1329f412e44cb87320f9c20684ca8bbf18642ef46078c12181a566c5350151173e30c85ce94ff062415a46218c46188453f4acb8a76184c28b4ac9834e06f2563c6110add2b1625c8aba8ad318042b44ac38ab62b0630085189573016c0e88ab8957f016408a411980b2046255ec25b0a1e0a2a2c7c6230b1d2aee12d8a7d94fa132255cc03300d116062c0825a8a47184c29145778aee091230ac4a909a218542ff4ab780b62ac255ac1730152023429686110a412ace06581f50489142e2d780a90a1614da298c531015116ae30085aa956306940e14aaf80d200140894aad808a01d2555c08706d6030a2bec57d0151141628280a88a8b18042a2457d8a8a180429845058a66151c0894119815214c428285450231091e0548535048e1426284857c955318442a04aa780b200d4067812f00d22a260548a890a29154e2fc855295272a4c2b24aa582f6044a551c6110ac92a8602f80708a9f184c2a745a78c22169a280c501153f155c0cc4a8d951a14d254eca890aad2a6e0578252953302a429885050a8a045254bc11300d22a562a08a938c221452548c559151f184c29d4a8d838214242b541578106055a545c1a50381055e07c81568aef02a42bb8a898c2214b2543c0af01620ad203bc05f00ed2a1625a851309c1299e01681bc9483011c5204a318106055a2c6c4b514610abe25a84c8855b0abc05e82ac8a2314442c6450f94ce163a265c3b30ba6132c287860c94f329bc289c6210a2629e2541c09506ad2a062e9850f0b0a097253fc4b509c5297e52f858e94fb181453dc6190b011436303850d0b3a0aea53cc603098d29de12a802e94eb03fc12e4a73896a132a538ca51005d29be25e84e28b13188c2c44a6d88a2173c30c85ee94d70e74213810b077d29a63108a678c4615fa532c42709b1298e1c884a48ba318242e84a618b9a177631185dc94bf188c3014a5d8522136252dc23503cd296622886070c1217c252bc4bd0536099a52ac01900560bea101c1a90406079a529c05f01c201c2524c2df1491151e2fc8546816b02d405d802e94a306ac25843d387a601941b88304949f0dec06145e38c22178a526c42106ad01d602f8074949718442e14a49810e0dc419743d987b212ac1e94a4788b6116426c4a3f810e0b6c51f4a4586da290e03282d90609290602f80e300e901ce02f80e300e528fe1a1836b065d28f6214829309b128ee1488a398852136230ac6230c2928de0d681e6946b07ec26885750bfa186a519c42109b128c626484e10c0628be3118620945b0fa426643a38972132a1d0c3a1074600ba515c2970511) (q (ReplayFast.packedGroup 6 0x104422947e380c2017c3f14c178a2a169c17f4b4d969a023260ac2650cd5304e032805f10d20c3c5104c1180ca01841878905025e2522607c41107613036032806300be20cc4a881d312fd302e032806300be0c3418c88329813019402f886b08ea218a54ac0b700ca01844848a1d04ca11d45038a9514512fe605d80b700ca01845fc8444980f128c4214c0580c6018402f883711d204bc4914c0380ca01841ce83d690130194030805f10021fdc40487fb180311d45ffc1cd0cb52ff6094881a97f7128c4eb4bf9874a0f5a455c8ab00c2017c5fbc84b02621ff23f1c8a317ee1f8c030805f02521ff25fbc061114622ae02f8814914722ac0978135114522ae455812b11b52fd600f8017021d2156030805f100e099442a4bf38b3e18a25c0c29317012fc60978135114d2fbe213842905f52fb620e84d897d70194030805f11ea2124097893297d307440e7895a92cf019402f8849039e259a5f3c06500be21240e889be97cb018c03082a104e52f8e28d85ad061e0bfc004806a97c30b4c18482fe97bf010406d8aa0816b02d4182437986f20c125eec4f309292f6e1a48bd985b60cba2f5c0af016210f415a45b9898613ba243c323090e17ac2dc4bd787fe29220e3c221038d2b3656684868b3b06542ce84cc976b13d45da4bd589020cfa5e9c39d16fb131425845bf808601da12fc5d50b0e097a283c47f16fa11e21a0c5070b7e0d025e8c4c507a12f3e205842d07ed27c64f4884f061627c25e6ca7b04bd220e0fa888297970a442f84bc988520d4a59dc08101062cea5e3c605178b29ec12e4bc384ba161c30784c695d70a3c5754bc1883e2da2566c5eb1599257614e858c910f07c40f5888690f321e40f6895c977f0f845dec39907652ede043808308322eda5ddc0ff02c92ee62c385d4976f0e7c2034aeb810202145754bb5887211825d9c08701060b322c0c5810b352ec6040808302c90b3e147824d059d2ebe24584a4835b08cc0d681c8975b013404f4bab823e0e741de83d517530f5c1bb8a42974f06bc2584ba5834e072227fc29316f1016e02d81a109fd2e8e1b282d708ea0c0a3e3c0cb01aa1f1a5d0c4bb09c12e7e11681ff173b06a40f346218c42180a5ccc06117312e6e16b836106222d1e5a382fe973301941ec4b9786f213b2580c35b061e2c041804b95809e043a5c9c22f04a52e46291808c8c2b07b430a8b0a8adf17b42b74b8f9302269c068836515312bb601f8aec971b021411a80c2971714f40814acb862e0ebc565806a81fb03f4518843d05592b2e5658102971303f451846158c2a145a54cc05915312e1e029802e939f0b5416989ce970b08640d181eb03bd2dee1b88b7a8afb05d42be8116970708d415545ef882217bc2284a79853a29e25c0c429013a05ba5bfc39f07792df611b820296f70b7c1824b7981be027a5bbc04d06920b6c17d4b75871e119a5b9c419073e0efa5b8c39f07852dbe08f8b6d898a0f6a1e0c39d07812dae14d826896d30e741df4b6785e611ba5b2c4f909b117862f0860709912d8e20d832b08052d86262811f07a92d7e1ce842707792d761cc85d18bc217441d94b5b846a0ac22f8c4fb09b117be2f785f10b9e181c1d984a7098d2d6608683c2849f0e94202424b8496093a1fdc40d07f52d5e24980c28b3b167415e4b55891613ba1c9c36f0726030a5a9c4fd09b10fee1cc83fa94ff08d453f4b5180fe0d942964b4f803206f25a6c5230b512c06580806c969700e402c80c9011614cc55485209693108c0b74b47960201aa5a2c46513a60c5c4e5446586160c444e6445f88ca134c22f4b1b81162c6c0cc4b4381c2011c03a4113830209940894b418296049259fc20b09b1117621c845c85c30b842584b3d86da0c1259dc42702d52ce61ce83bc9527068457b8a9303812cde1ae852c966b01840c680c2858b0b1426c4b33898213d421c84f0966300c418a833d00d62b9e573808c965f0c64035851f0b960e2a596c18f02492cae25084d8892b12542764b29844a14c2593c0c107292c16117819116092c960c88a4e9647113c1c24b2185a60bfa58fc48d01852c760cc808d1637148c2ac427184e209bc2584a4f8472293a58cc53d0a4915c606a80390ae12c5e2878288962b0cf4046457183da15c2589caa915492c462278198961f0db41ca420d841a1362037c06f0c47188c28a4b0d84c609fa57dc51b0aba066257cc00905fd2b6e56d8abe95e7010406d807495d3035c5744aed875e040a574c44f153f14b454f4ab9957e2bcc0a74ab5804206f224fc49f09b12ac613182aa8c33034418c8618955f12a42bf4aad898213b2553c0f102492a960bd80ed157d2a5e01c808a952b13ac11c82b295170adc13f4a5b81da05cc29285270a8a1574089819704c628de15b82aa8c472aa408a461f81be0d3404f4571811615c40ef461d8a8a2afa30dc2dd096114660348a950a3118661af83868c2f010c55045c18b8215ba30ac5230115184e097851884f3131413d427384e612b413c46118062022a300c0c9156917fe0ba8aa68bfb034c57d454986ba15222fdc21d152d046611381188bf301e4574453382ea14ca08ac175022917de0ba8aae8beb01e457c45f3809e06f2036c05700d901a602b806880d7015c035406f80ae01ba0e0c05b0381023e03c808e83bf01f40ef414f80f6) (ReplayFast.packedGroup 6 0x114c4b9434f86160c3c0318a171336128c2f7846484c303bc34c806500c6017c13086010d1a0f8c431899f141e0c5450e84a30bde274a130c0ef0cba18041be869900ca017c34683e304c20d3a32ec0ef0d32180434683e300ca017c431865780c611b423886588c0303bc34c8c1f159e1a6a239c26514050986431846d08a609821a7c06500c6267c605899c84c325c418c896e83af075c032805f0fce0984467831911a10d1657d8af684c3017c03281d70fce234c1a288d1062e230c0118017178210cc130434581de075c02f80650fce018c45b84a30bde22fa0ebc1d7061603bc1a7834508e517be0e8865888e70c2c1878473118d11f6132866888e711cc23688b088e7018c45c8453839e19621a7c1d706160c4418788d71782018c0308433069e229c45c88c708da22c427388af1152033c5f880ed0c462bda1a7c023002e2324130c2fb069a139c0b241d781de017c3f7845300be098418683090fd61f940eb834f0c8a0fbc34c434f80be0154011801708662f0451f846d05f61f6c3f487dd06620d34273807f06c21f0c2f787d884c3017c3f641d780be018c3ef822904361fc424d87e081df017c22380ef04c2075c3f6400d8b5a16ac2a38531001a2afa0ebc44703ad098622380bb016e019403083e907ba1a441ec8c1f088a2dcc0ebc0ef08e60d3c1f483dd0d221a7460184c50cda197413081bf0b0615b40eb434f8c0211f411080ef00be219c05d80ad072a2fd4212834e8c0303bc02f884a88fb049c077805f0442219c03188370932302423e45ef80761802239c0bb015a03bc23983950bde2fd432ac4250c6b0bcc59c45ef81de11cc2518221021617bc1f483dd0d2117be031805f106e210c0e6866a88e7088402f85ef10cd0d3e24f8291050903be1a78311183203ba0e1c0cf00c6018448489a3144e25cc0978175006a0684034854d0a2a0adc55181c30576089c00841c380c6268c0308909043617dc0e18263152903be1a7831106160884031869d01de17d423684728beb285c24c8a1a88e71974238c471039e074c4d184a3130111c64a9897303a2128c4b140ef890618d4188830b017602b4031847508e211cc4d1899b072a128c1a189811342087c0778c050c9103be031806111d2049c4918175171e03bc557825c869f0d3c2f7822100ca018c50e899f0932128c51189d30452074432e806500c6267c50e84a313a607440688061120a02e405b84cd0c1618342d985ed0636115401b812f02ea17dc00882630a9a28dc50245ef87d20f741f586910216192223ec69d0c8e17bc085868e869f088405d80ad00ca11f44678395093223541a783e907ba1a44294c42516d10d3e03288cf094622fc0688529036219542fa84d7069e21c410a81f50cc117d603288cf094622fc03188b703a217d232ac03500c6019445b82290662018445288cf00aa133430685ed08aa04bc0ba8af70a2a145c5a88523119a02341a388708beb1974266860b0c1a16cc2f6831b08a20b94208840b0caa2dc432b452980c6019445b88cf094622fc0e8865d090f2b8c266447d84420c2c1888345118e11f403188b905e611b445881cf0cba194c266841314b111f6188830b068a231c03188b908da22c40e7866a868b02ec0568395093211f403188b5119611d4114836906620d1424388c4868b018c45a84a3117a074406888cb04520cc405c8021068a0d1c24f886f0526079c45d81ed156e14a42fa447d86860d2c24f8293017200840f3847c890f0b5c243480791e604bc498466b8cba17bc32a463380ca018c4c384a317cd0886319831918220882327c06500c2237409588ac8837106c273445380c2017c0a24383896a137a1bfc32b08f1088631983150632114c1bf83830441082e105825284430194507894900c20194482817500c6267c010846d12e2073c01a8af70342145428b8aa90ac2045408b81b7001a09940f485ff140a088425f89b88c67114c032805f0c66113c40c463388a6017c03288628a6b02741ab450b8a160c0a229c38307020dfc186830f08a613ec24b84a109e614d4319864f07e6018c030805f00aa20e43fc883b10560ffc10f883500fe0b5c19085bb0a6e05d4409464f874a0fcc02f866b07fe21ac32788648cd702e405b806500c2017c43683db08ea131415988550cd5193e16b8ba315fa0c82319c38306fe0c34187845309a613ec27984970a6a093c05b80b900c6018402f8805106e2fe440784c502320acc4294535817602dc031806100be01542228839100e21b4114847509ce204403d817b1599114e229805f060e0c3c186885a89cf02dc00f8a3088a7008c00b8c1508da0bec187830d06fe0e0c05d80b700c6018402f8c13100a20dc425882708a62fe422284c508361364273885304ca19ac3278c09039a126c42144e7817202dc60e445380be018c41b8061100a136c2738a8d09d6302434786330d3a14d426681750c1a17b42294a8d80c6017c41b81a100c2201402a885309de060413282270936210c0e6862d15193056187830d00be304c4258c1f183514d6031805f106e01544358c09045214d2274c2c104fd139e031805f106e018440284c309ce13a46048c1510a5307e2608c02983702ec05b8bf9088a13145b984191836136260ec2c10565306e148810b050130665e384cc9633023458c810288a7))) (q (q (ReplayFast.packedGroup 6 0x5741ca83310491106e0f7817500c201940bc890702e6236452380bb015a0e5420d849e83df02ec056847d072a07bc214849e83df02ec056847d072a0cc41a5800d026a033c01980b9016e0194031806100aa07bc2f984a30492239c440897f09d2065c29282b7057215144ca8ab10a650926251806500c2092431981d1039e222447785b103d20a3c5868b4a849304d40678033017202dc032806100aa01a428a85170a3a2aa4291850909d221cc44485330bf6086c1248263146e22522d8c4d700ca18042ff895e83df02ec056847d072a0d2c0068135019e00cc2d8851b0aba065c15b8033019e04d42d88515069a0d1c07f80b900ca018c030805f002e008410586570c5a18dc5c0815d028619340de81e70cb608f40f7897b03d625420f7c135019e019432e890b03de255a32ecb0d1525196e032806300c225fc47789cb12be03a44e7805a8caf135c26a820d0a15082e05c80ad0415142e2858065181a073c4af45b189ae135405c80ad00d218cc10685b103ae082a2d8c50b00ca195a23ec5b10cb60e3c21184f908f9196e00680ff169217ce1a5800d026a033c019855b158201a42ac852300ca135c2f9808b03d218cc2ff86010a16195e6068af712bd180600b8ab48bff02e405681d704a517ce032806311022c2c25188888b63111c1a5800d026a033c0cc434b80ca017c00688490696218a110c44d044115f603e81a50a0515e601c84e9819202321a5c4e9075a008c00b806500be0ebc42b82fb07ba0184400812d01d210a42bc805f00ca1f4c07f881902de03241a545798046005c17d842900c6019402f883300c220045bb834d10be218403f835904c2210410d80d9153205d440c44e980be01940308801025a03fc0a2864108b3109c5b444218d1a0fa4348441f8a7a1542123c023002e107c123434b80be0194030880102ea03a40318833017202dc02a81990ab61514299811304c60d2c428420d802e008410681bc876b00e40648b18863709942fb42c7825e1082162c4c10c95023e0fa808e84c302e405681d704a6128459f41d7858e0b12006c00d01df10ac5cc4011817202dc27e84f5056500360eb8261001a13e418d830f06160c4407780110946119a077c3b51432116450b401184c213e42338261001a0c6c5b28311061602e405b806300c203bc4a189e51202266c23280cf025e05d42fb81d1043600441318a0106970b0415540ef83ae0984006831b06222d94031806101de23c4474846d03a2238c149816110ea07d432640ef801a0c6c18880ef00c60d2c4c0892d08da033c0978175068a258a1a5c00d06360c44077806301a20d2c4918c0508da05d44a9803503a6108657d80688697003418d81d104360c4424c846d0cb618b417e8475129a17fc4bb431b83ae098400684f900ca0c6c1a5831706321084506434b80ca287418a8421141d0c6e006806100ca0d2c4828949025e033c031899f01de0c6c507803709d201a40e884a3168913a60308065120a25240ba812f019e2bea18dc34b06fa0b9418d8bc50b610d2e030805f069605245f586330c6d0d2e006831704c2075c1a584590046005c1c784e9179615e417d828504fe13145d54579817202dc032806300c224fc47f89990bee099413182ab13fd13a624c84a300ca018c0308b4512fe23bc49589d5093e11b409980cf02ea08a44af81cf1526004413184e9138d142e11d81d118190d2e27c806514420c5c18c8a11143e0d2c23044a797f6289a006c26103ae019402f800d0a16218c4308313094e215a285c05f0a16219c18384a710b515de27c84668a17017c186830910b2129e27c842088b71884157442188ce0ed601180170776091e21082fa801b09845cc806500c6018402f800d109220b40a488ab0872192c32484b5055e180c51784df08ea191a006c26103ae2e6407783b5094e116c22c806500be0034123847d0fa60c243e8424780ca018c02f847d0fa61f2c251849908da1f343eb8c010f910036253806500c6018402f805500f2003441987f910260c242518499026205d40648831105620ec236821f06d2207c2be81f504c62a2c123400d894e019402f800d0a162064064846d0946208c42081a1007607340fa821b036e09142b085788a17005c01182fb08da128c24c88090a161a741f7810b0c8d142e03c805f00aa0bf423a881d108a20a40ba80c9043607340fa8576801b019402f84a309320034285885708ea2172285c06500be0c242858840801b019402f84a30932003441f830910810036044807900ca018402f805504361f1c28588570ffe205c42e813102ea0da454c800d00260c0a285c05f01121f1c032806100420c2401e8801103204c40ba8b1b03d207d42f98822894f116c22c806500c6018402f805510c6201441b881b02ea11f43ea80790192129c42d82d3094612644218c0910d6086c1b4850a894f017c031883708da128c24c8827108630245ff447d802e13fc26c43b5871e09821a5c023002e0d2c1dd82fa869f24fc187894084c3180413080ef0d32018c02f868d07c60d3c41b83b510b60c1c32b8866876b018c07786990d1a0f8c02f834f106e0184402886900ca0b9426686050c06173c51783b9076a10341cb84a70d2a10f41eb869b098a11f427146578932302434b434f81de1a6434683e304c20c3c32b834e88a7) (ReplayFast.packedGroup 6 0x128c47881d101fe051446f81350c6d0826030805f01fe2014186830910061ffc10484a30f8a1fec1068b9900c2017c40280ff148e05143fa846d026e1fdc0fa82930c71091e214816e836f14942b181b6845310341cc83b08417144c26f41ef81fe2f020e7c50d0999070e2b78456825709b413584b0822705d4124405b837a11ba02ac19902ea03a456d40118226007c008830f06220c2c02a8a17048e15da02ac113001a0044095801f061600cc18880e901fe018402f8055028a18ac077805b178210e421986410c96190c1cc840d076217342ee83f707f20d8416b817b157e150c2a585030b5e0c0c25d846b0951016e00f83110616003407f8a1903de082400f830f001a00cc1888063134a227c51284a700f20b5c585851500b611b44ba411382260044006812b04c1044e0e1800d002204ac00f830f06160c4407480630946073c232899b0bea2c2c10d836908ea145455485b50306044c22d8488839f007c0088311001a04ac18780ff00c6018402f846d08e2051431b41c38022007c187830b062201940308a1707b210ac23681cf099a183430785ed0b3e070a0e7c063134611b422941c380c6268c4b981cf03861152008c01f001a03fc02f8011061a0c2410588590452083605d80b700ca0184011801707b2083417d8b73183e1112114c011001a04b4114826180be03fc03081450c9108a6008805f001a04b407f806107c62f040a28640841700341058010841b14a421083dd07c61a62105c12d01fe0194030805f028a0f641068433041608242738bba841b19141f48648841703fc1e0864107c61922008c00d003e03fc030805f0416051400882fd0c8d0046105805f001a03fc03081450c56206c03188370452098c132885304c2017c00680ff00c2051440d801f10ce0c1c106885b0c8a091c008846684c305d4031805f106e03a425188430436092606a8a98845318ac0ba805f01d20154114850501ae035460388668453018c02f8837043608a4421849b10d5088627984d88417017c5fe800c841302ec0568017069a0e5427f84f9048e1362103c17501d22afa0c1c183157d07be011801703af0d0c51f81a196e60bea00fc34b001a0194031801f1266247c0eb892b0342081c0f782091236073c0568065017609843298423072a19641c08946840f02b400b809f03df10a413041a180ca018446e80e900c6247c07f864f00660154011801710ee01e406381ef0a4a022c04681e90662180448d8af70342145c2818a8f05ce040c49f83ad05f507be0328877018e018c48f80ff0c9e2b0457b891b08da128c49f8315128d075e006801f0696019403088dd01d203fc3278063123e2c2c28a85170ac22a3c29180d10066015408183ad03ae251c0f7893f05d60ba4046857d10ee249c578891b00b601fc3178347128907be0328023002e0bec198834d011a21da0ebc06300ca247c0e880b900420df418a834f08da246c0d081b703d207ac0f38926803f0d2c032806103de007c0eb817512060c6448241d78696003409a806500c601840eb899d12062744074820683af0d2c0068135019e00cc0328063062a08340cc855b158201a428581d7161611b44cc41d780ca11b44e5401f83ae0d2c067800d0066019407f80b900c6018400f820d0416261c47a841b02ea0b1c2118b4912ce2d4c56b420b803e08341a58319062a075c0068135019e00cc07f80b9015a01940118017049203a40ba820b058606642ad82530a7a2e0408183ad05f6283a106c4470441082e0eb834b003e0c54106800d049203a409a80cf006603fc05c806504160adc16083ad084e040c0b785390a7e2b5c554851b02262bdc4b642c1801a0d2c00f831503ae083412480e904160adc0ba8135019e019407f80b9015a0154011801704a6126c2508b8105f627fc50984d9044e09941af84230a0a0884318420d80ca018c0118017041a2662124c06500c2008c00b88ff041b2fbc595420b826a00cc032817515ba153413281cf13fe11b44b6401f83ae07bc1a5800d00ca018c03089eb133a240c074801f056e0b0c2398adc803f01941058917016e007c595841d1461082e0308065120604d4019820b00c201944818063133a033c05c80b7015a2bdc4b7825304122e7c0f48899136e022c1438a5b1405082e0748622840f188c58541d78696003409a81d703de135c26a8463088e033c019806500c2081c10580690a3615740cc817502e62362105c291052602e405682c0840f10cc27341d783de106c103800d01fe059410384d709aa0d2c006820d0492088432c850b03ae082a124c135019e00cc05c80b700ca018c030899d1206245c4b78175039e153428c82b704c609941558a02840f0d2c032806302ba092444c88810442081c2f78888840f018c032888109ae02e405681d70cb2094c0e7820710f5106e0f7834b001a04d407f806500c2017c4f5814304421912124c00d02ba09241a581350066106c110806300ca267405c80ad00420a4c14881e7136e10d412989d0886b04d406780330c29106e0ba80cf017202b458d82c703d20a44160c2530c02142a124c06500c223d44818873044202e4032806100420a4c0f3865f11d607b40f885b083df0d2c00680bb017202dc056806500c601840f7817502e605dc0bc88f511ce236447d89070836139c16082b1086a)) (q (ReplayFast.packedGroup 6 0x27cc09a80d5089a0d12228c42b031e09cc22883d70fa61d7a08dc28504fe046c0a2468d89ca2e843dc842d0f79184e3c782eb0f6517b624387a488a31144266878f0f761ecc3d2868d0f811146302860d0b9e17b422882290f0a1e6430987b088a31edc3cf86b908a1146628c874a8ecf18e43b9476597a2131425782748ea30a643ec465d8cba1d42327c64f0ece1dc41ee87788c9f193c1f183df0ec91f4e25987730f1b1e3c3d983dd0f811dce26486050b221f4c3b4c3e307be1e323afc77f0ed20f8c3b945198fb6138431285910fca28ac3a844e18a32138425d875e8fcb16442e7822914561d5a270c29909c11f6e14c8a848eb316442e7875904521f4e51587528eb328ac3ac47cb8fa61f2a3a5c74b0fa61d0e3ed8a730c0a173c114895d0e851f864f089c1057224d23efc97d17d220f236cca2b0db11f76028810e884325ac426898f13de27d401a8be908411f6e4ae87408fb32c5c12e4273838e063c139412382462db23ebc29905122b7c27247d38eee10b43bc474b881e1f4a3a4c7570e961d443a4868d0eb51f4e1c187cb0ef11d36191874d0121100e2b782e70ac10dd651881648607107420142e784b60a6458b4193837e295a0afc29302be126c107415f88da06e40d8801f08fe0dd40438293091e072424b849909362dec26c830304261074213815f02c6024c579832f004600ac17180c303260ab40c88b3516d9064e0c9818f05ce13141eb47cb8ed61ddc3b8868d0ecd0f063be877e85cf096413f84b1028612cc32082e71576191a0c9c1930246064c12c827f09621f2c259811d15761f341e087c5885a1ea43c387c50f390f063dd87b307821b023e8c7670ed61f143b847cd8eb61c143de87af037e0f844c647cb93c6244c14389b28f8b0e043e2477d84b6161c30784c9055e12dc3be47c988462d923e3c061016e0ac413943ab875610123e2c2eb07ba285a254c68909c10e0e25483828f872b1c2ab46ad8e460fbc355ca6b0d591aa635583e307ce1aa2355c71d07de1aaa1e8c3d7165a0f423d5c0b1015e0aca3d3c82111c2253c4ad8965063624623cdc639098d13d65dc822888bb13d422e479393b222840fa89768f2313ec1654755881a1d523c4c5cb0abd135e25a84d68def104437b476189e613c23a6c5a10a4113be27984ee8e5713cc2dc46bf97720eda2f9c5f30f611af6208840b0f551ae61c087888d3b10442fd469994d2096a1eacad307a91a5e1f587828d2b02fc1ca4691874e1092347ca8f0b511a36175838107ba29b411443c182022a041e041c38702070a029c05314ce0bea344cbcd0c49090e121823d160d19fe0da84868beb05340b4440f8bea103a335ca59098d19a608f82788cc3006c01682fa881f103c209840b0f21103e3c9840f0f4d129e216871487c30f8432343e587be0f8c1f386b4813710a404d84a687c30f841f2878a8cbf1ec41f487848cbb1d6c1ee87488cb70b9c32342678972099a32cc411081a1ed2327c64f0edd195e37c81b50e59194e12082ba8c9f0fa43b1464d882210343ba46478d7e1adc1ee86bc8c8b003431f43b1881a0ec2321c40b0f51190647b898d1096270449a831b13c118e625a84b9096e1d8202dc02d003a016a31bc6371412113c49e46378896112449c46339276281c2268a0a8c63040c54881988c5f161c316c41309a118ae2e08bd48c4f0e045ea462387da0fa453586b883870fac0e14621836a096a30ac7570eee0a6c3dd461387021142300c73b036a1c1a20cc419073e014c02783c288b70a6c22d45ff8e9a102c3a745fb8e56102c396450d8a1a13222fcc429150517d6206841508221e6a2f9c40d08221eda0e1c195038517be25b84c88bc300b400e82db00b516d617d846e8b630034332459d874a2db22bec36b06ea12922b8c08707420ef41df82db020e00ba212c4c109610bd621282f516b115be006868a8ac700343444561801a19ca2a6c189056115260a6828c8a7f027429ac2930a2710a4289847d89b2128423e4533805228c2294c14d02d5132e08084ca8a3312f414d84e08a270274149842909d1143e14c82af14be0a22254c4a90c4d142e1ee8b5d0a0b0e645e7450387322f3c25a85e08a030ea425843b187320fec53083b082430ea40908b6c89d3127c1ab446389f2118a273c28d0a1e096a26bc621098d12a630382ae8493093412444a785ee0d5a244c27d04e511f6236821484bf097c1dc4473801a19fa238cad1099911ae1f6859c88d312f453c446581922c6a22bc18f16810b0606982c0841b033c106445581a62f8a229c88710f110e61d28b60886b033c57f442181a62c0207ec19101f9106e10c857085870204161408f8076023a1e0c40d177d0df60668b1486f70334598434f81ae1522192c36506490d2e01885f88413062c1044303885214d2167c4fb059d0bf614d8a6e846708cc234423786f608dc061400f801e0bfa174c4af04ed071e1bd819109d611120d2c1a5038d0b9e45187fd114604c440a42c7898a0f3413b42c380be036c52742c18632113c1c542658d82019c3854261882e0e7c202420b896a082a124c4fb094908360bd812f0a02184a104c37307fe111200fc42305262d92008c313067a00f4066835b05a62f842d485ab0b46171c17683e10709003603080630022007c0068209062223a402f830f1212) (ReplayFast.packedGroup 6 0x13141e782ad04fe23dc4f989e113da244442589c1131a0d6c068811882bb0ddc182405b80b61074102809d15e611bc025865b037a2bc4281847b04f2120c24b83a509b229440ae8161049e10ac235838307c1140e025832b013e02c45d2811f01ba107457981bd15e211ec24b84d902ba058412783fd14a214ec2358284897b15fc2c385890c1e0abc32e84bd16d5129e0e581b5094e1c5a08dc191088a0304158405b80b6081404e846f0096196c5bd869308520254193811a87831c4c38b85030e29052e14c82bc8237012c0d88af3010206f4578802108f6120c24b848f09361364061815d02c2046c14a814b0efa16041e0414b829616342c0c6990d19052e13c8ae3099a1cfc38581238b02194a08dc483034e06ac08d827f0a76052c13c83e107ba193a08dc12302361d92349c09f01660cba32dc47908fe06a41df405b840a027402d45f7932e2724429893b0bee23f2194c02d0652164a32bc27f0c8327844fc84dd13f518960a98404840b0274237820502bd187e4a684df089a28a229dc8c11222212c4e0898d126a1f8429d44d182ce11e21a0c00d0ae21942166c1630295097e382842d0e01072e371842d0dc1072612f87b2823b19a413f409d813a07a4026811d01ba126c04f834908f1070e07481751531047604e81e90876047427c81438846119a08ec46d013a07a41728af3011204745bb82db06922eb4058811f059a09fc0e585710392050c0e481db14d60d0435287050dca1bbc37984810826070a1a0c2af0c0a164428786cf053a0a22166c1e90d25050e0a1829d05321b3a08ec11d084e11e40b3816108b1072638386f10dea12041a0411d823a11fa0a1c9af12ca07ac4dd411d823a09fc156846d013a07a402682e515e6076c0d685710392164c01682fb0852050c36b86fd0e0a1b9414e841105ce0a244dd859503ee13420a1c1e90b2600a413f8af3035a15c40ed81c9055a189430f82cd0286056422b86408c4b1894327461f8c0e120c23c46078fb61d0a2c9c3bf08f1072613c81c90e16164c303879a8ae315c44108be9129d047608e8081009a02740f482f3175a02b4178861e86070e7c181434188260d02323c6210dc517b60da85ec823b0274323811c83ab06d40ea464783d208cc23f463f8532193a312c4b5055e181453d82990a1e096c0f5850c8be70a643b84463899a18142e78a7b0b1a082c23185f304520a643ba45f38cae096a231c42d181e0a643b642758d7a17ca08ec11d009a02740f4811f013e0bbc23c847f06f22d6c312819107b1047e05880af05610476026811d08520bbc04084c5023e0a14231825504e9047e57986690cb612bc166811e84ef1314334828504ed047604e81e9009a2eb417d80b1005a079c23f409d813a013408e80dd013e0d24129822d08fd14062628500877f11fc24781e6823b0274236811d16ee0b6c1a48bad01662f6c1cf8bad016202bc213843b0d2609fc0e58647080a10cc1588af3077e11ec0f38ba7079e19043d381710ae21b2436182990c7d0efe213849709b205841df4693975a02b402680810c3f09545e94257853218ca12ac25504ad118e03180b90f8d04860908a7717a510ee026861e87bb0a642c643d58e421ce41ee872e823f131408f83d507ae02fc18241718d5a1cfa0a1c3a506050476236809d010211e423f8497093212342478a4303ce0084349842916ce025426c80c302c206bc01081ad023a10ec231411d82e22bcc0a183d902361ae408e86a907c110fe39c842d0e690fae1c1869682872bcc0408b25031e10fc091827f02861e9c2b886410d921a8c1f586c48d27079c0d7802d005206b40268af3175a0bec0578427056213640ae81610d251a5e3eb87188d27109c535839d17a62f041428407024a11143d3831b0ae21b24363842d0d9915c62b887de82bf057c23d425784ae00ba339c36f0729197e32f86b307da1e0232fc3e707be1ad232dc159028a052c08f827e89bf137c27284bb05321dea323c15916e518fe4ef844f125d09de13b862504e918de1f586c08843263c4f7842113f90f861f086470d2e1eba312c235031a0ac2235c3cf028911464fb84dd13bd108623a842086830e041a0409d813a1144149847908f61f240f1846a863723e44c789c3109a278c18d89368ae3074c0e6882c88d72ddc02685190ade15c400685630d0a19cc31f829908d515c65358b768a33109c2b844518526008c20e816682a30544082816487531a4c35083df0d350e9e26283a904ae12c2011c2930046109c0b34107884e0e840178107077d072636c86e68133103c3e58778804712340af847703c607840ed8293092e126424d81c909b2108c0118215036211b404c845104f1026604c84830a320e9c57280988a331f6c14c868d0c4a1644144445185ce193a1d3c7d10ef10b7644b8a17139a2854065833506b21d3416882d706f2283a13cc78d0ed2197a04cc0990bda121c3094273823e2d841ec83a70609048e0e38445031e09e204cc897142e285419a85ec8047108c204849b093202140ed809301320814579816308de16d41728a4300460b7406184510236052c13985190c9e0f64091850f031a1f3414c86368a33046c0b886b884e7120c215818f04e614641c1865a88a305c408d84510d721d7c3c681230ecd1ae64e088c1131a24d44fc89691096)))) (q (q (q (ReplayFast.packedGroup 6 0xb9414f82350936047c5a1844508f605940ed81ad03ce03fc014810f024e091c146864104c604fc10685f3030a19641dc85cd145e177430f850509ba1c040da8974848f1d4438c41ab86560c7c23782e5029a06ac24d848f08ee1534123824f04ae090414c84531355095e3b883b10eed093e37e83b10e01091e39783b10e6906ae195847b017a08b414f853303cd039e19584d902ce128423d81ad02d60d0c104824701e6062451880af030e01d4073827f04c6095c13a85f681cf15c412f831a8037026c0a0826d00960bac00d80ff023a06c432d804f15921a4c577832d08f6120c24c848f01ce093c215868909bd04761d583be803709b4175809b0282012c00d865b02de13540a882cf091a12642478477174a0594073c0870ac6082407384a90a9a01dc0de81ab04ae04744d889c103da224a12bc73904ae1c62170c9db13ce13744f4401b84da0bac04d856300960efc237828b010e011c00d816f09aa054417082ce875711bc028828a84eb1e4c26e827486fb021c309428b8a0616d20f8c28b135a222c0f88962851b0ab432b428b851607ac0fa8884851721f40f6895884eb25d444f81f513ad092624187da84070a6414541538e26104438b409b84da012c0a9809b03e711e424c83528137054c266860514f6012c195809b04ea0df4195831f0bbe164453d814d0492096c14681f30ac9026e1d584d516f6054c1958141013609b402584630afa120c24c820b06ae10ac101457d894a11ec1a1846f0a932bbc027816488c70eac5bd81530656026c0a0826d0096082405e848309320d5c101c2e50c0e118c1cb8bd0817b135419584a508f60d0c2378615040602f451843ab84da012c0b3847b02d6076c26686050b2215220a9c153005a00742f081bd077d054e136815308f2059c28383be82a713343028a7b01360eac0a9857d0362096a2bec56f081e021c136804b08de16d400d804700a205bc27ac4d505c30b8424c848f01ce05921e0c60104b5054e1d5809b04da012c1e081530362121a254c017008a039a246c2e1035211ea0a9c4d5081e021c23785b50036005c02382e109061264247820b0856093c073c15301cd0f06136804b02ce11ec1e08aef009e05ba1e0c26d009611bc2da805102dd0eae060848d08f62e742da801b03cd02b605680b904a50df653a816486f7095413b415582aa0eaa13bc3a516f9026e13682eb0096050411a825307220d5c17283530656026c1bd811f046a126c266847b0c0a076c0f382330eb206bc13b437b813608ec539860f0b3e2b8211ac22d046211ea04dc2eb01360cac11a409b8282026c373867f0e350ca60da8ae28137050453986050b220dec17583290282047c2b0849b094611ec04d80850466095413b437b893611ec23c81db063e0f043be8289053a06d436742eb8d2e0efc2f0849b0b6a11ec00d822d03cd0b3e0c682ce85c3129423d83950162079a16ec0af0d2909b61368429083a134c0c6842704da10a420e84d3059f054420783be859726ec44681f512c9039e07380c2856b1e1c3dc87010f521e743ab82eb037e264a14fc0bd15350836319893b10a623f4106891484db1a5c136411f823e2e4a136c141085210741074019803204241ba42498e620fec39b4235893611e2107c46f093611e423d82db045a0cbc059825282830a443e484fb052229940a041c7807a0df20a0c4fb0522050426c418d8cb6103c0a8c48d0afa11e20a0c429083a083c27d8291009619740dd824d059e084c1658141050601dc136826b053e12c40a8848d038e12640738b9917190546124847906d602720a0c291049a084c0dc84fb059608d414a82cf03762bac0f48429083a06c4093827d14fe0ad40b280b7015e02fc0a88191031a03fc0a08395005e09642368249090611dc16e827907b20b8425984a885bb0b7431c84f502c61f1444f837b10d118e631c8ae3098d1a660c380f902491a5e5cf849b08f506260c48a308cbb10a420e820f0c2a19745ca81090d272bbc235465d841e1854214841d09f60a440258165146206241658b9f08d518560148b4e86f70dec513420f89f60a4410784d88c270b6c017459385b614ee2be832e8a070b6c23743bf877e11e2107c04b0522083c20e84290a0614ec1dfc3bf0b03006c01685b48a77012c148820f083a10a423c85038bc211ac2da832f00360d1606081e6830b0d140c2817712950d1628184dd113e21a44ba894b134a0d14513450392ee21ac4a689a70a0622821a2c0cd0689140e064834488d711ec23f848d081f1784197420f849a08520b1c6130f49016e3d787a305d61e2a025c05b09f60a44532804a81271264233404b80b613ec148808100962f2c20e8423085211bc0268b7705f600b416c85930126093410782cb046a11e424681c7166a0f62095c739036a1c12025c05b05221f2402d84fb0522012c0b184d88097016c27d829115e6103c5e5841d0852012c049824d059e0b2c235812b050511ae23582cf04fa0ad40c6814489eb1ebc3d1878b0f6a0bac27a825a88d7030411c83950491103e02d84fb052228ec26c841d15e211ec23f848d013b0b8c197404b95e2012c0de802d0d2611fa02dc09d16be016a1bbc42716fd026604c840f0c2a0a6c3ad842d0e910816241847a80b70274237805b09f2108c102804b08ce0e3c5bc4119834e) (ReplayFast.packedGroup 6 0x11b400b82930096024c0a0841d002e012c014828b05b60062010c02100ee005c0dc81bb036210a414981410096057c27481db010a0bbc201802f020a2e0203bc429002e0a4c02580928043005c02582930282008404980bd0426076c0d887c90efa143c03b40bd83fe057a049cb2b04290086211802108de06c4572807784f2121a029c41d09a6057c0148b9f0a7500860a0841d002e008416d80288043050420e801700960082014c02308f1008617d802308f2006619780bf0031006e239800d07be1a1200bc01709f209b45ba801709f209b40a0801b0f9200a45db8b7316fe0634028815b0b7e0bc4142826108ce10dc010810707260794247847a805305041368093002d006e0918017803609b400b805304f20bcc01483c50f821e3c085863680a7005c0a0801b04da012c029856300ee0bcc1aa8357078a0ef4043810d07422d9c0d4849908f501de0a0804b04da006c00b864f03e60cac03b835708de12640d8847b03b60b9a03bc01705de0bdc0a0804b04da006c029864f0c7e0f5403b83e10ac607cc0438a3f064e02f412a82730a02046c222837d0cd20a7c11981a708a6249417a844f136902f6156827f16f628fc4ee830d13bd01de08c86ee80a718d402940178036005c13c8171049200a631187bf078212dc53e40178282006c1368029002e2dfc32783a508de06c414640538c9e0abc30285910179005e0148141003609b400b8bb7073e2dcc17882f901fe042c142807700a6056c2038b7b159e158c12b837b055a0a644ee8847125e04ec18886b680a700a400b82f904da13445bd8b7302160bc41cf8bb7009605ac1048b9907a6048434c40178052006c136814100960bac029811d077e16045d9832d0516005c02384f516f6193c1d2816d093e059c104847b07b22f440ed81ad097e044413f8421097a114412d850f089204aa014c029041a11ba014c14104da00a426a846b041a076c0d6820f03260b3c23c82f9090607dc5b4838302160a1403b857107ba072a014c14104da012c235820d09b2125c23c8029081e16041a240bd959e039c101401b8036012c09f80bd071e0bcc52640bd827e050405e801b04da024c0c6828516fe0be408f80770e7e1c2c3c78265036a11b4410418d82162dca08fc13f003613343028a7b03de097205ec01b04da012c09f80bd071e0bcc1ab40bd827e012c0a0826d0036024c0c681eb0cb610642f0811f0cb6178420c81b1073e0a3405e41eb88de0bc417c811f0ac60e7c05e828d053206d438484bb03e20aec2cd85990b2228bc0f5820283e32edc11d8204817b158c5db877b017a12ec0f8829d06f61d1a0f8c25b0afe28bc55e81eb89c605342158260823f158c5db811f0e31063609f801b03de2b3a049c4f9041a11bc0c9809308f104fe00d826d027e0e3c2bb413f8036048e27c826d05d60b3c27c8066823306d409140ad83d60aea033c43308c1006e00d826d0096019c23782470036050409f856f00ce11bc30a826d015a1354283818d010e17845bd839f083200bc1e18aef14a2042c0ad847b00ee101424d8499023102b60f88067827e006c17282f300ce02b4124c7c10e161e940da824e815b019c266860514f602b41e08481082611c2033c73f0e521cec3668723099a0e0430585b3063a019c35540ad8bda1bd2010c02100c602b40de8340846b07ac144413f803609b40258249003609b411a813f0ac6006c0a0826d00960bc417c825704ea11fc23c865b03b60214241849b03ee097c08f41f784ae0bd40fb82ca85eb04ac17341f785320b9c3468bf303ed0b2e21f83ea84eb158c12b82f905e20b9418f808700520e7c08f827502560a3213ac28d036a1bbc379838104e90a3614c82e715aa096c0ed814d0afe11ec2028a2f090610ac27242758902104c315425f8ac60a6410241f78ca60aec14486f303ee1654316420594d60dec14282ad0595047e365837b023d00a617c802909aa081212bc7190ef21dac05e824f84b61204317413f803609b4025813f04930bcc5b3824786ae126423d8aef073a0bd209fc01b04da04fc11ac46f16fe083632d846b081e06a41a241f188de006c13681f0827f04fc0d5824908f508163498192805300a4235413f85ca012c0a0826d003604fc539860514f6081418f84790906082c2158303094e096a102ca7b0c8e16f453d825b036a1b7436d84130c4d00a620780c1017e079c0148a3102d504fe09f846f040a13545bf818d88d62e7c0c6420582ce11ec577810d02dd07c626c849708f62bbc08683c4827f29cc30585b305ca04fc302859105322a14241847b03b60a220d5c1db0a1d064e1078592827f1c4438786c30e2e0e0418e806714d61a9a08fc73d0e1a064c2c585110b2218a451584e103b6081205ec1b50dc9026e04d87af08261e5a04dc411082a1e8a00dc09b028209b4025801b0efe1cfc3d987c10e1606d42088241017a07cc18f832b04b61eec2bf8585073217742e983fb0766039e0a68bba817b1e3c3d9873f05d61e940b18481070202f418f84790932059c2838960817b0e0420885c1067d006e136804b003607cc073846d06ae128c24c849f08f602f42a440e7803611bc17b826d01360504025831f06560c9c1a180e709aa06ac08f84a508ee059407f81f1027d06164d4888312a904fe39787390e6a1c8432c850a823f)) (q (ReplayFast.packedGroup 6 0x72411b827d097216c211bcbc101fe18220f8c06500c216720e9c2a104f5073620b8b6481730d6c17f40b787e6053a056c297015a28aa02fc2370372158c006865103e21584031805f0d0e12dc05b826b017214340e981cd105d02e60dc800d046e02dc13584ad0ac20a6417c868a816f08dc006856100c6018405b829504f6130c14c868a816f158c00686510ac21a1c2f786050b2212dc0f880b9016e018c02f850d03a6073441782b10512076c05d41f1801a158c0f88686846f09fc0dc41c980c2017c0a441b980c2017c0dc81490c8906e6030805f037100a615481c8804700a401182a48087010c03a4117846e045a18ec3fd06e60272139c35f071508de1b48272803304b400c831a837f06fc40581750fe5078e0f1847a810b021411b431b8066033c09a8068862b2f1c516430189820b641808304860f292404e83d6844f10ac26b4223844e088c4bc406f80de300a0fbc48b03ed0c062208b9685e305cc178414b82e6052a15ac03705690bf60ba8af48467035c119420d881a0832033c42300cd09b6199826c84eb0d6c13a42f989e62d520b7c0c702dd079626081e482af061c0ab404580be0112049c0e90125019e26a806685eb111c34e404f809e29c2178c0c903310bae0f6861085d312ac17442e787322ef41fc80ff0be90b8e48e88e5025e20b2143c979050e260a170c43d08710b3e21e83a516c505b601e82ed02da023202dc35b00b50b2e0ba8198858b04dc0b342c3826e2bb20a5c135029500a601181c900510afe1b28268830b02240f6818481470fc42eb85d90b4e156c17f80a7014606620f9c36708960bfc0f983f0857b0d8c225842e856b0c5c0918ac304f10ace09b816715222bb2088c0eb02210ab624582a5898213ba151c4f9146509362478b1e82d30a4c0b441b98372093214fc0ed15710a7632c86430f5d094e5e582528537035c59b428f889a10c2036c30f00d90a3616c83788517172c12c424988920922132c17904c90a161c2833114920a061f9842e84f3033c09d806a84eb0c1c590418d81a20632139c54b0b5e0c02136c35904d30b54191426786b6171c2d58be084cb0d74525426180be0384061425f82ee087429640d38c362e1a036c0d300d9096606c838a84af0da4180424f87c2197c1f283ef07d21aea126c935102a04cc46d424986ba0852123c41d0c49072627981c884670d6c227830d071508560698b2e84272b641c3420f80260bfa106c3990ba20fda105c42308b906de2d781b6840f2dec59e8352840b00b4015825884070214043847e83ef10f4556417182e201aa0f9c5a70bad07c625b8aba83df148c2bc41eb819a04fc19a8b4c80ef034c03b41e588822f720e5c825062225ba0e4c4c1088613c20dfc17b02e61fd20cdc44d033506ee07481750c6100860208020836f05dc06b8536811f00ec0fa81b7011d063601a818c83732fdc09d812f11ed069e1b983ff17b106561b98bd883272e9c25f418d83a601a20b8c51b0bb60fc20b7c03100d505b62d2852a82cf035c5884163861a2c8a0afc4c109da10f40aac373065d0546147824d0f21052e01980eb019e053c00c806a828b0d9c5f0414186b62f8209fc36105ae0bfa096c0eb02e6053a091c44b02f210d2088c033159503be13e8be48177122c23d406f821a01bc07783ed07be02ec09184c10221048e33a8a6b0c790446086806f01de0fb41ef84c5173210ac088845b0cce29ac31d4111875229ac32540ef80de02ec086806100be19e4077844b032a192426081450d4203fc262866d05fa29a412e40ef817619e426086a1173210ac262866d05fa2fcc0a5406f817601bc33c80b9016e1314260866d0d420acc14d827f13c101be07780bb098a1304037866308d219ea037c4c5017202dc05d812309820acc259806f052e0a64337406f898e183c2cf86030b120034093805f09ae19bc34f826704d2214c5e181bf01d20af4088806e82471314086812d017604fc031828117d624d40ca86770246263209fc12d017618f426b829b098a18ea096c0bb098a0a0409687e3058904b607f84b3178504ae03180610911048e23a820a8243109c52e40bb8176130405b8b99088a0a4420e85f0823f13040328061023b0e9421e83da823720b423a88488223034406782be821b00343424107891611e2082c35b08a9039e094820681970644161408f8196023a05ec0c9152d026620e8154812704b430e4077862a00dc035405b825e11541878547022a004c0028b46808b0114538405388462ed2025c05105f500a62488b5680470a9415180c28043036c04f40198a9e145a00bc017004211bc0d881410032100c0ed815e8033005c149802108de06e400c8b3b0376109c1d083bc8043005c14980190096109c23e4019802e0a4c02585130032005c149804b0042024c0b7816b01e62e52010c1410032005c025841d08460084269815f00a6008c5cf802b094a2e5416e8374804311bc52a87dd00422f640144021817e0dd200cc04b002e14d402580170526008400c82150362084c0ed852909cd008602580170526006410a81b1042606b4010814109a6102420e842300a600a40a8802300560b8c5bd8593094a0b745ad8a31088a059407f807717a209fc02d407784f2058c0e4405b81320b8415a89e3085a016a00cc141003202f400b401988de) (ReplayFast.packedGroup 6 0x1b64c8891d00ba0754027898b00da0d3c2e385c30152178c242824c815307542d5825680db247403c804f13160754132400f814a261c4c7800f1312036c416804f1316263c054806d130902a610785c50b6e09b2036c98901ba036c027898b015211b4416857100da253a054c2d7009e262c1ae81d5182d003e027898b06ba0754062838b123a0174027898b06ba07542e385c30b5609640078250814b263c05481fb1312029443f825981ba0962052c98f015207ec4c480a5105a038412cc97d043e08644c8824188ee25e2052c1fb13120294027898b06ba075406282410a2a147c2f185cb0509090648e803103aa092a0fdc04f13160d740ea81fb0b8e171456085b7048225f406e80e110fe24744168031049709e44c64241843e2644027898b051a09b44c241fb83aa013c4c580c5070a0cd443f80dd04b225f2054c04f1316263c1ae80a910fe036c0fb882d123a013c4c581d5018a07ec0fec13b131907ee02b85c70b862b04128800300d507de0ea804f131603141c540a9815224720a9c28d130902a64c7817900f2013c4c5835d03aa03140fb852d0152170c1f9838506620cd40a941f783aa013c22f868283b32614521898683ab013c4c5898d0626261418681a5930e02cc521415394922622069c31706222614045c28d130d013e02784991321013e4c680c501ca038c06f887f123a013c4c2882d00620c5c13c80d30a2e148c4be80b104ba022c4bc81e9173903e61ff815681a7069428b404f81ca25f410f80e3105a015c06f887f006201e448e80c5148a261c1b4898d062209e428a85170b4e09542968523130605e40b98175131e2434472815301f2038c055804f08ae1314137833301a5013e07c80ab079e0f2417f82d1009d0696291897d02a717a44a74135923a20b41718135154e22ca0a4c5c30581026e04d8149059e005a0a4c1a502a60524187829702320c9a0d2c1a50136092c16781a502920cec0ea829902320d120eac1a502a60d4a0d2c017034a0a74167809a834b06940fb84b7099218142c88a7b0292069419381530562096c11a8295087a09fa0d2c09b0662054c0a481b5034a0c3c12d85870c1e13341708272834b06d42678241065217bc31085830ada15d40ea81d903f607f40d28031065505260a4815388122f2a0a4c1530137026c13d86048137026c26484b7029109ee53d828f04b5054e29f81528453089c037415382a608a4167827a82a70d54114827b02a60c8c14c82a90b190d5639784110e710d4e3a084110e890d1636984110da90cee3a984110eb90ce626d80168487033c54f41dd806608520aac3ff02a906ce293833906760d8c03f80c9017a2c1c0cb81b303ba090c51a407d80fa2ca20e4c0b303920cba148c29109ee28e211ac2350a190a3e0d882e683970a3c0e58319061a208a078c0f10c36013a08fc02d003a047a0d4c1a9097e0ab400b433387920f3c528420f86b20ccc2fe41839552169c1b3820f03050d0601b806b00ee033c490433f81622c9a185c8910f9e0c2c447432d80ae0174424432b818e2e442b342f7900e04bc18588f483732e740dc42ef85de0bdc0904327864e1be420686fe864f102c37b42b18dbe1044371427b856209ec39643238e761044398430f8c9a1db4205876e85f313cc5d741c989f60722132c0d704c906de0db82fe85eb1e241a742eb85262fb2174c4b100c3018423c42e788de005c15ec4f3091611e416d815e8563104c208872480db00d403641b9837211ea031c4c100be018a154c48306fd0a6e14d87d4854f2054498830b12650a6e14d889c854b051c5ef429b86320c3c44d4133931a04cc472428f904e25cc18789708513032454e4283937e26f4185883c833b033c0ce427f89861d82139c27307da0f9c3b7427d95e620b213dc4150e4d09ce35783df0d61014e029801684bf035c0dd40d981b209ca12ec0c705d509361ae824c82c7035c0b1419b81ae066a02dc0cf00b5061611d8184827305e415e41118272044212ac0d504bd09460bc829a849b05e4147416386b6058a0cdc1790335092e2ff84110ea908de2218aac8443088400b422985ea17ec2068732844f0a9c249872a829305243d084150f5907de38184110df507c61c8838d00dd052620884130f2904260a38149021201d20ddc1290375074e20683990d7e0972031c4f30916018c17c41c984a2298a031c06301750216128802383ca008a006c00d0109013e006804e837300341264023801a008a0c9c00d1555034e00680d2825700341be4121801a095208fc00d0a3104360068540820300345c640ef801a092a061c00d164902760068b0480df0034061402f801a00ba032c4f31479018e23c819300c312ac04e831d0929017e27981f680370a54144400d8ac6003400d8127050606e2006c01b001a017c00b84f70242017a006c00d08e60f9c030806316661a2c25a81011785018e1f3800d00be0a54150868b096a135c21581f109961a02030c4c500be0194031806117320f5c5fc84af03a5006e02f801b09fa0a4421184d880371914037805f00ca018c030800d00360434332827d025603bc1748b6f052a089c345410d88e6006c5cc805f021a104414883a30c0a177c2e784b9001a10ac33581c9023e1a041cc822905ce0fdc21483330cf9072621584690d1501be037805f0c8a))) (q (q (ReplayFast.packedGroup 6 0x25f40f68240809705bc0638ae6808b0da45f04043879a263a018c21700dd00962d38aa905fe004c55f40098012009400b802788de122c0d4847a804b00244c2898d008620b418b8045049e07a4149882d000608841a582cd10fd00260128987131a009c416804b066200c44c5891d06b60c440b185c70b562b0417f800904f100c6001834d068621fc0188988809700944c38311008a000c000804b05b62624018813f10fe16b40ac855d123a24340918173131e059c339898a804f01440008074804b014416c805b004e009405a405b80b603dc07a8425002d016e022805105b20bec02d890d000200bc03a84290a7e11b41468991131a067c035800104a608b4036c22f050d01ae416894f0662000c4be8571031a023c28f887f0b960d3430c898a80b7011402882d905f610a40ac8206809f01440798109021d011600180451316263402d804f02161ad2027c0451316013c4c640438002010a02dc00106260c644c2882d00a201d2027c44f123901160008655008a2614027898905aa2c3c339898f130e0eb4001898d061207cc48e404f8caa0dac0228377023e0cba022c65500022c3c4c3898d0776014400182dd067e064c4c4849f09fe21fc0188075105900ee09e8072806b2a94486403186220b5c1b08c1702dd000e001891c802312744be400f819a084c0464003824e00040fe882d0006239409486171165001619e816c800707f44168001131a04dc03888b28003000443f80dd12fa000c4c7891d009e262c226835d03aa0014145855e800b000443f800501ba25f406d8003131e24740bc804f1316113400780c5015e066c0cc82b9024e260c13781348003000c4c7891d02f2013c4c5844d06ba0754062807900220e142e285c30b92148c2ae819b033202340938001007600c4128894f105a294c4be823d01210046027898b067a2614008804f131602cc198833517b22622008c3f3123a013c4c58003131e0d7400780c5015e11340bc803513060044472842f0b2e157c0cc8131131900d6001898f009e262c01a819b057225f4070882d0246263201ac003131e013c4c581d505e9004607d817904de049421781270b2e157c0cc4005809e262c001898f123a113406d882d03aa031405988e505c60b2c2ad85571582060c1a081d88007013c4c58035130a000c008882d00ee145428d85a71552157413a8987079a263447280051306060448e844f086900460018035130a013c4c580c501b6004443f891d130e0f344c688e5089e03b4293855d0595000e001891d0022261c1e6898d02622392008c035130a036c43f803d009e262c19e82750b52148c0d34003824e00d44c2800f009e262c4168045130e0d6c17180fb165a263413780111306000c43f4045879a04ca01ac04f131600d41af835b0116264201ac98d00b60114416803502762472022c00f095a12bc027898b123a113c5d480db10fe03844be8047001e12b425781d5009e262c055826f01f60f341e88987027a22cc01c81eb13120b6c0958045035e06141088a8704161c7a01ac05b001e013c4c580af105a247401a88e504de0f344c381050aba059c0b9890d0bd62e2201ac04f13162474002854b0b960b02002c91d02ea003c0ea804f1316031417e8115154a098c002890d01fa0adc01a405b923a260c02d882d01c2011c164898d00b620b4070897d057208740bb800310fe01e400781d5009e262c05780ab089e01ac0938137026222cc47283cd154e261c090805d05a206da035c0790ce20a2202dc177000621fc0ea804f131600c44c6844f04f2146c2ae843480070754027898b018a036c06e882d12fa247415c8177131a00d400180a8806b113c09d817d04f1003e027898b001e00d41ad8987078e0f2c2584035931a0294416891d0276013c4c5844f042a01ac4c2891d014a20b4007804f131602ac01980351166253c036899101b2261c02d88e5079e0f2407840d980d6054a036c0050012000c4c680a5105a01b443f891d0276013c4c5844f01ba25f400781d5043e036408985c711ca16ac1e682ff130d02a602b8255029101ae4c680a5105a01b443f891d0276013c4c5844f01ba25f400781d500d60d0428d851f0aba172c06c899103ee029c0ce82b70572260c27582c70f5501b648e80a5105a00c44c6800f03aa013c4c5844f04f204ec28b851b0a461574178890d034a26140548331066a01b20d2c0a5105a263401881d504f2145c29180ed809e071c4c540a581b621fc027898b01da261419e80a5130e263448e844f001e075406281c70a4e14ac2ae85cb070a029c0b38131032b0f3447240ed834a029606d887f123a2634007804f131602944c281fb06620cd44c482db063a06540aa83f3121a05cc10c814f01da12c41e788e4843315542e5823283f7013c4c5835b123a26340ea81630b8e17142d5852315f2069e06d887f0153031404640a5923a036c43f804f13160cf4133816280db069c4c4406b81b620b44c381d5018a00dc0358515009e262c2d38274801f003c027898b131e113448e400f931e02944c3800f10fe247403c805d009e262c0ea826500da013c4c5835d03aa02a441680e112fa08644bc81f70b8e16ac23b813f131102a60bc804f13160d740ea80c5016602a42e385e7070a0cc419a833d131226141408bd8815300c40ea8ac10495) (ReplayFast.packedGroup 6 0x1f4192817302ea0fcc486815711c9012600488b3131a01044c283af131e003c4c48003000201244c880cb018621fc0418337076a03ac4864049801201044c78191000200bc1b7810100922ec404e4049801e26244bc8985001222cc000897d0736253c0d18b85083615cc43f85bb057e0cc40098394808300bc01d898f03220004017836f020225e44c6800f131201fc00488b30006033c020831101a6261c4c883cd044a070c4724041801222cc019898f03220004017836f020225e44c682790a2e148c020887f04ba0116251897c808314545638ac1019e015c0c8800106de04044bc82950102030c04e899112fa01f45c28173157900be4c680091166000c4c5844f005e0774416402f800a01da015c98d00120c34010cbdf00e2261a009c01f0041003e004805110fe00bc0208045001e26141a48012801f011416f8371001e2434015898f02fe002445980eb00a221fc4c6800315da14e4584814f07e60cbc1a3898b05662472022c02b131e26344c380091166003c48680eb00a221fc001804900aa2612017c02b131e0c7c416804b019e2472015c02b130a247400488b3131a003c48680eb00062bb429e81730566262c022818f009d00ae028805510fd003e015898b131a014443f800f131e0dcc1ff8bdb130a002445983af007e00bc472891d089e097a017c00f01f2263a007c02b131626340018449123a05e406b81990abe172c007834e8057019c200805110fe00ac12380010326019c028887f0056263c1a3898d010e0c7c04c891d02f201ac017882d019e012a017c2170082008401781e903c2067c0f1897903be1f0c037406b88960024459800305a20b6c16f8985130e0ebc18480a280cf014443f802b131e0d1c1b5898d001222cc0018bdb14920cbc4c2898705a224741d7830903e500ae1a383ff031605540158a3080a3263400488b3000600e448e80c900ce00144c7836b00a224341ff8a3f130a0ebc07c88e501d206ec1da844706620824260830680a32474033898f001222cc002898d01d605cc027818f008a14f41618051130a156451f854f016d01162ad804480cf0c7c0458009116600e44c68003000203240bc844b163a00140cc833100d6156c4c285ab028a019c4c3408b905a031c025406786e229241ca8067039901de579887e809726344c48009116620b40198003009609244c5404b931a20b4000836b00ee0e5400488b30066000c1988347068621fc4c28317009501de4168077088e263400488b30066000c4c28317075e05c2044c009116600cc001836b06da26245cd898680ef20b4236894f00060004251838f093225f42b8899101a2087c0c6851d0a122acc122887f03d22eb203ac94f03ea25f4251800480270b6c0d08a48801f0c345bd8986800b262c0668009116600e4001898d001e261418983af038e001429280131715003e4c6898b019a00244598039001e0b6403a8989066a0d64046852b0b960e24224815d131d01d65bd800e80e30f340a3400f931a262c00488b30072261c186835b001e0cd44c482db123a0d6c00488b300720c34007833513120cc40668003089e08cc2e4855d03320bc40bc890d02aa263a02ac00908b22dda00ac8e502ea002445980e900b2032401c807f0006000407380550a8615142a384470a462a3c2ad857902060cc419b83ad130a011c17d867305a2263c0d9801480db039c4724051801222cc0758003131a0144576882d00d62612022c00103260dac022897d021a01b2022c009116603ac0b98551029e0fcc000819300de264400180d50332263451f8985001222cc0758003009e2bb42258539131e169c1e68045130d01be0018231047225f4581898280d70b6c02381d680a300244598173058a262c02780cf024604444c78985079a28fc4c383f30622052a027c173001222cc07588e5009e20b40678093022215444c2814f07e628fa027c009028e239445980eb000601cc4c28aed162614e2024c1450d1e2bb2021c331066a0bec026887e807b000c0c7806b11c900de03b856b041d00d601b82788013002401a887f0002012401e803510fe00240b082a2807b007c04f403b948220b201ac035121a056c3e48008806b247401a882d007a261404480090846111c001814d05e205ac2ad84d5158205bc0a1898d062229144c34035923a00d44c58009007a26140218001131a022421184470006117c23384d502d600ec4c3830d06b6009403888e4804b05d416580250aad00ee02883cd009e042c5504035801200f44c280430002111c001803b00e62394085891d0596156c2a2804f0069016e4c8821f12f900f601e80438192247201ec98d0002016c472803d00de2434004844700060c5c0b7851b0aba0bc448e403d80b62394004800102b624740218987061200f419e898b00e220b415a8a47131d00f601e80030002012c037c0711059010e48e805b11ca00f40048447000601bc198808d0a4e15740cc8179008501be48e803d0012111c001806f011a148429385a10aba06640538179131e2f5c134898880df0cdc03a898880b7002401e800300de16b4293805b011a261c1988337131229241f98075121a05ec14f4075949200240ad81cc80df002422380030aba01ae165891c80b70b4c184803d088e000c0a082ff027e262c05383691312264448e8465093a)) (q (ReplayFast.packedGroup 6 0x9c4031800103d2002400582a713e20a0c10f82450af62b042b481c1038a001c00282f700d100261318019001220f44878929137e23b44e2817308ea04bc08b4009865a074410d880d037e2124427807b00110066196830b13e20a0c03c821f03a206fc0048848802b2dec00a849908f10056279820303ca0c14016801d060211bc0de802901de0be2001c203001e00a411381e509e607c40018301060a2dec016801d06a211bc04b81bc8007080c00780950406089c01481f1001e079427984c3052201942fc8bc905ca0bcc23682ef063e026c1d38277084a28c41cb82ad05f2122c14a823b04c213b40b2842b01fe00540018019076e1e0c39781b5039500662e685d50bba161c1fb86210e69000e04d8003076e17542e9859f0c1a133415d864e8007026c00180190ec6046438e401983960fa423881cf053607e438940158016005400c8315000500661f181cf041a1b8200ac70103a61bf2007c1e5005208a2005c00b051e1bbc12d8ae50afe1bc42c7800e8017005400580530dd5002e22386ef00321bb425b84c90c0a29ec00540198dde1bac37483df099a18143078a7b0b22167c37786db002e14fc27986c50dda12dc12d8235015a122c14a85b90da1005619c82910de1002e12d81b10015004e279848b05d1004632d85e1065e030405980bf0371003e05d81db00360ab2006c2050d21002e5b382e680130da423a8acc800b046c42740038f5e000c17381b1000a2b143a740058f5e00143b7800909060f7424587b080131ebc002876f00121ec423d81db0016000e001853f0e59002e17381b104b615fc395858f003500260d5847a800b1ebc001872d00121ec415780050c0900261508150800b29ec27d80030e5a096c0d88a3d05cd000e3d787ad096e13243028a7b0c421be2000c91d0006002c0bc800d1316035c22681990ab6004c005800d1316113406b800510fe00444c28001002a0cc4026809f0856003c4c4800911660b6402183ad084e0c0c0b4815711ca06ec019827c802b0034005898b089a035c007898906c605e400183890f120662009c00d1316261c009830d1319004e007898905ae16ac00680b913150046006800510fe002c4c5844d001e2624001803704f90036008800f131200344c2800b06c605e403f80091166263401a882d0032243400983f302ae0052009c98d003e175c00488b3001e2624005800d130a01fc1b18179002200d441683af08960b54001800102720fc42f283090b6e261c1908331066e004a00fc00f1312002c2f1813880272c3c009887e803303ac1fa82c3083e04b2008c4a30932016a006c00b02f2002445980030022239407385450a8e156c28d80190142065c520882d001a0c6a00cc00b0022239400488b301d2003c4c4836302f201fc0018a990226033c4be8b4310590046520882d002224340418187131a033c02b800f1312002c1b1817900fe000c000844b011200c41214011905a033c00488b300ae003c4c4800b06c605e403f800307ea0064096855316122c1c2ab8197001b08fc022400b801e262400488b3131e2634005836106ca261c4c88011001a20b401982790a2a2aa41e6806c801b263c007898900160d844c38359131600240068985079a005600488b3131a0ebc0078989000623940a380e917be010443f4011931a002400080d3105a0de41e6801d028e2a82006c07100e5002e4c6898f0016264400680d3105a00444c58005005621fa008c00b1322263400680d3105a004452089848023002c4c8898d001a034c416898f001e2624184898715e621fc1e68014801b002c4c8802f130605dc4c6898f001e262403f80091166000400f882d0066033c13c80470a360874111855d12fa0034008803d031621fc227890d0402262c088843b1309007e0058991005e260c00f803b007208744be84a30012263c0058991000200bc4c1801f007600e4111800d031e23944c6800313160014227887f004a008201dc98f00ba261c02c8194803f035c06a801e8073002c4c8802f130626340bb800f131201fc296855700062c0c0b3801f92fa12744c5401182ee000c0028b030021002e017898302ee2634007898900fe0024459822b0016261400f887f00720324002803f0076011e02b8048807f0024459801f10fe03240178983045605dc4c6898f001e262403f803f105a015c1888531130e024c0ca403f803e21fc0028009116603240058985005e260c1158177131e003c4c4807f0002011c5508147079a261c02e852f0a460e6c03a80bc803f002c4c2898d131e000401f801f105a00ac025401f80020c64188898b130e10ec1a6801f161d00fe0178983045605dc4c6800f131201fc00488b3007e20b402b8033019e01265448278807f002c4c2802f130608ac4c6898f0012000401f898700ba0124025c98b06de10ec1a68293148e0e52024c177001e262403f800315d100fe1e682a4801700bc4c1822b02ee2634007898900fe00244598003075e00d4416803f001601dc020c337076900fe007898900fe2634017898302ee08ac01a882d001222cc579887f01920cdc0f7852e806b015c18b80cf151200d2017c98d131e003c4c48009116600040c8802f06de04044bc8041130a00fc1d782d5009220b402b8317019e00d428a8517158216842d182ed066e21fc04080c31322) (ReplayFast.packedGroup 3 0xb80030a7e001c236800500a6005c05d82ad03fe078417c82dd00020aaa003c53f05cd001600b84fb05d62bac0028023020e122c00681c88007000c08385e1091613cc01382f302bd000e003848b017613cc02982ad000608dc5c14007820e02ec1018053000e11bc004808505f1001e101800680130d0c19f866103cd001e01180b1173a02ea002c0530007000c15e8001802a130c002811d0006080c000846f01760be40ff8010800b000c26182ad00be09bc0094001802a080c00180bb001e037c07280e3018a13cc2618263035a0ab41d3805f0026122c030818904d6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18062 : (runProg 6 (evenMask 217) (s18062,get4 s18062 0) p18062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h64 h78 h80 h84 h90 h93 h107 h108 h114 h116 h117 h118 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u114 Z2693 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2703 114) 116) 120)
  have u100 := (R u120 (R u116 (R u114 Z2704 114) 116) 120)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s18062 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6757,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1105,(R Z7772 u108 108),Z1105,Z1105⟩,Z2339,Z3854⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z6964,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R (R Z1443 u90 90) u124 124),(R u62 Z2792 62),(R Z4482 u100 100)⟩,⟨⟨(R u26 Z456 26),(R Z7268 u108 108),(R u26 Z456 26),(R u26 Z456 26)⟩,(R Z1790 u43 43),Z3318,(R (R Z5170 u84 84) u124 124)⟩,⟨⟨(R u7 Z722 7),(R Z7584 u108 108),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2041,Z3564,(R Z5665 u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z6796 u28 28),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1141 7),(R Z7827 u108 108),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2388 126),Z3880⟩,⟨⟨(R u7 Z305 7),(R Z7033 u108 108),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1586,(R u120 (R u116 Z2922 116) 120),(R Z4730 u124 124)⟩,⟨⟨(R u107 Z535 107),(R Z7418 u80 80),(R u107 Z535 107),(R u107 Z535 107)⟩,Z1893,Z3372,(R (R Z5256 u100 100) u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z7619 u108 108),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2117 121),Z3620,(R Z5733 u115 115)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6832,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1193,(R u107 Z2444 107),Z4010⟩,⟨⟨(R u71 Z332 71),(R (R Z7133 u28 28) u108 108),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1633,(R u121 (R u107 Z3056 107) 121),(R Z4903 u124 124)⟩,⟨⟨Z586,(R Z7463 u80 80),Z586,Z586⟩,Z1950,Z3422,Z5433⟩,⟨⟨Z938,(R (R Z7693 u28 28) u108 108),Z938,Z938⟩,(R (R Z2186 u108 108) u122 122),Z3677,(R Z5852 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6864,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z2503 u80 80) u108 108),(R Z4246 u124 124)⟩,⟨⟨(R u71 Z366 71),(R Z7205 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u65 Z1700 65),(R (R Z3233 u61 61) u64 64),(R Z5119 u84 84)⟩,⟨⟨(R u78 Z695 78),Z7517,(R u78 Z695 78),(R u78 Z695 78)⟩,(R u7 Z1990 7),Z3489,(R Z5502 u115 115)⟩,⟨⟨(R u117 Z1053 117),(R (R Z7737 u28 28) u108 108),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2255,Z3737,Z6737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z6763,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1114,Z7788,Z1114,Z1114⟩,Z2348,Z3861⟩,⟨⟨Z247,Z6985,Z247,Z247⟩,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z2850 u56 56),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u78 Z477 78),(R Z7283 u108 108),(R u78 Z477 78),(R u78 Z477 78)⟩,Z1820,Z3326,(R (R (R Z5185 u84 84) u115 115) u124 124)⟩,⟨⟨(R u71 Z745 71),(R Z7591 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z2054 u56 56),Z3572,(R Z5686 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6805,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1148 7),(R Z7845 u108 108),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 (R u78 Z2394 78) 126),Z3886⟩,⟨⟨(R u7 Z317 7),Z7063,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1598,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z4772 u100 100)⟩,⟨⟨Z547,(R (R Z7434 u28 28) u80 80),Z547,Z547⟩,(R u117 Z1903 117),Z3378,Z5267⟩,⟨⟨(R u65 Z843 65),(R Z7633 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 (R u107 Z2125 107) 121),Z3644,(R Z5766 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6841 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1207 u56 56),Z2459,(R Z4042 u124 124)⟩,⟨⟨(R u7 Z336 7),(R Z7148 u108 108),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1653 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5066 u84 84)⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z7470 u80 80) u108 108),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,Z1957,Z3428,(R (R Z5452 u100 100) u124 124)⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z7701 u108 108),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,(R u107 Z2228 107),Z3692,Z6717⟩⟩,⟨⟨⟨Z162,(R Z6878 u108 108),Z162,Z162⟩,(R (R Z1364 u25 25) u28 28),(R u57 Z2521 57),Z4342⟩,⟨⟨(R u1 Z389 1),(R Z7223 u108 108),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1714,Z3256,(R (R Z5128 u84 84) u100 100)⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R (R Z7527 u28 28) u108 108),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,(R u7 Z1996 7),Z3501,(R Z5597 u100 100)⟩,⟨⟨Z1076,(R Z7747 u28 28),Z1076,Z1076⟩,Z2259,Z3754,Z6742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6776,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1125 u118 118),Z7800,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u62 Z2360 62),Z3866⟩,⟨⟨(R Z271 u14 14),(R Z6994 u28 28),(R Z271 u14 14),(R Z271 u14 14)⟩,(R u126 (R u78 Z1542 78) 126),(R u120 Z2859 120),(R Z4582 u124 124)⟩,⟨⟨Z493,(R (R Z7358 u28 28) u108 108),Z493,Z493⟩,Z1827,Z3339,Z5236⟩,⟨⟨(R u71 Z751 71),(R Z7596 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u120 Z2072 120),Z3591,Z5709⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6810,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1165 71),(R Z2426 u43 43),Z3947⟩,⟨⟨(R u71 Z321 71),Z7090,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1603 u93 93),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z4831⟩,⟨⟨Z553,(R (R Z7445 u28 28) u80 80),Z553,Z553⟩,Z1924,Z3385,Z5276⟩,⟨⟨Z864,(R (R Z7648 u28 28) u108 108),Z864,Z864⟩,(R Z2157 u58 58),Z3653,Z5773⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6849,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u120 Z1228 120),(R Z2475 u64 64),(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u7 Z340 7),(R Z7154 u108 108),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1659,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5090 u84 84) u100 100)⟩,⟨⟨(R u78 Z626 78),Z7494,(R u78 Z626 78),(R u78 Z626 78)⟩,(R Z1973 u118 118),Z3445,(R Z5471 u124 124)⟩,⟨⟨Z976,Z7713,Z976,Z976⟩,(R (R u107 Z2236 107) u108 108),Z3710,Z6723⟩⟩,⟨⟨⟨(R Z188 u84 84),Z6894,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1386,Z2625,(R Z4421 u100 100)⟩,⟨⟨(R u65 Z415 65),(R Z7244 u108 108),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u114 Z1746 114),(R Z3260 u125 125),(R (R Z5137 u84 84) u100 100)⟩,⟨⟨Z705,(R Z7548 u108 108),Z705,Z705⟩,(R u71 Z2016 71),Z3524,(R Z5615 u124 124)⟩,⟨⟨Z1082,(R Z7753 u28 28),Z1082,Z1082⟩,(R Z2264 u43 43),Z3760,Z6747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6786 u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1132 7),(R Z7812 u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2380 126),Z3875⟩,⟨⟨(R u78 Z290 78),Z7017,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u29 Z1557 29),(R u120 (R u116 Z2910 116) 120),(R Z4666 u124 124)⟩,⟨⟨(R Z519 u43 43),(R (R Z7401 u28 28) u80 80),(R Z519 u43 43),(R Z519 u43 43)⟩,Z1836,Z3353,(R Z5245 u124 124)⟩,⟨⟨(R Z780 u14 14),Z7605,(R Z780 u14 14),(R Z780 u14 14)⟩,(R u57 Z2089 57),Z3614,Z5716⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6815,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1175 71),(R u107 Z2433 107),Z3982⟩,⟨⟨(R u71 Z328 71),Z7102,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1614,(R u57 Z3022 57),(R Z4848 u100 100)⟩,⟨⟨Z561,(R Z7456 u80 80),Z561,Z561⟩,Z1933,Z3412,(R Z5296 u124 124)⟩,⟨⟨(R u114 Z897 114),(R Z7669 u108 108),(R u114 Z897 114),(R u114 Z897 114)⟩,(R Z2162 u58 58),Z3668,(R (R Z5830 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6858,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1282 u90 90) u93 93),Z2482,(R Z4162 u84 84)⟩,⟨⟨(R u7 Z344 7),Z7181,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u65 Z1689 65),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z5101 u84 84)⟩,⟨⟨(R u78 Z683 78),(R Z7508 u108 108),(R u78 Z683 78),(R u78 Z683 78)⟩,(R u7 Z1981 7),Z3470,Z5487⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z7729 u108 108),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R (R u107 Z2240 107) u108 108),Z3727,Z6732⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6950,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1392,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z4462 u124 124)⟩,⟨⟨(R u65 Z424 65),(R Z7254 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u114 Z1758 114),(R u126 (R u120 Z3304 120) 126),(R Z5150 u84 84)⟩,⟨⟨(R u7 Z714 7),(R Z7568 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2022 71),Z3546,(R Z5636 u124 124)⟩,⟨⟨Z1095,(R (R Z7763 u28 28) u108 108),Z1095,Z1095⟩,(R Z2318 u61 61),Z3823,Z6751⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1107,Z7777,Z1107,Z1107⟩,(R Z2342 u125 125),Z3858⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6972 u28 28),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R (R Z1444 u84 84) u90 90) u124 124),Z2825,(R Z4485 u100 100)⟩,⟨⟨(R Z462 u14 14),Z7273,(R Z462 u14 14),(R Z462 u14 14)⟩,(R Z1791 u43 43),Z3319,(R (R Z5173 u84 84) u115 115)⟩,⟨⟨(R u7 Z723 7),(R Z7588 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2048,Z3568,(R (R Z5670 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z6799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1143 7),(R Z7829 u108 108),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 (R u78 Z2390 78) 126),Z3881⟩,⟨⟨(R u7 Z306 7),(R Z7043 u28 28),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1588,(R u120 (R u116 Z2923 116) 120),(R Z4751 u84 84)⟩,⟨⟨(R u107 Z538 107),(R (R Z7419 u80 80) u108 108),(R u107 Z538 107),(R u107 Z538 107)⟩,(R Z1894 u53 53),Z3373,(R Z5257 u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z7623 u108 108),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 Z2119 121),Z3633,(R Z5736 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6835 u108 108),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1196,(R u107 Z2446 107),Z4018⟩,⟨⟨(R u71 Z333 71),Z7145,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1637,(R u121 Z3057 121),(R Z5060 u84 84)⟩,⟨⟨(R Z593 u80 80),(R (R Z7464 u80 80) u108 108),(R Z593 u80 80),(R Z593 u80 80)⟩,Z1951,Z3424,Z5435⟩,⟨⟨Z940,(R Z7694 u28 28),Z940,Z940⟩,(R Z2187 u122 122),Z3689,Z6713⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6865 u108 108),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1341,(R Z2504 u80 80),Z4318⟩,⟨⟨(R u71 Z367 71),(R Z7211 u108 108),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u65 Z1703 65),(R (R Z3234 u61 61) u64 64),(R Z5120 u84 84)⟩,⟨⟨(R u78 Z696 78),(R Z7518 u108 108),(R u78 Z696 78),(R u78 Z696 78)⟩,(R u7 Z1992 7),Z3491,(R Z5588 u100 100)⟩,⟨⟨(R u117 Z1056 117),(R Z7738 u28 28),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2256,Z3750,(R Z6738 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z6764 u80 80),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1116,(R Z7791 u108 108),Z1116,Z1116⟩,(R u62 Z2351 62),Z3862⟩,⟨⟨(R Z268 u14 14),(R Z6988 u108 108),(R Z268 u14 14),(R Z268 u14 14)⟩,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R u120 (R u117 Z2853 117) 120),(R Z4510 u100 100)⟩,⟨⟨(R u78 Z479 78),Z7313,(R u78 Z479 78),(R u78 Z479 78)⟩,Z1822,Z3328,(R (R Z5192 u84 84) u124 124)⟩,⟨⟨(R u71 Z746 71),(R Z7592 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z2055 u56 56),Z3574,(R (R Z5691 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6807,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1149 7),Z2401,Z3895⟩,⟨⟨(R u71 Z318 71),(R (R Z7072 u28 28) u80 80),(R u71 Z318 71),(R u71 Z318 71)⟩,(R Z1600 u93 93),(R u121 Z2956 121),Z4774⟩,⟨⟨Z548,(R Z7437 u80 80),Z548,Z548⟩,(R u117 Z1905 117),Z3380,Z5269⟩,⟨⟨(R u65 Z845 65),Z7634,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2128 121),Z3645,Z5767⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6844 u28 28) u108 108),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u120 Z1212 120),Z2461,Z4046⟩,⟨⟨(R u7 Z337 7),Z7151,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1656 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z7483 u80 80) u108 108),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,Z1961,Z3430,(R Z5462 u124 124)⟩,⟨⟨(R (R Z968 u84 84) u115 115),Z7705,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,(R u107 Z2232 107),Z3696,Z6718⟩⟩,⟨⟨⟨Z163,(R Z6880 u108 108),Z163,Z163⟩,Z1368,(R u57 Z2522 57),(R Z4350 u115 115)⟩,⟨⟨(R u1 Z392 1),Z7231,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1723,Z3257,(R (R Z5131 u84 84) u100 100)⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z7528 u28 28),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,(R u71 Z2007 71),Z3505,(R Z5606 u124 124)⟩,⟨⟨Z1077,(R Z7749 u28 28),Z1077,Z1077⟩,Z2260,Z3756,Z6743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6780 u80 80),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1126 u118 118),Z7802,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u62 Z2362 62),Z3868⟩,⟨⟨(R u78 Z287 78),(R (R Z6997 u28 28) u108 108),(R u78 Z287 78),(R u78 Z287 78)⟩,(R u126 (R u78 Z1546 78) 126),(R u120 Z2860 120),Z4586⟩,⟨⟨Z514,(R Z7359 u28 28),Z514,Z514⟩,Z1829,Z3341,Z5237⟩,⟨⟨(R Z754 u80 80),Z7597,(R Z754 u80 80),(R Z754 u80 80)⟩,(R u120 Z2076 120),Z3593,Z5710⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6811,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1167 71),(R u107 Z2428 107),(R Z3955 u115 115)⟩,⟨⟨(R u71 Z322 71),(R Z7097 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1604,Z3018,(R Z4839 u100 100)⟩,⟨⟨Z555,(R (R Z7446 u28 28) u80 80),Z555,Z555⟩,Z1925,Z3386,Z5285⟩,⟨⟨(R u26 Z869 26),(R Z7649 u28 28),(R u26 Z869 26),(R u26 Z869 26)⟩,(R Z2159 u58 58),Z3656,(R Z5788 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6852 u108 108),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1229 u84 84),(R Z2477 u64 64),(R Z4146 u84 84)⟩,⟨⟨(R u7 Z341 7),Z7155,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u1 Z1663 1),(R u126 Z3202 126),(R Z5092 u84 84)⟩,⟨⟨(R u78 Z629 78),(R Z7497 u108 108),(R u78 Z629 78),(R u78 Z629 78)⟩,(R Z1974 u118 118),Z3446,Z5472⟩,⟨⟨Z982,(R Z7714 u108 108),Z982,Z982⟩,(R (R u107 Z2237 107) u108 108),Z3713,Z6724⟩⟩,⟨⟨⟨(R Z189 u100 100),Z6910,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1388,Z2630,(R Z4422 u100 100)⟩,⟨⟨(R u65 Z418 65),(R Z7249 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u114 Z1755 114),(R u126 (R u120 Z3292 120) 126),(R (R Z5146 u84 84) u124 124)⟩,⟨⟨(R u7 Z707 7),(R Z7557 u108 108),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u71 Z2018 71),Z3525,Z5616⟩,⟨⟨Z1083,(R (R Z7759 u28 28) u108 108),Z1083,Z1083⟩,Z2295,Z3762,Z6748⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6789 u80 80) u108 108),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1135 7),(R Z7814 u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2382 126),Z3877⟩,⟨⟨(R u78 Z291 78),(R Z7018 u108 108),(R u78 Z291 78),(R u78 Z291 78)⟩,Z1560,(R u120 (R u116 Z2911 116) 120),Z4670⟩,⟨⟨Z525,(R Z7404 u80 80),Z525,Z525⟩,(R Z1839 u52 52),Z3355,Z5246⟩,⟨⟨(R Z782 u14 14),(R Z7608 u108 108),(R Z782 u14 14),(R Z782 u14 14)⟩,(R u57 Z2100 57),Z3615,Z5725⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6817,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1182,(R u107 Z2434 107),Z3990⟩,⟨⟨(R u71 Z329 71),Z7110,(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z3029 57),Z4861⟩,⟨⟨Z564,(R (R Z7457 u80 80) u108 108),Z564,Z564⟩,Z1934,Z3413,Z5297⟩,⟨⟨(R u114 Z909 114),(R Z7688 u28 28),(R u114 Z909 114),(R u114 Z909 114)⟩,Z2180,Z3670,(R Z5837 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6859 u108 108),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2488,(R (R Z4170 u84 84) u115 115)⟩,⟨⟨(R u71 Z361 71),(R (R Z7192 u28 28) u80 80),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u65 Z1692 65),Z3211,(R (R Z5115 u84 84) u100 100)⟩,⟨⟨(R u78 Z684 78),(R Z7512 u28 28),(R u78 Z684 78),(R u78 Z684 78)⟩,(R u7 Z1984 7),Z3471,(R Z5492 u124 124)⟩,⟨⟨Z1023,(R Z7733 u28 28),Z1023,Z1023⟩,(R u107 Z2241 107),Z3729,(R Z6733 u80 80)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6952,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1393,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z4466⟩,⟨⟨(R u65 Z427 65),Z7258,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1760 u100 100),(R u126 (R u120 Z3305 120) 126),(R (R Z5152 u84 84) u115 115)⟩,⟨⟨(R u7 Z716 7),Z7571,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2023 71),Z3547,(R (R Z5645 u115 115) u124 124)⟩,⟨⟨(R Z1098 u30 30),(R (R Z7765 u28 28) u108 108),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R Z2320 u61 61),Z3824,Z6753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6760 u108 108),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,(R Z7778 u108 108),Z1108,Z1108⟩,(R Z2344 u125 125),Z3859⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6978 u108 108),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R (R Z1446 u84 84) u90 90) u124 124),Z2843,(R Z4486 u100 100)⟩,⟨⟨(R u78 Z467 78),(R Z7274 u108 108),(R u78 Z467 78),(R u78 Z467 78)⟩,(R (R Z1814 u100 100) u115 115),Z3322,(R (R Z5176 u84 84) u124 124)⟩,⟨⟨(R u7 Z725 7),(R Z7589 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2052,Z3569,(R Z5671 u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z6801,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1145 7),(R Z7837 u108 108),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2391 126),Z3882⟩,⟨⟨(R u7 Z314 7),Z7046,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1589,(R u120 (R Z2928 u118 118) 120),(R (R Z4766 u84 84) u124 124)⟩,⟨⟨Z540,(R Z7425 u80 80),Z540,Z540⟩,(R Z1897 u53 53),Z3375,Z5258⟩,⟨⟨(R u1 Z823 1),(R Z7627 u108 108),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 (R u107 Z2121 107) 121),Z3641,(R Z5752 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6838,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1205 u56 56),Z2451,Z4022⟩,⟨⟨Z334,Z7146,Z334,Z334⟩,Z1643,(R u121 (R u107 Z3060 107) 121),(R (R Z5061 u84 84) u100 100)⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z7468 u80 80),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,Z1952,Z3425,Z5436⟩,⟨⟨Z942,(R Z7696 u28 28),Z942,Z942⟩,(R (R Z2188 u108 108) u122 122),Z3690,Z6714⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6870 u108 108),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1358,(R (R Z2505 u80 80) u108 108),(R Z4322 u100 100)⟩,⟨⟨(R u71 Z370 71),(R Z7217 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1712,(R (R Z3235 u61 61) u64 64),(R (R Z5125 u84 84) u124 124)⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z7522 u28 28),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,(R u7 Z1993 7),Z3498,(R Z5591 u100 100)⟩,⟨⟨(R u117 Z1062 117),(R (R Z7744 u28 28) u108 108),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2257,Z3752,Z6740⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6769 u28 28),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1119,Z7798,Z1119,Z1119⟩,(R u62 Z2354 62),Z3863⟩,⟨⟨(R Z269 u14 14),(R Z6992 u28 28),(R Z269 u14 14),(R Z269 u14 14)⟩,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R u120 (R u117 Z2854 117) 120),Z4562⟩,⟨⟨(R u78 Z484 78),(R Z7322 u28 28),(R u78 Z484 78),(R u78 Z484 78)⟩,Z1823,Z3333,(R Z5220 u124 124)⟩,⟨⟨(R u71 Z748 71),(R (R Z7593 u28 28) u108 108),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u120 Z2059 120),Z3579,(R Z5692 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6808 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1158 71),Z2404,(R Z3903 u84 84)⟩,⟨⟨(R u71 Z319 71),(R Z7075 u80 80),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1601 u93 93),(R u121 Z2957 121),Z4783⟩,⟨⟨Z550,(R (R Z7440 u80 80) u108 108),Z550,Z550⟩,(R u117 Z1911 117),Z3382,Z5270⟩,⟨⟨(R u65 Z849 65),(R Z7639 u108 108),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2136,Z3647,(R Z5769 u115 115)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6845 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u120 Z1223 120),Z2463,(R Z4122 u84 84)⟩,⟨⟨(R u7 Z338 7),Z7152,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1657 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z5072 u84 84)⟩,⟨⟨Z599,(R (R Z7485 u80 80) u108 108),Z599,Z599⟩,Z1963,Z3441,Z5465⟩,⟨⟨Z971,(R Z7708 u108 108),Z971,Z971⟩,(R u107 Z2233 107),Z3707,Z6720⟩⟩,⟨⟨⟨Z164,Z6882,Z164,Z164⟩,Z1374,(R u116 (R u114 Z2602 114) 116),(R Z4362 u124 124)⟩,⟨⟨(R u1 Z398 1),(R Z7238 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1734,(R Z3258 u125 125),(R (R (R Z5133 u84 84) u100 100) u115 115)⟩,⟨⟨(R u78 Z703 78),Z7532,(R u78 Z703 78),(R u78 Z703 78)⟩,(R u71 Z2010 71),Z3512,Z5609⟩,⟨⟨Z1079,(R (R Z7750 u28 28) u108 108),Z1079,Z1079⟩,Z2261,Z3757,(R Z6744 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6783 u28 28) u80 80),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1128 u118 118),(R Z7804 u108 108),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u62 Z2365 62),Z3873⟩,⟨⟨(R u78 Z288 78),Z7002,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1553,(R u117 Z2865 117),Z4622⟩,⟨⟨(R Z515 u43 43),(R Z7366 u108 108),(R Z515 u43 43),(R Z515 u43 43)⟩,Z1831,Z3351,Z5239⟩,⟨⟨Z777,Z7598,Z777,Z777⟩,(R Z2078 u100 100),Z3596,(R Z5712 u115 115)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6812,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1169 71),Z2430,(R Z3967 u124 124)⟩,⟨⟨(R u71 Z326 71),Z7099,(R u71 Z326 71),(R u71 Z326 71)⟩,(R Z1605 u93 93),(R u57 Z3019 57),(R Z4842 u100 100)⟩,⟨⟨Z557,(R (R (R Z7449 u28 28) u80 80) u108 108),Z557,Z557⟩,Z1928,Z3388,(R Z5290 u124 124)⟩,⟨⟨(R u26 Z875 26),Z7655,(R u26 Z875 26),(R u26 Z875 26)⟩,(R Z2160 u58 58),Z3661,(R Z5821 u124 124)⟩⟩,⟨⟨⟨Z88,Z6853,Z88,Z88⟩,(R u121 Z1276 121),(R Z2479 u64 64),(R Z4150 u84 84)⟩,⟨⟨(R u7 Z342 7),Z7157,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u1 Z1666 1),(R u126 Z3203 126),(R Z5095 u84 84)⟩,⟨⟨(R u78 Z632 78),(R Z7502 u28 28),(R u78 Z632 78),(R u78 Z632 78)⟩,(R Z1975 u118 118),Z3449,Z5481⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z7717,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R (R u107 Z2238 107) u108 108),Z3715,(R Z6727 u108 108)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z6913 u108 108),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1389,Z2632,Z4430⟩,⟨⟨(R u65 Z421 65),(R Z7250 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1756,(R u126 Z3293 126),(R Z5147 u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z7561 u108 108),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2019 71),Z3531,Z5625⟩,⟨⟨Z1088,(R Z7760 u28 28),Z1088,Z1088⟩,Z2310,Z3763,(R Z6749 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6792 u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1137 7),(R Z7823 u108 108),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u126 (R u78 Z2384 78) 126),Z3878⟩,⟨⟨(R u78 Z293 78),(R Z7027 u108 108),(R u78 Z293 78),(R u78 Z293 78)⟩,(R u29 Z1566 29),(R u120 Z2914 120),(R (R Z4702 u115 115) u124 124)⟩,⟨⟨(R u107 Z526 107),(R (R Z7413 u28 28) u80 80),(R u107 Z526 107),(R u107 Z526 107)⟩,(R Z1844 u52 52),Z3357,(R Z5248 u100 100)⟩,⟨⟨Z783,Z7613,Z783,Z783⟩,(R u121 (R u107 Z2112 107) 121),Z3616,(R Z5730 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6829 u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1184,(R u107 Z2439 107),Z3998⟩,⟨⟨(R u71 Z330 71),Z7120,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z3031 57),(R Z4866 u124 124)⟩,⟨⟨Z574,(R Z7458 u80 80),Z574,Z574⟩,Z1937,Z3415,(R (R Z5305 u115 115) u124 124)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7689 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R (R Z2183 u108 108) u122 122),Z3672,(R (R Z5845 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6862,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z2501 u108 108),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u71 Z363 71),(R Z7195 u80 80),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1694 65),Z3231,(R Z5116 u84 84)⟩,⟨⟨(R u78 Z686 78),Z7513,(R u78 Z686 78),(R u78 Z686 78)⟩,(R u7 Z1986 7),Z3472,Z5493⟩,⟨⟨Z1024,(R Z7734 u28 28),Z1024,Z1024⟩,Z2253,Z3733,Z6734⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6955 u108 108),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1426,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4470 u100 100)⟩,⟨⟨(R u65 Z430 65),(R Z7261 u108 108),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1771,(R u126 Z3306 126),(R (R Z5155 u84 84) u124 124)⟩,⟨⟨(R u7 Z719 7),(R Z7578 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2030,Z3550,(R Z5646 u115 115)⟩,⟨⟨(R Z1102 u30 30),(R Z7767 u28 28),(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2332,Z3830,(R Z6754 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6761,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1113,(R Z7787 u108 108),Z1113,Z1113⟩,(R Z2346 u125 125),Z3860⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z6983,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u29 Z1461 29),(R (R Z2848 u53 53) u56 56),(R (R Z4494 u100 100) u115 115)⟩,⟨⟨(R u78 Z473 78),Z7275,(R u78 Z473 78),(R u78 Z473 78)⟩,Z1819,Z3323,(R Z5177 u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z7590 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z2053 u56 56),Z3570,(R (R Z5685 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z6802 u108 108),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1146 7),(R Z7843 u108 108),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 (R u78 Z2393 78) 126),Z3883⟩,⟨⟨(R u7 Z315 7),Z7048,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1597,(R u57 Z2940 57),Z4771⟩,⟨⟨Z546,(R Z7427 u80 80),Z546,Z546⟩,(R u117 Z1900 117),Z3376,Z5261⟩,⟨⟨(R u65 Z840 65),(R Z7629 u108 108),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 (R u107 Z2123 107) 121),Z3642,Z5761⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6839 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1206 u56 56),Z2454,(R Z4030 u115 115)⟩,⟨⟨(R u7 Z335 7),Z7147,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1650,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z5065 u84 84)⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z7469 u80 80),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,Z1954,Z3427,(R Z5441 u124 124)⟩,⟨⟨Z943,Z7698,Z943,Z943⟩,(R u107 Z2226 107),Z3691,(R Z6716 u80 80)⟩⟩,⟨⟨⟨Z161,(R Z6874 u108 108),Z161,Z161⟩,(R (R Z1363 u25 25) u28 28),(R (R Z2506 u80 80) u108 108),Z4330⟩,⟨⟨(R Z386 u80 80),Z7220,(R Z386 u80 80),(R Z386 u80 80)⟩,Z1713,Z3254,(R Z5126 u84 84)⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z7524 u28 28),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,(R u7 Z1995 7),Z3500,(R (R Z5596 u100 100) u124 124)⟩,⟨⟨(R Z1070 u93 93),(R Z7745 u28 28),(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2258,Z3753,Z6741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z6775 u108 108),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1124 u118 118),(R Z7799 u108 108),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u62 Z2356 62),Z3864⟩,⟨⟨Z270,(R Z6993 u28 28),Z270,Z270⟩,(R u126 Z1541 126),(R u120 (R u117 Z2855 117) 120),(R Z4570 u115 115)⟩,⟨⟨(R Z490 u90 90),(R Z7343 u28 28),(R Z490 u90 90),(R Z490 u90 90)⟩,Z1825,Z3337,(R Z5235 u100 100)⟩,⟨⟨(R u71 Z749 71),(R Z7594 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u120 Z2070 120),Z3589,(R (R Z5707 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6809,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u71 Z1163 71),(R Z2423 u43 43),Z3931⟩,⟨⟨(R u71 Z320 71),(R Z7077 u80 80),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1602 u93 93),(R u121 Z2963 121),Z4828⟩,⟨⟨Z551,(R (R Z7444 u28 28) u80 80),Z551,Z551⟩,Z1919,Z3384,(R Z5275 u124 124)⟩,⟨⟨(R u65 Z854 65),(R Z7643 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2151,Z3651,(R Z5772 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6847 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u120 Z1224 120),Z2472,(R Z4130 u84 84)⟩,⟨⟨(R u7 Z339 7),Z7153,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1658 u80 80),(R u62 Z3191 62),(R Z5089 u84 84)⟩,⟨⟨(R Z621 u14 14),(R Z7491 u28 28),(R Z621 u14 14),(R Z621 u14 14)⟩,Z1965,Z3443,Z5466⟩,⟨⟨Z973,Z7712,Z973,Z973⟩,(R u107 Z2234 107),Z3708,(R Z6721 u28 28)⟩⟩,⟨⟨⟨Z166,Z6893,Z166,Z166⟩,Z1379,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z4366⟩,⟨⟨(R u1 Z402 1),Z7241,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u114 Z1744 114),(R Z3259 u125 125),(R (R (R Z5136 u84 84) u100 100) u124 124)⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z7547,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,(R u71 Z2012 71),Z3517,Z5610⟩,⟨⟨Z1080,(R Z7751 u28 28),Z1080,Z1080⟩,Z2262,Z3759,Z6745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6785 u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1129,(R Z7808 u108 108),Z1129,Z1129⟩,(R u126 Z2377 126),Z3874⟩,⟨⟨Z289,(R Z7012 u108 108),Z289,Z289⟩,(R u29 Z1554 29),(R u120 (R u116 Z2909 116) 120),(R Z4654 u115 115)⟩,⟨⟨(R Z518 u43 43),Z7378,(R Z518 u43 43),(R Z518 u43 43)⟩,Z1833,Z3352,Z5240⟩,⟨⟨(R Z779 u14 14),(R Z7601 u108 108),(R Z779 u14 14),(R Z779 u14 14)⟩,Z2083,Z3613,(R Z5715 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6814 u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1171 71),Z2431,(R Z3978 u84 84)⟩,⟨⟨(R u71 Z327 71),Z7100,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1606,(R u57 Z3020 57),(R (R Z4847 u100 100) u124 124)⟩,⟨⟨Z559,(R (R Z7450 u28 28) u80 80),Z559,Z559⟩,Z1931,Z3390,Z5291⟩,⟨⟨(R Z887 u50 50),Z7668,(R Z887 u50 50),(R Z887 u50 50)⟩,(R Z2161 u58 58),Z3663,Z5822⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6856,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u121 Z1277 121),(R Z2480 u64 64),(R Z4158 u84 84)⟩,⟨⟨(R u7 Z343 7),(R Z7167 u108 108),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u1 Z1672 1),(R u126 Z3209 126),(R (R Z5100 u84 84) u124 124)⟩,⟨⟨(R Z651 u93 93),Z7505,(R Z651 u93 93),(R Z651 u93 93)⟩,(R Z1976 u118 118),Z3469,(R Z5486 u124 124)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z7727 u108 108),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,(R (R u107 Z2239 107) u108 108),Z3725,Z6730⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z6939 u80 80),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,Z1391,(R u117 Z2761 117),(R Z4450 u115 115)⟩,⟨⟨(R u65 Z422 65),(R (R Z7253 u28 28) u108 108),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u114 Z1757 114),(R u126 Z3294 126),(R Z5149 u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z7563 u108 108),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u71 Z2021 71),Z3545,(R Z5630 u124 124)⟩,⟨⟨Z1089,(R Z7762 u28 28),Z1089,Z1089⟩,(R Z2316 u61 61),Z3818,Z6750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1139 7),Z7824,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2386 126),Z3879⟩,⟨⟨Z296,(R Z7031 u108 108),Z296,Z296⟩,Z1585,(R u120 (R u116 Z2921 116) 120),(R Z4706 u115 115)⟩,⟨⟨(R u107 Z529 107),(R Z7416 u80 80),(R u107 Z529 107),(R u107 Z529 107)⟩,Z1871,Z3359,(R Z5251 u100 100)⟩,⟨⟨Z811,(R Z7614 u108 108),Z811,Z811⟩,(R u121 Z2115 121),Z3619,Z5731⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6831,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1187,(R u107 Z2440 107),(R Z4002 u100 100)⟩,⟨⟨(R u71 Z331 71),Z7121,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1631 u28 28) u64 64),(R u57 Z3033 57),(R Z4887 u124 124)⟩,⟨⟨Z575,(R Z7461 u80 80),Z575,Z575⟩,Z1945,Z3417,(R Z5312 u124 124)⟩,⟨⟨Z926,(R Z7690 u28 28),Z926,Z926⟩,(R (R Z2185 u108 108) u122 122),Z3675,(R Z5846 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6863,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R Z2502 u80 80) u108 108),Z4226⟩,⟨⟨(R u71 Z364 71),(R (R Z7198 u80 80) u108 108),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u65 Z1698 65),(R (R Z3232 u61 61) u64 64),(R Z5117 u84 84)⟩,⟨⟨(R u78 Z687 78),Z7515,(R u78 Z687 78),(R u78 Z687 78)⟩,(R u7 Z1987 7),Z3475,(R (R Z5501 u115 115) u124 124)⟩,⟨⟨(R Z1046 u53 53),(R Z7736 u28 28),(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z2254,Z3735,Z6735⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6961 u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z4474 u100 100)⟩,⟨⟨Z440,Z7265,Z440,Z440⟩,(R Z1787 u43 43),Z3317,(R Z5165 u84 84)⟩,⟨⟨(R u7 Z720 7),Z7581,(R u7 Z720 7),(R u7 Z720 7)⟩,Z2035,Z3563,(R Z5652 u124 124)⟩,⟨⟨Z1103,Z7769,Z1103,Z1103⟩,Z2336,Z3833,Z6756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18062 ok18062)
