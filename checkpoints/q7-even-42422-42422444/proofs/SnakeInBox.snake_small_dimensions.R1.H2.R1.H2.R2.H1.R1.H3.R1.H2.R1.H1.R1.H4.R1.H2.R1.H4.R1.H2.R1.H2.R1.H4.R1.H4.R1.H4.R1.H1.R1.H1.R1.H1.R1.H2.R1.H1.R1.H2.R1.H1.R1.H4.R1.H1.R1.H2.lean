import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s34696 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348770959418) (lf 909823887658270768) (lf 90117)) (node (lf 10920940892388331929636) (lf 1008911876090232884) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14698586323) (lf 1144039658134257764) (lf 14698586323) (lf 14698586323)) (node (lf 2056413) (lf 5682263784414951669772) (lf 2056413) (lf 2056413))) (node (node (lf 81000834017446539126980612) (lf 9371720692151699734552) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 1117002666804314170) (lf 1450033) (lf 1450033)) (node (lf 1008927827197329612) (lf 1130496974890811412) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3211543) (lf 693635712381304852) (lf 3211543) (lf 3211543))) (node (node (lf 117108257235091) (lf 1143997876692402200) (lf 117108257235091) (lf 117108257235091)) (node (lf 1144019871287591070) (lf 9150593972437638709312) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15906676901) (lf 1130500274633703462) (lf 15906676901) (lf 15906676901)) (node (lf 3522881) (lf 114355115524118) (lf 3522881) (lf 3522881))) (node (node (lf 106113677910169) (lf 1008900880973856812) (lf 106113677910169) (lf 106113677910169)) (node (lf 58829979607107) (lf 1035940071595622476) (lf 58829979607107) (lf 58829979607107)) (node (lf 140203773452463) (lf 720657313366704136) (lf 140203773452463) (lf 140203773452463)) (node (lf 3539325) (lf 8560036937906308562980) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1335443) (lf 981896878281670732) (lf 122058139484248) (lf 1335443)) (node (lf 26941055131661) (lf 1008918473160097844) (lf 26941055131661) (lf 26941055131661)) (node (lf 1818834) (lf 138003608412254) (lf 1818834) (lf 1818834)) (node (lf 69826975096895) (lf 1044912086343401484) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1187979) (lf 981868287690752024) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 1008926169741606970) (lf 3959857203) (lf 3959857203)) (node (lf 17114603743) (lf 138003608223766) (lf 17114603743) (lf 17114603743)) (node (lf 3490077) (lf 828753600833699860) (lf 3490077) (lf 3490077))) (node (node (lf 48929945346057) (lf 116553870114856) (lf 48929945346057) (lf 48929945346057)) (node (lf 7121298999747529801888) (lf 8265096218100487585864) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1908841) (lf 1130517867088445482) (lf 1908841) (lf 1908841)) (node (lf 3440987) (lf 792718202718519322) (lf 3440987) (lf 3440987))) (node (node (lf 3422904355) (lf 9150485875051465343020) (lf 3422904355) (lf 3422904355)) (node (lf 59928820162573) (lf 8412724220483030745172) (lf 59928820162573) (lf 59928820162573)) (node (lf 811059) (lf 8559982879317617229832) (lf 811059) (lf 811059)) (node (lf 1116976279800709144) (lf 8560226089090658467876) (lf 1116976279800709144) (lf 1116976279800709144)))) (node (node (node (lf 1351813) (lf 14630469639) (lf 1351813) (lf 1351813)) (node (lf 130304007577765) (lf 119853881704500) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232909905947) (lf 1130500272620437512) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249018049) (lf 7453250294686092181516) (lf 17249018049) (lf 17249018049))) (node (node (lf 5435957257) (lf 8265042148516679974936) (lf 5435957257) (lf 5435957257)) (node (lf 12752191654) (lf 868410) (lf 12752191654) (lf 12752191654)) (node (lf 123710025212065) (lf 1130534358689366042) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309867) (lf 7674755343157132083220) (lf 3309867) (lf 3309867))) (node (node (lf 3959676955) (lf 1008911876090232872) (lf 3959676955) (lf 3959676955)) (node (lf 15369609349) (lf 9371954905720602493000) (lf 15369609349) (lf 15369609349)) (node (lf 136355080093924) (lf 138001461477438) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457381) (lf 792723705108496420) (lf 3457381) (lf 3457381))) (node (node (lf 55528894308389) (lf 119858310889516) (lf 55528894308389) (lf 55528894308389)) (node (lf 1712335) (lf 139652204838996) (lf 1712335) (lf 1712335)) (node (lf 958565) (lf 828753600028393480) (lf 958565) (lf 958565)) (node (lf 9328607284) (lf 1044936279760633894) (lf 9328607284) (lf 9328607284)))) (node (node (node (lf 83572548509828) (lf 16643981323) (lf 83572548509828) (lf 83572548509828)) (node (lf 4228243499) (lf 868404) (lf 4228243499) (lf 4228243499)) (node (lf 6510321755) (lf 1130488178260787212) (lf 6510321755) (lf 6510321755)) (node (lf 3227913) (lf 8781559983183671934988) (lf 3227913) (lf 3227913))) (node (node (lf 10403094675) (lf 9150539907251877609496) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 8043735284817523802176) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 138004682506350) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 101166210138134) (lf 3359035) (lf 3359035))) (node (node (lf 1279072873453092876) (lf 119853881704488) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1712329) (lf 116561923440716) (lf 1712329) (lf 1712329)) (node (lf 7315742765) (lf 1130525565817438282) (lf 7315742765) (lf 7315742765)) (node (lf 3252619) (lf 127555698163816) (lf 3252619) (lf 3252619))) (node (node (lf 10847144907794660253702) (lf 136350985551916) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12396576851988690042896) (lf 9372063002007264231514) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140754200461544) (lf 101164197281800) (lf 140754200461544) (lf 140754200461544)) (node (lf 139647305891892) (lf 909828291207708714) (lf 139647305891892) (lf 139647305891892))))) (node (node (node (node (lf 286727) (lf 981890281211904064) (lf 936845485422542896) (lf 286727)) (node (lf 58827831894059) (lf 12885426228) (lf 58827831894059) (lf 58827831894059)) (node (lf 1744981) (lf 1144040757645885542) (lf 1744981) (lf 1744981)) (node (lf 2105565) (lf 6272559594774731063308) (lf 2105565) (lf 2105565))) (node (node (lf 918813498284261508) (lf 954846689523826712) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91880723694654925561987088) (lf 1026932871938015290) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332690034719) (lf 1130534358286712852) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326231) (lf 792721505279934484) (lf 3326231) (lf 3326231))) (node (node (lf 116558434312338) (lf 94561892663336) (lf 116558434312338) (lf 116558434312338)) (node (lf 21475369008) (lf 126456722931776) (lf 21475369008) (lf 21475369008)) (node (lf 61029808365607) (lf 1103492970520854566) (lf 61029808365607) (lf 61029808365607)) (node (lf 3211601) (lf 1044957166320730134) (lf 3211601) (lf 3211601))) (node (node (lf 123708011454617) (lf 1144008871808237612) (lf 123708011454617) (lf 123708011454617)) (node (lf 99740291233317385788735498) (lf 1117004865827848268) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139654017433774) (lf 7010429355525432049672) (lf 139654017433774) (lf 139654017433774)) (node (lf 3506559) (lf 765702102512386084) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1409359877) (lf 13691347020) (lf 936853182003937342) (lf 1409359877)) (node (lf 11068262641749675245580) (lf 1117004865827602484) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 66526426865737) (lf 1103463281693196296) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902398014) (lf 8559982881516640485388) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302667) (lf 10201022488) (lf 1302667) (lf 1302667)) (node (lf 1466515) (lf 1117012562409111610) (lf 1466515) (lf 1466515)) (node (lf 14967070927) (lf 137999447965722) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 7453250299084138692628) (lf 3211559) (lf 3211559))) (node (node (lf 1261056275853246472) (lf 136347495333928) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 9445602264933327044768) (lf 9150539933640156676168) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500755017) (lf 1130531061228175402) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244383) (lf 1044936278955327514) (lf 3244383) (lf 3244383))) (node (node (lf 12013838499) (lf 8265060173910305767468) (lf 12013838499) (lf 12013838499)) (node (lf 15906513101) (lf 9150593983432754987092) (lf 15906513101) (lf 15906513101)) (node (lf 2007267) (lf 101165808287752) (lf 2007267) (lf 2007267)) (node (lf 9328558120) (lf 828755801064947750) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 1122313) (lf 1144034161448697946) (lf 1122313) (lf 1122313)) (node (lf 6936768500368374268044) (lf 1026943867054456884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 104576584825608357357961242) (lf 1130514566271811592) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195139) (lf 7453277316283856453644) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 9150485864056349065240) (lf 11879456909) (lf 11879456909)) (node (lf 16711622809) (lf 17046683706) (lf 16711622809) (lf 16711622809)) (node (lf 141302345375905) (lf 96767761621040) (lf 141302345375905) (lf 141302345375905)) (node (lf 3506477) (lf 1044916484390453268) (lf 3506477) (lf 3506477))) (node (node (lf 6107389979) (lf 13422362664) (lf 6107389979) (lf 6107389979)) (node (lf 125358554284164) (lf 9371972920119112007752) (lf 125358554284164) (lf 125358554284164)) (node (lf 61030211084363) (lf 138003608961118) (lf 61030211084363) (lf 61030211084363)) (node (lf 3457383) (lf 101166211137574) (lf 3457383) (lf 3457383))) (node (node (lf 88255274414894044026257412) (lf 1008900881645305900) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14966972619) (lf 1008926170412744794) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 8781397851398063046664) (lf 2007269) (lf 2007269)) (node (lf 116557561364532) (lf 7674755353052736733222) (lf 116557561364532) (lf 116557561364532)))) (node (node (node (lf 109961364504713) (lf 1144050654123114616) (lf 109961364504713) (lf 109961364504713)) (node (lf 7449600047) (lf 1144050653250650164) (lf 7449600047) (lf 7449600047)) (node (lf 6510321749) (lf 1130500272888872972) (lf 6510321749) (lf 6510321749)) (node (lf 3178765) (lf 999876089399148556) (lf 3178765) (lf 3178765))) (node (node (lf 14161240211) (lf 119856968712216) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956079) (lf 954868681233039424) (lf 69823350956079) (lf 69823350956079)) (node (lf 59930430971941) (lf 1103478676735262756) (lf 59930430971941) (lf 59930430971941)) (node (lf 3506491) (lf 1044928579017981974) (lf 3506491) (lf 3506491))) (node (node (lf 4228112411) (lf 15033172008) (lf 4228112411) (lf 4228112411)) (node (lf 14027399305) (lf 8412697194487219961932) (lf 14027399305) (lf 14027399305)) (node (lf 15906676941) (lf 1130525566220091472) (lf 15906676941) (lf 15906676941)) (node (lf 3449251) (lf 999903581619077182) (lf 3449251) (lf 3449251))) (node (node (lf 15503581351) (lf 112155286782004) (lf 15503581351) (lf 15503581351)) (node (lf 123709085573321) (lf 9371972933313251541088) (lf 123709085573321) (lf 123709085573321)) (node (lf 1040507) (lf 855758701897170952) (lf 1040507) (lf 1040507)) (node (lf 112159514787898) (lf 909820589123387434) (lf 112159514787898) (lf 112159514787898))))) (node (node (node (node (lf 548883) (lf 1116998270033264704) (lf 1071953475720118320) (lf 548883)) (node (lf 90068884532267570048622602) (lf 981894675969933364) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 102762974726248130400632852) (lf 17046683754) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007229) (lf 7453151215494289850380) (lf 2007229) (lf 2007229))) (node (node (lf 253969) (lf 1035911484024455192) (lf 253969) (lf 253969)) (node (lf 106114751783085) (lf 1144026463994478650) (lf 106114751783085) (lf 106114751783085)) (node (lf 12913153249393756454942) (lf 137999715434518) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522841) (lf 936836693356052500) (lf 3522841) (lf 3522841))) (node (node (lf 10256524826167014998022) (lf 1008900880973791272) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691389089) (lf 136352327729216) (lf 106115691389089) (lf 106115691389089)) (node (lf 15638257891) (lf 1130525563401519142) (lf 15638257891) (lf 15638257891)) (node (lf 3391829) (lf 7453223280784909303834) (lf 3391829) (lf 3391829))) (node (node (lf 1008911880453079192) (lf 1144008871808286764) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 981897982156300426) (lf 9372062994310682837068) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1007735) (lf 87970057207816) (lf 1007735) (lf 1007735)) (node (lf 83566373568523) (lf 792723700276658212) (lf 83566373568523) (lf 83566373568523)))) (node (node (node (lf 10000343173) (lf 14227767303) (lf 999910174259609674) (lf 10000343173)) (node (lf 97318390292645) (lf 1026937269984591924) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287234073) (lf 1130488177992351752) (lf 53332287234073) (lf 53332287234073)) (node (lf 1153061709118554334) (lf 7453223273088327909388) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1695903) (lf 7822284261949826400280) (lf 1695903) (lf 1695903)) (node (lf 1387172460461588500) (lf 1144037459110920250) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 17114587295) (lf 1130500273828397082) (lf 17114587295) (lf 17114587295)) (node (lf 3326247) (lf 792714904183635988) (lf 3326247) (lf 3326247))) (node (node (lf 101715631349897) (lf 119852807700520) (lf 101715631349897) (lf 101715631349897)) (node (lf 14295867593) (lf 981894677043822664) (lf 14295867593) (lf 14295867593)) (node (lf 66527500738601) (lf 1103492971191943216) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408225) (lf 7674755346455666966554) (lf 3408225) (lf 3408225))) (node (node (lf 15235080355) (lf 8265096202707324796972) (lf 15235080355) (lf 15235080355)) (node (lf 1695823) (lf 125358553464916) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 6125057697579801018376) (lf 2056403) (lf 2056403)) (node (lf 1138728) (lf 7453277330577507614758) (lf 1138728) (lf 1138728)))) (node (node (node (lf 40134926082057) (lf 15301640203) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707709974640019669132) (lf 1144037459110920244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122610245066907) (lf 1130525561388253192) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 936849886958714892) (lf 3293443) (lf 3293443))) (node (node (lf 14026940553) (lf 112160387203096) (lf 14026940553) (lf 14026940553)) (node (lf 34638576050203) (lf 109964048269376) (lf 34638576050203) (lf 34638576050203)) (node (lf 9445746397716005126304) (lf 134703731703882) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244337) (lf 84668301131798) (lf 3244337) (lf 3244337))) (node (node (lf 981871590588432522) (lf 13690830888) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1892553) (lf 1144024264971468872) (lf 1892553) (lf 1892553)) (node (lf 61030076604459) (lf 1103492972131467326) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 909820593955225642) (lf 3457387) (lf 3457387))) (node (node (lf 125355869642914) (lf 125355869110316) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040845519) (lf 1026940568922259546) (lf 16040845519) (lf 16040845519)) (node (lf 8523800679) (lf 8560054936911655288840) (lf 8523800679) (lf 8523800679)) (node (lf 125353654517812) (lf 999890383050309670) (lf 125353654517812) (lf 125353654517812)))) (node (node (node (lf 352267) (lf 981868287690604568) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 1008911876090232890) (lf 16040468655) (lf 16040468655)) (node (lf 761941) (lf 1130517865075179532) (lf 761941) (lf 761941)) (node (lf 3162383) (lf 101165002047508) (lf 3162383) (lf 3162383))) (node (node (lf 5704425491) (lf 8486511163792654336024) (lf 5704425491) (lf 5704425491)) (node (lf 11732696719070832476190) (lf 8265123235300205346880) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 13134604257418382426148) (lf 1103492970386636836) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3277119) (lf 111063023042582) (lf 3277119) (lf 3277119))) (node (node (lf 6375858207) (lf 15435874344) (lf 6375858207) (lf 6375858207)) (node (lf 15638012041) (lf 9371927886321861476428) (lf 15638012041) (lf 15638012041)) (node (lf 69826438324327) (lf 138004682096728) (lf 69826438324327) (lf 69826438324327)) (node (lf 3187075) (lf 1044946174962630730) (lf 3187075) (lf 3187075))) (node (node (lf 57727112241189) (lf 125351036928052) (lf 57727112241189) (lf 57727112241189)) (node (lf 1008921229322191048) (lf 15033253984) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2089211) (lf 8191264170624869285896) (lf 2089211) (lf 2089211)) (node (lf 125353654517818) (lf 1044928579018358826) (lf 125353654517818) (lf 125353654517818))))) (node (node (node (node (lf 1204357) (lf 1008916277022687304) (lf 936859785516154954) (lf 1204357)) (node (lf 94569476931722) (lf 1117002666804314164) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916693) (lf 137999716098084) (lf 14295916693) (lf 14295916693)) (node (lf 9445858999802391134396) (lf 8559955859918876213260) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 385055) (lf 1143997876691959832) (lf 385055) (lf 385055)) (node (lf 97318457409680) (lf 116555346772026) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101321435) (lf 16845832214) (lf 15101321435) (lf 15101321435)) (node (lf 3277083) (lf 6493992585651732906004) (lf 3277083) (lf 3277083))) (node (node (lf 1252017190627065862) (lf 1116987273641295912) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 106115557171377) (lf 8412634141893413404744) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911075) (lf 138001058709546) (lf 16040911075) (lf 16040911075)) (node (lf 3178841) (lf 8560036932408750424090) (lf 3178841) (lf 3178841))) (node (node (lf 1335331) (lf 7822320301741961707564) (lf 1335331) (lf 1335331)) (node (lf 51132727140427) (lf 981901274113589332) (lf 51132727140427) (lf 51132727140427)) (node (lf 1007715) (lf 74772696449032) (lf 1007715) (lf 1007715)) (node (lf 900803497686532120) (lf 1044936279626416164) (lf 900803497686532120) (lf 900803497686532120)))) (node (node (node (lf 11074117765) (lf 1144030862913814612) (lf 1044949469739286608) (lf 11074117765)) (node (lf 95119232770189) (lf 1117009263874179124) (lf 95119232770189) (lf 95119232770189)) (node (lf 12691900407449987481624) (lf 1103473177297993736) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 17249067257) (lf 828753600296828940) (lf 17249067257) (lf 17249067257))) (node (node (lf 1140957193) (lf 105563317338136) (lf 1140957193) (lf 1140957193)) (node (lf 12819259559) (lf 1117018059967332410) (lf 12819259559) (lf 12819259559)) (node (lf 12986944728738600517712) (lf 1130517866014703642) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162411) (lf 936849887495585812) (lf 3162411) (lf 3162411))) (node (node (lf 101165338624136) (lf 475176) (lf 101165338624136) (lf 101165338624136)) (node (lf 14295834757) (lf 8412724213885960978504) (lf 14295834757) (lf 14295834757)) (node (lf 136904835916005) (lf 1130525564072607792) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539297) (lf 999883785980543002) (lf 3539297) (lf 3539297))) (node (node (lf 1351717) (lf 9371900847131911159852) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 9371981933915436531796) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 738665111585325064) (lf 1728691) (lf 1728691)) (node (lf 11543085067) (lf 909828290939273254) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 79791760605869319544422404) (lf 15436177510) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288719399) (lf 1144039658134208564) (lf 3288719399) (lf 3288719399)) (node (lf 9224371956933029609626) (lf 666609718516678668) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3514795) (lf 7674701295563557027852) (lf 3514795) (lf 3514795))) (node (node (lf 1204243) (lf 8412670144302153367576) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957843482) (lf 8265060184905422045248) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7181475939) (lf 138003608764510) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 10738139158) (lf 3424565) (lf 3424565))) (node (node (lf 1812111373) (lf 14227767336) (lf 1812111373) (lf 1812111373)) (node (lf 57730333810761) (lf 8043735291414593568844) (lf 57730333810761) (lf 57730333810761)) (node (lf 109412288176132714901618730) (lf 1130525565012131902) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3342703) (lf 96767761383472) (lf 3342703) (lf 3342703))) (node (node (lf 125355869642884) (lf 9371981911925203976236) (lf 125355869642884) (lf 125355869642884)) (node (lf 53331750412361) (lf 1117012562409242714) (lf 53331750412361) (lf 53331750412361)) (node (lf 1693419988264583272) (lf 792708307113869320) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 1138740) (lf 828759099868315690) (lf 1138740) (lf 1138740)))) (node (node (node (lf 1400971) (lf 7084324427007554584600) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 981894675969933370) (lf 12819226791) (lf 12819226791)) (node (lf 14832853197) (lf 1130488178797658132) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 1044916484389912596) (lf 3293455) (lf 3293455))) (node (node (lf 3556941829) (lf 125354526933016) (lf 3556941829) (lf 3556941829)) (node (lf 140200686117039) (lf 9371927879724791709760) (lf 140200686117039) (lf 140200686117039)) (node (lf 15906676963) (lf 1103509463061299236) (lf 15906676963) (lf 15906676963)) (node (lf 3408193) (lf 999903577189629974) (lf 3408193) (lf 3408193))) (node (node (lf 12819095707) (lf 17046683688) (lf 12819095707) (lf 12819095707)) (node (lf 50032947060803) (lf 9150593979034708475980) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503516619794991923246) (lf 5460866824533992112136) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3416479) (lf 6494001601647080685604) (lf 3416479) (lf 3416479))) (node (node (lf 26940786647049) (lf 900825483422728244) (lf 26940786647049) (lf 26940786647049)) (node (lf 1008921229187940496) (lf 9372063005305799114848) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 893021) (lf 999873890375893000) (lf 893021) (lf 893021)) (node (lf 475147) (lf 1071957878195994672) (lf 475147) (lf 475147)))))) (node (node (node (node (node (lf 155653) (lf 139646432919559) (lf 8191264192615101841456) (lf 155653)) (node (lf 10920940892388331913224) (lf 1026926274868150324) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14295916691) (lf 136354743648356) (lf 14295916691) (lf 14295916691)) (node (lf 2056381) (lf 720657313635139596) (lf 2056381) (lf 2056381))) (node (node (lf 112711552868493) (lf 83566776451096) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416605737) (lf 954875276826345530) (lf 35737416605737) (lf 35737416605737)) (node (lf 1826911) (lf 792714906532446228) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 8559982885914686996500) (lf 3227927) (lf 3227927))) (node (node (lf 117108257235077) (lf 136349643374616) (lf 117108257235077) (lf 117108257235077)) (node (lf 1581121) (lf 9371954901322555981888) (lf 1581121) (lf 1581121)) (node (lf 9003074085041039229092) (lf 134702523793446) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3547567) (lf 122052099637270) (lf 3547567) (lf 3547567))) (node (node (lf 123705863954585) (lf 94565113954348) (lf 123705863954585) (lf 123705863954585)) (node (lf 99739700883462732043010058) (lf 126457528238156) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 139654017630414) (lf 6124985639985762959368) (lf 139654017630414) (lf 139654017630414)) (node (lf 3359103) (lf 8781397866791225835556) (lf 3359103) (lf 3359103)))) (node (node (node (lf 89070240874628) (lf 1008918476045942860) (lf 127555697705048) (lf 89070240874628)) (node (lf 24741897609229) (lf 1026932871938015284) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287332425) (lf 134705744666728) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826438225983) (lf 6272586616372495335436) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302673) (lf 1026904284635545624) (lf 1302673) (lf 1302673)) (node (lf 3557187619) (lf 1026940568519524410) (lf 3557187619) (lf 3557187619)) (node (lf 15101321375) (lf 134705744510998) (lf 15101321375) (lf 15101321375)) (node (lf 3522845) (lf 7453232284685629177876) (lf 3522845) (lf 3522845))) (node (node (lf 48929945329673) (lf 119852807651368) (lf 48929945329673) (lf 48929945329673)) (node (lf 9445602264933595545776) (lf 8412670170690432434248) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500755045) (lf 138000118513706) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490139) (lf 8560081968405024210970) (lf 3490139) (lf 3490139))) (node (node (lf 6644129827) (lf 9371846803936382615596) (lf 6644129827) (lf 6644129827)) (node (lf 14027432139) (lf 8486511196778003169364) (lf 14027432139) (lf 14027432139)) (node (lf 679987) (lf 738678308946083848) (lf 679987) (lf 679987)) (node (lf 94560953106439) (lf 999889283538681892) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 73735) (lf 14630469643) (lf 73735) (lf 73735)) (node (lf 103915728511117) (lf 14630469684) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232909840411) (lf 138001058430984) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248821441) (lf 7674611223571009454092) (lf 17248821441) (lf 17248821441))) (node (node (lf 5436219409) (lf 8412616101106624823320) (lf 5436219409) (lf 5436219409)) (node (lf 12752142502) (lf 136347495776314) (lf 12752142502) (lf 12752142502)) (node (lf 123710025113761) (lf 137999716450340) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391789) (lf 909808494495481876) (lf 3391789) (lf 3391789))) (node (node (lf 6107160603) (lf 1026926274868150312) (lf 6107160603) (lf 6107160603)) (node (lf 15369674885) (lf 8486529204579442917448) (lf 15369674885) (lf 15369674885)) (node (lf 1117020816129425608) (lf 134703731900490) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506533) (lf 909817295420342308) (lf 3506533) (lf 3506533))) (node (node (lf 55528894341157) (lf 9150566939844758159404) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966989007) (lf 9372062998708729348180) (lf 14966989007) (lf 14966989007)) (node (lf 958549) (lf 7453232278088559411208) (lf 958549) (lf 958549)) (node (lf 105557411659787) (lf 1071957877524906022) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 900803498022609028) (lf 16644137080) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7449468971) (lf 139646433312820) (lf 7449468971) (lf 7449468971)) (node (lf 6241869909) (lf 137999447851020) (lf 6241869909) (lf 6241869909)) (node (lf 3260681) (lf 936825694213242892) (lf 3260681) (lf 3260681))) (node (node (lf 12013707411) (lf 9371900836136794882072) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244527) (lf 8265096213702441074752) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007331) (lf 1103473179177041956) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 909818389160312854) (lf 3391803) (lf 3391803))) (node (node (lf 156136825323532) (lf 14630469672) (lf 156136825323532) (lf 156136825323532)) (node (lf 1908937) (lf 9150539935839179931724) (lf 1908937) (lf 1908937)) (node (lf 7315693645) (lf 1103509465611436106) (lf 7315693645) (lf 7315693645)) (node (lf 3375481) (lf 909831589071503422) (lf 3375481) (lf 3375481))) (node (node (lf 10847144907794593103878) (lf 139649520484396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12396644407632502292496) (lf 1026943867457142880) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140754200461496) (lf 1044936277747367944) (lf 140754200461496) (lf 140754200461496)) (node (lf 105557411708939) (lf 1044936280029069354) (lf 105557411708939) (lf 105557411708939))))) (node (node (node (node (lf 155659) (lf 1008911878976176192) (lf 8560226095687728234544) (lf 155659)) (node (lf 58827831861283) (lf 1116998268757737524) (lf 58827831861283) (lf 58827831861283)) (node (lf 48933972369429) (lf 136354877866086) (lf 48933972369429) (lf 48933972369429)) (node (lf 2105533) (lf 6493920523659648335884) (lf 2105533) (lf 2105533))) (node (node (lf 7527046280383705464964) (lf 981868287690702872) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215841098488869093392) (lf 112157300195386) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 69825498701855) (lf 137999044263958) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408153) (lf 101165808386068) (lf 3408153) (lf 3408153))) (node (node (lf 954846693886673028) (lf 864785690750451752) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115691421881) (lf 9150620994035402981440) (lf 106115691421881) (lf 106115691421881)) (node (lf 65428391780391) (lf 1130514568285077542) (lf 65428391780391) (lf 65428391780391)) (node (lf 3244369) (lf 765699907918315546) (lf 3244369) (lf 3244369))) (node (node (lf 123708011454609) (lf 94565114003500) (lf 123708011454609) (lf 123708011454609)) (node (lf 120410416455883) (lf 1144026463994724428) (lf 120410416455883) (lf 120410416455883)) (node (lf 1144045712428351662) (lf 7453151213295266594824) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3539327) (lf 8560054952304818077732) (lf 3539327) (lf 3539327)))) (node (node (node (lf 2483101701) (lf 981901276328181844) (lf 999903577189843006) (lf 2483101701)) (node (lf 11068532859376786292772) (lf 1144026463994478644) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 48933972287513) (lf 1130484879457419272) (lf 48933972287513) (lf 48933972287513)) (node (lf 14093884496544365527102) (lf 765699906978791436) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1433739) (lf 1116976278525132824) (lf 1433739) (lf 1433739)) (node (lf 1387172460461703204) (lf 1144034160575987770) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 17114587355) (lf 1130493676758532122) (lf 17114587355) (lf 17114587355)) (node (lf 3227943) (lf 765693306419363860) (lf 3227943) (lf 3227943))) (node (node (lf 88520954912905) (lf 139646432870440) (lf 88520954912905) (lf 88520954912905)) (node (lf 9445602263833815416992) (lf 9371900862525073948744) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 66527500754985) (lf 1130534359763107882) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277151) (lf 7453340374375221149722) (lf 3277151) (lf 3277151))) (node (node (lf 15235063971) (lf 112161729380396) (lf 15235063971) (lf 15235063971)) (node (lf 14027432077) (lf 9371954912317672259668) (lf 14027432077) (lf 14027432077)) (node (lf 2007251) (lf 909815094786473992) (lf 2007251) (lf 2007251)) (node (lf 125353654517800) (lf 7453250308979743342630) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 22541666230281) (lf 15033171979) (lf 22541666230281) (lf 22541666230281)) (node (lf 8707709976289488486564) (lf 1035951066443415604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 104576584825608357357895706) (lf 1130517864806744072) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3219847) (lf 792710506137124876) (lf 3219847) (lf 3219847))) (node (node (lf 14026940557) (lf 9371846792941266337816) (lf 14026940557) (lf 14026940557)) (node (lf 136902151184537) (lf 1144050653250650170) (lf 136902151184537) (lf 136902151184537)) (node (lf 1153045214564942032) (lf 138000521756720) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522861) (lf 1071938082557329428) (lf 3522861) (lf 3522861))) (node (node (lf 50031738740763) (lf 954875276826345512) (lf 50031738740763) (lf 50031738740763)) (node (lf 125358554316932) (lf 126457259802696) (lf 125358554316932) (lf 125358554316932)) (node (lf 61030211084331) (lf 134705745166440) (lf 61030211084331) (lf 61030211084331)) (node (lf 3342697) (lf 909818394931970086) (lf 3342697) (lf 3342697))) (node (node (lf 125905692565667) (lf 123156845821996) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040714443) (lf 123159932829786) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 828755799051681800) (lf 2007253) (lf 2007253)) (node (lf 119852807651339) (lf 909818390100131878) (lf 119852807651339) (lf 119852807651339)))) (node (node (node (lf 1138699) (lf 774702701744554008) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 900825483422728250) (lf 11879702699) (lf 11879702699)) (node (lf 6510321741) (lf 138001058463756) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 1044912086343942156) (lf 3195149) (lf 3195149))) (node (node (lf 945853788618653843) (lf 9150566928849641881624) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 69823350956063) (lf 116561118134336) (lf 69823350956063) (lf 69823350956063)) (node (lf 13134604257418583777378) (lf 792723702625468452) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3522875) (lf 909823886718533654) (lf 3522875) (lf 3522875))) (node (node (lf 6375596059) (lf 1035953265466703912) (lf 6375596059) (lf 6375596059)) (node (lf 15638012041) (lf 981896876067078220) (lf 15638012041) (lf 15638012041)) (node (lf 15906676909) (lf 1103509466014089296) (lf 15906676909) (lf 15906676909)) (node (lf 3473785) (lf 936859783905542218) (lf 3473785) (lf 3473785))) (node (node (lf 126455515504802) (lf 116553870164020) (lf 126455515504802) (lf 126455515504802)) (node (lf 123709085556937) (lf 126458870415456) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007723) (lf 8781505937789120135176) (lf 1007723) (lf 1007723)) (node (lf 116553870163979) (lf 8560199070791429079082) (lf 116553870163979) (lf 116553870163979))))) (node (node (node (node (lf 548899) (lf 1144019867797536832) (lf 8781695110963702595632) (lf 548899)) (node (lf 90068884532267569981440010) (lf 1008916274136809524) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12544308438262509879316) (lf 1144050653250650218) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1941725) (lf 7674512144379207122956) (lf 1941725) (lf 1941725))) (node (node (lf 385041) (lf 83569997676568) (lf 385041) (lf 385041)) (node (lf 106114751766673) (lf 981901273039798330) (lf 106114751766673) (lf 106114751766673)) (node (lf 12913288357932669026334) (lf 137999849668630) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3162395) (lf 87970863054868) (lf 3162395) (lf 3162395))) (node (node (lf 10256524826167014998022) (lf 1035922479140667432) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 141300197744825) (lf 139650862661696) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040927463) (lf 1103509463195516966) (lf 16040927463) (lf 16040927463)) (node (lf 3424597) (lf 828753601236353050) (lf 3424597) (lf 3424597))) (node (node (lf 1008911880453079184) (lf 8412580083304722071596) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 119860459298954) (lf 8265123246295321624660) (lf 119860459298954) (lf 119860459298954)) (node (lf 974947) (lf 101164196741128) (lf 974947) (lf 974947)) (node (lf 83572212269080) (lf 8560081973902582349860) (lf 83572212269080) (lf 83572212269080)))) (node (node (node (lf 11074084997) (lf 14227767307) (lf 1044946171204403274) (lf 11074084997)) (node (lf 103915728511147) (lf 1035944469373550644) (lf 103915728511147) (lf 103915728511147)) (node (lf 66526963769369) (lf 137999447818248) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153061709118554302) (lf 7674584201973245181964) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1695919) (lf 8265006119719660945432) (lf 1695919) (lf 1695919)) (node (lf 12819308723) (lf 1035953265466703930) (lf 12819308723) (lf 12819308723)) (node (lf 9371954918371161129118) (lf 138001058578458) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3408169) (lf 8560081965106489327636) (lf 3408169) (lf 3408169))) (node (node (lf 828750302635262088) (lf 123151745237032) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 15369609417) (lf 119860189937736) (lf 15369609417) (lf 15369609417)) (node (lf 57731139051561) (lf 1130514568956166192) (lf 57731139051561) (lf 57731139051561)) (node (lf 3440993) (lf 909811793030365210) (lf 3440993) (lf 3440993))) (node (node (lf 12013887651) (lf 954857686116761644) (lf 12013887651) (lf 12013887651)) (node (lf 5436465227) (lf 9150611997831264501844) (lf 5436465227) (lf 5436465227)) (node (lf 2056371) (lf 6493992579054663139336) (lf 2056371) (lf 2056371)) (node (lf 136348770959400) (lf 792724799788285990) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 79790579942186610048679940) (lf 15301959780) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8707709976289488437388) (lf 1035953265466703924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122610245001371) (lf 1103509461182251016) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 101164465717260) (lf 3318163) (lf 3318163))) (node (node (lf 11879587985) (lf 9150503878454858579992) (lf 11879587985) (lf 11879587985)) (node (lf 32439015923739) (lf 9150485886046581620800) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564843680) (lf 138002266587210) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3309873) (lf 999883785980035094) (lf 3309873) (lf 3309873))) (node (node (lf 119857371897994) (lf 1144026463994478632) (lf 119857371897994) (lf 119857371897994)) (node (lf 1892559) (lf 136352864600136) (lf 1892559) (lf 1892559)) (node (lf 109412288176133265261609034) (lf 1130514569895690302) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3244399) (lf 93469226500138) (lf 3244399) (lf 3244399))) (node (node (lf 1026915284114751620) (lf 9150611975841031946284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712209) (lf 125358956118106) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 828759097586614280) (lf 2039929) (lf 2039929)) (node (lf 126453166161972) (lf 1044926379995103270) (lf 126453166161972) (lf 126453166161972)))) (node (node (node (lf 614411) (lf 1026904284635398168) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 12885426234) (lf 11745452199) (lf 11745452199)) (node (lf 761933) (lf 1130525561656688652) (lf 761933) (lf 761933)) (node (lf 3211535) (lf 855765297221779476) (lf 3211535) (lf 3211535))) (node (node (lf 3556974613) (lf 1008889886529028120) (lf 3556974613) (lf 3556974613)) (node (lf 12953575599) (lf 8412697187890150195264) (lf 12953575599) (lf 12953575599)) (node (lf 13134604257418583777316) (lf 1130514568150859812) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3309887) (lf 12348751894) (lf 3309887) (lf 3309887))) (node (node (lf 10805829787) (lf 868392) (lf 10805829787) (lf 10805829787)) (node (lf 128107132035209) (lf 8412724216084984234060) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826438324303) (lf 1130534363252768862) (lf 69826438324303) (lf 69826438324303)) (node (lf 3219847) (lf 1071967772726902858) (lf 3219847) (lf 3219847))) (node (node (lf 26940786663433) (lf 475188) (lf 26940786663433) (lf 26940786663433)) (node (lf 8265082710607389065360) (lf 1144037459111002208) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056411) (lf 8781559980984648679432) (lf 2056411) (lf 2056411)) (node (lf 126453166161978) (lf 1071950177185234986) (lf 126453166161978) (lf 126453166161978))))) (node (node (node (node (lf 1335429) (lf 109960491778120) (lf 111063023157322) (lf 1335429)) (node (lf 95668988559498) (lf 1144024264971190324) (lf 95668988559498) (lf 95668988559498)) (node (lf 14832803989) (lf 138000521404464) (lf 14832803989) (lf 14832803989)) (node (lf 2089087) (lf 8781316788803793485836) (lf 2089087) (lf 2089087))) (node (node (lf 647199) (lf 900803493190123544) (lf 647199) (lf 647199)) (node (lf 105564995960976) (lf 14227767354) (lf 105564995960976) (lf 105564995960976)) (node (lf 123710025195727) (lf 138001460477974) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375389) (lf 7453223277486374420500) (lf 3375389) (lf 3375389))) (node (node (lf 1253401) (lf 1144008871808172072) (lf 1253401) (lf 1253401)) (node (lf 106115557171361) (lf 918844282260521032) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504007335) (lf 1130507971483648042) (lf 15504007335) (lf 15504007335)) (node (lf 3277145) (lf 7453250302382673575962) (lf 3277145) (lf 3277145))) (node (node (lf 2617548835) (lf 8265042159511796252716) (lf 2617548835) (lf 2617548835)) (node (lf 59928820162635) (lf 119860995244116) (lf 59928820162635) (lf 59928820162635)) (node (lf 1007699) (lf 7453178234893030866952) (lf 1007699) (lf 1007699)) (node (lf 954846693215076376) (lf 7453340379872779288612) (lf 954846693215076376) (lf 954846693215076376)))) (node (node (node (lf 1155205) (lf 1008926172627337306) (lf 1071971067906162768) (lf 1155205)) (node (lf 103915460059277) (lf 1144030862041055284) (lf 103915460059277) (lf 103915460059277)) (node (lf 1794139) (lf 1130494775062216712) (lf 1794139) (lf 1794139)) (node (lf 17249067233) (lf 7453232280287582666764) (lf 17249067233) (lf 17249067233))) (node (node (lf 3288473613) (lf 9371810764144247308312) (lf 3288473613) (lf 3288473613)) (node (lf 104465954128038) (lf 1144039658134208570) (lf 104465954128038) (lf 104465954128038)) (node (lf 1585320401457348696) (lf 137999044771866) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195179) (lf 101165002588180) (lf 3195179) (lf 3195179))) (node (node (lf 101165808427144) (lf 136347495383080) (lf 101165808427144) (lf 101165808427144)) (node (lf 15369576581) (lf 1008916274808094792) (lf 15369576581) (lf 15369576581)) (node (lf 128108608659657) (lf 1103509463866605616) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375461) (lf 1044919782925336602) (lf 3375461) (lf 3375461))) (node (node (lf 29140078370853) (lf 8265123224305089069100) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731147) (lf 14227947604) (lf 7449731147) (lf 7449731147)) (node (lf 1126034062429536434) (lf 8560027915313891016712) (lf 1126034062429536434) (lf 1126034062429536434)) (node (lf 1116987274916986924) (lf 936849888703545382) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 79791760605869320014209030) (lf 868363) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 4228259887) (lf 15435874356) (lf 4228259887) (lf 4228259887)) (node (lf 9224362949183415074970) (lf 1103463281961631756) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3383707) (lf 855760900920426508) (lf 3383707) (lf 3383707))) (node (node (lf 1543675923) (lf 8486457120597125791768) (lf 1543675923) (lf 1543675923)) (node (lf 11585104749883086422042) (lf 8412634137495366893632) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6778806339) (lf 134705744969832) (lf 6778806339) (lf 6778806339)) (node (lf 3473717) (lf 909817289648668694) (lf 3473717) (lf 3473717))) (node (node (lf 156132396138508) (lf 1117009263874179112) (lf 156132396138508) (lf 156132396138508)) (node (lf 48933703852041) (lf 8265096220299510841420) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 1130534361105285182) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 1044931881311469616) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 11543593004) (lf 1368103) (lf 1368103)) (node (lf 53331750395977) (lf 1144034160576118874) (lf 53331750395977) (lf 53331750395977)) (node (lf 1693419988264583256) (lf 8560081958509419560968) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 136348770959412) (lf 7453277332776530870314) (lf 136348770959412) (lf 136348770959412)))) (node (node (node (lf 1663115) (lf 7822194189957278826520) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 1008916274136809530) (lf 16040452263) (lf 16040452263)) (node (lf 15101305045) (lf 87970863341588) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 720660612706942996) (lf 3326223) (lf 3326223))) (node (node (lf 5704425477) (lf 126454038577176) (lf 5704425477) (lf 5704425477)) (node (lf 140200686117023) (lf 8412724209487914467392) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369789605) (lf 1130534359360454692) (lf 15369789605) (lf 15369789605)) (node (lf 3440961) (lf 1044939574134423574) (lf 3440961) (lf 3440961))) (node (node (lf 14966579355) (lf 864785690750517292) (lf 14966579355) (lf 14966579355)) (node (lf 58829040083011) (lf 9371954907919625748556) (lf 58829040083011) (lf 58829040083011)) (node (lf 13503584176538449985582) (lf 7453115184498247565320) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3441021) (lf 828753601907441700) (lf 3441021) (lf 3441021))) (node (node (lf 57727649128485) (lf 918839882200645684) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728595) (lf 126459138850916) (lf 1728595) (lf 1728595)) (node (lf 1711434936395595868) (lf 1044909887320686600) (lf 1711434936395595868) (lf 1711434936395595868)) (node (lf 1138746) (lf 7453340386469849055280) (lf 1138746) (lf 1138746)))))) (node (node (node (node (node (lf 286725) (lf 139647305891898) (lf 8560199074089963962416) (lf 286725)) (node (lf 1400875) (lf 1035933474257109044) (lf 1400875) (lf 1400875)) (node (lf 1794259) (lf 139653278580836) (lf 1794259) (lf 1794259)) (node (lf 2105589) (lf 6051198665889813790732) (lf 2105589) (lf 2105589))) (node (node (lf 112711552835717) (lf 864774695634239512) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055115281) (lf 981896874993221690) (lf 26941055115281) (lf 26941055115281)) (node (lf 53332690034767) (lf 1130514567077117972) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277079) (lf 738678309751390228) (lf 3277079) (lf 3277079))) (node (node (lf 83572884127876) (lf 139648178307096) (lf 83572884127876) (lf 83572884127876)) (node (lf 175926223028272) (lf 125357211287616) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 138001058676774) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 127550328864790) (lf 3195211) (lf 3195211))) (node (node (lf 106113677861009) (lf 11543150636) (lf 106113677861009) (lf 106113677861009)) (node (lf 99740291179273090748661770) (lf 9371981929517390020684) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139654017630382) (lf 6493920521460625080328) (lf 139654017630382) (lf 139654017630382)) (node (lf 3383707) (lf 7453250307880231714852) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 1035940073810214988) (lf 7674755366246876266558) (lf 1089541)) (node (lf 59926403964965) (lf 112157300195380) (lf 59926403964965) (lf 59926403964965)) (node (lf 66526963769429) (lf 138004682154094) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902529118) (lf 7453178237092054122508) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1433745) (lf 1035911484024504344) (lf 1433745) (lf 1433745)) (node (lf 3557187603) (lf 119853881704506) (lf 3557187603) (lf 3557187603)) (node (lf 140202833862863) (lf 138004279394326) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227941) (lf 747678907909849108) (lf 3227941) (lf 3227941))) (node (node (lf 1261056275853262868) (lf 123151745187880) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9445602264933595545760) (lf 954873079279550536) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731273498697) (lf 1130525563669954602) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539291) (lf 909828290133966874) (lf 3539291) (lf 3539291))) (node (node (lf 11208532131) (lf 7822338316140471222316) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 1008922871877861460) (lf 114912724082829) (lf 114912724082829)) (node (lf 111830139851395718072385586) (lf 747685508200841224) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 94560953106443) (lf 1044925280483475492) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 188423) (lf 14630871130) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 1117012562409111604) (lf 130304007577741) (lf 130304007577741)) (node (lf 50033349713947) (lf 1130507969201946632) (lf 50033349713947) (lf 50033349713947)) (node (lf 1157564758855778496) (lf 765688908372852748) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 9731940489) (lf 900803495471939608) (lf 9731940489) (lf 9731940489)) (node (lf 12953526425) (lf 139646433312826) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490593) (lf 137999850668070) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440941) (lf 936830092259754004) (lf 3440941) (lf 3440941))) (node (node (lf 3959644179) (lf 12885426216) (lf 3959644179) (lf 3959644179)) (node (lf 116561924391044) (lf 125357748158536) (lf 116561924391044) (lf 116561924391044)) (node (lf 136355080093896) (lf 138002266783818) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539301) (lf 90170691616804) (lf 3539301) (lf 3539301))) (node (node (lf 55528894275589) (lf 9371927868729675431980) (lf 55528894275589) (lf 55528894275589)) (node (lf 16040730831) (lf 8412724223781565628506) (lf 16040730831) (lf 16040730831)) (node (lf 958517) (lf 747672310840082440) (lf 958517) (lf 958517)) (node (lf 109960491499572) (lf 7453340380972290916390) (lf 109960491499572) (lf 109960491499572)))) (node (node (node (lf 109960827576452) (lf 17046683659) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228243495) (lf 16643981364) (lf 4228243495) (lf 4228243495)) (node (lf 6241869901) (lf 1130494775330652172) (lf 6241869901) (lf 6241869901)) (node (lf 3293449) (lf 8560226075896518934540) (lf 3293449) (lf 3293449))) (node (node (lf 14161191059) (lf 8412697165899917639704) (lf 14161191059) (lf 14161191059)) (node (lf 35738356244511) (lf 8412670166292385923136) (lf 35738356244511) (lf 35738356244511)) (node (lf 126459139874978) (lf 1130494776941264932) (lf 126459139874978) (lf 126459139874978)) (node (lf 3440955) (lf 909820588183601174) (lf 3440955) (lf 3440955))) (node (node (lf 1302559) (lf 1144034160575987752) (lf 1302559) (lf 1302559)) (node (lf 1646729) (lf 9371900864724097204300) (lf 1646729) (lf 1646729)) (node (lf 7315693613) (lf 1130531063375659082) (lf 7315693613) (lf 7315693613)) (node (lf 3408249) (lf 936853186835775550) (lf 3408249) (lf 3408249))) (node (node (lf 11745419427) (lf 105557411708980) (lf 11745419427) (lf 11745419427)) (node (lf 12396644407632502259728) (lf 125359358771296) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 136905574121656) (lf 1071957875511640072) (lf 136905574121656) (lf 136905574121656)) (node (lf 105562444922938) (lf 7453340383171314171946) (lf 105562444922938) (lf 105562444922938))))) (node (node (node (node (lf 286731) (lf 1026926277485690944) (lf 999895880608448560) (lf 286731)) (node (lf 90067113590792198824411146) (lf 1144019866924613684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51133264076821) (lf 139653412798566) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007277) (lf 828743704692031500) (lf 2007277) (lf 2007277))) (node (node (lf 918828891648401546) (lf 1008889885857579032) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11215908654132681342992) (lf 13690830906) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 69825364451407) (lf 16442982422) (lf 69825364451407) (lf 69825364451407)) (node (lf 3424537) (lf 855771900063236116) (lf 3424537) (lf 3424537))) (node (node (lf 116558232961156) (lf 954857684640038952) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691421873) (lf 12885770304) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208400242012188368994) (lf 1130517866820010022) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3342673) (lf 909815095994433562) (lf 3342673) (lf 3342673))) (node (node (lf 864779649745617040) (lf 11543199788) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 981897982156300426) (lf 136353133035596) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1144045712428351662) (lf 666607517547266056) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 774702708119928856) (lf 828759099465662500) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 2483134469) (lf 1008922874092453972) (lf 1044939574134636606) (lf 2483134469)) (node (lf 11068532857727317475340) (lf 981901273039798324) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526426865689) (lf 134699301388296) (lf 66526426865689) (lf 66526426865689)) (node (lf 141304358887615) (lf 909815095054909452) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1695883) (lf 1143997876692008984) (lf 1695883) (lf 1695883)) (node (lf 1387172460461703188) (lf 15033172026) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14967070879) (lf 1130494776270176282) (lf 14967070879) (lf 14967070879)) (node (lf 3260711) (lf 828759098391920660) (lf 3260711) (lf 3260711))) (node (node (lf 101715631349909) (lf 105557411708968) (lf 101715631349909) (lf 101715631349909)) (node (lf 5570650179) (lf 8265123239698251857992) (lf 5570650179) (lf 5570650179)) (node (lf 57731273269289) (lf 138001058758704) (lf 57731273269289) (lf 57731273269289)) (node (lf 3318163) (lf 855768597501820954) (lf 3318163) (lf 3318163))) (node (node (lf 11476983971) (lf 9150503889449974857772) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323533) (lf 8486529211176512684116) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007219) (lf 87970057748488) (lf 2007219) (lf 2007219)) (node (lf 126453166161960) (lf 765703202024013862) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 40133852274697) (lf 15033524320) (lf 40133852274697) (lf 40133852274697)) (node (lf 8707655931444491223180) (lf 15033172020) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 104576584816600607743361050) (lf 134699301928968) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227907) (lf 8560081960708442816524) (lf 3227907) (lf 3227907))) (node (node (lf 10805715081) (lf 7822338305145354944536) (lf 10805715081) (lf 10805715081)) (node (lf 136352328261784) (lf 7822320312737077985344) (lf 136352328261784) (lf 136352328261784)) (node (lf 1013431976714698912) (lf 16845832352) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178801) (lf 855768595756695574) (lf 3178801) (lf 3178801))) (node (node (lf 85232590957989897410068490) (lf 981896874993221672) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1695945) (lf 9371981927318366765128) (lf 1695945) (lf 1695945)) (node (lf 59930565173291) (lf 138004280049768) (lf 59930565173291) (lf 59930565173291)) (node (lf 3359083) (lf 91270203244582) (lf 3359083) (lf 3359083))) (node (node (lf 125905692565637) (lf 9150593961442522431532) (lf 125905692565637) (lf 125905692565637)) (node (lf 1827023) (lf 9150593986731289870426) (lf 1827023) (lf 1827023)) (node (lf 8523817079) (lf 7453250292487068925960) (lf 8523817079) (lf 8523817079)) (node (lf 119856096297012) (lf 8560199068592405823526) (lf 119856096297012) (lf 119856096297012)))) (node (node (node (lf 106507) (lf 83566373699608) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 918839882200645690) (lf 11879702695) (lf 11879702695)) (node (lf 794717) (lf 1130507969470382092) (lf 794717) (lf 794717)) (node (lf 3244301) (lf 1071933684510818316) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 9371927857734559154200) (lf 1220629) (lf 1220629)) (node (lf 11732417495893935505438) (lf 9150539929242110165056) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 107598678076773038304280612) (lf 1130500274499485732) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211583) (lf 96762929217558) (lf 3211583) (lf 3211583))) (node (node (lf 4228112407) (lf 15301640232) (lf 4228112407) (lf 4228112407)) (node (lf 15638077641) (lf 119860458373196) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 1130534362313244752) (lf 15906480301) (lf 15906480301)) (node (lf 3506553) (lf 111061412544586) (lf 3506553) (lf 3506553))) (node (node (lf 26940786663461) (lf 119852807700532) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085556881) (lf 9150621011627589025888) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007707) (lf 7674755336560062316552) (lf 1007707) (lf 1007707)) (node (lf 119852807700491) (lf 936842186887659562) (lf 119852807700491) (lf 119852807700491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 918844284475113544) (lf 909831590682116158) (lf 77978150488493595035746308)) (node (lf 783720904639398026) (lf 1026930672914726964) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12544308438262711230484) (lf 139654620758136) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1941693) (lf 666609716570521612) (lf 1941693) (lf 1941693))) (node (node (lf 647185) (lf 10200973336) (lf 647185) (lf 647185)) (node (lf 864788446912544912) (lf 1008922871206674490) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12913288357932668928030) (lf 138000118136854) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195163) (lf 999887088139354132) (lf 3195163) (lf 3195163))) (node (node (lf 1252013892092182534) (lf 94565113888808) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 106115691323553) (lf 7822338331533634011208) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777063) (lf 1130534359494672422) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490133) (lf 7453232287984164061210) (lf 3490133) (lf 3490133))) (node (node (lf 8265006124671624741008) (lf 9150449846254446313516) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 119860593516682) (lf 8412697198885266473044) (lf 119860593516682) (lf 119860593516682)) (node (lf 974931) (lf 855758700152012808) (lf 974931) (lf 974931)) (node (lf 83566776221707) (lf 8781442902787499622436) (lf 83566776221707) (lf 83566776221707)))) (node (node (node (lf 1122437) (lf 14228217940) (lf 1071967769371279434) (lf 1122437)) (node (lf 97318390292621) (lf 116555346772020) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426767385) (lf 1103472077786349576) (lf 66526426767385) (lf 66526426767385)) (node (lf 1153061709118423230) (lf 738667310608580620) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 927837191354318986) (lf 8412580072309605793816) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12416606375) (lf 125351439925306) (lf 12416606375) (lf 12416606375)) (node (lf 1843297) (lf 1130507970409906202) (lf 1843297) (lf 1843297)) (node (lf 3424553) (lf 855785094202769428) (lf 3424553) (lf 3424553))) (node (node (lf 87971199090824) (lf 125351036928040) (lf 87971199090824) (lf 87971199090824)) (node (lf 13758963845) (lf 9150566955237920948296) (lf 13758963845) (lf 13758963845)) (node (lf 66527500509225) (lf 1130517867491098672) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490145) (lf 8560199061995336056858) (lf 3490145) (lf 3490145))) (node (node (lf 15235113123) (lf 116559775957036) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 9371972926716181774420) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 828752500516749320) (lf 1859795) (lf 1859795)) (node (lf 900814492802809900) (lf 8560081975002093977638) (lf 900814492802809900) (lf 900814492802809900)))) (node (node (node (lf 79791760533807327459983364) (lf 126453166194790) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 15301640244) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675210) (lf 1130531058946473992) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 1044936278015803404) (lf 3350935) (lf 3350935))) (node (node (lf 14027071633) (lf 8043735262827291246616) (lf 14027071633) (lf 14027071633)) (node (lf 11585104751532957909034) (lf 7822338327135587500096) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1153045214430625952) (lf 138002669240400) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3375413) (lf 90170691190806) (lf 3375413) (lf 3375413))) (node (node (lf 119857170497674) (lf 981901273039798312) (lf 119857170497674) (lf 119857170497674)) (node (lf 15436726472) (lf 139651399532616) (lf 15436726472) (lf 15436726472)) (node (lf 109412288176133265261609002) (lf 1130517868430622782) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3285391) (lf 101166882226224) (lf 3285391) (lf 3285391))) (node (node (lf 125355399856260) (lf 9371972904725949218860) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535523156041) (lf 126458467762266) (lf 44535523156041) (lf 44535523156041)) (node (lf 66528440295513) (lf 7010555456314998652936) (lf 66528440295513) (lf 66528440295513)) (node (lf 425991) (lf 8560289140584953397286) (lf 425991) (lf 425991)))) (node (node (node (lf 1155211) (lf 10200875032) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 1116998268757737530) (lf 12819226795) (lf 12819226795)) (node (lf 15101305051) (lf 1044912087619141644) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 909808493555531796) (lf 3244303) (lf 3244303))) (node (node (lf 5704458261) (lf 123155503644696) (lf 5704458261) (lf 5704458261)) (node (lf 12953575583) (lf 119859653066816) (lf 12953575583) (lf 12953575583)) (node (lf 15638241507) (lf 1130517866685792292) (lf 15638241507) (lf 15638241507)) (node (lf 3350935) (lf 909831583300042774) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 139646433312808) (lf 12819112095) (lf 12819112095)) (node (lf 1663051) (lf 1008918473831350348) (lf 1663051) (lf 1663051)) (node (lf 69826438291535) (lf 1103512766159634536) (lf 69826438291535) (lf 69826438291535)) (node (lf 3375485) (lf 127554087092312) (lf 3375485) (lf 3375485))) (node (node (lf 57727649128487) (lf 136347495383092) (lf 57727649128487) (lf 57727649128487)) (node (lf 941365585509941392) (lf 136354475212896) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007725) (lf 936823495189987336) (lf 1007725) (lf 1007725)) (node (lf 9329000506) (lf 909828291610361904) (lf 9329000506) (lf 9329000506))))) (node (node (node (node (lf 1204363) (lf 13422911560) (lf 999910180299456586) (lf 1204363)) (node (lf 1417261) (lf 954875276826345524) (lf 1417261) (lf 1417261)) (node (lf 1098999269653364884) (lf 138001460928574) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826975227999) (lf 909804095509020684) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 647215) (lf 918817891968040984) (lf 647215) (lf 647215)) (node (lf 105564995944592) (lf 1117009263874179130) (lf 105564995944592) (lf 105564995944592)) (node (lf 140202833862875) (lf 138002265882646) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391773) (lf 738671708655091732) (lf 3391773) (lf 3391773))) (node (node (lf 13745439023113) (lf 3892740136) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288670369) (lf 112163608428616) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040911015) (lf 1103492970789290026) (lf 16040911015) (lf 16040911015)) (node (lf 3359067) (lf 765696604954247194) (lf 3359067) (lf 3359067))) (node (node (lf 2885984291) (lf 900814490588217388) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921869) (lf 9150566961834990714964) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007667) (lf 7674539163777948139528) (lf 1007667) (lf 1007667)) (node (lf 1008889888743620632) (lf 7674755351953225105444) (lf 1008889888743620632) (lf 1008889888743620632)))) (node (node (node (lf 11074183301) (lf 1035947770391609434) (lf 1071978764487606360) (lf 11074183301)) (node (lf 103915728511141) (lf 1008926169741606964) (lf 103915728511141) (lf 103915728511141)) (node (lf 52233044189211) (lf 1130496974085505032) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249067201) (lf 7674593209172499939340) (lf 17249067201) (lf 17249067201))) (node (node (lf 5435957261) (lf 7822320290746845429784) (lf 5435957261) (lf 5435957261)) (node (lf 12752191666) (lf 15435874362) (lf 12752191666) (lf 12752191666)) (node (lf 1585320401457348688) (lf 1130525562596212762) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244331) (lf 7453340371076686266388) (lf 3244331) (lf 3244331))) (node (node (lf 828750302635262088) (lf 139646432919592) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 15369674957) (lf 123158724870216) (lf 15369674957) (lf 15369674957)) (node (lf 136904835915977) (lf 1130531061630828592) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391845) (lf 1071941381092212762) (lf 3391845) (lf 3391845))) (node (node (lf 55528357437477) (lf 8412697176895033917484) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449862223) (lf 1144030862041235540) (lf 7449862223) (lf 7449862223)) (node (lf 2007157) (lf 8781388844198808289288) (lf 2007157) (lf 2007157)) (node (lf 1144008872681259052) (lf 101166210547750) (lf 1144008872681259052) (lf 1144008872681259052)))) (node (node (node (lf 110511187370117) (lf 1138794) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449485359) (lf 1117019159478976564) (lf 7449485359) (lf 7449485359)) (node (lf 9224371956382669815962) (lf 666609718919331852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 7674755338759085572108) (lf 3178761) (lf 3178761))) (node (node (lf 1812111379) (lf 954846691000483864) (lf 1812111379) (lf 1812111379)) (node (lf 12953559213) (lf 918839884214009920) (lf 12953559213) (lf 12953559213)) (node (lf 7181492323) (lf 138004279853160) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 90165859352598) (lf 3506485) (lf 3506485))) (node (node (lf 156136825372692) (lf 1144030862041055272) (lf 156136825372692) (lf 156136825372692)) (node (lf 57729796874249) (lf 8412670172889455689804) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742821) (lf 1130517869235929162) (lf 7315742821) (lf 7315742821)) (node (lf 3359091) (lf 111063023747146) (lf 3359091) (lf 3359091))) (node (node (lf 10846892702916925472774) (lf 1116987273641803820) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 53331750363153) (lf 136354072559706) (lf 53331750363153) (lf 53331750363153)) (node (lf 1693419988130267224) (lf 8781442887394336833544) (lf 1693419988130267224) (lf 1693419988130267224)) (node (lf 139646432870407) (lf 792726998811541546) (lf 139646432870407) (lf 139646432870407)))) (node (node (node (lf 1155085) (lf 8412490000317058220056) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 1026930672914726970) (lf 16040583343) (lf 16040583343)) (node (lf 15101305037) (lf 137999447916564) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 828747003763834900) (lf 3195157) (lf 3195157))) (node (node (lf 5704687637) (lf 9371981900930087698456) (lf 5704687637) (lf 5704687637)) (node (lf 17114325167) (lf 8486511185782886891584) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 1130496976098770982) (lf 15906709733) (lf 15906709733)) (node (lf 3473729) (lf 936859778536783894) (lf 3473729) (lf 3473729))) (node (node (lf 14966841503) (lf 918828887084269612) (lf 14966841503) (lf 14966841503)) (node (lf 58829979623499) (lf 125358016593996) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503584176538181550126) (lf 7674476113383164837896) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3473789) (lf 7453232293481722200100) (lf 3473789) (lf 3473789))) (node (node (lf 57727112224777) (lf 954868679756480564) (lf 57727112224777) (lf 57727112224777)) (node (lf 6107603027) (lf 9371981942711529554020) (lf 6107603027) (lf 6107603027)) (node (lf 2105595) (lf 8781695088973470040072) (lf 2105595) (lf 2105595)) (node (lf 136347495383047) (lf 855780692129726512) (lf 136347495383047) (lf 136347495383047)))))) (node (node (node (node (node (lf 548869) (lf 918839886428602432) (lf 8781560002974881234992) (lf 548869)) (node (lf 58827831877675) (lf 105560230330420) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728659) (lf 15435907174) (lf 1728659) (lf 1728659)) (node (lf 2105581) (lf 6124985642184786214924) (lf 2105581) (lf 2105581))) (node (node (lf 774698310208405636) (lf 900803493190074392) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416572945) (lf 1008918473160097850) (lf 35737416572945) (lf 35737416572945)) (node (lf 69825498701915) (lf 1130517865612050452) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 765699907515662356) (lf 3293463) (lf 3293463))) (node (node (lf 954846693886673028) (lf 94561490010152) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 21475369022) (lf 9150611986836148224064) (lf 21475369022) (lf 21475369022)) (node (lf 61029942616103) (lf 1130507971215212582) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178833) (lf 130849266401302) (lf 3178833) (lf 3178833))) (node (node (lf 123705863905425) (lf 1116987273641361452) (lf 123705863905425) (lf 123705863905425)) (node (lf 99740291233317385855918090) (lf 13691076684) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407076245678) (lf 828743704423596040) (lf 131407076245678) (lf 131407076245678)) (node (lf 3408255) (lf 7674611236765148987428) (lf 3408255) (lf 3408255)))) (node (node (node (lf 872488965) (lf 112159515033676) (lf 909831584239665214) (lf 872488965)) (node (lf 26941055082509) (lf 13690830900) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287332377) (lf 1130480481410842632) (lf 53332287332377) (lf 53332287332377)) (node (lf 14093884496544902529086) (lf 693631314334793740) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1695889) (lf 83569997725720) (lf 1695889) (lf 1695889)) (node (lf 1466531) (lf 14630469690) (lf 1466531) (lf 1466531)) (node (lf 140202833862815) (lf 138004682096662) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162407) (lf 8560036929110215540756) (lf 3162407) (lf 3162407))) (node (node (lf 1261056275853262856) (lf 426024) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 9445602264933595480224) (lf 116561655005256) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731273498665) (lf 1103509463463952426) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162463) (lf 101165405241370) (lf 3162463) (lf 3162463))) (node (node (lf 11476967587) (lf 8043699245025388494892) (lf 11476967587) (lf 11476967587)) (node (lf 13758980237) (lf 123159530176596) (lf 13758980237) (lf 13758980237)) (node (lf 2056437) (lf 792721504474628104) (lf 2056437) (lf 2056437)) (node (lf 94567328481320) (lf 8781695104366632828964) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 319495) (lf 1117012563684425818) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 1144034160575987764) (lf 103915460010125) (lf 103915460010125)) (node (lf 104576584825608357357961290) (lf 1103492968507588616) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3187075) (lf 8560054939110678544396) (lf 3187075) (lf 3187075))) (node (node (lf 10805715085) (lf 109961363914776) (lf 10805715085) (lf 10805715085)) (node (lf 16711688377) (lf 16643981370) (lf 16711688377) (lf 16711688377)) (node (lf 123709890896033) (lf 138000119103530) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457325) (lf 999880487445659668) (lf 3457325) (lf 3457325))) (node (node (lf 6107127827) (lf 981894675969933352) (lf 6107127827) (lf 6107127827)) (node (lf 125358017413252) (lf 9150611991234194735176) (lf 125358017413252) (lf 125358017413252)) (node (lf 136355080077512) (lf 138002669437008) (lf 136355080077512) (lf 136355080077512)) (node (lf 3359079) (lf 1044925284241702948) (lf 3359079) (lf 3359079))) (node (node (lf 88255274378863047984037892) (lf 8412724198492798189612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695947) (lf 8486511200076538052698) (lf 1695947) (lf 1695947)) (node (lf 2040053) (lf 8560036922513145774088) (lf 2040053) (lf 2040053)) (node (lf 116553870114827) (lf 855775194571587622) (lf 116553870114827) (lf 116553870114827)))) (node (node (node (lf 109961364447364) (lf 17046790270) (lf 109961364447364) (lf 109961364447364)) (node (lf 7449468967) (lf 17046683700) (lf 7449468967) (lf 7449468967)) (node (lf 761947) (lf 1130496974353940492) (lf 761947) (lf 761947)) (node (lf 3326217) (lf 8781587004781436207116) (lf 3326217) (lf 3326217))) (node (node (lf 12013756563) (lf 981868288764755992) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 8486457142587358347328) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876069) (lf 1130496975964553252) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 93464394285078) (lf 3473723) (lf 3473723))) (node (node (lf 2080595991) (lf 1026943867054456872) (lf 2080595991) (lf 2080595991)) (node (lf 15638077641) (lf 8265123241897275113548) (lf 15638077641) (lf 15638077641)) (node (lf 7315497005) (lf 1130534361910591562) (lf 7315497005) (lf 7315497005)) (node (lf 3424633) (lf 104464342777918) (lf 3424633) (lf 3424633))) (node (node (lf 15503515811) (lf 109955995090996) (lf 15503515811) (lf 15503515811)) (node (lf 123709085573325) (lf 9150612004428334268512) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056315) (lf 7453340364479616499720) (lf 2056315) (lf 2056315)) (node (lf 109960491499578) (lf 7674755355251759988778) (lf 109960491499578) (lf 109960491499578))))) (node (node (node (node (lf 286739) (lf 12885426187) (lf 1044931877553242160) (lf 286739)) (node (lf 90068884478223274941366282) (lf 954873077803057204) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308438262711230546) (lf 16643981418) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2007261) (lf 7010429357724455305228) (lf 2007261) (lf 2007261))) (node (node (lf 918828891447050372) (lf 1026904284635496472) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215908654132681310224) (lf 1117004865827602490) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 69825364451359) (lf 16845635606) (lf 69825364451359) (lf 69825364451359)) (node (lf 3490073) (lf 909815095591780372) (lf 3490073) (lf 3490073))) (node (node (lf 116558434312324) (lf 981879282806915112) (lf 116558434312324) (lf 116558434312324)) (node (lf 106115691389105) (lf 1116998268758081600) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400238713586335782) (lf 137999850078246) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3375445) (lf 87971265708058) (lf 3375445) (lf 3375445))) (node (node (lf 1008894837821472912) (lf 1116987273641410604) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 113263389532298) (lf 139651667968076) (lf 113263389532298) (lf 113263389532298)) (node (lf 974965) (lf 8559955857719852957704) (lf 974965) (lf 974965)) (node (lf 83566373568519) (lf 7453277329477995986980) (lf 83566373568519) (lf 83566373568519)))) (node (node (node (lf 9463472261) (lf 116557561544788) (lf 936859779073704010) (lf 9463472261)) (node (lf 11068532859376786243596) (lf 1008922871206674484) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 66526963769417) (lf 137997836271624) (lf 66526963769417) (lf 66526963769417)) (node (lf 140203773386943) (lf 87970326183948) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1433759) (lf 7527136356769936703512) (lf 1433759) (lf 1433759)) (node (lf 11363716796102272647188) (lf 1117015860944044090) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 17114587343) (lf 1130496975293464602) (lf 17114587343) (lf 17114587343)) (node (lf 3309863) (lf 7453277320681902964756) (lf 3309863) (lf 3309863))) (node (node (lf 101715094446217) (lf 116553870164008) (lf 101715094446217) (lf 101715094446217)) (node (lf 6644392003) (lf 8412697192288196706376) (lf 6644392003) (lf 6644392003)) (node (lf 66527500738633) (lf 1130507971886301232) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342687) (lf 8191210137324945391642) (lf 3342687) (lf 3342687))) (node (node (lf 12013854883) (lf 9371864818334892130348) (lf 12013854883) (lf 12013854883)) (node (lf 8707854109071898132620) (lf 1026937270387376212) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056419) (lf 1044923083607834632) (lf 2056419) (lf 2056419)) (node (lf 9329000488) (lf 828759099599880230) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 40134926016521) (lf 125353654567012) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707709976289488486540) (lf 1117015860944044084) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122610379350171) (lf 137997836812296) (lf 122610379350171) (lf 122610379350171)) (node (lf 3252619) (lf 909828289194442764) (lf 3252619) (lf 3252619))) (node (node (lf 11879456905) (lf 8265060162915189489688) (lf 11879456905) (lf 11879456905)) (node (lf 34638576115739) (lf 8265042170506912530496) (lf 34638576115739) (lf 34638576115739)) (node (lf 1153045214564941984) (lf 138001461280830) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211569) (lf 909811792090447894) (lf 3211569) (lf 3211569))) (node (node (lf 86871821664394) (lf 1008918473160097832) (lf 86871821664394) (lf 86871821664394)) (node (lf 15503843529) (lf 13422641224) (lf 15503843529) (lf 15503843529)) (node (lf 59930564976683) (lf 138004682702958) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391851) (lf 1044926383753330726) (lf 3391851) (lf 3391851))) (node (node (lf 94569074278532) (lf 9371954890327439704108) (lf 94569074278532) (lf 94569074278532)) (node (lf 1958095) (lf 9371954915616207143002) (lf 1958095) (lf 1958095)) (node (lf 8121147495) (lf 765686709349597192) (lf 8121147495) (lf 8121147495)) (node (lf 123154631229492) (lf 8560226090190170095654) (lf 123154631229492) (lf 123154631229492)))) (node (node (node (lf 221195) (lf 83566776352792) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 954868679756480570) (lf 12819243183) (lf 12819243183)) (node (lf 6241820749) (lf 1130514566540247052) (lf 6241820749) (lf 6241820749)) (node (lf 3326221) (lf 87970862514196) (lf 3326221) (lf 3326221))) (node (node (lf 3556941843) (lf 8412724187497681911832) (lf 3556941843) (lf 3556941843)) (node (lf 11732696719620923834398) (lf 9371900858127027437632) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 13134604255219359170596) (lf 138001058660388) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3244351) (lf 1044931877552914454) (lf 3244351) (lf 3244351))) (node (node (lf 6375596055) (lf 1117018059967332392) (lf 6375596055) (lf 6375596055)) (node (lf 14027399305) (lf 9150566957436944203852) (lf 14027399305) (lf 14027399305)) (node (lf 1957999) (lf 127551604064344) (lf 1957999) (lf 1957999)) (node (lf 3539321) (lf 999910178688843850) (lf 3539321) (lf 3539321))) (node (node (lf 22542605918217) (lf 123151745237044) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085524113) (lf 9371981940512506298464) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007675) (lf 909801897425715208) (lf 1007675) (lf 1007675)) (node (lf 119856096297018) (lf 999892582073565226) (lf 119856096297018) (lf 119856096297018))))) (node (node (node (node (lf 1138821) (lf 981894679258415176) (lf 1044939579503476798) (lf 1138821)) (node (lf 95669055742090) (lf 13422362676) (lf 95669055742090) (lf 95669055742090)) (node (lf 14832804051) (lf 137998105485324) (lf 14832804051) (lf 14832804051)) (node (lf 1810621) (lf 8191020978444014092300) (lf 1810621) (lf 1810621))) (node (node (lf 253963) (lf 1116976278525083672) (lf 253963) (lf 253963)) (node (lf 105564995961004) (lf 1026937269984591930) (lf 105564995961004) (lf 105564995961004)) (node (lf 12913288357382577569822) (lf 138000520839190) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244315) (lf 1044923084413141012) (lf 3244315) (lf 3244315))) (node (node (lf 1252017190694215686) (lf 11543085096) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 141300197744817) (lf 8265060189303468556360) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638257831) (lf 1130500274902138922) (lf 15638257831) (lf 15638257831)) (node (lf 3539285) (lf 747682206444732442) (lf 3539285) (lf 3539285))) (node (node (lf 1008911880453030032) (lf 7527172396562072010796) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1679437) (lf 8486484175180238897236) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 909801896485765128) (lf 974899) (lf 974899)) (node (lf 83572212318232) (lf 909828290805055524) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 10000375941) (lf 1144030862041055243) (lf 8781650089261079969866) (lf 10000375941)) (node (lf 103915460059301) (lf 14227767348) (lf 103915460059301) (lf 103915460059301)) (node (lf 12691792317210304249880) (lf 1130493675550572552) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1148555359906676926) (lf 8560027917512914272268) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1187857) (lf 864774698452910104) (lf 1187857) (lf 1187857)) (node (lf 12819308711) (lf 15301640250) (lf 12819308711) (lf 12819308711)) (node (lf 53332690018385) (lf 1130514567479771162) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457321) (lf 909828289731313684) (lf 3457321) (lf 3457321))) (node (node (lf 101165808427156) (lf 7114014760) (lf 101165808427156) (lf 101165808427156)) (node (lf 15369674953) (lf 9371927884122838220872) (lf 15369674953) (lf 15369674953)) (node (lf 13282196222757367775272) (lf 138000521166896) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3514795) (lf 936833390794637338) (lf 3514795) (lf 3514795))) (node (node (lf 8338730055520019054755) (lf 9150539918246993887276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449747535) (lf 126458065109076) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 7453223270889304653832) (lf 1859763) (lf 1859763)) (node (lf 94567328989228) (lf 855785095410728998) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 79791760605864921497911300) (lf 15435874315) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 1117018059967332404) (lf 3288719403) (lf 3288719403)) (node (lf 9224371956933029675162) (lf 1130534357481406472) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3449251) (lf 7453340366678639755276) (lf 3449251) (lf 3449251))) (node (node (lf 14027202705) (lf 8265096191712208519192) (lf 14027202705) (lf 14027202705)) (node (lf 11585104751532957909018) (lf 8043699256020504772672) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913040483) (lf 16845635672) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 111061412429846) (lf 3391797) (lf 3391797))) (node (node (lf 981871590588432522) (lf 1008922871206674472) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1646665) (lf 9372062992111659581512) (lf 1646665) (lf 1646665)) (node (lf 109412288167125515646877738) (lf 138001460691006) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3309935) (lf 909823892490108976) (lf 3309935) (lf 3309935))) (node (node (lf 1026915284114751620) (lf 126455380754476) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750412365) (lf 14630600794) (lf 53331750412365) (lf 53331750412365)) (node (lf 13872496543863466164312) (lf 7453277314084833198088) (lf 13872496543863466164312) (lf 13872496543863466164312)) (node (lf 425995) (lf 8781695105466144456742) (lf 425995) (lf 425995)))) (node (node (node (lf 1269899) (lf 774702702281457688) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 954873077803057210) (lf 16040452267) (lf 16040452267)) (node (lf 14832853205) (lf 1130534357749841932) (lf 14832853205) (lf 14832853205)) (node (lf 3260687) (lf 81369766215700) (lf 3260687) (lf 3260687))) (node (node (lf 46732801155093) (lf 9150593950447406153752) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114341567) (lf 9150566950839874437184) (lf 17114341567) (lf 17114341567)) (node (lf 128108474425509) (lf 1130525563267301412) (lf 128108474425509) (lf 128108474425509)) (node (lf 3375425) (lf 104459510726678) (lf 3375425) (lf 3375425))) (node (node (lf 14966595743) (lf 16643981352) (lf 14966595743) (lf 14966595743)) (node (lf 58829174317131) (lf 123158993305676) (lf 58829174317131) (lf 58829174317131)) (node (lf 13503584176538450182190) (lf 1130534363923857512) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3391869) (lf 130852622024792) (lf 3391869) (lf 3391869))) (node (node (lf 57727112241161) (lf 139646432919604) (lf 57727112241161) (lf 57727112241161)) (node (lf 1008921229322158224) (lf 139653010145376) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007709) (lf 8560226073697495678984) (lf 1007709) (lf 1007709)) (node (lf 475143) (lf 1044936280431722544) (lf 475143) (lf 475143))))) (node (node (node (node (lf 1335435) (lf 954875280517398604) (lf 1044946176573243466) (lf 1335435)) (node (lf 26941055131685) (lf 981896874993221684) (lf 26941055131685) (lf 26941055131685)) (node (lf 1827027) (lf 138002266234954) (lf 1827027) (lf 1827027)) (node (lf 69826975227967) (lf 76971719704588) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 81605370723245044590002182) (lf 954846689523875864) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 1144030862041055290) (lf 1466419) (lf 1466419)) (node (lf 15101321423) (lf 138002668584982) (lf 15101321423) (lf 15101321423)) (node (lf 3440925) (lf 6494001592850987663380) (lf 3440925) (lf 3440925))) (node (node (lf 48929945346069) (lf 105557411659816) (lf 48929945346069) (lf 48929945346069)) (node (lf 141300197695665) (lf 8043735289215570313288) (lf 141300197695665) (lf 141300197695665)) (node (lf 1071984270166999206) (lf 1130514568553513002) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3391835) (lf 7453277323980437848090) (lf 3391835) (lf 3391835))) (node (node (lf 2886000675) (lf 109962706092076) (lf 2886000675) (lf 2886000675)) (node (lf 59928551710733) (lf 9371927890719907987540) (lf 59928551710733) (lf 59928551710733)) (node (lf 811091) (lf 693629115311538184) (lf 811091) (lf 811091)) (node (lf 10200743947) (lf 909817290588504100) (lf 10200743947) (lf 10200743947)))) (node (node (node (lf 1220741) (lf 119856096428122) (lf 1220741) (lf 1220741)) (node (lf 97318390243469) (lf 1035947767908483124) (lf 97318390243469) (lf 97318390243469)) (node (lf 51133398212635) (lf 1103478674856214536) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018081) (lf 747674509863337996) (lf 17249018081) (lf 17249018081))) (node (node (lf 3288473609) (lf 8043681219631762702360) (lf 3288473609) (lf 3288473609)) (node (lf 12349489318) (lf 1117019159478976570) (lf 12349489318) (lf 12349489318)) (node (lf 1585320401323098192) (lf 1130531060154433562) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260715) (lf 855765298966937620) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 954868679756480552) (lf 1269787) (lf 1269787)) (node (lf 14295867525) (lf 9150593976835685220424) (lf 14295867525) (lf 14295867525)) (node (lf 136904835899593) (lf 1130534360165761072) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424613) (lf 747687708834709540) (lf 3424613) (lf 3424613))) (node (node (lf 29139809902597) (lf 981879283881033772) (lf 29139809902597) (lf 29139809902597)) (node (lf 14027448523) (lf 136353669906516) (lf 14027448523) (lf 14027448523)) (node (lf 991349) (lf 6494001586253917896712) (lf 991349) (lf 991349)) (node (lf 3892740107) (lf 999900283486847014) (lf 3892740107) (lf 3892740107)))) (node (node (node (lf 110511187435657) (lf 136348770959466) (lf 110511187435657) (lf 110511187435657)) (node (lf 3154468903) (lf 1144040757645852724) (lf 3154468903) (lf 3154468903)) (node (lf 1810525) (lf 1130484879725854732) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 909804096448970764) (lf 3211529) (lf 3211529))) (node (node (lf 1812127763) (lf 116558433779736) (lf 1812127763) (lf 1812127763)) (node (lf 12886450348) (lf 9150503900445091135552) (lf 12886450348) (lf 12886450348)) (node (lf 15504023779) (lf 130852622082158) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 1044925280483049494) (lf 3522869) (lf 3522869))) (node (node (lf 156136825372684) (lf 1008926169741606952) (lf 156136825372684) (lf 156136825372684)) (node (lf 57730333745161) (lf 954875278302806092) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742797) (lf 138002265997386) (lf 7315742797) (lf 7315742797)) (node (lf 3424627) (lf 12349341784) (lf 3424627) (lf 3424627))) (node (node (lf 88859811084653856798556166) (lf 1144008871808679980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 101553310987325458780586000) (lf 139652607492186) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303956185273) (lf 909828288926007304) (lf 141303956185273) (lf 141303956185273)) (node (lf 139646432870411) (lf 8560081977201117233194) (lf 139646432870411) (lf 139646432870411)))) (node (node (node (lf 5167751181) (lf 94568200896536) (lf 5167751181) (lf 5167751181)) (node (lf 8781505959783715651750) (lf 13422362682) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832804045) (lf 1130493676355878932) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 7453178241490100633620) (lf 3162391) (lf 3162391))) (node (node (lf 83418980840614172431630340) (lf 10201415704) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 17114325151) (lf 123158187999296) (lf 17114325151) (lf 17114325151)) (node (lf 15638241445) (lf 1103478676869480486) (lf 15638241445) (lf 15638241445)) (node (lf 3506497) (lf 111056580591638) (lf 3506497) (lf 3506497))) (node (node (lf 999903581619609754) (lf 954857684640104492) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 58829979639883) (lf 9371972922318135263308) (lf 58829979639883) (lf 58829979639883)) (node (lf 140203773452495) (lf 630578720528236552) (lf 140203773452495) (lf 140203773452495)) (node (lf 3506557) (lf 747687704002871332) (lf 3506557) (lf 3506557))) (node (node (lf 57727649128457) (lf 981890277923356724) (lf 57727649128457) (lf 57727649128457)) (node (lf 1745107) (lf 15301689444) (lf 1745107) (lf 1745107)) (node (lf 2056429) (lf 666609712141336588) (lf 2056429) (lf 2056429)) (node (lf 136347495383051) (lf 7674755358550294872112) (lf 136347495383051) (lf 136347495383051)))))))
set_option maxRecDepth 524288 in
private def p34696 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d402290f3018602fc6a38c43005e0eac045514d9962059c64b514b995e059c64a51419a5a450467750ed80ea43b28a0c21f1a3144fe3b8867ea27b0adc8a0802f227d191e30185ff04f201d489d824b014605d46618647056e44f48a4c02f010d451e0e089848c8f05d43238ccaa28b011488d514382360182877c09f21de1972323c39304f201d489d914502ea05e40be81650162180c2ff824b043e0adc32380750be6030c8a18cd521fe334a323c26300e2451c36686470ce232646a48045077a027a8a3c2630515451615b8d18a28717cc2a889bf1952110c66c51418c0617fc13c80752276092c15b90e1010d44fe677913d9a5a07e462150e18c0617f42f880a3018e4382489c5f1122a246c2b88912a27706b410d513986c20d1a897c303214944b604f86751a9f193c35590f687270e4c8968d3e984b0c0418782be872730941c986030bfe0a04125827519c244746a7510784b2436602390f5013d309688390d921f233048978393047234ac6a78ce10622329c0b38c248f471e8c35350d9a25e0e4c11f8d3f0072436468a81f318ae353c3938ce0a26f059c088513584f20afa899c6470cfe044a852c289214a0772898c7710d4d44be1c99129225b4484670512b8ee61a52894c6030bfe449e127825300f209d4891512584a6448e0d3821aa24305d42f8826f223f0c5418043938726353a87ad0f50cf1439630185fd0be243921c9c39319c244762f8817506220c0288dc0df2233027c88bc675222b193c3418112a22700e403a80c5010d44460bc88808727029405590fb1a560e4c1378d3f043e33ec1108c77221f00e4043510d8d0a1d54356510b8222014c884c67f0f471dc432e467d8ee619f21c9d1091a9e0c3c69f87a30726074467d81ed056e3452884d1070be20c043d1839304f209bc68a8d3f03da074467d510782ea3382880c397070543ee03c90faa1ff0e941c84c25a1fe036406f8c24a11b01ec84650ff808a17c4180825504f2046468a8687033e43d60ee890f8ca61aba3d1c5f3121e1e8c0be81791ae6330422190e88f47245448487a721f634ac104820b072627442ae84d90f461e942f9890f0be2246c87a85b305c243fc18080a504f209bc68a82bf1a7e0774355864f0cea440404f80bb017e31dc6708c57220b04c4881c02f00c144062f390eb06fe18ac2a987870e9f1de43a750ff9a9e0c4467050fd8d5e027c3298678a1f709d410b50f5a1f643d466041d183a2006c0ec50fb82ca43e62f9815380ee054a87bc19f03b943d60b38ca6a1e70a24878c09f0d9a43be3b88670a1db00dc04350eb8be60ee4874d0ab1acd439e2d88420a1cb029406790e186560c02831c5f113c51d1e2e68627208a175a1c9c5ff0bfa16bc2d38d710e8e0e4c87085030bc235dc02089a106b20d7c6b6906318ad43868708747072614e486e50e384de41ca870c74713c1437e01a9062984b22046604393872614fc4f0465b8f06196c3bac7750bf50e4e2fe85f30b4e178419989dd13861eec4d6839306fa359a4d1c0cd00c122062f987bd80ee055a3a3d0d90bfe17cc2f885b30b6216bc2d382e1057e1d1c281851f008210840be83cd215641942598d6706aa41b46b6833306220c0405280ab011631dc1ce89aa8e8f30942f885e70a42411c4ef87bd134614ec4ec84dd0b9e17643b1865b0e8e14323dec5f10be627144c887bd1ae218042d885a7086a10a444089b9083a04040aa81491981411e2e69046a1bb16c486dc355079a108286cc2b71a9d435e16282a7057942fe85f86e08bc7172c2f141af835e06c42dd50d58b8e14f42f046598cb21db2869c46d097543460a4815ca19f173486150cd8eca1b5e3bc86d6a18b17ec25e90c50eed432e2e38641058e178a864c1ab0045431e38890c58ef21cc2861c5e90c511b6636c83070caf195c37d50c18f0642fe3c286d4a17b0ab4847c5fb211e1b622edc5bf0bb51d7e3af85a4a1771a7c389c7690e2518ce2f886328d1f1964347471d8f0a1c7285cc69f216f1da436c50b580421392859c273042942c625c83f98ece1da439943f187e2029c1fc50af80320d12856c0e3020942ae03d83c7072942a6082802103a9429e14590a58d4e428e3b886cca14317c431e909f85ba186284ec0a70162063a84dc0cd0256018a84cc7550d09425e1e3909586aa424e28885baa12302b401144f38b8213cc39fc5fb0e7e423e3b4877a835706a40d585ba98a301ec628908d87920e52845c12d020942261e880b4a10f11f41d750858b6a1082841c48709791c9e066813100c1065e3b887268323065c0518190a1030dcc032507f8b8e178a83ec4c320f70f0c1fb5079853602bc0c95077819e019283ac37100c941ce0699071863a0a6a837c7710e0d0e3603d83c7071941b62fe860109a941ae26484c70c3141a60bb818d031e190c2608618a0cf01ec82d506587820d841aa506381a241861b78064a0bf05dc26183c309654176068836f00c5416e1d183bf071941662fd83050eee1de437c505788ca17b41be855f088e17ec38e90558f0a1dd2829c277042d41462df85d909da413e3b2873d8ef21cf2826c5b10b5615b4825c47d0c314126230844887df0fa41f780b4a08f176431390458ec6410e3c2878282a303a40a850418b7e14d421785dc8807100c011503f8ac225ca2ebc5bf0bad) (ReplayFast.packedGroup 6 0x65614089c30c8e065468281ed03e607d46778c431a9a319c640c0a3019a4392633c03320e9270e0ca85b313860afa4e2c14b091e32f24e1c27d0be214742c249918be20f442c4498f878a02d20cac281032a441413e911d056e331248ac0c52291243613e87a58be216220ecc1a5039d065630085a70b62065413e911d03b2319c64c812f083a0b2448380a322921e9405d8c62920f17c464847a58ade0b842f985e70f4a07b44c889c3131e261c0a4864b8b8a192a3d2d0fb0f4a243448a890701fa32024c8c5bf0be6179c2f881ed03ea411c4c889c5131205243254c9998ce065413e80350be2018463fc0a70b11319e0ec819504fa447487d918718ce0064888914f18fd3246162830098cf43ec6339111229e065413e911d230e076463fccc7122a07cc619491584fa17c40cf8915220d319e0ca827d0be2319c058858898cf00840ca827d223a461c0ec8259008e17c41808303039e464c3d290f3122b0ec42c441d9832a09f488e85f302ca054c4894195832a05940ec8c671102006439385f3122a0e4c87d8cc70aa24682633c165122630be098918a922b07640ca81650be626fc48a898b03da052c6178cab00661c9c4894c2f93160b842f38881004200640e78c191306192e150918c83b306540b285f303b226fc48a898b03e607d48c9814b18aa30c44408021003213fc0e941d9832a05941c9825903b6011c87d85f303b2331c2a889131102008400c81cf2326192a489d181191d07660ca839321f6447405580b303b2456c8a541d984b2076c02385f30aa207640f9864b922614142bad0ab22dd07662f9839518910656140839304b2011c87d864f0236418c0ca81f303b204c40968c2f187a30ac038819f01b6044434287550d7e15d41079141232907660ca81f503e607b41c990fb19ba076461e917d0c9507660ca81ed03ea3374140864f20c6046c1c98259008e43ec09781d919ce324463f8071033e036c870857483b343ec0ec807100da444c63341d9832a07b40fa8cdd0502193c08d839304b2011c87d81d9192a326408886850eaa19dc04f83bb233d076601982810c9e04bc0ca81ed03ea3374831811b0726096402385f3033e07640e7801f004205542ba87550d0a420427f8ca4a103044406f80db18f115d602386770d5a027c2ba81e299bb02dc8c380c319ba33548408cc2832b0a0432790630726096402385f3122a1e942b990ab0eba46540ca81312357154466951a98ee21ae28d3c07b0729469601a8060a2fb0eec8be464b808e0e4c12e8071013e19cc32586bb033e083c2a8917ca33f17cc896d0ab1a3d1b4e023825d2259193e88283930be61b4c8cf9187186607cc32791a1a156334a327c04704ba01cc1dd809f0cea193c35591a1198e468e03c82750436066488351a1808e097487b519f82ea447418880a5031946763b086aaa337037c8ac5199992a320461e9197823a04428cac0bf032a1544624519383da07cc61b46d38da605d48c5c311019a0632369c04704ba17c48c580610146029406280d1060244a46318cd5060643ec03686d30442331a8c5c019005e00c48888c6318fa056465446618ec219828bec5f3215631228b2c04703e645f2882c64722ca4414649918b02ca059c87c8caca2cb01ac0378071195a33f40bc9164a20b02dc8828cc4a317191c649918b0726463c12e9158a3230114089518f8be60eec8558d0aa2b301148ac5105817e02ec61d910518c9462e06c80df2315463615590bf05ad1b863c286e0a28302fc05d914121fe309a8c5d111195946262f990aaa30f02fc61951858b8a0aac8c1d0cd0bb1065687d80b7018602fc05d8cc71a4230f46338175062204c4017806300ea022c1f58194a2b705e487c466ba2b619aa8c0c167195145fe35d915ba2b60a2a84dc031213545f60148052a1e316cc88e82bea0ab1dcc335475da1e20a2a2d2c5a50bf641543ae465b8cb618a28bdc5bf0cb6433a8bcc0cb221d45de04f86750c9e1aac0f0517580e2011c0cf9169041e1aa48b9c7730d7545c60239168a2df342c6249169017e429a8b6c6710ee219a28a4c075229143fe1df90fe8cab027c32a867aa2d719d404f5169833e077a87fc0750be643fa8b3c5b3057d4596440827522c7008410d51558be60eec68cd0ab1a6531ae2b888fe8c8f191c89490fb056e31ac68c4c9981b2037c8888cae98d70adc66691550726191c15b912904f217c40ba8301193231aa8b0c973040e24e28afc05322bb000c088508180664202369c0c3076e1b4a64ccc9922ba059c06f804501760884131807122be458405a83b122b145862f985f1014e062c2598d4913c6270424389caa2bf01ec3db85511a89457687c8cb2a2b71dcc3675155856e34b28a9c07b077e02d2323c2b70c8e05d4666513d8ec21a0a89dc6830ec219d2870d0990221191e13c90e10c8e069401c807522760e4c2f88301016a0c0c87c913d043a453c0f591531a5a0ec41e0834f00ca32640229154a2b3027c33a91578c9e1a0c08c515584ba4504369c09f0cf20a34329c6530da5454e64c8167196545468a88cbd02de322a8a8c16702d632828a7c06f00e232ba8a0c0c3017e312a89ec1a51a8f00e40e7464784f201d489d83930c0617fc2f8824b0c8e0c0418182b721c202d487c913d2282346464c8d2d1966098c0b3806f0762)) (q (ReplayFast.packedGroup 6 0x42ac83182d115562a942b98ce0a41f487489680af016247c40bf817d240a468408891c3229e059402185f3013e19cc3b986950d761c1467090ab2416037c0a682d1199d482e64d8c9d00220e220bfd1f10222488c0bf467b8cf6027a8d0c11123e2470c8a78165016202bc02185f3234205d40bb9229240a489c8f4809f0ce619dc3b987550d2a1aec38286f1225a42ac91782d11842482c6b04c2188ce0b442f385f10aa2110c2228011158a084410983851842187c907522f9ae6110c874522da3860e048f35205a40a098413183811ab548168e18d1b0702478a8d0d1a1225a4814670522b87562a2a8f3d19f077634aa8d0d1a102fa47c48e1912d23ce48968f19224a3cf46848968149022247c48e1914f02ca028c05480430be6027c33987730d2a1aec382921d215633848f38cd3002215441c28211072e01fc10e808d18c5468666c85f3088646828f4c0b1015e17cc3d291db23d247ea874c5f321d148a62f98d592156110c6a95227a33e110c69252259a36098c6ad5223856e3332910c623092d487e10e8298a43b47c48e18cc6a437028c0578298a43347c48e18111242f18a44e18cc0871315441c451e384c2478a90ac3a30721484e15b8d48a4231984385520f83460684906c5670b490e062f8858c802309841688011002605341c08212a417188c1785205877617cc8f783bd2409482604f86770eaa1bc41785207a3363252902c17723f5480e338809ea40347b412d8d1aa3ff144c69e51fda3fa099c1348d06a3fb34541328d5aa3f742ac6b051f9843a0a2a8f0c65d23c147de3118443092d47d631182d105e147ce2a88aa4a3e347c487350fda1fa077a8f8c5b302fa0b0a8f7c5f3077646828f5c5511a35479e0bb817d199d47861aa835700ad1abe0ee86af0e5a1a1c08c51dd8b660b8416151d7808607bc0158052a2670b44176512d816202bc3d250ef8cc21b42875d0ef00b533ee899865c98fb34ac8de8cfa822302bc05485f323ba04448f38cfd043600840aa4111816202bc2f891c323d631f4875811098fb17cc0388073225904468e18173198e05cc63e91d723c205e40b280af0152010c2f981550042036408886850eaa19dc04f826104c607ac28e8d5aa3af02e48eb51ed84c2095c69751d7827e18a40b980b1015e17c40608cd518c643fc8eb8cd2a3d705cc0bd8cd8a3d302c405785f1077635cc2c6c51d0b19479e8ee813f0c5202c405785f123ce342c2a885891a29479e05880a923cb17cc1ca50eb877a162487551e384d234aa8ebc55123ad47860b98c8ea3bf059405180af0c460bbc181829aa3bb05e42d981db0585442e021915f0e5a1abc0ee800f000a442a8afc0430cca1a1c8af51db877a43aa8ecc7550de1475e2c48ce0a3ab028c8e9c0af0535474610e8294a39f0c7411f829ca39b1cb43604ced99da345c891c0792245472e8e58cc0a37b069c8de51cb85a234aa8e4c075046a085a8e3c2710b1147168b6809ea0df027c1f2906f0ce1470e03c9192a38346c418451bd80f208c410c51ad861e0b0a8cac6610cd945a606f8110a2930b44106514182f2339e137830099bb01c41064cc58b7e450235ac2830611195e32b86b493470b9c18246299346339c3144cbf84d6086a314c9a3009218a466e81348c53268c3148c7d80ee17cc647811d198a31f2314c9a3197e05ec0bc86290be6239c2f88901199e3364243862311e645a46704cbfa1f2268a65dc7870dc71de437148b78eaa1afa314c9731976465445b8629060a07e48d688928c5317cc47388a70be2240430085e70bfa1be438087790e061b8c3c582d70b2e18a42418487099e23ca65dc04919ad31e6051829a934732a48de8cbb18f232fc6188031134532fe8a48cb1197631e465f8972a37b25cc65d8c79229232c48de8c31197f07e40ff81f3195632fc656803d034a46fe27f81d4a37b04bc6595149a292441c8a485b3057a0c7465451bb819246028d7c0d3053519be38686f50cdd46562f891aea29346542f885b104de45241805195a32a46f4888519581a632a28c6c0b705354206064823f052932ee4b980ed232a046c65982c5195204c46458c3119760114014918d196a44440b690810cfe1dc432e91bb1962034c8dec26d053546ee0ff80bf197e01541ad8cb92373145c832518d856e44848c651b780ea032411f910ea36b448465851b3831213528d8c7670df5195632a870ca35b179c2f88901114e22dc173864aa32b46b48ca51af9202229c17388b6a35b03b430085a70b6210748c551959126322c08f8cbaa32706b4139821aa31b32b40f98cb0a31703cc07e88dca30f0f3425946518d8200543968650a30308fc14c517d8bb245be2fd87650ef21dda35bc75b0d6d335e66b8c8f024230ca8b4c6030c0217c42fe832709a209c464846598cb21c528adc3f9097545260be8420a28317342ec5115a22a1af288ec4d5096544168828d008e3f1de438f47678ed21d9a889c679013d1c463bc8710a147171415082ac8d731ae48518288a22316cc1615107861e32ca879c2130d7a1d84355916921cb14142c150e185420aaa831cd530776356a440c0770432085c01080af110135360cc821899cf05cc87c4cdd80ee17cc662c0e102a9329606390ec993317c413e8c91878a16223c1c7850f06433a0cac195122d270e6578551196d) (q (ReplayFast.packedGroup 6 0x17c4222843f002215441c282130fea084456283970ace06740d181a1043a187c03f85a5182e306401c808e86f3051c2f9908d028e17cc2f88cf706f20edc1dd8d459aba417c669437999ee09a40b4806f0086027c33a87610d060de48e18d11992a037c08981211a450de667b8d111a8a05a4134806f0086027c33a87610d060de4687c0431926037c08981211a1d0de603c82690086027c33a87610d0619c43b886cd1a6e07cc1bc91f904310de633a87610d56010c1bc4d37808634dc64b8121022d351603c8147022209ac68ac6010be617c42fe83cd096602d406b80d309a93446134806f02d2481a67bc147072a0b842d98d2b19e701e48c982c298fb19d43b086ab1a5601e48c98d1505c247f40218c7d03de066c0ee43958be20f441ca8c7384f616221cac3d102d20e546108c8f19fa348c68b8c95024231be0f9910a9843096c1328d00872b17c41e891c6828f17cc8558146859f15c45604147872a0b3c6b98d61028e02fc05c8cd91a7231cc8908d590d4e34944e2c55112eb0b4456046a784d647220a3c395059e35cc6b083bb028e35643538d250aa225d49098d1092eb0e541678d730d4e3494037813f0be2308469c81f312ea1b4c4e28936984304442f8826f1a920c02353c111008617c403c919304ea43ec688821b060208741338199034e0c0c67b81ef03ba1a9c3b886cd051248320a3c395059e35cc1dd806f008605a4134809f0ce61dcc34a86bb0e0a051c8e18c211a49051e1ca82cf1ae60eec0378169008609a404f86730ee61aec68881471a4a1544168819f0425051e1678d11072a35cc1dd806f02d2010c134809f028e34e40f9807904d2192604f86750ec21aac3ae821d04320de60cc81dc828f01e433987730c9219c43b88669059e01bc021826b2392085c10d8c73043a0664013843d06f2051a378d1051a09142e03d85f320b514261c98d5a859f17cc85582ce887b009c04042cf88860e548ed816b00de359c21e82cf1a3e142c6a9827904de307c284450b88860b3c68f843d04aa0e546b391db02d601bc02182d10c4647741368d33017e4822167c39523b601bc0b5843d04aa010c221826b1a6602fc6b382751aa6188c167850b0af71414832450b813e19e439687570af910f616783950886359c8ed816b00de0444021843d1a3e098c285857b1aa6307c04f86750cee1d843aa86ab0de247d48f04c1f817e47c4669457b9a3e17c41688623100a47a405a450b87820b3a220c0a7053510f61ca84431ace476c0b5806f087a43d4679443d817e02e469991c918dd0b3e1ca84431ace10f422091db02d601bc6ae80c11a8a0b3c68f920f1aa609e413785099a1634cc0f986d2859f476c037816b1aba03040218255013e19e439687570156359c60f85e70be209d48c9826b1aa6342c699862303e615ec564857d0eba0b3c28585090ac216926a2c4431aba03041ca8d6723b605ac03780431a8a33cc68f8263013e19d433b87610eaa1aac37891e12416354c8fac6472242334a8f0c263022217c468591e11aa6485418051e184c605ac8fa4cf3808601e48c9821b1a1606640d3826719e6027c0f7802b0ce243f43b8850523c135162218d5d01820e546b391db02d601bc08880430be243d468f8263013e19d43b086ab241e48a418092151a160adc6a25215808643dc0f98d45061e34ca907c4432417359c16886230be22b2287ac0ad072a110c6b391db02d601bc02191930436342c0cc81a704ce33cc04f81ef21e90e562f98381072943ce33086bc872b0e540a4806f008617c46b0920b078a485412a827104f609f413b8d391a22356469280bf033e07cc0b4920f06fe43ca907c3c5008617c49075215a342482e1ca8d6100de010c2f88d6901820ecc90580b304aa09c413d827d04ee34e46888d591a4a07cc0cf8169241d35261878d48a41b34e48908cd8828f051c00a4395872a482c05980ab088605ac0a4806f0be648549064c69817e02e4634520d84ee09ec13882550166010c68f8d331a1602fc0f9819f0be2160c28290fd091a2b221cad20b04f609c412a80b30156110c0b5806f0be648341ca921882ff05fc04f521d8e0e0f8290cc0430be235746998d0b01820ed40cf81f3241f439487e520da41609dc221919ea41717c48fbc3cf0b1147c68908d32a3d303546694d478c0617fc03c8217043602d40d38d46a3430f143d2514f843e0652896c27d0b11351e0658252998709542c44c8f8be2194613b8588870301ec1e5839482ff19d43308056822317c405780b1022205fc05c80c10702318465c90ff0b1248621c0c38102ee439a1c0d1f1244605fc05c8c630182335487f8cd323e2470c663912d19c215442f98ccf07020b44552837924550e060bf80b918c6030466a90ff19a647c48e18cc7225a33842a880bf1996024c088914f199e0b4464780df0702330c0d2823f1a8d0e06021802b033a1944109417fa3e202c405785f302fe42ac1c0921882ff04448f891c3229e059405880af008646840bf817502ee48148f4809f0ce619dc3b987550d2a1aec382872b070217cc85585e70be247dc907920b01be053416882d3183a35646a9855107120e1c5ed8013065a0cbc239861d241a083a907cca7241e356a8fbcd1b233e34948fb8d2aa41f037c168814c82ff44b40bf817d234217cc2f8921d241e) (ReplayFast.packedGroup 6 0xe0a661ccc30f4a47f46ad811300de010c6b385091a0e335c1cc81f300f214143ae90fd043a35326b3c7a523fa01bc021809f0cea1d8434186710ee21b346ad81130be617c45ef8aa705ce0a3c0f98d0e99af17cc2848d1b2156335a6b0c06f0086027c33a87610d5607cc0ee4d5b80221e9403780431a5e34fc0b48269013e19d43b086831a6d1e963d283cf12191e963d28d59879e30623d2ccc318420f3c008806f0be21e946838c8f04b2355c68d47a59842096c3d285f118420f3c2c1858904ee3444289835d1a513086008806f0be234bc0b483cf191e306468b8d011842355e0cf84448f4b0b443d24d1180de17c467e81f321ca1e5a66bcd5319ab15445eb47a58226187e2f98aa6873317cc2f88bdf17ae15c45ea432f9a5e326c69f432da3fa356c1c94011822604442f985f1184a470c136801107620cb491687a5065e14241dd85e701ae02d44248573107d0cbe8ed8113022217cc1cc832e8bcf0de46ae432d87620edc1d98c1921d10046008832d02d243d4890905b192d0cb60088c2504da470c08981110be60cb489085e70f4a0e4c6638cd501ae142c05a91ab107d179e1e08cd4865b0044612826d2386044c03781110086187c3d29205013e19d43b086830c3a179c1968c1c8c3b355428480d70a16187405a432d8be60b4464d87ef065930762f985f11a56346c690862301ae212405a461f879a0f3c30f8c1d199a326c1974ccd8782355264dc5f30be20b443118aaa983b0f3c1e08d6c8c3f0f04690432d816a035c6b64011802205a40b390f52242326a008cc9300223094136811300de044402185f3240a027c33a87610d060cb460c85e70a1235648558d150c3b31dc6a945e784da470c08981110be60cbc1c1839985a21fbc68a438380863442197c5f31a4a35cc85582d123e63582196c06f00860044612826d240a027c33987730e0a470c08985f30bce17c41978383183a346c28490ab065a354a1c1c011184a09b48e18113027e04442f985f10706034c05a87ef1092188c8e54383984a470c08985f30be233843118aab05a2331a197c0110c3e3092008cc2500224484911401180220f3464b4011984a470c1e79225022601bc02185f30bce17c404f86730ee61c140088c1d1a36142485583cd1aa63564196c55107062a945ed8387065a0cbc169861d07320e6c2d24011984a470c1e7922500de010c04f86770eaa1cac08985f30022488466682d1154d33361e68d24998705a40b38c9a992f05a40b58d58984b04442d985f1184a444264ac00500a5324e08885f104de0c041879121199931f612f90f698ef17cc03c91eb107d318e6b48d2501ae241a4c8c7730e09241e03c826b01690e4603d83908f2f010c04f86710ee2197402b800521f90e0e1c483831a360e743538c6c802319cc3b986bb0d2a05a403790e918fa004433987730e0a0ec405380ad022601bc8748383072e0e7463b803b0111193e67e86a718c9051e63686a71a35044e08881470226193c05b80bf017203048e38ccb18c609bc890807519aa1b4e1e180b48c9f051c32786d3198609e44c886468da7193c64985f3028e17c40888d670966044c024905b0da60adc83680d719ae04ec6a481490f2d1b4e6b3864f04da1e941bc811320c6325a327cc930be6051c2f8813f0092355c2b790f12336356c8e4905f1226459c66b910523de15bc0378043013e19c433a87710ec21974341864f04ea332c0f986d300a6457464a464f8222241c3278ccaa39301bc2f98d0d1a6a327c0f990ab02ce35741dd86d3234634828cdd0f10be204442d98c2584de3092878cd570ade044c2f991dd21d742ac8314d579ace044c284890d1985348e48685089987051c08991c71927359c0898c93183214241db8cc30c8e34bc12e8d569987359c0a385f30be204442598c9307a618042fe826d21d6044c6b38c93183214241db8c97a40a355a649c3d30be6051c2f881111ace12cc25a81130c0217f46618509076e47748e48d5b09aa43c413a8c971a46059c0a58c9303e624e2691c3b700de010c04f86710cea1dc43b087070d060f94687835b03e61b4c6914c9780de04fc8a6919b192d47768fe8d56a39317cc2f884b30c0217f4875d12109a9355e089806f0086326c6ab80df02ce048488c4cc39ace17c466181131ace06842f9890d21d642ac1d98d52a1d7044c03780431a0e34bc0f98c9b1aae059c090835b21d5471e2f985f11aaa417c66750f5827e244a82dc5f30be2417c8908d549ae31c1c1f24d67879a051a6afc97112e615c44bc4d5b84ba099c6804113828e044408980b7017e02e40608ccb18c601d41e691dd1a9309b405a4c638be617c4638905f18c5332e2f985f11996417c69a4d458be617c467b905f198e1a9c6314cf798e21a9c6904c739a561a9c63b4c178be20edc63990e8822717cc0a3908d02250de603d91e48227051c2f985f102260ec41bc91dd1832359c1db8d4486f30de408982d106fe2b020d0c5f1238d044e1bc826102d201bc021809f0ce619d43b987610d2a1aec3828683182e068464e80df022604846af4c1786f2098403781690086027c33a87610d06051c1e68c1723ba30662f88c72982f010c65380df022604846b8461f84da1e92222c583087f010c28290fd03e607dc8ff41a3814e02cc14c41a185a209840b4806f0bce)))) (q (q (ReplayFast.packedGroup 6 0x44c027811123fa43e40088cc1028e32c465b8cad00e60eec106816d191508360f980bf00f2010c32441a1a386055c0a34113879e10fa027c0110c5217cc0d0804f0a12044c2a890ab1aa5044e027811304d6346a027c1a1022217cc027820d238643e48d38146841b17cc85581a1022243e400881110be23304656814700f246f41358d15195632f40f7862312f1051e0089216809f013c88881a12386051c0abc11121f1051e00886291972330428589c2809f02cc05681a1022217cc1e6804f028e470c8f1820d02ae008407081eb0a0a470c8f18011009e03041d886290086145c1a782d300e2027c33886790ee21cb432e8757065a15441ca86230af90cb60608043194e32246bb8029023a0d7402a42d38be234ac6928d290c460d745aa4147879a013c0d091fd018202cc05681110be608340ab802101b2038410d90ab076200443148043028e01c404f86750ec21a0c1698551193a465c64242d38086329c8cb8c88828f0ec405980ad008601240a38073013e44ec8cc420d81820ec405980ad002218a402185f3198242ac4e18cb7237a1a9c10b80731956318410e809f00560e748b68080834317c413891f68227004408885f3196a346c03b8112828f004408885f3196e347c089d16302ad013e0b681711941004608885f30226004405b80bf0182051c0d08c691a6a01d487f8c1f041a0e4c3238d010782330c68b855112c2013c0fb832d1661083613e898e8343324c0a3c011018202fc08981a1028e0834665832f1a7108360898011034208340608111222209b4666861c841b051c16881110226004405f80b90182068410680b7222217cc3f783c11a91051e0898011017e02e406081a1041a17cc2f8814718d2332c6978d3f1a2e01d469c91930c4634044b28011017e044c2f985f1009e07dc1968b36828f04440898011017e02e406081a1041a35140a382d3238609b469283c118390b4e00880b90c9e03046a281a118e6044408980bf041a02dc2f985f105a6318c3118849016a09ac4b28011022617cc2f8804f03ee2cdc1b38d2885a7044c00880bf017203040d083c1041b17cc69a8d551ada33dc1688c9b154a35a42a88d5d0792179a0d0c011018202fc05b8113022217cc16983c5034208346348d2f00ea0b4405a827b1a0224c400880bf022617cc02781f714f20cb61b38d3c85a7004406080b9017e02dc0888d3518e209c403a8013879e02d2008c1130222004400983b1013a0b4c1c483930c8e0cb41c1918f1986479c0f9839887130b4c00983b112190b4e00981130be617c4169844523b60e0c2ba82d1154a2aac2b983888aeb004c22285f321d5111600983b1087f306488842d3802616cc1698cf323cd0e562f991fa871335cc82f8ce08707004c1c185f31ada0eec8558d5c865b455469f42d380260b4c68d919f07720e5469242d38762323a106cd351a2e09dc6a340138022044c169801307120e4c323832d041a1bc41ccc043009217cc2f8893112ca25842b882070aa215d2106c01100260e24323832d07260b4c1c1811300de04fc08880430be617c41068399198633f40f9896512c215c48a591768733004c1c182d307820836690827504190e262f8801304fa0e0c169838904ae32440378c9f01be059c8ac438985a60e0c009827d1932083608885f106020c0c0218d2100f2464c87d821b1a1a08740cc81f304b24292009c2d307060044089806f008617cc60d83992386480404f86730ee61aec382820d087e11146aa85092156354c63b855107120e1c0098397041e08741108c6d01960232222c2d10c3d10fe1cc91c30706306c16980112402470c0379206841b0e0c60d806f00860b4c00883992386480404f86730ee61aec34a8445041a10fc6aa420d84f60e0c089806f0be60b443f7814d001e0374106821d0442087c8d08c8718e233d460c803d014e021a222d1c31a4210fe1e28c1887330e0c60d806f008610fc8fe809f0cea1d843418d0f0706306c0378043087e47f4169811303e60e642bd9176873335b48bb8505073110fe1c18c1b002201bc2f883cf087e47b43d284451aae341a222c06f0086027c33987730d761a541e782d30022044c2f982d10fde0534007820d043a088410f8c170be211123d2c383183601bc008843f23da0f3c2f88d571a1910fe1e7843f191e346a21fc7a50706306c1e782d304b6323c8cf8cfd1a220d5c0378043013e19cc3b98705079e004408985f10b12160c052843f07ea004c8804c1b82d2471c64b4c1798ca45e467247a585a60e0c6868d211aaa099403c8277043605a40cc8d6085a70e0c0088113022217cc2f88d351836305c6108d3f0c8e34043d283c11986345c2a88aa517b6258416981f703de34f469683671662014447382c914822f6415585cd2305330e13a8d469843305c1708383002234d42b783c51a45305e008806f008634bc0b48c211a7e09a404f86750ec21a0c69781691a6d0e0e2d9838307620edc1d990e9182e243416147a58be634621c1c011022617cc3d283830c8e330c4b186f183e61bc2661c0110f4a0e0c3238393065a01bc09f80431a02330c8a6809e9987010c33a87610d56330c68b807904ea086c676819903de0772661c5f3215634cc0898cd487071e94089806f008617cc66191c3244a335c0b4809f0cea1d843418aa705a2) (ReplayFast.packedGroup 6 0x15522a9c5eb0aa5112e2f6844a888f17b422344ef8b8213ba278c5c109e1077602381dc810301b4040420f80e2083a0a6c06f02990e16039838483c7011c0f141df808e077a0f0c04703c104660228118822b011408a4117808a045a1c3c073070d0abe2e282ae855b171415642b18b8a0ac220ac5c30829104e2e184128823170c20842ab8b8a0aaa109c071042517662df85d88c4b17a431242d58bde0b52226c5ed089911262f684488eaf17b482442db8bde0b6a16cc5ef05b10b5e2f782d68bbb16fc2ee440f8b86103a313c5e90c4d18ae2f4862a842301c410844eb8b8213aa276c5c109d91d563b4875e8d1b1da434647378ef21dda361c7790d851a763bc869c802b1d8400a46a58ec21a92381c77124051c0638187008dd71c0c37546df8e061b7a365c7030d951a8e38186a28d231c0c34847358e6e1cd2391c7370e451c5639b87148d431cdc35047518eb61d423a4c75b0e911d063ad87408e9b1e143a646f58dea1d623a5c6f50e951cbe37a872e8e1b1bd4386472d8e5a1d5a395c7550e551c6e3aa871a8bf71e042fd477d8efe17ea3bbc7770bf51dee3be85fa8c9b1dec2fd40158c9a0052176c2d102d209841764c4f808e31f2625c0df008a44da624c03d211531160629102988717148704c2f82ea30ba620c079216530f601e90ac9877035483e408f80ea023a045c0750115140e2e48502871f01ec1c7421b80f2086a10ac0790429085e03c8216843301e410c46378be218da318c5f10c6118d62f886348bc3171c2f0441d8b96107222bc5f308ad11662f9845888b717cc22d44558be61152044c0750111021e03a8086811b01d404645e58b8e17920a8c07702a1053e03b814e82ab01dc0aa445d8be611722d3c3750b4d30de03c8cbe9867004462b4c318022313a615c0111895309e0088c48984b00446204c21802230f260fc011187530760088c36983700446154c198022309a60bc011186129e60088c54938b18ec30c46b98d72083a4e1c123204d25866c581591af51b1e3ad86c692273adc486c0bf22c90eb61d6906a916f031c03a8089010e063445b856d05ba092a45bc0c700ea0224043818f031a15b41238643209521262b6824a8f4b088472747739c5a056474746bb841e1aec3b986cf05120c0c0c647058442087c71846f38de6395c3828f9b00661bc2382c25900de067c110820f0d761dcc36780bb03da0a2a379c02f0de31c9c80a46ef843a3292357c047033607b435746ab833e01c4023825b0c9e3894110820f0d7a1d8435590f703da1a5634a80331e21193e0b6819f00e2011c12d82d10c9d1a0e33b8683005e3d443938fe08d071a0c35346c1805e03148a146a79e1a1a6601786958e4e3c92341c19f00e2096c16882130d7a1d84341802f018a450c3498ef1065a3b5a349c169008e45a233bc6771e291a1602291148cef00bc06291431dc6037c02281691f560b44062825b222a19da33fc0df02ce19e605f804719f6459230fc06f0c3d19de0388075042608440ce821d221e3df233ac67102d202fc02182d100e2096c8b4867f0d0a1a0c3b887550ec2197433a86bf0dde084414191328ceb010c038915f0e5a1b0464a8212891b456408c848d0d0e18741784673806e0412338c1211f95193e06f821322ae1af230fc14d0c3e084a324d10b0c8f04847f446298966101422d461f916e1a6230ec72d0de5179e132816905a243dc17886ab0ec21bba194cff503e6377a190c3290c160c822d8c16d2215169e2d982bf022209bc2f8830f18f20c022bac7710d250e262d8838921f10446088857502f6439a2bad0f9022115ce128850b81920a6a284c01118850e260bd8420822304446548cb3002210fc6184111871235041c481110022311421fc0cd0a110e2608885b3071210fc15e80cd0c02169c2fe813100d206440c682cd02ee17841b984ca887f0e2408880cd0bfa10fc301850906450e2688891c31ab20044624838918ad142609891a4887f044488891c30c0616cc2ff80d3087e14242858251005e018409882bc8a17034c1368298887f034c136843f0535142610685b3057910fe008831d188504466678cd30132437c0884113834a0752088d1110132470c0898035022210fc222c36500c910fe30085f30be217f405180a722390446663811119b1027e04f86770eaa1cac248439980f2414a1cac03520b90e4e0198064871300444e28c3c8707031c0c6432f80f2180c2ff9125042d0cb6017872685a719dc04f420d80661c9a088c443193604420ccc0d7078202d20abc0d70da5051e8e28080822335cc64d8ce081330044619404f84e20a6a008c04f065a004489081571225004604c8011041a013a04cc1570022470c196915105a6051a008c5f32156055c612832d0122026402780110222010c2f88cad196207cc197807921f609d410d821d06020664897432f809e17c40a3827d23ed08361068646865b462408890f9009e0cb415b801119650cb61968157017e013c00891b519510cb6088832d21f2013c08885f104aa0c040088cad04b2441c658432d82ae309402782e1002232c465b8cad065a0ec41dd8d22865b07cc0088cb700e6013c021809f234619d46a78cae85a70f4460c41a18086068404f404f8022013c0ab8cb4841b0f2c60c404f8be642ac02741a18086445a027c1130342)) (q (ReplayFast.packedGroup 6 0x47470e4289817e095c03882210d75022e144812b01161a1676b81211ed9022e144812b07aa32a47a18039017e095c76b816701be3db4342821d0116032c65a8f6a81173b5c0458cb507563daa65ac0df02ce0d6c649c6bf00b51a160cf86848d733dac1db83b51ee618bc7b74289825602fc1ea819f00e219240ba80c70512046c6498cb5194a08740c683030d7132d675b8123203532ce0d581d699631e8c6274c938236329a489c913023a048c77f49139cea048476148b7879e0d52144c175017e067c12b88b7192600e464d8cb11226329410e8289041e0c0c35e866100b632be06380111a86406c1d6835b2031244e45b8cb1195e243c33289129963324c01c80c7017e067c12b812d195e1aa448791730cca083c486805b043a3b0c1ad808b07563b02657c19f04ae0772655c0bf121a016c761835b20ca3b02649cca91f2e32a40968e9b0cfe3b6a45bc175194e00440cf82571a8622dc6498eb6995302fc12b821f190d329e0638ca182ea0c440c64c93921a1e9632e824da2620772095c3d5033e095c09587a51942093405d8d7b1c9e067c12b820d0e0a3262126c19f04ae329c08d80cd049a00cc03047a582561e943608daa8de71bcc35e47a58c9205d4095811b0d82309c62388b70727362c6cb811f1bdd04ae3d280bb025638b46bd8393041a393a1c9c0bb04921c14727813110fd04ae3d280c3012202dc1ea812b1b563dac64983931e85324e0cf8257043e083c35e8f5d227a31140978e8f19263b5a095c0b707aa04ac6548039195632b610e8086995719241ea812b0122067c12b820f0d7a44f464b8dde875b02241d68192992f311c613817518d2362c06e8c969953067c12b8db7043e326264bd1911b2d04ae3248175018602dc0178c97213604ac0448c2f031e0fac80c4c97992e0f540cf8257041e1af489e8091188a04c475b8ef1192703748c847a587aa067c12b8c930f4a32866508e2c8f4b067c12b87a5194f35ec650c22119311e96126820d0f4a067c12b8c99841e326435e4c9f84fa004a126c19f0e0a31f2124c24d0c2a0922649c3d5033e324c6d58c7d192f087448a439386d20e4a649c3d51926325a316c27d0c5a0c0264ec3630691326e01c80c7048e021a64bc0c7192e087410f8db70072021a64cd19d03b9325e0cf8c7d84ae31f2649c3d5065a324a64ac73f09e1324e7788c91989e44346254c3da0ca3bf21eac3d51e9513de3b88c3d020a13dc647c0e50b750a2612b807105121ae436880050cc2014a645c4ff03a132261ad8fca990f06740158c77841e43cc02946858d0a083a1eac2570c9231dc71d8221017632246e18fb907aa04b464343d5862238ec013804302ea01c477181671f96048462586812132415433182d3010201541ea818d01aa3f22644c683190f05647514c8584ae067463ed17f041d31e62fd8701060d31de324817518ee31e47518fb918fa3df401c832d1dc6370c08e80bf005207fc6258fcd2132198c02a83571f960d6c7e484ff07560d1a63ec1f91f720cb46e14c799a1634246348fb898ef19247dc81751a1634246348ee31d460cb46e180bf023a00a4639c05318e344246254c6d8c7241fa634c12d116d319631d84a10c61270e02986bf8cba44fc8c84675865a3ee2339c6a50d79192633a86730c923c7c7ed8e491eae3fec0cf81591d5e098416882130d7a46740ee86830652375c09681ef1f1e1aae61e82c28d070334095864f80620182324c6491ea219247868675033e0964339864f0d7a46740ee81f503e607b435f91d90c920b046d58f6305da0c0c3b98f711e8604bc0188771059a14fc033464f841e1a0c1108e248c9319d43278f1b0ce639047f2816905823b9406f86ab1b9a07cc05d825902d2037c35586491b991abe356909902311aae12c820d0d5e3e12327c675033e096433982c10c9e3cac7128ecf04421aac1078d9b0d7a07cc379d19d189d193e0cf82590d061af489e919d03ba07cc32786f31bcd193e0f981ed02d2193c33b8d968c9f08343278eda8d07084c10782d10442395a339c6750ce63fec78f81691fb60b44130819f04261af489e86771dd519ce341867513863c6c6e680bf03e609643394c5787ee0eb41fa48b7806e22da339cfe502d23b94885811b023a3aa433982a90585270e33a868313863d8c62b8c6383e636aa376c21322e61bb262bc19f04b2313c354917304260b4478649c3833e096462b8de703e6313c354890f22e61994107821d194a3af44e1890c98af067c12c8c5703e6366c6cb82d102d2037c10986bd18c344f408c4c57833e096462786a9121e45cc109820f05a208746cd8ecf194a02fc0b6915f023a39fa341cc571eae315c3418f6298af00bc39382c08ceb3c547e28fab1f620b4413081690cea38ec11082110d7a44f4771867781be046233acf151f8a3eac7d886771b8619d477146779f8a19dc7d8448d82e2123262ac16f22291ae612b86b8828f01b40a34c51808e43f23c2c04722ed196e2f4865a8bcf011c2f3478180e245223bfc3bd24411de62f4917a8eef17a48234771807a42a23b4c0d320f11d860679102887b01b421e475f84be45d2325c5ef0c951d6e01e81ce8e8f17a43a347598be6314202bc04300ad014e021805280b3010c02c40558086015202dc04300b515662f585588aaf17ac2ab45558bd6) (q (ReplayFast.packedGroup 6 0x3248764961922a197412f819f2352083c10e80c904de0c3c14a4915819209bc8eb850b061e46047cb4699922a3cac34c816d1d9d1a6634a89150116131c4b0869893873cc41ad8f328d33270c0fb8f3503de3c4412f819f1d9e1a64645820e9387270c712496181923c344b081ef1e22473c792496192c219748eb8cb0997307bc658d1b71e210c6618c8618995318ec2508634922b1a54263891503de022c6548cb11f36405472b8cb91ec5322e10e8c8a9973056475e8cb5825a1aaa658c4c704be067c16882130d7a44f4349919d0cc2022c34a891503de32a461ece1d004e015477f81e306b6141461e4ca9995232b68db8f9a9953097c64dc19f05a2084c35e913d0d2646dc76d49c3804e270a48ac08b098e245434a4c558052270a48ac25f033e315477a82d104261af433091d700a63b6c013891498ab326c12f910a922b46dc70e4695898e022c34a89151b36033c1378c5505353286067806098ab0c3c7924915922a033c0698daa922b245433a8dde922b24543828f5d00fa01843b949159942097c0cf8c551c3a393c137830f12290186018806098ab32a433a8ef100ea09bc12f819f008e32b40be901d18aa487c1074cad84be01c402380b50762446a62ac0df18a932a60b38ed6994f097c0cf807121b132866448e1d005e1c9c7784c89862a09bc12f819f122b312c340829522e608741074695898e1bc479586951b351a6635e913d022d1a5678686991c4a3b3c0b686950d0639fa34ac25f033e036c8c8868122e6083c11186948de3131c48a86f11911325e230864c9913097c0cf89759ec60b4410986bd227a1a4c76b46f184be067c0ac8c9712ea3af401886f092eb097c0cf82d104261af489e86930d0639d248ac91512ea3d8a48ac4c704be067c64b84c704be067c644825f033e2454017821d041e1af489e8727202a1a4c7784c9b82d2059c77a4c979bce0b4410986bd227a1a4c6cb4c8998d2395a63ec6931df931a616882131c3a319e35e913d0d25318e18a826f235d131e78a84c71c76022c0ac8f4b1d46034c7dc831d025a0634057907298af130c0c942ed86060bb23b4c63d0c651c1613784c9862a0a6a263cf4b0ce6370c0458fb91f563c546858d09063a09147e480c1098e438c7e244c7a36e3df40ce826105a2084c35e86610e0909160648769053a13242638243048a1862382d1b71efa00ac02a870519123f22617c47f0c311d7e18a826f21011c161ab80c91a16342418e829b053a02cc12187048ce73c54339875f1e9519d618786748ebf1a0c75181591c7519d6137829a8ce719d47a5415784de05f40ab44f782fa13da095c19d041e19cc0e3408b81163fd4045812b1fc1192612c85070af113de13e90888257022c0958f24850b40d41de90308117192404582851f623d5c78f8e49185e375c05c802702b23abc775816709ee1d7c090900089ef04b46988d3303de07dc7c79005007a13da623c2a105a919e623f841c850b0a1404586490cf23c6c7128f0d033e088405d8c2f1b3607cc63e4679850a022c324812b1c823d446178dcd0cf2191c7724679985e37340f980bb1dca0f560138c72850b3c541ea8faa811719241428c2701163ec46eb86791ead270e658805292c344c4627475f81be270a33ccf1f00de3f6c698875f1dd63abc0b3811d005219e464881ef03ee3e3c8028c9b06da0f0438243f387820fca382c0c718ad19e6063825f008e01d47ff80c10cf2015432e87050e0519e67ff835b2001022e1428c270c92022c7d58d1d1b9a19e4754875f1ea11afe35f91d68ebf05d463446799e3603747728167023a19e2045c961050a1d7c0638c6301150c4e189861881171d7c063808b1e191d7e4b0828518ce1d7c6234c7786b6016a3afc11b12c20a140458d9b1e1a32a40968f110ebe00e46564c4792c20a146238c6783e604ac6cd4c478c92022c6508f0c92c30f5478a4285850a31140988f568e0b0ed4382817d20051c161d883b7016a09f48034285850a0eb662281311ea10ca6381921c850b00bc09587271e190186097806082570f54324808b03da07cc0fa812b050a334c6688dab1e863d747b880330ee604bc27b428583e6067c12b83ad0d060ca4142820f1b2e1af435dc16701be31821d6c3ad0cff393c0ac8eb6875b30bc4b0428584421c141068d7a825707d40f981ed025636ac7a18f71018a319a095c175018e0a14188812b0707046c0c64285818e07d40f683291f2e319c80f412b818e05d40f9819f06220a140958289825a0632142c31102ea095c0488285041e1af489e83830262325a095c31103e607b465381311b6e362c6cb80dd025637b40638175184e311c64d8039075904ae0b381f3062205d4023825700e204ac6f9827d1896426418082d30c5e0ed46f8412b808e095c03883b72231022e1ea819f025602fc04582890d7638b2144c08b02560f5414480d50cfe02fc0cf8cab0d77088463e467f817e095c126865d00a6016c0138e5d06b6397a126c19f04990a26045812b017e0f540cf82570c9219fc144811b025a393c110802718ed0a260ba819f05121aec655ce1d0242397a35dc19f02ea0a246488e1c8cff022c09583d50d76046c3af82211c2219fc70e475f833e095c3af820f0a0a1af43308caa8d7719240ba808b02560f540cf82891c22313c4878665121a) (ReplayFast.packedGroup 6 0x333e5328ccd924e14c452a4ccb89ae13b2663c7350f11330e3208618821f03840a74109821e00640844cc18a7e1782165c641059641fa65fc6a302c132f638a877c9973121c23084ba996b11dc200841c8aaf15742ab4cb18e221cf4275859f081d32be17382d8995b16d42818041068932ae23d8ca587fe107264dc6e5193342dc8514c918d421df2644c721190f1c4c2084c858b9a176a63ec27506011cce39887330e2231a63b384110b2a176a62acc550559315e27080228d8311b43604c558b2e176a61ec40108a9270e20284568d33118c34c4975a3620c1a4b0c0fd02c1244e17083068f471b8434d47738d3e1a8c3b387618bf616442ed475f8eea0a8437082da8e0b45bc2eb46f185420b6a376c1a70429155e03980710aad1b4e8b785da8d8301bc036815e8d7f1c84353c7670bb5155e26c85568d330ff4226469580ea031c05a46938032073a342c03b011119fe01e81d48ce319fc0b386708cff19fc766816f1e5d19fe0b6816902e23b4a339c0d518ad19c60b581691df1134e2698dd504d23772327c17701aa1b4a323d13f0cd1187e2e481d489a7097412d8dea899b00bc04444518952101422a415188a20542264c4d30c12133221fc0cf075b00d483a439382da4642196c40508ea126422a424d81c208360b9814e8117053c0a980e908a9016610f8c8480970164025808a81270a6405983f481173b9404586471b99022e7a8843f1fc1012e02c808b041a024c126804b018202e41968f6b1eba3c341c9875f1ec50e4e12f84c8865b244c655825f187909361268f0d049a0164045832d075a377c04980b7072601621d6cca11b550cb61968daa849b0eb434c8059049a022a176c0d70531024e17680590d0a024a1c1c5190b750bb6049805905da3b3c0908f3285db022c02c820d05da034c8e980d307050bb612f819f062a0bb2246c4e50b750bb618e82ed20290916057818c812709146d5808b012601621c9c11b0c9d024e1c9811b01250e4e78686c10ee50cb608d87610ee50916106825f033e016408d808b01a609143418d9b0ce2063412f819f008e01c40b2817502ee379c6cb8df105a2037c246861e848b0e4c196811b048a3c92338c3151bce0bb616886ed05d9131e25084ca875b022c02c824d1bbe022c02c824d1e4a022c02c832d849a1b0433f424d823609160698694841b01643398dc30ce23b8a049c0cf0c9d016604584c7075a024c02c820d1b9a030405c8f511fce390478d8245236e3e12122c24504990a263d181de849b07bc0cd8fe51dca1a4c88681dc841b01647a884c7075a02dc02c824d1c8202f47f3820d01161c14144420d9fc208340988f8500d207c41b98fea8513016478d83ad0126131c7728fe50d261a1c48781dd03363e1410682c0849b01641968fe080b30eb40488093098e022c0cf86a7017201647868e25197209343788e7e849b32e476780db189e44348c84059875a1a9c05c8093016e131c04580591c5a093472b8c891c3909360cf8c68848b0c5411fc26f0d7101661d686a70182024c05b84c701161afc122897512c200dc18a8175194a0a241268243047e3e5c32e802b195e0162122c01103de270c652823f1f2e33c47ce831d048925d635f83ad098e067c0498975187b067c378cca5043a326235fc3ad0d4e022c37886be938746dc7a146f181821bc44b0cf6b1eba1d7e137830f0d711bc605b87048d7f0eb435380c1098e067c049808b0d7e3d8c7478f6b05a200a410986bd0cc246748db8f4303de1d7a35fc6a7098e0eb4049808b0d7e07bc64d8cac8d7f0eb435380c10126131c04586bf0de23adc0148961202913260cf82d109911bc604980c10d7e1bc40148961063a00446a8824492c3067c16882130d7a19848ce875f80b245c41ab85050de70f041aa46f1992239d235fc19f204a0b4410986bd227a31f2353c3ad0d7e366c05b86a71c4a02f47988f0d1e4a04c41b480688d7f0eb4263808b0de21afc7ae86bf016e322477846bf861e09bc8c646998d06377a34ac31d23a60632264c6f304250eb6263808b09920eb434a8fe10d321afc75446998d3207bc7c2830f04de420472081591e351a6678d8ee50d320f5472046bf861e3d44069828982ea0a2234ccee501be059c187826f21021afc7c2469589923f8426484c7075a022c34a81ef1f0a1a6465a8f508d333e148db8e411e36056475446959e363f940b4826522163b92285c19b0f4a475a1d6c4c9011637347f08f1b19423aa41d681591c811326263808b033e097c34a869904de13242858e25004e3c9418786b91386015432e91a912c11ae606b829a8a171324137850b03de3c44792830f2101142e2648f25019209bc18790811e2209bc12f91d1190d1326137850b1eba034c264450b8d72059c76b830f0d72059c28581ef0ebe09bc0698295043a067c12f820f0d7a46743308c3c8ebf31547cb875f1eb93156187826f21023b6a35cc25f033e011c28581f70d7231540698f5c99170d8c1aa4c5584de0a6c18a8f5c8d731ae4187826f00e2444c8e6896192c2083a35cc6b90ce9258610e82968d73035c06980a704de3dc47b586b9076e3dcc289858a922b0edc730450b8a16097c126865d00a632440138e1c8a1709bc48a81ef0a160c3c8db8f96922b097c48a865d033e46a4107821d12c2322c62a8eb69917))))) (q (q (q (ReplayFast.packedGroup 6 0x51a829c46721a141262dd904789c6008a812c513116d31060d68c408b0b00a405f80528b07160c0598584a03f06bc13681eaa03b096c061906ea037063c757818ca033158c2754ec18b9e135c76085d8838f19b435281c6a02b118c1fe840ea00b118c1fe9004a00f189482285daa00b1c442075003861212fc39a86fe9fff16e41614ffb81b646427f5c0db072516c60f982590b613f9e0b68f6a9fcb11e41d74fe1844e02027edc4911f931cbc3444319863e0c627e2c65507c53ec636f82b09f57176486682ac800702fc0f982590e0633b432e800300a531460cf8c509f3b097c8b8450b83de142a7cdc78319893e5e113875c9f1f453c6104f858b4e309a6b9c4631ae53df61ab85469ee7165c1564f7189b215742764f6f89be140a6edcddb1b8d3dae132910a9ec71b5c1584f5d88fe32927abc5cd0c493d4617390ce9e97059c8a24f438eca3cd636b82aa9e6307046214df19be21772797c6d921453cae23484ba9e4b15ac8504f1f8ad6186278dc0f71b193c560f681ef1bb13c466eb82aa9e1b43bc14546af8d5e078a785c7010f15376e0f68dda9dfb1b5c1564eb39d6636140fb8e9e9deb35dc8514ef183e607bc7c64eeb84b23142772c5b50b7206da769c19b04ce077a6f9c02f018a018a697d09106a925d6221814c8cef059c33b4843808a05bc8894841818e021a228c25f03c504660b68118871711e41c584508e1f0314032437b92ea1772104c5cf0b2a16fc31d8ca918ca1284170827d041235a43878e2b157a1fec5398a9b0afe0bfc05a8ac106f629fc2148843151a0fb42688187115211c442048438b2a1644237855f1979210607a830708221c4c37d470f88be11f423a856f151a2a9c7698ac086f70fbc26542098b9e0dec1048c0686f732a4632820905fe389477282e10b2e16542c885bf0afe2f5c0a482d70dd21bac35087230bf61134387847d06f62e1a387c3750ab632a4632827d10ba02d4250863b06f62e1c1f684d10d2a421a1bdc39f02bd082e0c583ed09a108267128ee51952319413e856f05c212842e785970b2a16442c985bf05fe1c3c23d847d1de237cc2bf8d2f108221144218b6d016a157c05b85fb0eea1df4375874d0e2a0b5416b8553041608240a0814506f60ddc8b5801501f6104a697c47d0b2e16446978ef50c2e184c769814910520b5c05a86e90dd61a842fd855d16fa3bac26480cb01ae093c12981cb04353bae23e847b1de2061c0ae80f51dd537ce5ea8ed317051c3e63284a10c761c3c1e284ca8e1f38ac65485970b7e0b847728e2518ca15bc250863b0b2a3bf442288351da620a426583eb103a10a4207870f0dc237ca77ec63b1952128417f84cb1952319413e80b5094218ec77cc0d5099d3bd64e08ed313553bc65cd8ed316c13bae4748ed311a13b967158ed71c4b10147124ee387960e3a76dc38320c93b5e233847117353b4e2c8859306fa157c3bd87510aa53b3e76780f301fa2362767c88f01ea28c2766c1eb003e02d2760c7650e7a13aa75ec3ff0b753abe321909e9d5300c40334ea38b420aba74dc4d909d53a1e2ca85971b1535a617b8d689cff101414e84549ceb05d46794e678b9a175a730c02308061074080818c9cbb118424384469caf0cec0114e4f80320d2a724c03b011d37562e28dd49c773ea47dc85511f8538c632085e09c5b02e4013814685130a2402b45e38c82178a2d2c4d70b82169267accf5097538ae1ff8e258942108270ec1890655209e2b388269be7052416b4dab88ea36aa6f8c7650dae428a6f6c2ad0dbe1dbc2ed47b78abe1eda6f5c47308ce20826f3c07500f2093c124856b1aad375e3a086da997f32fc2fd4dd5a11e310a6e6c7651b871b5c6214db789b213b26d5c07b00ee127422c4d5d80f235746d581591d0d36ae03a80791c5531a62348c689b3714842814c698b7e10943be864d0e2a31a2413c561104d365e2138d7387fa10423cdc07b00ee11dc6b947939b2e1e4c07e879a9b2f03d407987c89b1710446bdc2ad1aef1b7c38b4d738802116a6b6c02700a535a631e86349acf0a6c1244d618ef61d042754d5d80f201dc7854d5b849e02ac050829a9ab3137c2dd4d57802e007c0ea445d80f601dc20284ab08b935562f787369aa717bc6974d5190a6157442e4d4f9d7e056472d4d398dbe34e26a6c4a1099d351e15090bc9a8b121c2244d4380f601dc6a0c40508b534fe0138055232a10f232cc659082134f605580a10531321e643864c997b32f42074d398ede176269bc1591c5d34d613981ad03d534ce1368d249a630ffc21083cd191534be2b082070eea1b8416a4d2d836606d42dd4d2b8e3e1cc425d4d2980e2095c8894d25834a07aa14ac0d3063a0a52691c07307721c0a690c1ff1f81347e25b84949a3b17443134d1b81a634660ba80b49a2f034c68ac177016934461e083f49a1f14bc5a54d0d8a52148c5a247838f061d8a685d04f0bb1342670a81211bfd341e1e786309a0303540638e12922b245473383bb1cb933f62a88058922b0ecc48a4cfb807a042a67bc3fd20ad33d639a877c99e701e413a80b499e3036c06f8e0099db011488c4ce5808246fa670c041004533660ce822319b9335e31d863099ab0a4c16e856d0106093a335c66b0101334e05980a703d6006c032429d878e0d5214bc29d014a0a5a668d0b70df5) (ReplayFast.packedGroup 6 0x157c4d9498396be15844d2497d92fa28944c1526180360d125e4c5ed0bd62f2292fd25f08d611845ac525f96b611945c9525d8b2a32f26acc5c91ab12f6e58a846b16411d862f58bda8da71d8436f82ab0b3a165c3694d45890647c25bac3fd1a8927264e4855f0ac226a24e4cb750ace272259fcb3f2495496e2128429085a230292ccbbb0ac226d292bc5ed0bd62e6292ac9690a6a2cf2929d01514852cfe213842b167d49465d5842f16552b365668ae2a49f173c52f430585060c12926cbcd07fa2ea2875d0eb1432293c2118a38a1d74934875842f141d49365098429145d2b362178acca49723dc464842311c129062f685eb148149264938535142d491e2958a5aa48b16fc8775037890e15c41be9036944b159c5124a1f88d6118450f4f6987fe460a7b2cf69096e3d92921c4e1036d42f62e290bca4830b8431a4bd98bda17ac5ec47618ede1d8291fc29f247548f619e838ea47717346f64b8b9716157c2b089ae9717277c2b38b8aa47330442b089e2a1e70cc41fb4b87970e157c2b089aa97af43cc2244b8997ae15844e049dd981e15844f049ad93ba157c2b089ac93bb27742b38b88a46f14e42f2523583760aaa4e5c561139548ce0d581cea46303f490f4bdb8bd217b45ed522f8e6e1be41844b87970e159c4ed522d97fe15944ed5111a22216442ce8deca45741443b285a11e6948a62cb8f10a44f450c2ee522581da3292911c5c50d3e1a8c85b85fb0b3a0ab2910cdd71995487e236815ca41b06ec906521d838607044884ea3a16e3a8a271c4e30b7548660e181c11231485e2368467179928865108465147948560288128a42711b42338a3ca22316fc888520f8b7e1b4a25cc3db097126f62b089bc8e0b16fc382520d8b9a1d1a8add15b0bb5482e65a9209807e0d1a8cbc46d160144468cb864d0b2e4442903c5db0372450a5c2c5cd0b9e2e12902c1bb12cd2de6239846d16f148062369200a40703b465a520188e62dca8ffc46d08e62dea8fec46d08e628828fdc473144547e65cf846516c947de2af855d16b93a6e233846d1725342e2ae8d0b1d3547d62b287369217070c0e0890a8e7f1cfc74d4c6981fa31a28f9c0f7082147be36f91ee96e3118c2378b70a3e315c42e88624a3df165c15551ed88c611bc2348b66a3d703dc8a851a181ea22626bdcd7b08291d0e8d08742a3d3109452551e78a060d0462b51e58bd217348cb51e38e021ad28f0c6fb0d1a04a265ec5c31979477666882b0940b281450651db8a5e43828ecc6310ade154a8cfc5cf233d475e2129196a3a706242674cbf8ace01fc65f4fb19f6217ea8e8c77b0ea2473e26e85710aa525f62b0855f12f9472e1e580b4a39310948e3c0fd22a14716238846d08e62d6a8e0c03901111d163a187450dbe1c548d482aea36b10948a851ab877e132a8a8ce8722a128162b88a04a353168c20951a38abe15745b9504fa032413c73351a18e2a1052866d0cd0bad467e29185d89d83158c760519b81fa46668798412a32f17143695193878e0e3a8c7c55d0e6d46362f584d90aba462639f84eca30717c42dd496b8a6a14a44b54747a286176a372d1450e8d1a9e37285cd0d4d330e16e8cc2a30316fc2e08a56a2ff0934267517b8c7218d28bcc0d100c945de07690a2a2eb171c31f8618a2e30a04184516da382176a8b4c63d0c61459e07e915ea2cb17bc6a3c5c51a8d458e38a8742a2bf428c8668cc4a2bb052479341b5836a069c2815157884a10a459d5155884a10a459e51518bb643d63b286d70e2243d28a7c5a30821453606a83f69e873d0c2ee51078bd2441a7b9c7370c9a1d9485b8f730bb1452e2b88beaa29315c45db51458ae2296a8a1cf630ec944ee20385baa26f16d40755133880e03aa897c04103a944966688308a23b14bc7cd511b81860ca235fc5cd0d7d330e2e38cc287f30fe42ee51198de242fc62151178f06176a2acc4dd0ae2156288ac0fd177d444685b82aca21f16fc2e18a38a21305cc05a51078e6e1d94662510585ce192a881c5e90e6e1d947334b47884610945a35101a1720ac287fc42301fa3a4a87ec173032543e62ae8be4a1ef15745d850f5882243ce2d182ac8ebf17bc3af4cbf8b8603f465f50f18bd2173436950efa2de1772875c423084a2862531c5e90bd6298a874c425084e225a873ca5521cb157453047738b7e1dca760c5231d81438e20284209a3f0ed468f508b81a6422a7f0c02d1fc1365e2318d9692eb05ac4ba50e18aba3a6a75ec5cb1d79343e2918d0ea1b3035c6884d1b84de346a6a6c63b1a991e0613087808eff05c43bf47778b7e1dda841c4612105074e02081d2a1a309c4839475981960222339c1770ce510f605c843c802300443ac4cb780de17cc03990ab196d427e31e909ea16718e42f050ad8c7e41fa3dbc5670f6d1c3e017870e82a305ec0a850a980de01c4378422d838608b2852c5390bc1427e17b8632a123149c0de85651995423e010801903a9422e18e8192a11316e415f508187a205f431784b288a3067c228507d8956270a83cc63b0c6941d601e810ca0df41bc5ff8563170d41be2af855d16f9353e6a78f2c9a6f34dc787506b88f61072686c46711a92d0e5a38d0d1685418e8868116899b066c13281dc818b031426641d3846213fc0d381d2a0bb100422b410f82f6043a82dc0bd076e)) (q (ReplayFast.packedGroup 6 0x15298dc1f326354dae0d781eaa6d300840825367991e041233fc1ab0cfd08566968214a6cb174c2a3536389be41929b0c1f900a5305e1c48c16a6bf009c02a535d814602c41fa535b8c864d6623d84d4a6af00641a35355853e0b5a942c5e925094d4e85f82d6a6a301c40378e22a69f18fc26a4f659eca3d9a9a6c4df0a72140a830c0d720c146ae23a849d08ad126e24d91ab08a94d2e2168471241d48ae23b907ca45348ac2c99228a45748ac2ec515181fa11c48a84f0d817e3c3402b43e187660f820ebc04103ad4d262368cf4a68f16d49a2c45724c6116a9a1c5b908414d060c082f506414cfe2338736a67b16fc2399106a1df16fc23990ee9f1301047c4533b8c7e17826cec0bf0186367299cc973266f157c4a8511f82ea447a99ac41f1a5905fe021817ea667145c6455331819a13521dfc07904e602d21d2c3bf074a0e42994d3290df1417623b905ca65f0b84858532d817e015a1eac0b907a94cae23491b4a4770a8491d50b9a1720572860d0c121453c2e78592bea6531b8c993c2a105ad4c9637182d6a2b711a4212915aa64711c420a46598cb2175a990c51d200d15562ae85549d3711c474d4fe181763f8286cc36721b14b7e23a92dea5cf15ac97352d78bd24b5a8c0c5c523014c7e31f9280a63b42ac08851df84d2477a98dc6ad0cc6014c00281de9e9701bc7a55125a24a428a8fac5c123e94c66149829101694c5e232864ca62b1284264531381e6428a988d0af02154c3e2c08632a61b03f4851530b807e0d12984c0d5131d4a2e0a4928aa60f414c982d0b921454c0e15090bb81e637b2208c46707fa03d420890bb20a54c061388d16a5ff0bec17c80b4a4f349e495f52fd8a6a25ca8abd157164a10bc5d24de1981e157c5c6411d9d76378408e8ef28f071e0c73352fb84a60944148821aa5f300d40334c7f814a31fa97bc07700f6116a97ac9b722754bce21092f18b720af2977c2d108861fba510c6bb0d2d287e50f8a20a5db3e2422d52dda5ba2b5c2378ae09033118c23788208f3b0b9c4f347998f3a10bc21987988f3b1e7421a8818a243448408852eb8b6e0af2974c3fd08252f6e0be8300962f2f6c234846f162d4b9e27081cb0a0506d60da821aa5cb3e946fd81ef1fa54b8e95f8a7aa5c310cc5ad422b840e08aa96fc49913854b76231846515a94b6e1ff9048832b30940ca8c18a5b30a8496941bf837e310a96bc5ef0bd62b1296ac5ed0bde2aaa968d2d11542119454352d188c211ac54247a78b2e430a3c6c78d0f4e01443da4f8980f6008a722c5f325a138d671a8fdd1c96088c7c84e359c6a087c1138e449c6b38d41108f88a5a70b9c16b4f8f984a04447c78c1ca5a326dc932421784d6085a610c62908b1065687d819504423082938c1a924e14b3e0bc87bc8d27008434952bd9f9637bc0f9900094f74af453d842915294af621292bca20716fc88152cd9d263b6408e8daca59709d410d4f8fa1f63e3a964c551041d4b1e1bc81108db31b64155510f8b8a443a962c2bf057a4b0e13c81eaa5830f341aa52bf85ce0c1a95cd2b91d7d492e4db85ba845f159c1174ef1a49636d47788f7aa57b10bc53b52b78376310a822c0a501460c024e6c02b03de04aa4ccc99b084a26624dbc2a7208926864d089cd084626da925d2bd256d41161548022a00f09ec0f548c1918222f42198b20918310b421288c0961717348224abf9fe240b41688f3a8c4b189431585d1157e0b9c5854b3f8b9a401a001c04700052ca623583db097d281e59f924b16522ea2502ca05140d4af60fc81ed1b814ace6f18ff703e63f02928ce5716af101c9594ad396ae4af4928475f8b8a1d7a566cacd15a62bb42118b00959b2b342148425159d2d5e5ab8bc308462fe295ec429084a2d0295cd2b91ded4aee17382d4a57304746f452b79f5e3bc46e9410b807e042a647c0e3191d47e68fc8faf03ee374a95ac4ad08ad37366e68cc4a5670aa42dd524f8bb2331492751f983ea07fc6e04b7196e247e2958c99f085621fa957d08d210d4ab61fe846324d94aae2918a5a8a4b149460552a98a5e14c44a452a78b9a2f7a952c5e90bd62ef2337c5311289131e31d84c687c719bc1f152a393c2070c532526da4da1dd2950cf0b0c4d2dbe31f90d487db0fb4231846516c50fb65ce846f16dd0f9e1f683e701694a7e14f90bca53b03b485e5229a45213b294dc5a308914a662128a36a52f27ec19889f8a22f173488b4cb3808232ca94ac59508254a4e21988dea52315bc31b528f818609743ae4d779aee104a946d26d0da94a2e38f8448a513253c232895ea297452c5fb52878a4217828a7c42701ee193485e8713229d48b691685610aba27422aac4d90aa94a162e2865b0b2e42f2941c4610e6d4a06164907ea4ff174432d473f8bd61cfa934c46924d13c460de886c9b6f3c446db527d8bda17ac5e8527b860e49e666882aca4ef1b5c345527587a218d2939c0cd00d146362e0918ca30f461c21052718082073a937c53f216541162ed90450c4d2ca62188b28a1e316fc87851e3a3c617ea936c71d089149ae16485e4a4d311845cd5267884a33d2609c5e90bd6304a932c4050b75498e1e4838ea3b3120c8ec4d9781ee365a8f5c42d23d5497e16282bca3db1124858c4830c6928968f6925e936710bc59349a5a162176a4c1c9830ace) (q (ReplayFast.packedGroup 6 0x17b42f78aa48227172408950038d0245cc3c0434b80820d2a69fc0b91a7d3e6601b810c9ef300fc0864f3f84ce07dc3cb4eb381820d6c1f2921100a93a9e13083289d3f0b3415e4db588da400a0f8c1f11f323f040f78de283e33a7c0fb81f11b693a7e7bd81fd1b813a560c184ce9bb747e4959444f82f6113c0a94dbf81fa46826d2c1f103ee36f2644cc891e7e07dc6d14c8983fa07c46d2444787fa3224223479389661e4c05a4d839d66360c6c781f31d4d36ce073814e9b073a7c0fa8d829b63376c6df8f791b62376c6df8f791b653a3e0f582c29287247c48589429b7f376c0fd81fd03e236fa6d8c1f51b6139ee0678859806a0192411c0cf00d11ec607e91a921791e3641183510f1a1ec4295885890472074411878c9c8317bc2f587f49c4701fc07e81629a6f03f49cc4c21840e01ec03a807900ee01fc7208e2306fa05243fa48679a6e3a4a426c0f32221209e0828caa904714d43d847ef8bda17bc3f74821904e208c2308820904f1194235883a903f16fc91747b7904e1edc4d54819903220ac232881e8f1b1e3443147938be602b4054807b00ee30823c6d38f015a02a403d801d002e007c03b85210f1a34bc2f285e1216617f430488670c5221341648792909b0cc44264793815602a42908017003a02b485985e10c8217f4433938f060202840c9807b00ee182431481070f2639ec6ae478d8a4249ac9c780a90a421e343cd83ff2166461a746c07500f2181c30582508f1b479c05080ab05361e3273dc07b00ee3a3474a8e7b25de3a3a3c6d1e7271e005c00e81070f2635741a880a10152064c00f85210f1a073c8ca8de69d3f07dc0ff8e9e8f1b005c050806300ea01e41248d810f1a4e8c81b4d5d815202840c98d5ca747088c1108e98a71f148499d8862a5570bdc65452a188da31e293cc2a124f14a2e14d8de6a49f03cc744521d81e63a128f3c5211c613de60fb81ff03fa3de28d2c46d0bde48ba81bc07500f23824702821f1c15219e05680a900f601dc99d85e10c123082426c58310b220a403d8867109a217481b8844a32b182c2f0514d8ad2479a8a1c5310382450c662508b820204e27cdc5eb0abe11cc39b4a9588da11c454a4f7d88da2b8a79ac531271d37362338471152527162f889c49543119c2368aa0979f11b45e74d6b88da119c5784ca384a203240444c2d895618c25d9c2e725424afa077c2a501de0ab2572c46d0e6d2a5e1739329257d28d62e485cb1939256e8ca843c8b574aac52a443982ea0af2206cc2d274603b42d5840d02720dac6a5440d881a469421c93a9211516f679a85a109dd10e621c85ab0b92171c9db4439a34a30b4098843902364e8c6298ca31a7600a406d80bf127d16ae8d28c2d274616f40988c8d18a600a49d18c2d234a103421c811b1946036c2d58d6b018224fe02a892f8cba44fc08a45ab8b5610841e6914c887310348d28c2d274616ac1ab8421079a16f4098843918a60d6c8a68d6a8f3b036c08a45bd8b92171c2a38d4a887317242e38f7c881b16ac2108483094210348d28c2d03124e8c2e485c70b9616f43ce843917662ed46e68a9688734e8c61691a5031210342d584210942120c2de879d087248a42ae85cb177510e69d18c2d081a16f42e384b50236172421c871901de44fc08a8ca3276e151a3cec5c90b8e172c3ce8bb30382256a3cec5c90b961e740e08ae5176a3e6c1738a968f3b172c49f895d1f360b9c49745bd81fa10368d28c2d03124e8c2d58421094212642d584210906171c2e585bd13fa282c50689ff081610346628765251627922dec5c714ca17242e585bd146228ec2e68d0b146916f62d5842109061034214879d27620d4492787650b9216f487387368f3b286c3ce8f9a9303249452481bd130148160208348938f487490289c6a72b168415551a5985a03b409a93a30b92171c66d836b0a8d32362e485c70a8d30b69ca811f191a30b406691a4a76f0d442a04c2da72a048c08f8c2ca72b22542e580fd11bd4c262b2939485f732a463284c71a9a0be417d9308a76b09640ef4b2181fa2c829d9c3ab0d094ec61b18c2297cf060c25184ce8e7f157439f4b4797662d1c5f353ad88524eb29d7cb39168e2c8a9d6c42f17414eae2e485cb06914ea62d581770841236e5d1843311b523c6212842d11e14e9e212842d11e94e8e9d185c90b8e03f466753a586a24dca9d1c5c90b964e8c5d885c70b9614c45df53a38b9625629d0c18709a94e7e150820705b54e7628f83510a8d4e6e6b48f81213d4e6623890bca72f043c22a5395838648a29c9c01b068d4e4601f8ca4a71f070491453018ad6140a97ad2f500453e061e89300896312c431a4ddb9f02376c6dd4f819f0207cc0f78f929f033e040fc8fb49e13059c0b58f08a71b0a8c156538b8c0617fc1258f8e9b8f07ec0f68dc685a7010c05f825705a54e262438f56a70f11d43de538587fe10829c1c03f19554e061e8912ca14f089c05d90a6a6ff03840728456a6fb01e413b930883c309940f0404f863a013a9bdc0b900ad49d62c192750b0d4de613b821a9df33be426553778b8611c439b5373a6ea4dcc4bb492992de24a40e1891894af06ec0de8a56a6eb4dd44b6852312e14dd6295853117f54dce601852718154dc62998c02838f00b411381c71fc14d860159360a6df07fc02d536d8056) (ReplayFast.packedGroup 6 0x19743578eeb126635e20efceeb1af2077c0cf8e09237a066c70245799c163814135c26b0af141c614c821d121133f6705892d079e0f1c70d8e1103d606940d68e051c1207ec67e43e599e2385c1da82ed1a6638140159071079e122c70c835d03fa015c333870d07ca12dc70a448b8916060a838cb5103023b32678c181079a33c41368b511d9933c670a835b079a317c62d8e0b235237fc6848cf10cba44fc0f58279022e05b4707506383022d446a44c6184b219848ce8c60966337fc0b692ee931f0f0464547279c320fde1e28513191507861fa847d07ed02466bc8dff1a1224b4705826d1c0e09bc70781f704e2386c283809103c119563de8e008727001400f80170f1a386428983671a5d0da61e08e1283bb039c07493c0800b37fc32a80d9000a0ec41e683c70782385c7088e1302de01cc1769158800b00640ee80051c260da48bc8d7886d30da4705892d03ba0d5428286551c2a34241c990990cc64c6c70385171c320d7c9b74369800a384c0ee8355003a06041b480d70332263c9e3400583ba0d54282865505da38547758d790e4e0e4c684835b1c161a1c84c8b31121e198c7038055000a078a393ce150caa0e4c34390991a12243c1ad866319e2318470341dd86ae1c9c84c866306ca35e40ee8e071662382c6848cf1925a4dbc64fd3331c312cc6010818106d209b459841dd86ca35e439390990cc61a1c48783570caa31840ee8e0b012a0da20eec3570caa07740fb83631c3107760ee805698c307cc67881dd800a0772393ce030e4e35e41c9cdff01b2342408a43699bfe011432a80d9193e09c4136826f04d6386c7038e0f1c1205b40388c6122d60bb4709906306ce38642838451121e0da43438d791a120e4a831c3550a0a04648868450993f00740c080b516a3034c7014b31a0c6386c28e81ea8f2f0d7c70a46f58f2e0a2428286b19916386232ac65504aa008410d8e0904c2327a32ace0704be382412a80210435123e25b83b51d65122e62f8c5b2352385c70a81ad00364ccc70d8e0904c601c417680a7078e0d347088551091601946bc448b896e0edc021835b167631941968b5116620f94247865483bf141c13381f703be1ac438686f50915418e1db83bb1c26384403d819884d30edc134916a99e307cc996498f84e2263a484c263259113361388586846338348688e0283c3418c0f041818462384c0c083b51c2e05dc70141819c0608c470982ed0302381c0b2872702e605d46bc8dff1c0233c4707806f04ca342467642ed81822422118d38f0462383c0ba8e02846337fc6848165022e060470380af0d0e243c11881f31c1638348398e02846306047038165015e3dac2668c4f017e38147048e0b04620bb2144c1f704ce0a2262ecd2d043531661d183f49267342402d492d817e24269dc8e028d73097414741a1817e4d820c0ceeb0301060e28b81ea830337fc6bc8d091c0605d470781771c2e05cc70081812642386c62583bd04d21a1c0d0861d017e477a0c0ce0302ea383c0b98e010d72316462e81a5035a381470482d110de060c0c08933125a11b40b186a30d4217ec37f8225121245c412446b99dd635e468486b89dd71c9c70146b982ca02bc6bc90711a4a07ac69a8e051dd638240fc8e1b00e2098c7058dff27961ae47098e03278603040b98cf119d941c683885171c314f2e6bc8e0d03f2382c18e8e02a0e335e405180af03fe383470590711c054e3e86f8d789dd738140fe8eeb1c31477e8ef8e0a9dd702c405785150b0d19260d28ce48af308c414c41a181be01bc0b281a08a6f1e3405a8cf304aa09e41378e091c0e382c038819f0af2077c05f8eeb0d6214dc37a835d0c92384c83dc55127623842245c26703ee0ec41e683c1078e15f470b8e131c220d74060938f09160f92694c0c102fd327e79f8e0e8e5b09ec1e785868d5f0d5c1aa45798f1a141c64f8e1a801b386c1db80c30a0a09541a88dff008a05b40068e0704e63824694872d0af215f42a886231c22385c83d90aa801b05b4022800d22d645648ce800f03c50036005800d0d5d41ee9e384991bfe498c28284531c024f347058e1500e209540528397279641ec70953cd84aa09b470393c9833e4f229e5c167008a030c88d8fc508623d2a9e4c1e3221a19da9e3ce1b014a0edc1de83bb1c26385c70883512156126483d53c584ae087c14553c398be316c1da91a91c2d4f0628d85baa77f3cfc7034cd386d6145c6698354a77b01c4130916aa7770c3c706437386e601a29dccd790e4f00d43938e0ca76f383c9d4c16d1bfd3cfe15b8e0c98a30d9442c474b80e231422bbc453215514de048850703ea3e7435886f50a6e15449d48e108a6f0b84283878d04b219242bb83b7077a384c70b8537033e382413a864f1c0514de28381f504b2077c358874b0a6e433c3c58701233a1b44183828e8513141c1448f3ea7630e8c8c953a9a1564ea470081671bfd4ea622993a39c2e4e660b78dfe851300040068288a71f01cc1d98796a5df37fc959cd092215496e64d93268c5b18b427b84caa4230d8c81250378bd640da503ca071183230492d8435085e235a8f3c1ff03f23e928d4c41f035d32fe43c88af110a22cc458846d197d39be09081231cdd468657680fd141546566df88e292ff26dc15e487b90f603cc07a897e90f721ec07e8876a06f)))) (q (q (ReplayFast.packedGroup 6 0x10486440038026382c6ff8eeb000635e2007cdff001a02dc7758d79012e442a005c00d1dd635e40f98b511c150006707800d001e381c02c8091000a01c470481ad00e638447c48e05001600046ff80131c16009432e913f023100967758d7903f2003405b80a7004a015a02cc059001a02466808e0280b337fc0b68eeb1af2003405b80a7014200140098e0b0d5e381401581f902fe00961ae8c9e80272d44006400f9bfe383c0b6800d016e029c7758d790086004c7b5850b03ee07cc7028e191c1600948b58ced233a003c0f185051915009603881d31c11004e7758d091af100360068013079a4e8a009c0911c263bac6bc8013004a381c0f9892d030206647078cf31c1201642828f9d2262197470a8d0918ed01660cc8e0f001a01647758d790026009470381f3030237fc0b3816f1c02385c03b84f71c3614dc3584199a75200360f08e0900f2024470980590026009470382591dd635e44968043030206648b580731c220f1c67980b51c1e09dc70d800d00e638441e380251c0e322c42b85071c3106660f08e0900f20244709801303020664109835519e602d470782770019084e7758d790086004c49680251c0e09641e38e1103e60f3470b8d230d9a0a3c18181e11c1206041188e0f0426186c63e4213802600947038259125a3bac6bc804300b20f1c70880730cf61cbc0488e13079a084c70b4231802600947038259125a3bac6bc804300b20f1c70880730cf61cbc1e68e170122384c1e78e1b0c46084e68f8e1483c3016400980251c0e3bac6bc81f3125a329a0ccceeb1af2004c0128e0706ae3182048c0590026009470382591dd635e40f9892d03020f0404887270f1a02d413b8e09033215ec3a5419981220f040c087270f1a02d413e93b6812307841e080910a0a0d52048c0911c22386c1e0818103c206649db8cf31c1215440128e07033e016400982591dd635e40f980051f3a1aa48b9899104260fd41cb83870876052c32a419981223844039826b04620662135c0590026009470382591dd635e40f9892d0f0908c60488e1100e6386c1e080590026009470382591dd635e40f9892d0302141c29b93b70f0907860488e1100e6386c1e080590026009470382591dd635e40f9892d03020d5c1b38c610dea386436887530a0e14dc35c857d05d6383a048ce1b0026009470382591dd635e40f9892d01222cc47074091878201647758d790026009470381f3030214dc1b48e1880b30164709809120c9016602c8e17002600947038259125a3bac6bc81f31662383c1db83b31c36384403d84f6812306040488e1b077638449e391528123016470b8013004a381c12c892d1dd635e40f98b311c1e0e4c27b4059802600947038259125a3bac6bc81f31662383c0c083b5077a0ee47098e1b1c2209f48a94025812202cc9998025002601647098eeb1af238640ff835d12910096048827b1c36004c02c8e1304e6382403882791c1e0954055892d1dd635e41ab826b1c0a08c41ab83b7125a3bac6bc81e1034a0014012802284633bac6bc801303fe08c470c405986c20162135c02b03f2015c33286532789016604882731c1209ec70d8013125a3bac6bc826b1c3207fc1768e0520f60162176c1a5012202ac0028ce084d7145c37942319dd635e40fc86491c0907869d4817e812302447098181078202d43c691b91c31024600982810302024470c878d016a33f47758d791c320d7400981ff069e2522048c48b0a2e06041e78ecc80273bac6bc8e0b002638640f08e130122381c136851707c902460f08e131c1606041358091076e0ecc70d8e1104e201ec05a409186da08c4704825f00e23bac6bc81e11c260bb4705809100860bbc8b5436d9c1a382c33a93b684d708c4704819f04be3bac6bc81e11c260bb4705804301660ec41e683c7079e385c7088e1b273201c488991cd20e108c67758d79046207bc2bc423183c2384c1768e0b01220604135890704620ec41e683c7079e381470b8e111c3601cc7698267121e0ea2135c1e11c260bb47058091002638640c08e0900e2097c7ce919d121e0db413580b507620f3470b83a9908637fa135ce0900f61eb41358e1086db382403882ed1dd635e4021827104de386c70793b704d109ae2898e1b0aa21eba118c26b1c1507867058181002638641e082311c0e07844838e09033e1c9c70d809105360a5c137821d1c1e114435486ad22e61cac48487811c22380470d90ab0aee10ec3bf8e16846309b428b8ecc83c3004c70c83c106ce078486c83a904610da61b68c5885df4674228423198be316c18c8e0c8123004c70c80910a0a322c059829a83bf02cc6454091802638641b180130a0a024470381991c260a741aa83cd03be0f3c70d41df9c2e38441d9807305da0c0c7758d790086099c9dd8e0f0c4605c4889861d05dd0666282898f1c310246282818104da066476640138f1a024428280131c0e418c0ccc26d1dd635e41f28368802702443c681810a0e386c138801281231e347758d79000a02440fb81fd1c0e1abc70240918462386c3c68eeb1af206040cc8e0703be241c05a8e0901223e74898865d12663bac3cb8d78833306643c6818106a63522357c1a519c106663c68eeb1af206043578e0704da06641f28e128d5f08c470d878d1dd606040ef8907016a38240488f9d2262) (ReplayFast.packedGroup 6 0xb745c08adb24f22dfa5c0d0a30dbe1dbc376855d233e0d445c05017a1ca288a7f1cf9724153f5e7cb8f9d86c6482a5c8ca29151e2b7c93c8b909f2f101430b92f70c220d0c7cb8f3f09c239127cbc617067a101465a8e010d5a498c9bf4f8b8c22180c1a193669e7f101497b8c5b9ce23292376cc5b072e3cfa186c2dd208a0c343768f6b8d0a092279fc617080a32d4356926321c5317619b84050bc214e486d4c5b8abe29842af8c5d1e7e2b0462d80570abe2eea62dc60b19820e5c7b58c5b174e2c9c2188f89a502237a62dccc1169e108c2158c5a9ed7101430b860b1ed5316e202928118b623d279fc4051e7e3e2c7c48a9b158e109462d8aac9f1710145328a37084a316c5264f899e7e157c1cb8de105ba2eec21290e3090612642558aff17ee03f47c1d0c11ea13dae24c849b1a113d6677184549e7f3cfc794855f22a22eea79fcf29158e015c5df4f298abe298278fc2e7222d3bae20284ab20fa18d48c18ed382f236ca72cc9ef14023d4452844d1a6ba053a106d2df093208342684e4394aa2ec48e38c0298bb0b742b18c5d21c612ac71ecab7160a29546028bb11c670b9c15080fd24f531762028c5d0956108262ec60b0c2e32d471990e309063172719d2df093245fa62ec563196a03b462e8cb501da0b745828a551afb49e455b4c5d8ac617e455d8be914b2428c36e86a10e6a058c1d084bc939b16b42d985b918b909962b385630abe012c1cf839b1c8639646be8e3d1c6609944e64d07895e341a766c5b70b6616e469691c326f2147a3a9c75308b5039e07381549ce3040408180229a3f035468f444788c6111a115c5610455371e0fc8dc685a701c4169404f81aa013a726c0bf26dd126e23a849a92c311c44b04e4788da057a690c1f31a410c3618691409a2b190c68a4e37896a08c2396c51d0e59065689481949c3702e49af4e19804e4dea70bc26f223d38561629340841711f410544a58c76129261ec4771879384e03693509c2317c41e785f3215644b408840cb81964eca707c5cb25b518967ab86249c1b0b7497d4db78aba36da369c5c50da5382e1db928e9c1317cc9324b7588c62dd2271c2a709c5381e23891c88417190c1054e05818e1a121f9c36107e500f601e90c89c0709b468b4e01807e0412679c0bb1f2d1bb60bc8cf2862f0c3418b861884ef09dc3764dff8ece1c4c94a85d887f310cc1fc90d2919f4afc8d888ce8af311a492e85789baf12ac23b91931879331e66390d28eff18f43bf4dc98b7e2b92699c1eb1a66138428141b783ce06da6d2c47d1389364e233814924d909ae2e1826a9af303d432c4d2b8b7e441a691c5c91e3d347e1e2800c9a3332a40068c649a2b11ec8e94d0fa3624afa684cef907ea132a680c0fd264533f62dc82a7029e4bb2678c0fd08e205725f3c4d521be04d2276c4ed1bae2f9a653c14917bd327e6058571181d32460f690a6990f3d64339900898ef03f45774c67837606f452a4c61a6f2092262fc40118b712642104be785420aba5a8c63925012d0e15e82bf04f24daa598c5c3190d1dfe3bf8634931f4824652496b835e401a499c5bf22f924b60e088da921312ac87148db8b8a1dec2fd87410dbe236a478c56503861cf436b88dba72a13b2093c0450086049a469c617083a03b493c48cf88663212449c43323c9210e576928111611ef623491d68f5f11a42e2914e8f5b10bc64247a5801e147a25cc46b097118be31793808f2f03cc15847858b920d0472244a5894a15fc318477f8c7a0c941918f810c651d6686787870dc61c7c94d82d68ea7053c0aa817b08a9091605282448e97031c0464727833e319c3c046f5814202a40c945998c9a166427546cd81ca008a264c49f0782132235cc3ff0b960ce41b28363136e29e484582bf035e008a358c5630abe3002356d3971a811aa664890528ceb00dc3ac465581c205cc3de4649818e15f601b80888af749dc851452588c2121c69584488007000c292852f12d514962928c02875307041d482b08af3109438245378066019a285c50b1fae3e9c0f78dfc8a1736946e481fd1f05141e2cc905089ef03cc89244ef8be2122e1ff8ca5020604044db904887cb16542c88471190d0ea66eb84ee8727182c30b8be686db00f40198138846308c49534369856a079c15b92c7227633821a7d0171fc60b4479442ef8ada094c30b8381075d0bb607990bc851f1644922426b88e203d4643423184122f2a116c0f501e628da109c0f501e628b20f1c07b04f6472a0f0c8f111b5074e8c58892833301ec1e48d14800b00147268e37043e391a0c0c0f314c904763038615064504665b6856317a5025e08e80971ce2048c6c940978242047c6c34091919a233c21288d280b30a842ae81c3273e081c1168159055d015e23880fd1dea1052012c47108da2ea2009c5ed0b864ab2007c5b70575003613e8d1880170e9c1c64005800a3f7c1118f92800b089c1108f8a80072d0c6878b528003380c00680d31c16000412d8e0f04b24efa000c00d16a200040018e07013637fc00680b71dd635e470581f32565000e00680911dd635e41da83b71c2e386c28e8cf08003000c7038f3f0001000e00580031c0a066c3d280031c0a3bac6bc802b0016003405b8d0900a5000e7758d791a12002c0078003001a37fc0b78e170142001462f8c5b083e)) (q (ReplayFast.packedGroup 6 0x17148618cc7149d0bb62f4865b0b2e33d452782ed11ed12a65808a75141617142f4846d0c9a42dc8bb8cb4882b0b740c983cb0f0907762f482dd012216fc25684a903ba1934389877915d6282407e84148ef30b7425684a90ef2109457544a9895a12a43dec2dd14e512a69018779095a185c18682dd0f7a10bc25482a108da17a404890bc8953101422b84a91a8227e4198838e8f7b12b416e923b14111de616e8aff095b1ef452687bd0c2e10141868457095a120c16e83cb012218443018a7105ce11b43bc4a718b7e17a420292f708da1de439b8cf505c21cc43c38433084a29c444189eb0202040c67e802314ef06bc16147bd8f7a11b430b8405061a115c2418aad11273c2c7a847bd8c2e10141868457090602443bc82e7155a101430b830d08ae024469584830b7e17a439b87650ef217343d688930f7a0c3417386171a821014308860315060a7453b889b09c63cfa541c35115360cdc9ba430d85ba0f2c048813f21c6120c0878a830b7e2b6c2f48a950e6e1cc43c3830d150e29c48f28cb5153610945564a719cb2434c2128cb513d50c360488a830b7e0b741e58adb0bd204fc8718483021e2a5439b878714e239641868425196a27f2538c2dd0122064c871810f15062b6c09f8483152a29c42df85e90e6e1e1c7ab85cd196a483c566842506a22b9a538c5e914e20a8469b8ae2952b0b74236847116462a54571ccb515c52c8e65a8a2e952b2a547a88cbb25b12a5665a8a9495b7438c08783cb15b611b42388cb517552b6e871810f03260f2c56d89f7156232d48384adb9506438c087813f05ba0f2c04885ef15b628342df877d0d4232d46788aee95b7024454185bf079617bc39b873121c6043c2418adb14a2434c2128cb514752b6e2f78091150637540dc813f0ebe08142df877d0d42057c40f8ad980fa2b5614082489507438c087813f03260f2c0488a8317f229a4565846d0b8a17bc3be86a1196a33c45e14a83a1c6043c241813f03260b740488a82950f0b9c2f487750cb61b842cb92d2950732d45414783955e1e0c4fa4a838bd2443c01287370c9a1dd43be8787216e1b843508a29155e27d49188a9c945328a417387a78f4e4b4a514d1a12146282a477ca6915962f0c376c5ef0dd9236663e82488303060448146478c8e0202457c6110c063f8a186c46d21e1064e7eb83cb05ba0c3430581930bc231747ce430d8c160c342f047838b8a4d22186c2dd06190e2e2db8b42861b0c3430b86110c06182c202838b21c612b43c18d411fae4bdc84b8193067e26da3c1cdb321291bb623880fd1a8d0c363058fd70662064a0eec4711ef9064e94081931172237c45489051c6622520c9c191021208b40ee81931d2507765fb8a4d15fe49e45564193845a109c54d8bc115d649e451b40918c16438c25481dd0122435464585e081230774871849909060f2c56d86ed05ba2364048819314520d445c28783061a2b542128ad8861b14842ec876320860c347a88b7a8f072a0c2128a86861b27a47a88a2a832728a42908783061a064c56a90a715050c3656c8b23150d064e2908e070f05024646c81dd21c6126424183cb15b61bb4202861725ee0b7447792e7177a02445c890e30c22382430b9347021e10140ee83cb093212a416e860309f60d9418681350586064c052936a812322bc0488a29085a4b82457ca29170a176c3b2876d0dae1cd45928a6d115e4c4c4fd4bbd8c0635645c8c2a91cad2c9659190d3150d2c8e5c88f1f16f523ce1248d351b6123be83788d985ba2b6c1e590e3093223640ee48dda00e0b0a46cc33311b9230e5f98e0717791e165328b11182a2b1c7198bbe83bb0b7456d90e3090612640ee84050c2e230c6a088d90b6e182c94083cb09524bdc1c7878511bb439c71e855d17762fc47038c0e91b30a7430592810796101430189351ab20b8471e8f970aba2d3c88e8c0e918712b43088db3029e382400c92c109be0d220eed0e3095a0b7430886030c16230c6d9814f1c124b040ee8511057e178416648c3a1c6126456d82dd0c2e182c6a088c32182178429c829c91870b74871849903222b6c46188dd0aba236246ec10914c2462c74948d9821223167678e92918723644618423085623bc2ae88f29187230c2138b390aba2cea461c8c30aba231246cc8d911ba10c4591855d164923765d0855d1749236646c855d11b943060c882cd140e3d7a5c8c9e91e3e28aa573cae70ae22ba25b1ca5122a22eaa514cb63145203f45c850a7a1162dee5bd8e0716c91e0e4fd89e9145628a417387829dd72b548a889fa8d4f1a9c96c49358c22180c9e082c28a3307048824455926a157449b43cb880a185c308860b095630b431a8eeb05fa11541e585188327101487e92b50325422e6878c84a0f74c14678507381fa22c2838ca9f1c0e2b2a44fc0fd01e6227a831ca9b20a303f44f9501786c6140a7ebc49921c5146628c85869f2f30442ae8c0495b7101430b92f70c22180c3058adb06623e5c65285e1067e1ab44db90969f2f2b6c7ae8fd71f2e180c308861715b60cc46eb84051c02038c7f1d3c1057d3f5e56d833107160d527cbc6030c22185c56d83311bae0b741664dd7880a329479f86ad09c60a725c0c8f90aba23fa56dcfe3196a03b43058fd70bc23e5c6eb86ed05ba2e4456d8a890aba2a2a56dc6ed202e) (q (ReplayFast.packedGroup 6 0x345c05b80cd1c4e3cb47908d9f04b605b401381731e660e441cb833120b63cf41c1835483a705146559383020a038c0a0861b0122185c301860b043a074c10982ed072a0f8e2888ebc872b132c24f8c8a85db0b7410e8091028a32ac0e982450c16185c0a0861b2706041410984cb093e128c34a83010b1a008400e8e61019a345c03780e307fe12d4176858b234e0e52176c0b70c3631fc1ba858d00de0bb47318e1f1afe39ac7258e5b122a01141ae901c85db0bb404e84d30c420e741f1843c8c4340a412d9008872b40046f79035205e40cc0ff80431c150bb62c6839507660bb22c6c16902ce3bda176cf011bea40ec0b383bb05d9162e30886030706162a1cac06f05da37d46cc839d008a3f12176c06f0086009c8b58173227a19dc7804213a0be4e120e9ccab27060414071801d07fe185c30886030c16133c26a84a320ce0e540659065191e137c89c839707ce095476c8f6d1b5a38bc022816705da38b20b2c21311aa03f444541458122051425181530212050430d82dd0c2e182c0b29045060231f40c6827d09aa219c1d28e9304d63c3c0a4821311ce3d4c7bb85511ed9059604881450946054c24f81090282186c16e86170c22180c3058615043a059426a901b016e033406380d31a9e074c13582e70b1a03cc839458d93fe221420889fc84d709ac44f888283a73a0473b8eb11d8a36340008169008a096c01381731d8606b421e86bb0cd906b61cb839082e70e7446941658122054c084905f0196219a0a2c10905ba185c30581730996133c3c28175028a032c6a7414585ba05040b9860b0c2e132c26782450f0a02c40ba8091028a05949a181090c360b0c2c681ad207a3b1c0ac8e69074a08ec8188fef0aa2074a0d6c0910c463b2c783815901b61e747368681074a08ec89590351fe60b444ba4165a686186c79c8f2d0c463cf42c682c2828b185c30584cf0f0a05d408481451e723cb474086210c4603cc07a826b176627f20a2c6170c16133c3c2934302ea059408481450292084c75f8ec705a2188c7558ecb058606b4990414584d639dc0a284f781be124e510814c84d703cc07a89ea828b124c7634141896a024416e86170c06182c3ff814102e6133c3c2816502ea12c49a19085028a03cc9c281091d0239dc763826b1556124e22190ab1d85111e28b82c284d7052433b8fc90925051647688ad1d7a196c4714141888e185c305826b09aa0244251815309421ffc16e8f0f00de05240a2814115f223b40798e932146042436e83ff27061a3c83380cb020a3b640948f6d1c5e038c05c82ed09ee200c8ac44478c2e182c13584d50122128425181530ffe08744568aab01e63c3c749814302120ffc9c19067072a032c0828f6d1b5a38bc07180b9004e0bb4223837d1589200e12a825b06023d9a223c80510062a440a3825507cd0bb6308860307763b6c7bb426b812212843b084a302a6120c3ff82dd0c2e1844301860b0c2a087412284c320360c0405b80cd018e034c1768803115a2aac0798897028622ec6558ec51b1a353c0008eb1153e009c12d83fd04d6111c1d088d38766051a45dc4a10c060b742518245060204249c181050042038c75e82c30a3607aa44bc46702ba1a7c34d90b70e3a2f5a176c4a309420914180849f112e0bb49838057173d225e9c18cab020a038c65580ed054212d498382c3266617845f082311bd91ffe04882dd0c2e184430186150ffe120c25184a1093e054c5068a470fc222644fb87df08ce10440a48a3b1e1e4e0c65582450986406c08280ed1a2e0c0479b80b701b2414c7688f211e5a1a6c12d82e50e3a45641d9844a8fff024416e86170c06182c267878502ea12c49a19085148e22644fb84111d7a28ea3c2cef9031a133a3c1c3c102ea4cec16183670a2e0d523bcc26d05850dce06883728ddb1444645465b9b7e0c322c7c635095b131c68f8d4c89530c1c37c86fb0dae1d9c62a43cb948e104444c430d9dea35ca175c2a10292428c170935282e7185c30886030c16185477c84cf02e6406a0eed0b92145064e0c980f501e628e20c9c8e101fa225a048cfd703260b741e58091080a185c18684570906077417588ef221e0f2c2548a5113ee28ec23685ef24cd12a62548ab10dda2eaa254d0710bde11b439b87310eca31a45778a9f21a646946ea8ad306a22ee44ae85cf082b07ec2ec42ed81e64652175c1dd0c2e1014186845703260b7404882eb05da0f2c2028cb501da380407184150b7e120c2548a5113ee226423685ef086633d2254c4a9156217bc85182a10dae42f437c91ff060e0cc41708935258112a623691110866459445644159606283445d846d08664442176c617061a12b46a042eb87962fe45348acb08da0a842f7929d1969077630b8405061a115c2418d4103260b74048821d03ba105425482ed0b1e12b465a80ed080a17a4236865b13ea1ff43ff88ab0b8a10c439b864d218a2a0463c86f90f0e42dc19b835105d60c2431282b115720704705465b88da0b9c46988970862286419b8351230249fc52e458f996a03b45279279155d12b630b86110c06375c198919285db10542f48617080a115c241819301221844301878305ce12b42c782ed0e6e196c79f87310ba2434c2718bec8b1f185c20284150122064c22b84830bd21e0c65a80ed08da49e452744ad8b1e) (ReplayFast.packedGroup 6 0x6648438819048a0b9c08b8ebe848b21a441c91c70fc108460a081a100ba185c305804b09aa04c41c984cb098e127c0c382dd0122054c11f81e32502443c3b0811b0c2a107c1088245040a08dc119823b18fa0b0c13192af053e16dc1738b71050a091c13488ee850b1d943718ca705b509a624184b5048e176c3be859504621c8c6538448848b05041c9804b0c2e131c30584cb093e13540c3928103420b740488153047e078c02e841f0422443c3b08615048a0a04121823d1c2e0b0c2db830921561bec38090870ece091c2fd83ed21162dc2123cde120de366c2ee424584aa02ac30b860b09aa04c41c98153030e046c123862d04c60b94134828505a23aac7738dcf1fda09147d642859da2367c78b8d9d18dd09a679082d11fb9098e79690291d7e3bdc7fe8de9048a3f1a123c60b0c2e132c20f84d502624a0424f84c702361844301827f05c20acc18385bb0df21bec36b86e30ece091c13482632116176c2cb8ca705ad09a66438f211dda40446ec8fb3076e059c060835d0511098e2908a6505420aac6e38976848f1bb46fd8fd31e763c147649039201e0916060802903e631ca108c0ab0122054c3088603056a09e41df81e5278203ac1aa8e5726e6150455f405d82820e4c30586170096132c26a84c7093e061c16e809102a608fc0f18139048a00be16e821106da017401792c103d20b0470b88d8848b061c18080b5058201e43c68cd3157d08fe0c39383195604b41088301016a0b0403c878d26662afa0d0c1410c164a0430b804b09aa061c265849f098e0e4c16e81a101da04b40f1938304220c0405a82bd0f82200491f8804842302ac0e9c9b703a5078e16e812d03c6385c1808c7d04f20afc1548f9920ea09220f1c12d0c22180c97582c116ae0efc0868f9920ea005c70182488343050430580910c2e012c26384d509960e4c0a982dd1956418c08d8e811cee3b140378167189644f484c81a11c2e0c04758825504fa030c7a583b71d95068673b804502363afc0d08d8d02623aea0d0c663018209a476592111d921e341ae8f811c9a3ac20a2c9f701fa2a7a08bc2e7257e3cb48148ef71bd21be437b806f01ba163406086e3208618ac86183b70b2e33b413182d4817f010427f8c9c813f2be45068aef18ee0c32025c09102820e4c0a9804b1e4e02fc04881410726054c0258f0f013e013c6328e16813f012c0a080910726054c05f82331e3a3cb413082431c26389c08d82dd0ce604b40988f391d023b443388d9f1fd6011485580b9227a027c79940bf812205041c9815300963c8479380bf04b6096479682b71e2d02fe04881410726054c02580bf1b3e04c478740bf812205041c9815300963b44790811b05ba02fc08b8f2d056e3c5c0f98f0f221619cc0b78f38822f02440a0839302a6012c768804502360b74170816d1e1e045c0c38673227a3ce49a183c1058642ac1df8f331e3a0ee49de409f877245aa025c1a1009605043058617048a3be408d84b501220b7410e90ab028a08cc121823d053609540f190df013d078e1ca9026813f04fc338824709a606740f18c4b1e06387c6cc80b9013d078e340868922e61cbc3c082ed205506860258141048a046c25a809105ba42ac11f8145a01a40040f18eec809705043058617048a3a542678ef9027e051408d84b501220b740d08211078242ac8188eff1cea05ac6258fe90d0e1a24487872f05a60c0413c827d1f96012c142903508a215c424a42d38782319468c878d07ee40ca108c11b078239d412382111e0605ac1dc82ed0e560b4c1de421182360f0473a824704ae024410e816718961a04344909922e61cbc176838304220b4c6fc8131204108461bf814904210e0e1c183bb207a347c00b801d10561f3408680fd1d8d0e0e12b8f4b0176032c73442479fde3b9c0f1c16b07c506860a086170c160914267811b096a024410e81e3074a08ec123838302d20e5426981a11fde0f8c77344d39f463b741f1c44307723f6c62541a1823606743c086bd0cc244f40d08c4b077b36640988ef2872b3fa47cf8eff033a400c6254383a056409c0b5844307721244394913d18963bda0f1c141048a046c25a809103c640ac0b58ef7189642ac34490270e5e0bb622183b90921078e0a0860b0c2e091474a84cf1df2078c97980bb04b605a414081410c16185c1228e95099e3be408d84b5012204b409883c105da0e0c04f90ab257a3bfc6f78fe71f950e0e7818df90b623f42176c0bb04b605a414083bf0492069499090ab05da027c0ac8ec6813f01bc22183b9013e3d2c0218d9885db3bfc1428f4a83c7096c08d8e691ca604b409880011c3e35fc62580bf21323d2c33183b9077a243472f8e6d03c638fa122c2450986032c7174245898605140a086170c1608747af84c302363b646258681213241543318be7025e36b421e8e1b072e0d5c98541d3a26a25fa0a2c141043a4e0c655938509860514655812f270a130c7af41458c22180c0e98144842702e46b641d382020ffc83281d320920f8c3c68f7483a704ec08d82b3042639c40d78d2d03a5084e03c82b503a73b647b38f530e4e3d320a2c10f1e1d050604882dd0c2e1844301860b043a050430d8145270632ac0828021003a038c07081d31da209141098f0e848b01149c183ff0996135479b84a3093e091473086950602)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ce265823d099d09a6048860b005e4a04301861100961fec121839104e60aa41538023066a09a2139c02f0c360b742518c7d0096182c94086030c224cec3fd8243058634d429e82699152099654d842b14fd021604280912155090e99d83ff270610841b1849f136e4252042c02f2676182c940804b05ba185c042823d099e127c1b98243055209940849383020909964548e6f1b01090e3088603083e0d9c84a423d8ce64d0c3c18784810b18542e2861b0bd2182c01792812676024416e861709961354251849f031a411406380d30492421c0dc82b10dbe02146558dcd0bf606c6560855f1519021699986aa805f1fec563802f0c2e182c0428be7005e09a4250808501da185c30584d50122184430181b1047a3de49b18b56847b4e0c08081e398ae06820d8c1b1156e078c48e89ed14c2119c298855d1a55078e8a18938836324f44fb8ac51576157479a402f85ba0b340174145955227d45658ab91586119c2ae9284810b0b740178085030e0b3204fc5b7226d021616e82690ce6017425080910ec2127c0f18153005e063405a812d0262045c6e6910f028a31e42fd82e10e020c24846826505c218443018b57050202446e6910f04d212843b087370f0e00bc0f1849f016a120c16e8617010a09f404f81b1058607a4139862526e634ac64f41b185020ad413f8237036234ac2908db1127106c6887864d0e262a743d889f4813f15bc04f8f57053e2a7469b89f4810b0b7430b8085036226dc04f4145828a0b840f182dd031a09a424f80b5005e04b40488153048608f4132c5b50b6e03ac161893503ca139472b92c08487024413481e305ba423424f80b50ce6128430b8615013e26dc042906f0b0607342898f6e847b18443018b57012209a40f182dd031a42340a282e1093e02d408b802f026219cc2508483221e02d40a981b104fa0b541198243047a35241328a8c85ab18548378de10b9a09cc161827f053e08dc28185210bb21d9436b9063055a27ca139c1e504e6008c0e68f6a8363185c30a83af010a08ec121802303ca09fa04fc62d013d051602e826909420c1c37b904303c60b740c6849f016a045c0178131025a02440a9841f028a16dc075910f05ba19cc24180910c22180c85581b1010a09f486790c315522b0c54782d38b2a415a13ecaab153e2b1467b8a90836316dc011904918ae06ac0d884550586385c2a08db0828b1844134841f0c0616ec02e84a1060e1bdc82186fb0122078c16e818d093e02d408b8dcd0ce6120c4db908d0c2a02148378de1039a433c2818a9f028a14846ff40858c2e185404283ae84d3078c16e86170c22180c30584cb1df2133c9a19085078202d468c842116ae09a41618c7d04fa0d841aa851f07ea151c1a0802303963b92134c1e920c9078e01782dd0c2e182c2518e95059900be30b860b005e128c2679343087100be3088603005e0ffc9c189b7115e2d0a017c60b0c2e0b740178785093e128404881530c22180c30a821d021209ac73e81e31b0e010c13484d51d72406c0609045018e034c75a80011d5a05a412d802702e6469c75b426984d604242618e8a83c704241358e8b0c2e18443018615019a406a017c2dd0c2e1844301839305aa09a416982a926860c34250849f03c602d40178138861b04dc09d803102190b5630b860b030e1354068813a85a70af415f8279060212b4632426987fe4e0c65581010342411c1c541a1936e3af202ec1a104d20b740488cab01da017453942b384623eaa134c2dd1411068616e8aeb0342185c30584cf09960b74134878502ea4d0c74f933b06ce111c37942698c164a0416e809100962bd413482b314ea282c8d090530d3e42dc98642b3885229ac4fc8289829203f483d4269834209a2142d2e71cad09a63058617047f0d8426541a181220b74241823f15ea068453789fd1162098e0a4824581e6225a0d0ca7307fa118c0d041d38292074a11fc4a105ba2c4c16e809115ea119c3de860b2502443c04884a10ec2120c16e823f0b460ff457689fd0292091422582630e6e1d7c3c38f570aa22ba2131c2dd0c164a0457687bd0906091c16d86eb0f163d5c2a48ae8848f153c574424585ba27f4305928115da12843de910f01221d8424187250e461bac3c4877d0de23d5c2a58ae8847f1ef43059281221e0244250876109060b7411f8aed13fa173415081491b26112439087250eaa1bac378854d15d108fe3de82dd09060686504814903410846233814907fa074e94690a28343112407e8c990e4106660a484670eb105060a48896813f09ec161405da1461b74350905315e9012e04882dd0c2e182c30a81410726012c26584d5098e127c0c3928100ba066404f8a7513ca045c8a88a6e822f02ac9c18cab025a074a04fc61505ba02440a083930096182c30b84cb09aa131c24f8187250201740cc848302a6046c11f809f0342045c1088091234d084664287650e222cfc2b7911705c20b7430a90870476090c13f81e9140a3404573411781220b7496e90f10722045a0d0c84314162bdc8d0830c822f3bac08b814915c2015c4ff419982a61a5405a81990f1a1f9440488111026421c6f581492206201c08bcf3707363cca02ec1410726182c30b804b09961354263849f030e0b740488153034208fc0f192810906046c30a805d026208441808695016a) (ReplayFast.packedGroup 6 0x4b9c13e8b9100be2374319405f82360d5c17e82ff016a054c05b805f1da224fc6cf42d587fa17bc92285dd0eca1b8c38f84490d32120c31a82e105b2153c53040e781ce054c0588179126a0d52134c017068d03e60768617194a03e2123d32705b60b841238269089503e616e80f901fa2baa134c483090e18d457740f9842203b42df802f0122185c6528e9b01fa0b545d380f9048a05245ca8f3512a903e60768617194a03f44ac8091005e03b410880f90c2e329407e82d5174e2e6c048802f0c16052413482e105da07045d842ed98861b7c3b782ed0b2a0d442ec85310a562eb2176cc430daa1b8438e814922323a6c3ab844d0906153c31a82ec85ab03f4048802f0c2e03b407c8ca51d3608442df82d51aaa1d941c1861501f208442f78091005e185c0768ca51d360b546ea81b9069e16fc6aa876501fa46941228149172e173c20a8954870700bc416895704fa2e8c1bfc5cf0a5617621a7c53b1edd0b5607e80ed05aa03e219ac2e704790bb64618b9902924b6216ac617194a0ccc168cbbb0abe2d8213ec53b04f904ae39886f902560c1a13fc425048509f6308860325ce137c92840f981fa03e2139c4871e3d08de2ee876d0e6a182c1bd812ba65e12ea07cc0910c2e03b46528b9b04e6084413e80f9012200bc30b80ed194a3a6c2df821d0292091411b8b27029209a4171852f0a6a04ac62186dd0dae1a8439a86f91c8e2ca418480bb0cd504ae0a4826905c60b8484582a10c1609fc2ed859502561cc425d84830c6a2f02095c6e30e3e0b6c095844c84ff0a843b2876d0ede1a7437187350e02391c16d8b29061206740e34237854217747a187650ede06e434e86e30e02391c16d830900fa08da13ec61701da3294108802f012209f407e81491725090e12185dc84fb03f41088091005e185c0768ca51d3609cc590826905c21a9c15085ef0c162e4c5d586350906255c29a85dd248a1d94371871f05b6112c2a78ba484e709cc30b80ed194a00bc5908429005e2e9a139c61701da329421289b28257153c0954269a6520c1a122c5ef234a37542fd875f050206e43518205049201f47234243a00a1d92108c617030703b465290628283244c31a40858c2e489202eca2f090e28b2027c4a30841012e6c481211ce500be017804b096a024416e86170c16021408d839302a6013c2048cab1c564e1424f805d1a6241941aa84d506ae0cc41b28117030e10dc2be8301016a1c6438d80790f1a44fc33181411c52386c6d041418cee3bec1688ee880bb0214305804f270a127c65581011c564e0c1ff80910726054c940802f05ba1844301835109c6008c03c80a101561e342c48301126a16dc02e84c307ea0cf49ce82b501bb437c09d405d8c2e182c26a812d0582060c1a7404f812202141c98153023600bc25a86170c16050402e84a10c6a31942638d4d05fa3be421082e126fa0f3c68f869522a6005c3c685870e5a141428983512112013c03282490372084406e864b1b423c640f987a881bb3c2406e8243022a056471042438d0e1a2484c890f0e5e198c121890d08a23742121cfd505da3f32108cfb51e463bbc7ef825f279101760a080850c164a04017805d01220b74108824309064afc37c86f70dae1b8c8218f51145205241224243805e017410882e7010a0e4c30592810282024430b84cb1df242141e0824304d20912135c30125e509a60a48a9714c909165ce80fd1489090e2e683610de62ecc11e856f0f1a02d429081e90a3d08f618391b119890846533814101fa2f020a0c091005e050424184a104222f7c2338149047a428c533423d8daa1c7422483fd178108ee0f58d3504da092211bc20515a908ce2af8a26842300bc02e80850282182c9408483012208ea0a0c091010a0e4c0a9860b250200bc02e82dd0c2e132c77c84cf08420f04108814105ce49e418386f90df61a743b38233198a0d849244233a0a62912108c407023618d463282fd1a321a5400b878d021a161c396800106a2144c0328e831b1e39e414d8d8307a905061198a66810b00bc02e804b01220b7430b860b010a08dc1218245047a120c250814111da238c1088898828305042168be1051229a20a0ca3b02822e7a122c245094209966df919501e628ea121c09100ba00bc04282370486064c12284831125098e0a48164848b0b7430b860b0479090e017805d05ba024404286170c1608ec241823d899e1e140ba93431d3d08de1ff8cab01da10842418237047749e4173823b148a3c2c867423b85ce0524829869b20861b843d342379c56299c65580ed1c5608ce85186dd0d42414c5ef40858c22180c04293831956090c00e8104810b0244305861705ba09cc2508483005e02144828ca714ce09145ef408581220b74025802f00ba0214119822d24f228dc2158a168467237c44a88e90542052498690bf25a502163058cc1010a2254474887511f2052428c40858c16185c1398483010a28dc1318b9a810b021495f86f90d3a03d48298a42810b03dc93c402f8c16185c16e802f250209cc2508ac913e617a4305802f2502180c308861700964cec3fd824304d6024416e8273093e37342908615010a08dc119823b04d208f41d7893911522a341328cc1156e158c496423d8c164a0430186110c2e090c1358109267608f41b989391152487492781f91b01)) (q (ReplayFast.packedGroup 6 0x4b120a0c02f01220b746b5813100ba0024029860b02820cdc5684141a36a428c36a86e10e3a0a842f790bd15c205241234131805e0b740988141159e0b74017800910160174029827d15fa173c15082dd1f5614ac4a04141826200bc02e800900a6024485186df0ede05040a48b2d107609f45e3837f12bd05060a0802f01222f2a0a0c05d00a6002485186d50dc20a8416b82e125b21bc436e86a10e3a04c42f7802f0c16119c85e816102aa0cdc0a0839f0d32112c8588baa82ab2d0431a84830896153c59d414180ba014c00490a30daa1b8415082d705c24b6438e802f0c160cdc1998b5b16f60ff48f6413180ba002415085ef00a600bc04882dd0c1604c457d8b39178a119c0a490a3217a1b5436e871d0dc21a8416b92d902c20b845f486350906112422583fd073e2e841988b72826304c42ae802f17e104c602e8009054217bc029802f012204c48b28fab08ce08c2098c531217a3a6c0988467165904c6198928880bf16fc7b94009805e2ab402f809100a601740178aa1026200242128a9a8263017c048802f1542017402982dd236a29ba015c129024a05740b184bf018200ac33b83a10c8d017e16e805f14e503c626f8f8a80bf02440178aa100ba014c02f800980120c248b686f90b2e3bf2004c4a905c2182c07880090e8e0ac42e686dd0e6a434c24186351591002688884a904b613a40fd81310bb6165c15686dd0d421cd40ae81630d82434c25f8169076a0e846798009038d04c63b2876d0d3a1b5c39a8163271a12fc1d081c681e312a412d9111043a177491387650eda1a7439a815d02c6434c25f8169005a02ec1da83a10fee051a02fc091005e2a8402e842f00be1fbc3f380f106620cdc14087e90fe2158c40f405f8c2e3294219842f02620404017803f01222a8402e80530b7e180c02f828106121be437d86d70ece0ab4158859d053e165c39b8e0f0bb213a40a08331066e2a245598f9b06fe24da0a0c03f02a9017e30b8ca5086610bc098802f01222a8402e80530c22180c02f83070df21a7436b8163056201f40dc8141049105560f18a7c828339c499a93848263226c1988337113a228c7608351114903c6048802f154201e403a878d0fde1f9c1248331066e06e43f487f10ac6236a02fc2e10c2e3294308860301f1017602985bf005e024416e86170c22180c305921301e201744f789e513da1f042f6805f13d60ffc6528101026210bc4f38331066e27a44f88e710ac61cdc2fd86f90d460c240b1803d1a5a2b62098c131060e1bfc07fc73501fe4e12098c7c1022b0b8407c41038c6a1cd407fc48321a5017e212805f0e66434c65c8717090627dc380814080bb00bc52680911486182c16e8053005e0244909805c81f3040c1ff81a10b6e29dc738405d829217bc2df90530d521a7c34d86a30d421c4c38e87390dfe017c02e89fd01f203ee241938481f312ec22584bd085e0e6c94b405d82920c1c18482e105ca0b8c02e848321a610bc07c405da70a18d402e40f9889612f4039839b0766030c3ea832881e300bc048921305ba014c2df860b01e2220c3c787911116223444285ef0292487c354869b0d461a8438e87390dfe4afc183830911320b8417282e30c6a120c869844b097a10bc1cd83b3223503c64f9802f149a00bc048921300a6290c074c4330bde16fc0a490530d521a7c34d86a30ece1a3438e86e10e72176c2ee81270252434c25f85950b2e0d740608489090a113416b82db00e60e6c753405f884a35ca029c085005e024407c80530f1a1f3c3e6827f0f91014e042802f012203e410885d305ba017c87580e700a606441318f0e80a7017c04880e7005e174c04280f921d60b7410892130c1603c4029915c81cf055407480e680a7052408d8f0f1da204c406d81151b3e1a0484c80290cfa198c07f83fd00a603ec50089f90a4a14d416a8a0c81f7052484580fb1426294429a82d481f703ec02a8535048503ee06082871b69014e014891f124a161402980c11b6903c690989ff147a28444918535211608dc523405f810a024402f80f101f60592078c02f01f2021402f80f10122484c10882dd13fa22244678433147608dc04280f9199a0bb449040fb805e03e4042805f01e2024490982110ba60b7487480f5110a09cc1e5823710da3334295827d112103c651780f51119017e042802f012203e490982dd042216fc305805f01f603c494c8a2f124a102c0a4819906fe292c13e8ccd14921cfc53041998eca1dac371871f0e92112424186350c620d44170856f14960b5c2e7852b0b42143207dca3d084a28b2078c0f1084a27f402eca3b05ce01740cc40f19402249452882e706a2292c295823c80bf021416e802f01f2084404880f1145e280451e805f21162d8a078c0f90422024416e80f101f627fc8458a4681f70b74048821101f202141c180fb141a052435f8b7481f70b74048821101f202141c1802f2426087413987dd125603ec0a483930bba0dec3b2876d0ede0b8c172869d0e3e1cd4380815f0d3212fc18480bb02e50e4e07c85310a56296413e8a5e870728b44fe8273147503c6042802f012203e490982dd01e2017c4fe8921046e3334176c52b04fa28ca078c02f012203e490982dd13fe248c11b8ccd0a5609f451f405f869a00bc04880f92426084430580fb01e2052416a8521199a) (q (ReplayFast.packedGroup 6 0xcc0d2811306ca019405080a5014e349428d836925ea32044bf428799024bd213fc9e305062c4a13ec28313c109ce31d930e84c710944ac4247866e0752122cb050cde2c42121c0e51ab2075211ec4d502ee132a11bc63b0b1d00e601c81d4841f2fdc60a8a671c0e2f020cfc19f04be083a108c121192507762e2847101fa3ec20c1c53f0bc905a68a58bf082c311cc2368b7682a3172c6174143a58242120a0c429084a266a08ac22d01fa225207cc6331f0218d2078cc9f182903a623787432031039e0a8810f089e1072048c5650ac626aa02ec1c11e62149c9104053893a41e2017c3330a8900ae0178009012200ac078805d00a603a455792170c2e039c5d482a10bde485c0a140e7979a0524305840901fa4c3436a86dd0e3a1b8435080e681d30024048802b17ba03a40a4800900562b1a074c05d01d203f40178009012200ac90b8cf10d3e42dc38992e9261a2aa2074c02f00120244015921700ba014c16e86110c0603a408a8aa9127617b407c88ab059a03cc0b082ad217a1b743478169028105861ff829f168503e6048802b00122aa42f6880101e201742e280530c2e18443018ca5026203e419b82e102c24a8208ac02b0012024408a8bdc828704c4652833701da058485e411580ba03c40a4802f0012024401592170b8a014c1228131066e0582074c009177e00ae30582dd012200bc029805d01d204540a1821d1d3600ac7c4828901fa0ff40158d7701fa0ac49408191021221bc0e088a3198243fc44d402b8bda03cc0b98a9b0f5e365c21387170e221a4435186df0e6200ac3cb417381e64c1a0a1c60b00a603a40488b9b022a0244017860b00a6017416e928101fa182c07481910212050a0a2c4231d25050e749842711d10456048802f0c16014c0748e9b00ba2f2c30580e9155a182c0a4814303ba03cc08a414387fa03f46bb930c81e303c404882dd15e903c600480f105ba2c42078c60b05ba014c07880e915d503c616e805d051229ca02ec60b00a60174074802f012227cc5268a43146e4a0405e889481d334c42f040bd884e1042042c5c10e7d01760048a6480a70024029805d14c901f60bd815280bb0b74004805316220244029800901e22aa42f6802f155e200407480850b8a485c301821d00ba22ac03e8acb017a1b7436f86a10e6a17ec0b18cb9210610c41d08a8106622a3a05ecaa91596121c44b81430bda1ff41ff85c505620ab42d1829f1ab22ae45618145038a1574174877d244643143918163017a05cc72e407d80a6002407880e91002017445583ff0c22180c2718091155217b40178aaf010a171490b860b03060ac415681b9053e356455c8ac30aba1cdc95092230df20b840b183090c6601f41408c608307171436f86d70bf604ac218814195020cc46f040f1801202440298bdd010a4c1a074c085005e00240488053242e2b1c30590a30daa1b7438e86e10d42039c0a48bdc81cf4c9c96c921f05c22fe45e6924d23d90216004805301fa02145df405381e2039c02980e9260d045694088d681d3014c07980fd0c2e03b4652860b1f11039e02980f1005e185c30580e703062ab42f0853912722adc0e082b10dba1c5439a8d7321a603ec54d40e7805e2ab4305805301e2119c2f690d514fe108c0748a9a80a727cc078860b21aa00bc04882dd0c2e180c08a8a130f8a4a040738191110e050421385e1141e014c652414182923c3a08ac2dd012200bc078860b022a293421892811129045630590d50292182c94080e703223c3a078c09105ba2bd40178091148604545e580f30c16435423680f10282070415886dd0d1e2ccc0b4c431242905064988947214649e4218816881e3182c0a0843101e224c4851927902d31b5c09589648283182c86a90a5165d03c6218805101e204a42bd8aa2822b182c0488a432502435443888bf022a4294472411591420a8429981c11b6e239a078c60b214903a630586170c22180c1ff8ca50bc203a40768353253e4252074c60b2502185c308860307fe32942f080f1007e14446a8924a80bb185c30886030915014e01f81a106a61bb2004c11501d201740048053028210bc6f8853505ba25120a0c11501d2002402e8053005e024416e8af10292050429a89408283202c5788d6b06ae174c30b86110c1605040b48211159a10d427788b284230a8430590a303321b542ca871d0dc2112499782d683334334851416986ae341c1aa4141a2be2c0a098d2c127090456074805d00120a842f78053005e024430590a30daa1c7437081150262457c7d585950462119c0a490bd05ae1bc4224844d05c2120c2a7863517e504c6305809100a6017400480e9022a00bc29a8968822b428c36b86f90dbe1dbc36e87350d4210bc3d6921f060e434c17084830c6a329a074c05d0012014c048813101d2050408a4161866241ba0a0d0a30dae1be436e87350d420a842f786170c22180c305846d060e4afc82990bd05c2050440b8b370c6a120c25d8433194a03e445f4141866e0cc408c411580a601740988091005e3a6c8da800921461b743509053173503a6098805d00a600bc04882dd1ad605048da8ad115d60174029800921461b54370802f01220b746b582a10bde42f430b86110c063294198816115e620340748149116a045416b41618ac6157456e4155826e0c3401080e306a2) (ReplayFast.packedGroup 6 0x90c1ff833d249639141c687230221090e04b85850a42137c98081cd25ce17242e9878d04864be43944243812e161429084df2602073497385c90f1a07a61a98023136e15cc12182b7225a147a04bc58509be17243c68521012e1a4c0f483ff00823384225924a86270b0c185831283d30d4c04b858509be17243c6852103d20da4938851f056b44b416141e983d2025c29b85d3140e30c4349858509be17243c6804124961abc84440978b0a137c3c685210a0617fc04b8ebd054e0a5204bc58509be14842818569057207a42e98a0706a60d1401d80970b0a137c2e485210a0617fc2ad90f1056a356470483fb0ec232f45e042b5856a3b3496b851f241e16242ca82710e710ae63288b16812f0d4c2c284df0a42140c2ff856903d2172498885d3140e4be42ad8673225a147c15c80971ab238241fd8761197a174c50388d7117a238c46a88cd07b614c2339c5850a42137c2818569232617fc0f485c90ba6281c5ab861325e20d4c2108753096605dc7af41e98b0a1cac28081e88ca314d43398958852b137c1a1864a83d30d4c2c2872b0a4217fc26f85c90f1a2d5c0f482d5136e383a0f4c5850a42174c1a1803b006a0a542b7912d0ca216240f4827105860b046d882c52686120c39985d515a62b345d98a7a8e6738d459f891a852b1614290803f006a00ec1a184df0b921cac2ff85690ab6174c2df851f03d231043998d591c120fec5128761026a04e414a82c50bf61c0439c8ad325c62b3239cd0f11c6a32f44dc4733856a04e2395c5850a423dbc020872b039e0f3e26f83cf08291cae2c285211ede1a4c3c685850b92148426f8f6f008226dc2b98023225a1052171c42f05c51ca65038c3125e91c9e738906a8e471c8c210472582fa12ca391c17d230d090e15f8033027214241214713939210944c146fba382093a379c3ff0cdd1bc62db86bc8ddb0b1435e86eb8b6e1afa365c78d0a42453235fd2710a0503ae4db802325ea101c1c480ea8d7b4b141cd82be8ae70af41b482c285ff0bfc2b946bb8abe0df48e846ad81fa2cc2355d0b516ad1aa623a86188d4f11cc5ae458b8bde162a34fd2f126d51a4609b813b006245e2346c18926b119f620084770d5919ce234846f129d19c605180a7096519be2e585bb0c021072335c5cb0be610042dd465b9f0a065232cd3910045192e2e584032495191e01582508c6303cc7454039849600e4127462d8b9610749c88ea90a12492a298c5cd08c2121c4d243e5a7060d1a07ac0f507c912961a882e48897384420a43ef87de14c405a4273894a09cc225462b9ad20f4484f41878bde47d2006c18700191466708851e83a7119c0e9444b8c76112c1f785188c4b09bc13887a48c430aa415f45b1988633444d145818b0215fc05a44e985ee13a22c7c2e7161516362f485eb1801162e2f58ab48b0b174c17285d32749041e07081068aab11c42398b148a9b10b46bc449f88fa1352242c483027e417222cc6431c3911462388467163d112e2538e9480b3112c02c82cb103a2d144638a17090a03cc16382f71c621dfc2908a7f05ba267c0e1849e80b31164228844b0a9a285c40e8b45090a170422385fb0dbe1b2c3ba86e105ee13a453f82dd133e01645a7454d968a121422c8b530a9a285a274c2c50efd121622584e905ba12122a6c8c7109a38ac2a64553a4ea18ca299c73b0e9a1552242c44b0c7a11642f8855b02a21212228c46d08ce2cf42288b328a334e8405a444b95a2112c31c9281088e14cc53f8b45167a231c50b846d054203cc277c4ed2179112e5a285c10a3214cc2a98a7f167a112c4848b328897207422c844702924e14277848308fe121458e877d218a1a843918e47073a112a277c5cb09de04c228cc533168a2d4c59e88c708660b9428c455388da119c4848b2c8a33116427685dd0eca1d3c2e08447248a4cfc2368b2d095630f41bd8b3b06ea0b8426c92910aa512162428519163115ee6d18f4502423b522b9c4a70c6909ce17e82728a9b2cf421988c68a9715cc1254549835644ba299ce2b08b114c60c584d48a4b0324046451b88fa08de2508236898f11e483e43c598ca128431d84c7078a342228cc563163913b62ae8b4e89d315944cf449581e63cba22cc90909290bee6d582fa8117022c22c44d38ada4282265ccbd0b2a483a261c4ab1ad112b62b68cc285f711d417d44a384364de413a8632893f13b426c8b4e89370b2c4634495964e29fc5998289142d08de11b8c648913173c49944858ac62d12223c5e9088e2d5222ac5450a05111e484844688a311dc200849d0c763be424d8c3d18b2132a226c49d19ad111e2f68b32887312ac8bd441583ce147a208c5910b361962205c1ed18710fde6448f471b5e07bc7a743e38a7e4cea1eace6f1b22047c6c043cb8bda4c5a1dfc4d707510ef66388e1a877311ec26543a583f237121cfc275139900f62e58c8f083200f21cdc4e1034a140a1cac39d08790e4e8e18248870700c40324329938e2602186c5511fe90bb603b910885d3190c26742e585ca4aa45a2853512d90b965a9937112ed0b8e5fa9155174d0a1e6698033006a0d94143806500ce029c09782d706a90b6e20e860127810b5e16a8ca51eba184c7b7834685ab0d241a285691edd0a1e01a836500ca0d9401a93ab0142029c4db8355057a079c28d82868067)))) (q (q (ReplayFast.packedGroup 6 0x5421edc3db17191cfe96182be8d671acc10142e3a2aa0b8c59344519a1a10d4228449d9f361cfa226c47308ce269a17fc47308ce2b5a045c2ff08ea12742268ee30115201e23884671459201639e90e09007173c2e686ca8b3317643b287670e7a16623ffc07900ea356a2cfc59f08251ff603c807504a11fee9bc839f0c651fde3cd88208fe3377c6f285511b951fa62b089848fcb1c3c21f82528fc3119c52147ad8bd61eb23eec5eb0b7e463a3eac5eb12651f363c088c68f9303cc15881f902511f1626f8ebc8f8307cc7aa47bd88da49123d8c5eb24891ebe4858943037a25ea08ac115045a237a3d6c56115c9050e26f81428f5317147cd462584da1892283c5910a0d1a36321868c8f4f01645a442ff8c760bfa3d2c6030bfe1e761298c3704a1096612c8c908f2f17bc6c94579884a15e22ccc5c10b311e461368d328a0f17d4283478f8bde37520a0c1411341136e26d84ea828326640a0842f1361104600492450822495a3c4c773248910662dd841926151e1641092448f0710a421a88e285c7174c1714781885210d446f454d8b3617ac952854d12011df62338bce8ee700242f785910b3617ac54c854d114d1d7e0049244898317bc2f584c118ea01fc54544af8ed212bc97f40f58b7e03d49a54759a4ae10945e447578c0e182c1254755a1ee2eea27cc47309f11d0e32191b28e7f119c5ac43e987d20d441b4473b88e211cc50e473988e211cc5af472788e21c9a09ec18902791cce238846d174d1cae94c8a4c8e532ebc7038be28e4f11cc5b046fb9492109451846f7a3462f8a353c4710d4d1bb65dc842d11f91b4e2f592a5084a2fca365cbb9084a2fba35ed1e914651abe4d7846b139d19f6238847316c918be239846d129d18b62b08c008c4f11c4395444b88ea112a2eac6fb0495163e063824e8b1311cc58e45858cfa32d229ac535132e157c4ce45358ac2159c58d453188e6119c5b6452b9c5625e228cc435085e23d227cc46716d1133e2e485691b49132e20784ca841732a4250820b25fd103e2cd840e8993065496344c18bde17ac4c5444b8b6a12747ac844c882b34d4298426389820c9a0c5d31903160b74193401384662982004c0090026491c493401386a24924004c58500120cdc20a800900260d3413183699952319417e858684c7105413183690a56162220ac35100110ae6603855f1705090e20390da8013090c00985f10b0a17243c6800907fe07a627182948013002492a844b03d1002600985850f1a148495584a10012108411b8613195900262e485691b4a002416f41e98b0a07a426f852105724c040e683448573105415c8b87241e165465e86d312b206ec4da44158bd64bf422341e98f1a004c2c292550b9217c426f8b570a420d043658e45136e008c0dc86af24d20d4c9738415034e469c1619081259e1b4c0f48b891e3a3fa42218fee889745544d9440393e6299c2c78a08879f15ac757432da3260cb21cdc8ff0ac221fa11fd3a725262e9a04bca2714c20df45214013812e08fc00942b588061c9a11fc47b0b0a17243c68521066e0ffc9c18243067a137c722924b071a044411f862d056e146211fc78d0a42316c9c2862f082907a60f48535169e29fc103899e83d3458448b4013812e004c29581e9176e30342f482430a56296c2c285bf1fae2f541fe8333170608fc15a848320ae301a15ac78d0a4210842038284847f275c0dd856703b907a600985350b0a07a411f856b056a14d41a88b27118e2d544cf842d01ee483211fc0130a6a08fc15ac351142d08fe2c2852109be004c0f4853506a22c9c4638b55085a03dc2e6823e83d3004c29a80970b0a16fc1a88b271fae2ccc1fe81e90c0e184c2b48b4f163a415c24183531a1107a626f85c90f1a14847b78041056a4b9c0f44013879e249c4ac801310ea10b407b85831abe0424765423fa40e140a009c013047e13ec2c2423f80261614280844b0b0a17247048013079e090c04b89270b7e1e3429086bd00820ccc162894512e61d8499b84c901d64b9c1cd872905861754170830718f21bdc5b89043047d132699b8e090ec206e42df80ed025a0ac426486d50dbe410c2fd8b710b9a08fc17092c7098b0b0c5ab86ae847f357c3134157864a133c0ab84d48027161429083cf0486025c2258927002615ac98080090d7a16bc84282c506ca120c4a28733026a13042628d2280270f3c12180970896249c2c2801309f217fc2e485bb083e184c303823e813f2d5c7bc40138e72025c1218fd70b0a14841998973266e1e3428186ed210a315c4a284830e66027c09f89590026258a399c0ed0e651ce6121833b0b091cce4bc8f831271112e1e782430b0a1e341538b90879f0d44225924922a2256215ac52109be010493881cf073610541e782b48e531ca48a8872b88e6252a394d0f10ee6254c4ae8e2312351c8e7b786130c0e0d8426a444b929210a44ac4097812e090c2c283370895098e391826312d11c8e295867397d610945db465189f64bd22c4d151176d112e04b83690a562fac52d8e07176d0da622583688ae70294342453183d609b4125436986d22562225c44b0a562edc2348bea8a3f173c4ec444b92d211a44ac43fba07e245a1b4c9692392249a121c243129214ac5a542438a6a14a44b8409786a2025c2c2852109be4c040e685c90f1a) (ReplayFast.packedGroup 6 0x13f6000889f001213f4117c32d0f0634ac117855489fb190c162820d0312185c34884d4882f15ac14988590522094418b854503690c2e0db8294813f0b14018400180020c2c04f82930d0a216427e83178ad60b74128807909be17241a189b71c1a470c335838d1f0a34b420b831689fb027c2b582dd00020a4c34282510522498410d41378ec204ce92280cf85a222d4009409f8616137c0008217036e04dc2f88d3d052a000418581370a4a427c17c84df042e002469e82992736033c04f92110445027e2f885c9058a027c09944c189be17241ff8c5b0c020e961a1924a826f04dc18584df0002085c0db8d3d1cf630c414a40d79a2a035c3464137a5ae2e1c00481a08063062409b803102750c2e09880010ba60c2c2b582dd05220a342a281b504a1088e0848ff11f4a39ac764822310f50c6e96b88708633427c138927486172e1c00085250012174c2a284c103431c9c9224161a5f202ee1a184df136e19ac1c68f8f052a08640db40018176137c2e480010ad60b7412582531bce1a1401d8e05019605844db8f69032b19ac9ad86712709058693085728003065405d84df02c218f444381b70be200045c38009052a1e6c7208784832b0584715800082c3002496b8195170e05820cac0bb0342190c0008e4906064be4185860303290c2e96b84df001208640db82950f362e1c6f5924486070624348868c834302ec96b8001170e068410c84df036e17fc0048e4909fa0a54002879b11050686162847b09be0d0c97c830306160c6c0d043038c86172430c86a9071a3e3a0d0c2c50c860c9c30181a1003a209a000c0bb00020c0c17b909f023a22fc7b74303970e002496b886f0012190c96b8b87215e0c649858137000302ec5c383030012174c162851f0c7a0bdc84f8887255647143b983a50c2a0c9c3a58000874b3dbc28a8e4925f20e9228fc2c5170e147c8e2838e836f0a9c0db4219a1f6310410c81b30585147e32192d7058a2e1c00490af0633232c18c867d071d003e8e1930125ce4b2c007444d8a8a4c0205dc13101750cae1ff9186851b00ec1a240bb8ba602ec0e4c56b05ba092c2a292e70ae5067617b8552829f04e401a8d2e8177174c0a791c5017615140ce8b870012181c30a811d06560bdc87d874b25ae0014881851f0e0906763788502817700242e982c50212151408a8ec88003042400484e71c6a21ec0008e9d1d563ac4016819d04ae02ec14686d10d9e1a948b981c91be233720a7d261029e15ac16e8573049508361628458829f392485792610c8600240a7861309fa083410c8005089a4aac3b08870919711d4106414fa55642bc2e985450a0632b40a787611c9249840048219063200144f1414f88ea053a2b0c189058a0c8209bc189026d0c662e68e670eca1c442b04317862e0c6415d48c3940e4c2c1628138917f145416048bd8ace278a268ccc51a561d944c1897d10261b5c986420da5be134410647238a761c8a230c8bd08d611844d348bb8eca1c4445d43cb92fa290c1e58a26917b26ec1e589a89177494c51b47d58faa298245ac0fd1d0e43d42eb48b3885234ac50d48b181fa017a457c371027505860b092449033033c129454b9032152a456ca4d085e285a109c95b0425099e133905a915721640668136914f117c4e291c49087210c21484468a97117c11b440f881e1cda0f2cd3503ca152a452c8390afa029410d45739c1a15cc10d47cd920a10b45e047818f9a1e042168b2683c328940f04739970e0e3a2b0c7390ac2260c80a89a70abe26fa3c1c783165610b446540f5885a03d244fc5350852260a354c6430d51224621490149027227c4c6427d84fa25da0f0c1e124892046409897283c312240f0478980f201d405080ab1acd1d4e00f84e487cf0f9c4488695093d0e3e0048788829f4d1c3a9814f01620e3a1d2ce35074a2042451c87307f2259a13ec27d162114ce2998f7091432b7c587837d15ed12360d5848c9127224c944489f8ace2a3244dc89b12d9128e2f88d2d09450be631e82f9261d227618785529137158c4a84899922e159c4a848979fa63e9497281ed1942403a449c46108d62532090cedf024236ea2b0c9830ace158480a8b6a91230f9c843488d981e157460146758b823252324c6490cea1352445c5ef0bd62b0a444d39309c9221e1cc90fb0c6505e650392cc82a7054c0bc817b0c691b363668420910b2f942b18b768e7316fc38285d7093b1ce4238849d0ec9220e226924490e32e1c922486fa38a4912436c4891a561bb22bac593102911462ba814c847b11444f0418d847a063426a4869978245245dd483b9076300a426d3af275a2d1a421c5e90bda2e7a41dc563171920e6651824a905b11c42338b9c90571eec1038800903f23442b188f88d5317cc354481b88ce11b45b348158b824622369c5e90da5024604889d10ace2df2228c565180500c601890768787151c1e1430d861a38ea1e1c2e514f1035e06b83c307e908be2148451102901fe03f822e902f4b2c9c548159a561e0a409c55d12d9204648887bd123120367de81211dc11fc6694817f017239421d2c3a51e2a36e40f98f90874b3ecc1d28f7e8fcf00fc1a447b5903620543f387b51842205a186c30d03e61fc2186cfd9061a3fe2405c0a5015e063a0cac1950645024e06b809290130cf41f841518ad2)) (q (ReplayFast.packedGroup 6 0x3142e484df068604dc2b58789071a26dc1a793010f8a00ac08887e5208a142461382b70b4e1a1489440c5801e02ec2b5834f00564984146879c8177003c062833700020a5c05d81b5032a05847158798832b031419b80bb00122e1c0db9037032906de00781a1018906d600784df018a0cdc05d85f1036a08640db81a1206e00045c380090b7e0a5405088591c5620843268933216e165c37a87b5026a10bc07682ad0f9d06d60da903700122e1c2989244832b17743b286d70ece38ac0ca41b5801e137c0628219036e1e6c26041a18b9217cc3cd840103d102ee0078001052e0314004938506060d4c24180bb0a62068205dc4b30ce202a442c80ba83434b5c5c389330b2a16fc6558e3701da017c5309057144d04de2f9879b0802492a067c46f0852033a06bc8bd135d0316007800906a22e1c06280d705c6128463283c50842184c2898cac81af035c19682e281af2e1c421808d0b2e173433e8bc11a6e22ca062c5dd0eca1c4406b91c50996031492240d781ae04dc22f83c4832b16fc92292d1143e118495b8892830b079420a4155806e229209ec3370261003e00783370262003a067c5bf019e1d942eb859124b9033e388840e818b17bc2f58a98801f003c2e980c5019e17c401589090902348c0aa8e8d005615ac19d8839136e470c16182fd06c606d2067c0cf018a1b4c8e288030012061449940c5827a0cb400480c5030b0b4415c80090b9e17643b287110dae004c2fc919a82ab15ac0a18454819f003c015856b001217240c288a7019e05520c2c0d7019f17e40674137865a04da007c00f0012242409e91c5170e05543ac91c51266173c35e88b1176d05564848136827b18ec6838368826f10449228a4101fa495a007c009026e2e1c007413780122e1c09b413b85ce2af209bc32d018b1d8404685cd0b9e19f452f88b1177102362df85d9093a24ca007d1c5001e200c3698932801f2e1c147870514c622d4952400180020d4400780c505ea0bdc0468320801f003c06282f7011a002409d81370bba17342e78b850eca30243d48a5e801f0314000800f062a0c3c0aa4137a38a04da007c00f027a023411f41418b6a16bc1c5413d858a03141798001027a15ac16e82530496381445781b4827b031417b808d001e200c8e292d700121c4c499400f818a0bdc004813d058a031417b808d238a0004004831b0ad60b74129824b1c0a22bc00740c580020cdc0008351028202340008009018a0654261862b213e18f48e28553099a202c19382dd0ee61c4c0f040c5811a050406286d3238a00240c24141811a4714000814103420d3c2ad838e8343050404681a10c7a427c31591c5099a161c405832705ba1ce20d0c141001204f609e82d122a2004a09ec13d0b2206820cad09f0c7a0b1493a80ab04f60aec31082a71cad050604691c500020024062853b069e35bc2ad9244818b03140004133970e1cda062c2c50582435c92f81eb055202ac72b408d80020cdc0008351018a0bdc0468009026604ee96b81410e4e21b2099c0930001031600083370002031409984df0a764c04391831d01a6189414c40c58c8604cc18c8001011a031400485c9027615ac16e86a90e4e1d840c2c86d02830b44009842d022a06c48af89048277000404680c500121c9c96b8b87027504ce9558643030a02342b08b8700121c9c099413b89a2122437641339a561f32046c001066e04cc2b58001069e002404682f725ae04ec2e782b9034104ee3938137a5ae033c382408d800204cc2b5834f011a0a44321855302660b74321856b0b921aa41c681111a46117c004813682670234000800902660bdc18a92d7170e1c9c88187050b2a173c3918bb90d5a297a099c08d0a4a000400480c5170e085c111853b0346133484f80d7a5ae0682062c643058a062419286170e860dbc09d408d8c86000400485c9018a0bdc6b4808d0ad60b7413190a0811b0bdc2b0909f011a14ec72483990445023617b85610212022c84f861b0c86154c4438153014a09ec0468e3510f63aac7588e9d1d7e3a0475281ed0bcd0316321800901ae15ac16e8253018a30c4691845f25ae04ca09ec7270342440c2a640d780120cb43b08b870341024e162818902a90006049862b213e0bdc00085d301ae04f40a084cd032a0a4c3428859062d0656315909f099a137c31e85f11a7a221c185414181260bdc31e8141030b15ac16e818504a505062e9800101260bdc84f80d7027a147c16281310a3a0b0209eca07058a047686b93210581035e9558093823a00042e9809305261a1442c80d711860c5c09840d7823a024c14985d30d0a0b7420b8001023a024c14988590f020b1406b930b0279027e1a181e28127024c04f811d24360c82049c09f023a11ec3218d3d0126068c1dc84d51c060c5418e82c0813f000400485d3113e027c1178a06813f0004171809f023b04742e981410ad60b741258253039201e470284df06861a1406589b70329050608e8001028213f428fc79902c204c227ec141023a32ac9c18131020a00740b04141823a38540a0832186560c0e8c98584841b2724217853482830b14181411d823a00042e981410f0106167028326828315ac16e8253018a0834461411d8ba600042df84fd238a455c50390eb028229ec16282a10286354c1708321023a061428183ad1185) (q (ReplayFast.packedGroup 6 0x29fa095c46901ee109c09582ad8dae1c4415644ef96a2231c2898b3d08da18e42778b27084e02f45998a17261a1b5c261812b15a113be50b845b8542144c59e844708da03cc98390a316661b7423b84010d42057409f905d08b60f2491e84ef1689144e8568513058e2b42289d31f118e285c2898e2b0a0f141c5aa4513942e2c9c2898b551c4a0a245994513942e4c7c463850785ce125227ec7110dae13e6238919a855b0ab42d191f289d706e46e143db87b62c1226ac9c10506258a268c55f239d09660e681cb004506de2db81b68337066c12c81ed27690a461488943140606ec4c944cb86e24be2260c539260112ee020803b0f3912e603a807b075d12b600485cd1265098e2328262894306e43c7449d8b9210b223ac5c51f610ba624c847505d106ae20f81aa89130424745446188c2122443c43d587aa4b32244c28310fd118614188b8888302cc220404ba572012c091811f1b290dce0348373019a4d3a22cc01906911156622881900d1034603480d1266110b62b4904a882f23243188a18882300243bb440f9056217a1f4c8290abe21721edc96d050627421e2cf7904c90ee601582a725ce072c2b58539030a0afa0a7d2c50552053a1ccc5c9068213d4075431585ba0c542c785d4871f17cc23c84ac87170e2c65c431b83220c6a1c5d0c71ae50df6154913280630624018436f981630545ee8b8d04c6303a181c47b18b50096181802486d30b0486b82bd200e16dc28a86be86cf0684098434f867a0002192c40106490cb62458130864b17cc2e5804124650c861a189b68637160c2e1886919bd0c662e185c5146d0c5e1a089b6845729d41158b0e86174dcc2a08f9281bb0a5c17285471f2500c601880dd0d190c0e1988b78839315940e4426ba63e02b405580a900f601dc9408c6d0bfa1824314826a85ff07048c641c3850626120dec1bd228e245a0dec1bd0386249a17ec5c70d3e0b02149c29310d6070443b42f588e62e3216dcbf507b62d4a169cd2d10710ae6239881a8533047419541c98bd20722149c1c31e21047684f82f7023907260e185c103910a4627387ae851f451453042418ada0904045428d80f201d41274265915604e200bc0170691084e01a834883c7378c1098e54839319347518814836b0744062416188e228da07acbf11c0e2eea067c46708da2f2a05dce9b148628dc5268425090e12ea046c2230175022e045800d00022df2006c08b00020034004808d036a033c900805f01da03d465a927c81eb003404681b5019e0004004808b240234ac0b080f5126649142e7842f0f4e06561a88bfa81eb00242df8be30bd64e14484893309060b4c5e240cf8012022c0008cab18be03b4147408d80120034045800123f609940468a4914c217ac00481c921de10bc1a88a14811b38ac6958a58801b0034004808b00021a9c2e9808d019e1ca42f59245126622c442685cf06a22eb2067c00914c21bec3d8408d811600040ca8264801b002404580010d4e16fc0da800d065a49f404687750b261d3445881e305722eba006c0090fa228c453080cf0bd6078c50a80f5195231941f4834d0019078e6958bb5051a296207aca3101ea223a006c00d2629055601582de826f05543ce408b811606d409b8f350c5e0a4a09bc299144d022e09b808b053200048378e2b03c60a4209bc08b05320024062800120de04da15dc0090b9a342c53041379a5633143b7870108ce04dc95f8303150904de17f89fb14da480c8af408b8116471415d408b826e0aec33e808b0a950aee14c82bb001200048378f3500be03f44a542bb8012021453041378532002415d85f9026e1cea15dccc50eca1c4436b8d2b0aba29848cd8b5e857316542df84b50c76022c118837d23b2415a14cc00908e60a62149c00905250a662b182938b7e16642c985911ac10a467158a2a84cb3ca4511422384462952049cd2b04ca017a018c18901261a4401887430c2e1162147c4f900bd0a3607e805f80be16442ce8faa836706cc3fd41578be642ac89081110be20f3439285fd0c021354301826f17b60c3c0ab878d0b660afc00b906114f20d9c85685170a89098e2f586ba831702840c542158b960b6a0f0c8810429031600480c4836f407c16140c5818a00042df81e105ba098c44d81b70c5e0a34117877b12661d042c984ea851b35a424187ab09d2228a131c00104c641bc79a80c503c206dc16e8d69090629343ec84e907f22252131c0c503c20b7400092ab2402098c1468591248a214c5f284e9086623e2146c58b1265098e4428d690906214c27483f9103d08be2f789388447158c5134217885222d20f2c5cb1ed1078600081e1036e02440f28f3503d34c2448b41e5a3fa249c0488985037a02ea0f0c001036e25b400080912402295455b878f037627420e4c7d50b9e294a0dbd2ab018b00240624161a3fe2dfc2c68be90d621ef4499842f0b9e07243d340c5836e058406281e11e6a25e20f1cf3512a507862b18b8e83930d445fe41b782c2000460241b5800241ba0cac6f7032a381c8fb41959c0e2eba0b0c0c5000241bc0b0933d1e6a25420b0cb7d08e617342f4906f126504de79a86271a55031653380010ba6333c5308cc50eca16fc7cd8a268177141c2ba8932801f10bc25c40018002003c05d878909be17240628343136e3da4000800f0176) (ReplayFast.packedGroup 6 0x26c1fa4007800e38e40138fbd012a12d4086805b072e0e747dc838d1d660ed424c8fbe80b704347de835b1c36199c386865f20aa02e404a84b507be0edc1d98fc31f7201ec1288faf016e3d22003cfbd021a026c876857d01960e9c1cb8fbb1f720ecc05a8dc101820d6c059870b0e1219844c8936d00aa016c7bd8007236e08e41c28ddb24220c3205ac03f01361112022c095096a043404d80d901c23b84789804500de059c05a8e390afa032c7dd80e523221a2438680b310b23702059c0cb1f76026c2be8fbd012a12d4060835b016503961d38fb9076604341ab836506c637047e080c101661c2c38386610e06016c12a811f23f102d677080e11e26043405a835706ca0ef46e040b59dc20384789816701ca038c06c8fbd021a340c68291912132198c7a4909b1b82386c1ad835f1f763f041e0909481670e5c1d3838107bd02761ad8fbc812b02cc1b080b3012a1e341b18fc0812b3b840598fbb02d63d2405a8357021a027404a83b707ae02dc7e18faf06c60d947e08ddb1b82393432f866520aa194c128828b0dde38e20b5cfbb01663d24770816b07663ee41b1836500f602dc6ed896882d73d2405ac16b1f7e05dc7dd80b3021a026c1b18365079a3f046e0878d018202d412a8f4b049a3c4a0b5cfbb076a3ef425b80b31e923b840bf816b06ca37020b5c35702d505fe0b7810d227e065c62584911e2610ec32a416b81820ed425b8d70823f46ec0f8410f8a8e0b947e040b3807e043c6818d0506920d141cb811f1e263de401080e31dc202cc26f913a8167043414e8355258222dc7dc80b307623efc62584430d0226441c3821b1c75047e08780e11ef1043e076810d0812047c7dd8fbd02d63b840bf81a91b8203040878a13086e1c6438d913f0cc6312c70d936d2202056a087c41b023e3eec0d48dc101823ef40b58ee102fe043404d8d031a0a12dc7a48fbf02ee043c7898c4b2132198c70d936d1c723dec03a81ab18b6063a0d4c16b01360e0a0bfc09b06b60e0c6e0416b86c617947e083372749048e47c85231205047e08f809b07e5047e04d83c121e504361ac8f49021a1a0c750410d9f7a047c77040d580a2053a069c68b025102de1db83b51f863e047df409b9e92029c05180a50d2a034c71c8faf01363a8405b817f019b056478940b7824619b405180a5014e1a5471c80cd1b82009c08680d51f7602dc1ca8081035a3ee2091c09b1d42028c05280a70d2a38e40668dc104ee198470d81231f79026e06680d3021a026c7df82bf0caa3c4c0b5803f03c206a410891bf1bb5084615f80a3014a029c34a8e3900da03346e0802701a63ebc06a8fbb01363efc1da82770fe2096c12b8fb7073e3ea20f0c0a3014a029c34a8e3900da03346e0802701a63ebc06a8fbb01363efc1da8277016e3bc47bd8e190fe2089c32f825d20aa3f0c1ca8081065e3ee2086c1e11e260e8c71c81591d4200fc15f81e11e260e8c71c81591d42038c04d905d0219078615f80a31b6505fe15f85b9014a340c10e822103c1026e06a8fbb02fe027404d83b71f8648447de8ee104ce0afc2dc8277016e029c05180a50142340c6e08f490d2a345c71c8faf1bb6009c1088f0d01be08741108f1303c307847d4417f887e3704406817e887f0afc0508035136d05fe0bf8dc11e920afc13b80a70146029434a8e391c36197489f8ee118963b4c789417f814e02940508fb7074638e47a480cd1a2e3ebc12d817f02da3b820bfcdc1004e3ebc03682bf04ee02dc0bf8d211de206a467243a3818e3d221c0c3b31f710d664068dc0865f0e5c771427781aa3eec7de835b1b82099e0668f4884a334fc7f0821d04423dec13b8fa881ab03547a4414b8a16144c6d8404792f2256443a89690a3a258a005c3410ad6002c199804707561c3c6158a79029e0d6461840478c06011c0328e7b014a0cbc12740478be642ac016c1110cb60adc284400b89fe002c8e18389196e180c2f983970ad6087419987e5182e307460f80470296094c60c8f85005a0e8c1c08011185630cc0b582668297470c60f80470be608741d58235185630940f6814b204a30ca0a5ce0b12c6052c49c400b8c0617cc2b584ff04a22124005843f22420262157c2af0e8a1b7427884ef8e2a167a276c01b26d1126e0e88cf9088f111c494445b9b6225da223c44714ae48644c3444792de295c4e943b98c5a2752182c7a312c1053e50b83b9029e2d4c182808b037216242df844708b6121e2fd91ef1265116e1828b1d0abe2d3a182c14f16a620741828b2708e203f47038b3d08fa0ee411b8b55198a1d9436b871123310ee60a7800916a50c16182833d16890c160a784e700b22d4c5aa80090b9a342c5a7414f888e053c5a285c1060a0ee459e849b15a213b495043b987720c140a78b45263e231c50b80f312920c1c0e091dc8773432c568414f829e0c1628388c709de2d541658ad105ce29fa0a7c4ef16aa141c463845b25020b2c91b8ad112922d2c24385d121861e1c3c586d70e020c144cf83b9142e053c07690a314fd121e24184ef16aa182431f8b3d090e39fc599449b8936141e50b8a7f08b642b4150845b167a141c59380f7084e11a46bd45078a0e178c568450789de141a22dc4ef16aa285c16382c915a2231c53f82e708b60a8459380f724f51476213838a8a27110426644ef89de))))) (q (q (q (ReplayFast.packedGroup 6 0x14e4898052811b29842f5875e807b2954666808d029e0d4452d919f14aa00f45268ccd011a053c1a88a5b09ae173c3ec87650ed61cf43a49019144e11f411b8a67051e1432046c00f146e10a42ee87650e7a476c5304031858a00c202dc09d012900f6004800f146e10942348a6121ce1ec2007c09b144e00f4526846b011606e4004800f011a2952007c00f066e053a007c03d149a026c5138009085e17743b6873501f6003a01ec03d14aa38ac15d8a66807b016c04d87d90002137c65584ff007a17cc0048097071a359202dca5b0136289c02d8ec114aa0cdc1b3405b94b6173c057847b013616fc3ec8a4300b6000419b8a17086a14a444a85d918b61d9c0e583ca80b7026c51384650bda174c52d85cf0446016c49940af815e290c05981a1016a299c642876320861d943a7809b015e290c5138a5b016e30f46a28a60816f0dd42688a60816b00240578a430802026c22591ab00a6177409f82e10cd627cc3b2829f264902ce52a80af1486100404d8009016628242ee87650dc602d4533844b2356014c09f82e10cd64d544f940b5801202bc521809b144e413c2d089f31e3e121496940b38136088c0578a43144e0bec533847321e102be7158a670136289c232801321e1026e19e8a5508fe172c0048a6121ce026c53380af1412134c84f898513e615bc10381bd0a65026e04d8a4d18be1f840048d2a813711b404d90f0815f02bc7158a4c815f027404d8331142e0254297833d14a9027631d8a4d013a026c00485dd01fe1db204ec63b0e56242400488bb0bb9026e25a8331115902561bd85dd05c2040c3b6405b8b56299202ac47d22e9012e29b8454808b21f444781bb10e500960e88297004a0f6c4e8896d14aa06ec02d4025808a00940de804b130a48b4914404b804a011402581bd03a20a5c02a8a090386016e185835101b9015601280452611012e0f48926808b0024012c9e1052e09f40e8844701ba0094675823d2302091402282f508e20cc45df4045a3c625da012c29703a209f42238ceb01ba0c2c11e80251806011422f827d052e3e34166886314ca2c441398c150b622b1a012c1d104fa111c06e802518060a5c0e8827d088e33ac11e804591b62992014c9cb17e100161998001004e25dc1a88005066600041b280270052011419b83ec805317242f98405005201542c1850b203e012a02ac4050be612ac04a829700aa016c8b440959b6225ac02540298ade03c461684ab0c0e18dc281802909c24b0c6d84045800a0ccc0008027012a15bc0788045004e0ccc000809501e215bc00283651b62026c31982b705ee09f46e98ff703fa3e3204dc027066600040788bd9000a378431e833704fa443c2fd870106122c4204ac365012a36c4396804a812b0ccc0008027000a0a5c0d184cd213e0cdc18c836e8097012c04a8dfd03f23e9a04ac1ff03f636f202dc63d04f60bdc93a404ba02637740fe8f94808b427c14b4029852e1e443b4830f03e100160138333000200141b292e700564c042b585b709be1054022804b049603244bb80550ade03c4014829b04de0b0a02ac1f10a16052c2c18271063e2272025c23508b501162b592e700561e72002c07900ea00142b58646800b1e3403a80791a7a00143dd4029895e45a2013c0270bc2182c303864100520b842109343210a101c281805506760764161402980521784320933b066e49ac0c88109004e4cec1b08f6506ca012c47a40298bc219040148607004e0cdc2f2860b24d60adc0848421080e01541b28297008901563ff828480530cdc99d85e10c8249ac0c8810906ca00a2021d26b0229009e013841f0bc2182c2fe86070c82010a022c1151b05010e2e4833b09f616ec93887ff136d009e20f8351069a178430586090c0e0cdc32090b32676009c80b833306ca0cec2db926b008a010c259404583221ccc9a2813f020e0f5496b831b008a061465f81330df221d42308308808b0b0c8a08db110e9010e39280af1d1d00a61ea8874804f138480b40079e92001c1cb804306c23eec01380951f71001e08680b31b82010c1ab80071d4200a41b08fbb01820154333870d004e0f847dc4043808a3eec0138fb9008648447e183bb016637047de835b00b63efc25b80b680b702cc02d8f49000e026c0bb8139031d016e0228fbb004e3ee402192111f860eec25a80b31b82027405b40459dc2026c06c8e390782009c7dc804324223f0c1dd8045016a3efa022c0b31b8202e40038ea1008a0332021c0b31b82026c7e080431f763b8406c8e3900b6001c75080db01663704086892f1c3503661d58d1080873b8408680b31b823f041ae80071d4200a406080550cba44fc33083d30f1a3d2404d8ffb189605bc7898fbf079a0bb409c8042816f3d240138fb9000e3a84086802901820154333870d07be0e5c04a40b598763d2204ac39d1c0a38e202dc35f1f79010e0578fbb1b820304021809b012a3edc0b6805b016e241c9de8fa880b7043402d4095821a346c02dcddb10e9009e013805b1c71009e1ba80b3012a3efc01385771e2502ce04d8c50812b3ef47dc80071d423704014810d2762123c7dd405b874e026c342404580da001c750810d0136036c0b78ced04aa0bb47a44027800e05647504007800e02d46e04007808a02540038fbb06c242b47bc8027067a043a013c3610782) (ReplayFast.packedGroup 6 0x311c56341598b920cec0f48e45206e0ccc1c681f10be226dc97a82f705c249bc19b910f0e6643ec0ac8001248626b413e82b720b222847fa415985ee172419d81e91c8a40dc170926f066e443c399833303720d440ac89ad04fa081a0acc3370e660ccc004815900121ccc526897d0af224cc2e78a3283e317c42e481e916ae0cec72282f705c249bc0f88259052d081e3bd90590d8e08ac4ca41f185020cdc8878733066600045ec8de120b22c420f4c4fb03c313d400241d991f6149c47c41778622427496340e389da0d4c1ff810501c6323c044c17702ae205c9634087810e0224015884883a711bc0e08563055d067e8478cfa81f3346c07c4159970e03ea091c12311f5037e7a08da703fa3d6a05ccdb1008d01de6218aac80d70a0c02882030cae1ad2030cf0500ea39ac03c8ff100ee3cec00e90230cee1a048b981591d92018415b902d157e098466c8fa518923dd2030c0771e7619dc343890f0d0241548b9816701be01ec81980751cd601e47f880a100d6007c7e9825f189e225c3ad8061043a37ec0cf80b9087a0ddc8ac415980ee3cec03a81591cd507262e492f48387165c05941ad88e203f40e082b1075213bc36e41ab8be60adc98e41a98aba12b20a8c2dd001605420d1c56308d624b209cc73d038216f2087c43108562e9a086cef1008f03a40a28047058e04342f18108821b051416580e981d2245c493810f12d211b402380ed12ee4cac4ac800900be4c240d1889881d3249c02380ed021a0514493804701da043c4b4813912b203a40844139808e03b4087896908da1b74350815d027e058c39a813912a206a41d084bd090641744b18149127106a636f8927021e25a423685c5045e17ea09cc5cb028a249c087896908da11fc26989790bd204e419e881083470cf44b641459272249c0878969128a011c076814521461b74350921f027e4c1c4b1927912f225cc2639336828b043c4b4892708da011c0769165127103a699582cb12ed011e02380e9196a258a074c0e912ee24e4493814902e621d48659281128a18e454b897881d3043c074862f1272011c4938969028a10bc0a783370116226c2504145821e18bc49380090bde49142ee889b0eca13ac00040e99eba011e493804712ee043c4b48e0712b1011e0d482cb028a06a432081a312f2043c3998959124e25a443a80f7084e009c2f090d512da14844b884d701d207244a88917071e011a0d4c1a312f22564493894501fa49e449c41a392b2249c08789690c72432c4a2812b16a221d20a2c927028a25640878969029e108c07e82c91d750516087814f028a432c0c8414590ea256449380f7021e05144b44197859209aa0c5c46f082504ce32181328313137c260418588c64ba20bfc03d14c905e63fb873282ef0f1c1bc909682df046c0bc416b8c860fba0a5c3710fc905062d481408267028c0c5410f9fae04cc4ac810f0a5504ce493810f12f218ec4b18939023f03f41fe814903a64cbc92d410f92c6043c4a2893902920b9c493925b01da03f46558958821f249c0a5810f10ea062408f813312b238ac174897912c6119c09c410fa196043a099c1330ba6043c238887503120ba44b1814b023e03f40b5813912f105ae65482eb1271052e408816b0296026c1fd416b88fa4ce20a5c97307f6002c99b41398b8a1cdc3b280e50267432c4bb411f8bd217b44bc82fb12c5043e4bb892701e600240878969086637c449c410f92ee043c3b28cc50bb208244bc410f924e1b5c086d0a31271041e19e8024820703cc90f40ff8c1217f419640fb8b7e121a072c009198903863998217174d03762e48f2481b709fc4bc40d988c221d2066c1c1050623c435940c9982a0b9c58840c1859a1cfa006c397001902f655092448177172c29c84df0bc217f41d240278a7e009a05bc8eb173a10ac59a40b5907a1f4c41287f308ca1e3a04ec473012b159c32640458526011202dcb0f160e465c042405388e222d201ec00914c200f44f9800f146e014c521846307fa0254119809d0292016c2ec87650dc61c7c34c84490a9e120c92082d880b71fa401e89f300a6290c0078a370fb20824526805b005602f42748894812b00f40078a3700a6290c23185ed248a24cc104872a807b003c51b80531486118c2f68a67007a29843f484ac807b299c0078a37007a0a3c04a8429012f0d440a7403d94ce002466287632086014c5219389149a00ac05b8a6700a610441708111007a025c05a409580a6003c45d8c84807b00f42e48095085a190c20140b786ea02d653385cd13e6014c521800f146e052434c87210ece02ce00485d880b7003c39580090bba1db439a8a09149a014c11980bb00b6299a057d3770ec9026e2e483ce80a7026c53085eb00a6004c004800f146e289c237872b2489026e53085eb00a6004c004800f146e289c2378d2b126608245334095807a003c51b8429011b0ccc0a74053801e014c7eb872a80a700245308479007a17240078161011a1fa40298a4d0136299c04e84d3012a282204dc053149a003c4f980090bba1d940b0876f0e021a7423c803d146e1f642e692bf14120d044db809b05c2456c24189c324be04fc08a815c8137002453085f3007a1b942028d5880a7298400789f3001217740b0808d0fd21dbc3808479007a15a42f985c91d5e2824029833514cd)) (q (ReplayFast.packedGroup 6 0x1ae475e81af058a04b403e82c30c0e0b849ac8b7918f2016a010c01100064e141e680b9009e00ac1ff939326ae09a462d8e7100464b043098215007600d416182531a3604d2008c003009e0ffc198856d0cf20cfc008812f050e0afa00fc01f00ea1d4c3d285ba8007000c002808900060014198802b07fe172c309860100c5001619880b9009e00ac1ff85cb194a1bcc3098601067200143fe8e0f00f9000e00180b90106013c1ff85cb25f200841e193c08043000c05d804525f2141405c80830056013c01b8cab07fe172c010847f0ada0cfc3fe80c10a12188482440c18ada0f0c1894021818a0d1c01d83f105ca0b6c0108fcf1f42402c0cd8e64808b02ec00180371956020c022847f0322022c16b8035059a3d7c20b8f6106be36a2022c3ff006e1072001c0b90106150c01b83ff0cf202e40418003008a00ac2ff845514f1011605c804f11123af201bc0b9006e15b4309898e806f00ac022801b006e1e72022c02b008a004601587fd0172013c1ff842109060f349608347018217f42f885f302ae4b1c008824b04ea1c940be83e681830ffc2e5802d209100fe01f808680c7018c09b40bb8172020c2a340b9866e013c05c81431d7902e630083370b5e002c2f985f10bfa013c1ff86f3071a044486e83530842055c04cc7250c9244a2032c50919020192041c083066e02642fe90a521b90266041804f07fe024e6ac813c8107432c02783ff0b96020c0499281032e0b2415f85fd035e316a049c083194a02269c88087805a0412041c04f00560ffc2e586130c12180423f85e11d7a144403ec4e5091a018e00d82d2809f013c15382a900c601d40114063809e0aa4153802b00c632ac0828303014202ac018928a80c7013c15382a9004601f415382a900c609a43cd80ab01520284015832b06a2379c14d863d033901f615482a70b6600ac2b5809f066e1e74054878d0f3613fc03087ff219601f4162829880fb1e6442387a1100205cc3ed4063805611fc2b68659067a355c3ce404f854e00ac9c88613097501166f9881900c50086062882305b60fc47d08df71f9e07bc023401d837a2742002c365003a00142038421005a0df400c835106c20d8c022860d0b96171c3078e4f0aee0ebc0108841026a02ea010c60f0c1a0df42bb83af0c0a171c2e58083009e01f47eb873321fa04d41ea889502462e040498020809f24240a9404586a20074016837d07121aaa010c19103263a5a00ec02d008a0064010801d0b9207840754045805a006400e80210b920222002c04f005a0df4203842102f60e241a8834d06c20d941b1807d089e3f5c2618453000a0bcc3c98045010e13ec2e48b56810f008472781d70ada020c7f2404585e600840f58621061e02e2002c02d06fa101c210835100fa3f5c1b1836505520064010925f058607ac69a80a5101609b41ea8047000a423c0ec808711e601147a34005805a006400e80210b920014044c4fb01d5013e016837d07120aa419b8ebd06a242d2016c407055200740108089005a0d441a6836506c60264027933b0182190c0848331066e106c324908f02d6031417982c30476111c9b98fa50242240a060c02d06c6026499d8351011202ee154802101823a7a04cc02d003200840448099048e042204cc02d06c60d941a880890212172c19b80bb0d5614240bb8098817700841a8819101764b0c0bc40bb8b96064404c8b57080e0d4415482c3057a06dc1668d350bc21d5c02380df07b603640de857a805b038c20382a90032007401086cd04864eac0168157017500b60718243003a006401086cd079a4eac0ac808902120aa401692cb05ee423c3498501067a0d9c3e2802b062a449c39285fd01964d620acc40705524b1c05dcd590cfd00b604480e3048600649d58109080e00b46f98159003a423c05d82cc805b038c04481090356006412182a923260d1c3e28537005906ae00c8021067a0752071c08900320074010806701c61f9c36683cd035617fc3018157258e0de496580391f1d06ae15485cb080e04c49e082c32126006403380b918c605e61fb804682b3101c15486210a124f02071c5c90112006403382a9003a0084084833d0d9a04c40a191930832038c98081571f1d022600c801d004239c41088179215e11640ac81ab025e022436641ab880e0aa40108cef040d056600c801d00420564005869282f3101c1548019003a0084210834d06c205e40d586210586423c30f812d09f60724704918320da1c920d5c17906ca085c2e484fb16ae06ac2844217804200640ea817986c649ac1a8821102f204b400293731e8d0846010801d1ce200640dc8211025e0b24162812d0d9a02241a88363000a085c0a281b907ed085e0dc8019004207ac69a80a504da021c1c9802481130f3420382a90032008422c824327560b540448d58842306e40bc42079ab24b120bcc2a90c420064010801d1ce21b341e69333258a0d4416a41598b92194205ac33324de056422e886307d20d440bc87ef0f1a00040dc89330b9e02d203bc077149907c692c91eb073507a63158d690c7a17c42e482dd263215ac12784e9064e031c83441598be2172419d89b702b207a427d84c483d30d8c002415983e217c42e481e906764bd472282e124de0cdc8878733066640dc0ac802b0ad6072c1258001040a37843ba86e114ca) (q (ReplayFast.packedGroup 6 0x379c6ab82410ff9028605086170c2a48b4261861b01c60d5c02e85ed0b7e06d405e84b9001e0cc41f580ea817b06d4916863d0c6615fc261861b01c60d5c02e85ed0b7e082c19887330e6e1d9406c40a1a45a18f4319857f014206d4261861b01c60d5c02e85ed04160cc401e84c3001e13a43b2823f022a1b5c85180bc81d71ccc8b740a181d618f40508d3d058a0c9c955818e81d718f41918d3d0efd01166b482f70c7a13a4022832681c74aac9b28059098618f417b8d69213e120c0a9872d05860b040d982c50a32002455f8aad07f222a205ec0090179037e4be8c431025035e399847481871f046d440b38012031204dc5ed192d026606183b50131025e85e85a3166102565c380c4807711f4005809a8043003c3b280090b7e1cdc69592d4801f002405985cf198a037c00180211c56003c4ec8a5f261204f45fe400f81be00847158003001233144f1803b01be00847158009198a003c9848c048077037c0108e2b0012331419e834f034206e45ef80df004238ac0018009198a119c01d898901ae031201dc0df004238ac00780b30b22002466285bf007602545c74021801233140718bf7004200242ee842f012d008607180df000600242ee80b30b9e33144ec8bef004210bc5fe83371699038e07580e301be000c55680b30b7e165426182311ad2120c014879681d7038c06f800300121774217814f016a0cc40da40e381be003c00485dd01be038c1a781b9016a0cf400189090572083406240e381be000c01140df81be038c00485dd06a20b8a072c2ff1775038e07180b3041202cc2e780090ce6177206fc0df01c702cc2e78009198a303400485dd198a0d445e08429029d036600485dd0166173c66285d301b2038c06c8009198a03947eb8bdf08c62f02072c0d90012331491c803d016616442df864d216e036400480b30b2e33142e989e3246a03a206cc0b30412036400485dd0ba60b8c05a802481bf082405940d981be036400485dd0166173c66285d3003e038e56983510d95037e06c8009047e177206cc0310012331495587cd0bb9034e82292c68197172c659403ba16e1d9c01d40c581f616442ce9184818310bc5d340bba19602ec2db844c817715ac16e87fd0b6e4c0431e85ad0b6616e40c4814b05ee35a415482a7062e13a414a84a30002240c085824b03d24e6c253816e806f00dc33d4099806e444a00ac0370029021e01b875c80e34e0c043406f8382158c0e985a10b4613c48b1818a80970dcc30b804a80d7432c57a8bdf148618e44b1806f138206ec03888e900ba4a1c035406f948601c4474805d12c601440378003173610ac046c0f700da034a038cb5117bd01be0678471173638ac5ef405d97be01bc5ee814f00e2290c5b78bd524de2f4c4b18845154e017428d811880e301c49378bd280e3432c5e5808d17362bd431c80711485023685985211486258c0e08af509ce0cc40018b6d052e074426a8ceb034501c683f812b059223a2037c07100dd02267038b9a80e335a4004848325562f2c1fc801f11d101be0448a43154e053c0388e3700de02645e9808d1485026600081b9017501be71b8119000206e419b800900dd01c65538a430132046400081b900e202ee62186df0ede02ca04ccb6d179611ac3c781b900022f4c046cf35028902260468a43154e020c150800900062e6c70380fd0565020e0048a4313824c245e9407d80de0cf403e406f8bb21d9436b8c4300de2a4a03ec0090bb21d9436b8c43154a1ea4542407385de022a038ce37016901be07e8e07056208c469c406d81ee0ab2017c02f0a81016e215814e808b202c327403b83860aaa01bc045007600dc07280b304122192022c047007600dc425904106fe053c1a8885680771fe43b286e3215200f401bc037101e011401d87b8808b01143eb81bb008d01163eb8045009f0a0c023404590c201b403882290d8a1b2485b86a105621b04079807d25021e7a01dc00300de01cc022869b0e3a1b8401d86990f8e42a43f5403b80761f2c85487ec808b20cc037806d12c21f5a01dc08300761f7c01d8861006e38943e18a4d0d821a8437f8913087100ee041886500763894556800310c218e401d80370fc61fac095805a8077020c04c8045007632d4076804e8077389452692030075011604c806f00da01147128a4d01122e9a022c08300de01b441b80450dd21a844b087de808b020c02240998106218403780710d821a6c37090a905b20b8421c87de81130c14854408390b600dc041808900de01c43df8caf0f85022604190a90ff1020e03980710dce1d442ab855910ae1f5c3fc885110c201bc038856b269a06e488c407d8c7e212a031c10f029d016e9408794809f00ec3ef4045a1521f7a01dcc9b215100de8658860806b145480340238ba60092010c5d300124c240bf401f858a0472008c29f217a05fa001c3ff009e02e40018005002216bc3b8866e8023000c2e580b907fe1522002c003017200ac9c283cd000a00442ff85fd0be217cc0ab92c70e4a0de4146912902fa0f941f383ab022e127a008c3ff0b961522002d385079a000c05c804f07fe172c1988351091a17f42f885af0be618040ab92c7013219ba001c0b9010600841a893730106000c008808b07fe00841a8888b000a172c02780b9003e39c41b2836106c620ec015918114f2) (ReplayFast.packedGroup 6 0xcf400a8053001a022c0e681cb108a0ad44744015867a022c0dc800f0eca1d9c36b82ab0b3a16fc4e0809d16d9001603985d3004a003400288e4801b290c079800d00ba01cc57a9279154d003600c8bdd007203cc02984b5046210d400a804d0e8e12a48b685db260642ec0dc87650eda0a8c152800d0d3a1b5c34787c9024a071c0b6849302b501360398af4802b10d402984b5046200e4079852f001e06643b2876d0e7a1a7436b88f11ec61a3c077938d037207140068127025204940268057002a136c2fc816302ba02040b384510cd1015e3368697087a056c0b3814c8073015c01c80ed1956014a01cc053096a00645228231086a176c3b6868f007204a202bc0190236014c25a807302ca015c4ff8a45100e08c421a80170bb62f7c3b2876d21161a74347815d024a059c27b405780ae10d400b8bdf190a1d943888d011735015e08d816500320d5c05b882d173a35ec03680571a020a943458717024a1a8c0ae8167092501ae27e8b9a80a301c4655401980a6006408d807100a632ac00cc0470236042452180f300a618fc1ab8051003210ac5cd40199b1a37cc033806924e60344433801901464e1a029cbcb1486033c553805317ba381c5cd806b03720d3c001808280d7310c36f876f001d014e5218aa7054201cc57a85c5206e01ac95f82e700a649e437c86d90ab603b407e86e3037205545cd92bb040a08947ae89c102320d0c41c4073948601cc8658bdd001e1d9436b89c101d24adc5534073800601cc8658bdd1796290c76b8b9b006247ac4744073a1962f7401e84b521962f740198073019e0082039d0cb17ba00cc5ef800f0eca17e4039800300f601f455289bf030e2f4203ec5f90bd206a44de407ba1962f740198bdf0b9a002403e807983720d3a039d0cb01122f7202fc06d0e610106826906a80730144491403580720d9401a4039806a17242e58212806b171c074807300f600d402f81ff03e6344c2e580be806b010430680350c221724039807b03a200e400d8cff00f228d469d4041810e069c020861e810f171c03980e900f701ec0438c3503e6338a043c1f9081501ee01a8c3f19d207bc67f4073806a172430885c70c1a01ec2a093731a6a314c69d808700e633e412581f9122d01ce01a85c90c2218340d28072810f172410e81d1006a34ec67c821f1a4d01ee04c807b0a2e314c02381f9010e33e204cc07b006a145c69d407b810e00d403d8c3f0b8e33a40fe80e880f702640ff807a8133011c0fd8c35010f0104089407b8b8e03a203cc03503ee07d461f40738072074202fcc4d0b92423c2e5840d20ea30a201ac03500be16b48d682be806b00d428b805f00e60c7466d85c7006a17242524073806a17242e384a51a95017e2d6805f04de1de202fd1af006a17242e38351191a0b9466d40358b92171c2a085c90b8e4dcc03d8d4b061e017c3028035096201e201ac07b00be021c6a5830f006a181498c807300f1021e2e485c7093501ee01a85c90c0a171c9b9844100f603e466d407b8b8e17249b9805f00f3171c2c180f11ae901865ff85711809017e2e580170012160c6ba85cb002e21a42e3800f0eca13f40bf40358c1e17242e385cb00f201ec05580ad0f1a350c6118d271ac6161c6a88d750aa2215442f882f14c21fd441f884f0b9e0a8401a405385ce31e201bce2b002d00d61fe8034802f003c3b286d70e2200dc00b84f914c1005e00b8053001e1d9439987dc80a7002400b805f006e00f402980b522a900de2e9817f001e1dbc380803315d60c243b587490eca1b5c0048037177605145db84dd0b9e2a6c62181ed0a1d017e01e8bb1002e00243998e0701fa2f8c87c805e80b3381c5564045a61a2ab201bc5d302fe005c02c80b5029e005c0228033001e1dbc380876d0e6a1d9436b869d00121ccc2df861b01c2381c57590d3060e2ca418484bf02e2096c1ee83d910622eec04c80370f5a1874397808705e2125c0df8149028e057a02cc35100b202840078765001201844028bba80c3003c3b28009002e0d4402c80450e6632c42fa80608143005c2e980450e66390a03ac7370bea17ac0598a6080c31ccc2e985bf0e6e157407a817e808b10a406040178066005c2e9804505be133c0124045807a38942a58009002e022c0dc80450dbe1dbc06c404581be031200bc00f0eca1b5c71285bf206e005c04581b90026152c39b40138026310c0d84017805611f42b684cf046e11f400b83eb097100d623185a480674aac019402f8ba600040179300806700cc02280a101ba130c05c8480806701141cb80b500c2003c3b586b7213e0bdc00480450c7a028416e821d02360b1486b925f09d20b0419180bb00ea076c01a8033050206e410081e280c30bdc31e84b1008a02d4050815100120b742b585c91182031c0f487fd09fe0182063c4a323863ffa050c0450986028481b82f7213e4aac05a8569067a031c1628368818f1ccc00485d3118249140f8817e805300a42129258817b10a402940a1a556130c5c39037057216fc8b7800e80e718d41e88632808b007c00787650dae0114315909f099a18f417b85532556130c30d80e306ae01742f685bf10160c9c16e8073245a4a0a039c32900ed011617b863d096218f4319857f05f2130c05082dd017a160498c8133064e0114063800300e6448c66a834a817b)))) (q (q (ReplayFast.packedGroup 6 0x8c1a0930d05121b5436e8019016a410c3508003011201648f88d1d09060b84002813f136e040c92f809480070c5c001402f813a00b605a8420803f0004399401180320172001c0b51ab100060008011000614e469840038002004400183ff0bc2181c2fe86eb012500460168011003e00040189385079a039c162833d066e0d0c13292630836019405480ac805b000400183ff012a00b419b92f900a20cf419b80c700f230ac01a84df00ae086432581cf007200bc043803303763e1a01ac0790112151406280c91bed00b61a18000802300041a1800100220cf46558045006a06441f8807900c23a42008c02d0021011602281010021011601a80010286000c65586f30642021c6ae4011a70a00d4000814301ce000c19e80ab01da011404c81e500ea17b40084045806a00049c283cd00060cf404780450166055c05d81110992411442c4045806a00040a183ff009a0a7c02280ed01560cf4001809f0f6e42f401c4035866e000600180350c12117c05b847f00021784290806b012206f42f684f280d700d423d8001219618249408191000618041ff80cb016e17b423f845f052e02441ed8f41199248bc1484035994a000401f80af250249ac1b180348003000c0358077002602ac040800080cb25fc03280708193035402340bb879202ea040c4d9010219d2063c3371011031605f8046818304fc00240bf8a5a053a05ec423029d02ee21d8390800b115c00240b98932001205bc477000902d62028004816717cc002403b8be200ea057c2cb032d02b66a084b280e301c409840ab8156119c00240ab815a317c05540ad88e20082055c46d0051028608481911189027625580048137145c77840018002300a04ac0011205022e00080c88113000460540878002103a040c001254501fe000911480f3000416d40778002222a03ac001135901ae000823c80c300040c040598002327a022c0011825010600089dc807b0004446403980021f6a01bc00110c500ce00087b2805f00043dd402980022fd2012c0011829008e0008ac6804300045df401780023782009c001181d003e0308bfa8013275c1418b088003004c01280b90026000401b80248003000400b80230efa00a40048b8b0041002603a80128003005c3b0800f0eca1b5c0098023004a00241a781b900ee00cc19e80008053004c05c80248027008c00787650dae00f40098041084a0112009c013001e1d940118733002e4b5c2df8039004a1cdc168856b007a1b5c54d88351886428c0dc80ed022a0b140148f6f062e0e640f382be8053004c0128029005d01068a8803c80530b140a04013801e1d9436b85d3004a05fc0148a7300f201045754001800206e40094029802e00942e9817f001e1dbc38087650dae010401492bf00f22f02014c025011200a2020c0170046174c0bf8409041e022c02c40298ba6008c020817f00d600a48a8925880d7010403a8b868083002403580231a5601fc3998041057101fe011873300eb0cf4012406b8046003c3b286d7002e009402385bf2472036c03580950e6e0cf4399406ba472003c3b285bf000206e403a800103721abc0358b8e8077029c069402380fe009419e801700760094040923900fe011c2df808700461d9436b8737012b16742f589df246a298a011c0090bba0ccc0114087810e1d9400740878bee48e49bb8bc0810301fc01280b9002e174c01d80090666053c0bf80bd178101fe00b800f0eca00ec5c78c110f52299a035c00f0eca1b0c03f403b801217a42e6803b1fae01ac5c38531126501ae01283330076053c0128fd7000a002466287650e220cf4448800924b23b5c695403b804a020401d8001037215ac16e806b001233143b286d70bd2004c00081b9007a14c407d4081801233143b287110dae00f404085f9010e022c8289198811700248b34087804a00f40048cc50ede1c043b286d7010e00940d8833d15350206012803d001233143b787010eca1b5c0408087011302e454d408780f24afc57540818bd200240578cc48083009405c8037864a0d3a012c081006e009400b8040810300940048037245a34aa01bc46d08ce001401b808918be2f92020c00f0ece02242c685bf0772193201bc009011200dc02084711a56021a020c089176100de9168025804a000c0448086804b00246628765004a000c0448baf09fa2982012c089156e00940158089001233143b286d70ba616fc0bf80371f364c34851864316fa2ec40768040806f02246878b04806733146e48764804b00942e980331c0e05fa019c089010100960448be4802f005c01b85d30066000c0124037802e000c04d8017069e06e40458325000a00dc0048a4d08ce025204dc33d002d022e00b8003001e1d9c00b85bf0116001404d922d067a2e1a045c0170066174c192810701150266915800480f301e46214089807a003c3b280090272011a043c0171809020e07e925a8103000c5d840538ada11f4029407d9fae001203dd0b324223192039cf711996301a01ac03501fd01c601a848a80d700d4354405d806a134a02bc03509c5014e01a8eae809b00d42dd4039a4b21cda011c14f0852005c5e0401988f2001200ac40901ee035a006c431029d00160028bdd001a4c7c029400d801a23a2002ca43001e00140358764800b0014001807309ce008a002ca43000a) (ReplayFast.packedGroup 6 0x11f401d8082800f0024007800700b9002600180070012046c019400980020084003806501fa009c2828109001600b4004803680170004032805b00b1001e0008013000604240068047000e003c010801911f200745f2842700150076000800f0026008400380470212000c00c800d01fa007200cc001001a03f40138019120a008e02d80288033009c2b580150032012c60d85050012008c016c5831d95008e00285c500b600ac03e849d11a2098c47f401980323a4c05e805b11e9001e02380010046004c0034023800200b4013800d009a008407e80130212008c9588eb08047009c0488023005100b60098001001a008400780fd007a024c026810910fa004400c924e8053035400d400f8052003a002c005002900a601080fd0042011c29383be804300a400a802100a6296a014c02d005217440048bb313e5008600080150a420584010402d8006299a012c051002b004c000801500ee24140128895022a49e4454402580b20056000822d0002005403b804714ce28dc01489f3004a035402d91e1257d0096000807714ce00a417385e9063200c43998c79004e439a00dc47101190056000801b00621ccc00a800d002f109c01c838b090600b200ac031003617a40128001008e2e9c3998017002a018c0e0802717c900960008031008e2e9c399802500c6035404640258062009c87c8bf08037000400d80310e66046c03b804717822fdc213806d011a1be406a8309004e479c0ff8024803701dc01b4017812e166c2ce8d8a801f00040064009805e005c2b8852114c2011c02b861b002623fc2828043001e070400d8f6305621be436d874100e617e48378331177600d40048168803715c4530861b002623fc28280f7000221a200bc01b0ae2298400b802f0a42015c02389db01aa0a0c0dd82030d6e1bf4184401b802631aa00bc03f003601040098571008e000400b40418ae2015c1738ac08037004c0338069188a14dc411801b014a086c124403f859e15c41708a610026015c24a88fe805f00bc00085710a0a004c1478bbb11fe011c06a80f7017e4be40848d8e805f009c0174035806a00e6213805f1e5500be0008047005e15c4282861b001e2eec009828f006223fc0e080f702d23d8c21386f90e623cac01ac623060d00be023800100ca00bc05f80330026035402d92f91bf500ce0098058805f00a400080310072004c02c8065084e03dc013805d0a4e07047d28025833e3b22011c02700b5005e47f8bbb01aa005a002c07100090086530808514a9000e002807500060064010802307aa132c03b4023800a01ac03a889511520004006811f005d00860028075007d004e03a80048013008400e8003001a011c00990e703820ac436e87150011004e023800d08e24ddc00986f914ce4afc4f9402180064b5a00ec00314aa35f46024011801a0c2437c87110013061403e40078212087408a800900220074026804f008e00840e880071d31008604a80d525f2361200ec009022a0424027821d009a00647444011912a087408a804700120a0c084804d190600340dd821d07360772004c059022a08740848029001200440dd82b10dba1a3c00e80d500c604a200ec019004e0744742401180120064084811500ca01142138e928013011c0848115005208740dd82b10db61d040088079012a01340e88e9900124244049401185621b7438a806500b635cc03e400798ce0072002c025000a145c00380410bfa008c00881df0111004613c8060800f001401280b126650016002808f008e001c01980c3008e0044002808f0162028c42c802106a900ce002817505810016019800500230dac012400580fe011c77880410c0e182c01a80870022000400282bf06da26da01ac033010201fc03d4033804a00cc012800100fe00d4086407f804601fc1604021804a022c010809a80f70744086400b8016028201dc00b0075000e03d80028013002c004409587c6000a025c04b0005015602a80028127002c1ed409180161182047c00b23a9022e91b800281130bf4001408780161ffa041c00b031902060c1800280ff002c673407996de000a03bd0b3000501d6164800280e3177c001406b8c72000a032c00b15d50186005830080bb002c5824059801622e202bc00b1619014e29c800280a314f4001404d80160a5a022c00b1281010e29f8002808341fc001403d8016264a01cc00b15fd00de0058b12806b13fc902403380060eb40538c8b0a7200041094027804e000a018d33b000500a60058a08804b1794001402398da000a010c001240900660058190802f016c6f4400d801a1ccc233807c801b005c5d8800b0006009c00c810911be04540108ba70322003474940218032045451b807d260e2a6a00cc003004e0b2491b82430789005e00b8ba7146e011c001933b0a42039200bc0170006002c25a84e7178228dc023863903824a040c88109022a31ec3aa8474802f139c3aa8016800b002c0024017946e17a40098046800b045400240138006070449684750a42010a008d0ad0005002e8658002800b06442444003800205fc03f80ab000645940114003802e00f40bf802100060a240114003808200ac00580030032348c01180b5004200bc0458645010602e40604003808205fc0108003002218f408f8022800700940058053005205fc01080370026)) (q (ReplayFast.packedGroup 3 0xc01080f7002d006600380128007001c0018c0c802b0064002c009001e00740058021000e0094009800f0012046c00a80470a4200945f5800d17f603dc066806f13ae00ac0028b828027004c47d401d8012001c012801311f60024012842700190066004800f008e00940108007003207040068db9002623ec3b88f1a803300240078194802304ec606400f804e00260098009002a014c00388fb001200540298021008e001c011800c80030004008400d80022eda004c0010012003401080470046004c47c400980020084023800d00120052005c02100ba011c00a800100ca002629081ac800b00142b683eb00aa) (q (ReplayFast.packedGroup 1 0x240128007001a004c00380170006186c00a802101ee003c0058021008e004437c86d7056207e4000401180220c1a00bc007001a001c5f58019003e) (ReplayFast.packedGroup 0 0x2401280070002001400080210026006c00640018092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34696 : (runProg 6 (evenMask 217) (s34696,get4 s34696 0) p34696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h56 h64 h75 h78 h84 h90 h91 h93 h98 h99 h107 h108 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u97 := (R u99 (R u98 (R u65 Z1689 65) 98) 99)
  have u34 := (R u98 Z1712 98)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s34696 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4416 u93 93),(R Z7719 u108 108),(R u1 Z4 1)⟩,⟨(R Z992 u28 28),(R Z5345 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u121 Z2115 121),(R Z5859 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3198 126),Z6885,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z270,Z4783,Z270,Z270⟩,⟨Z1182,(R Z5530 u93 93),Z1182,Z1182⟩,⟨(R Z2396 u78 78),Z6124,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3424,(R Z7064 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z470,(R Z4900 u117 117),Z470,Z470⟩,⟨(R Z1603 u93 93),Z5636,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u98 Z2605 98),Z6408,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3619,(R (R Z7283 u75 75) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z790,(R Z5201 u90 90),Z790,Z790⟩,⟨Z1888,(R Z5743 u117 117),Z1888,Z1888⟩,⟨Z2869,(R Z6733 u16 16),Z2869,Z2869⟩,⟨Z3879,Z7499,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4524,(R (R Z7763 u28 28) u108 108),(R u65 Z31 65)⟩,⟨Z1079,(R Z5366 u90 90),Z1079,Z1079⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),Z5942,(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,⟨Z3230,(R Z6915 u75 75),Z3230,Z3230⟩⟩,⟨⟨(R u71 Z318 71),(R Z4818 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R Z5559 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2433 107),(R Z6224 u75 75),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3456,(R Z7097 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z555,(R (R Z5078 u84 84) u90 90),Z555,Z555⟩,⟨Z1653,Z5665,Z1653,Z1653⟩,⟨Z2666,Z6476,Z2666,Z2666⟩,⟨Z3737,(R Z7349 u108 108),Z3737,Z3737⟩⟩,⟨⟨(R u1 Z828 1),Z5256,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1940,Z5768,Z1940,Z1940⟩,⟨(R u57 Z2946 57),Z6777,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4044,Z7559,Z4044,Z4044⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4637 u56 56) u120 120),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1115,(R (R Z5393 u90 90) u117 117),Z1115,Z1115⟩,⟨Z2308,Z5988,Z2308,Z2308⟩,⟨(R u126 Z3303 126),Z6976,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4842,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨Z2484,Z6292,Z2484,Z2484⟩,⟨Z3524,Z7158,Z3524,Z3524⟩⟩,⟨⟨(R u14 Z602 14),(R Z5120 u84 84),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u98 Z1757 98),Z5692,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6536 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3780,(R Z7400 u16 16),Z3780,Z3780⟩⟩,⟨⟨Z879,(R (R Z5289 u56 56) u120 120),Z879,Z879⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5787 u56 56) u120 120),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6808 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4260 u90 90) u93 93),(R Z7595 u28 28),(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z4723 u56 56) u120 120),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 Z2351 62),Z6040,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3353,Z7026,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z418 65),Z4866,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,Z5609,Z1553,Z1553⟩,⟨(R u121 Z2542 121),(R Z6348 u16 16),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,(R (R Z7217 u28 28) u75 75),Z3589,Z3589⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5168 u84 84) u117 117),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u99 (R u98 Z1845 98) 99),(R (R Z5714 u56 56) u120 120),(R u99 (R u98 Z1845 98) 99),(R u99 (R u98 Z1845 98) 99)⟩,⟨(R u62 Z2781 62),Z6664,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3854,(R (R Z7451 u16 16) u28 28),Z3854,Z3854⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z5310 u56 56) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z2053 u56 56),Z5837,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3118 u108 108) u123 123),(R (R Z6844 u28 28) u108 108),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩,⟨(R Z4312 u90 90),(R Z7646 u28 28),(R Z4312 u90 90),(R Z4312 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4440,(R Z7723 u108 108),(R u1 Z10 1)⟩,⟨Z1038,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1038,Z1038⟩,⟨Z2136,(R Z5865 u117 117),Z2136,Z2136⟩,⟨(R u126 Z3202 126),Z6889,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4789 u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1203,(R Z5536 u93 93),Z1203,Z1203⟩,⟨Z2405,Z6168,Z2405,Z2405⟩,⟨Z3430,(R Z7071 u16 16),Z3430,Z3430⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5059 u84 84) u93 93),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5644 u56 56) u120 120),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2626,Z6426,Z2626,Z2626⟩,⟨Z3690,(R Z7290 u75 75),Z3690,Z3690⟩⟩,⟨⟨Z803,(R Z5207 u90 90),Z803,Z803⟩,⟨Z1897,(R Z5748 u117 117),Z1897,Z1897⟩,⟨(R (R Z2875 u117 117) u120 120),Z6739,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,⟨Z3885,(R Z7508 u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4544 u56 56) u120 120),(R Z7787 u108 108),(R u1 Z37 1)⟩,⟨(R Z1097 u30 30),(R Z5371 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2256,Z5958,Z2256,Z2256⟩,⟨(R Z3234 u64 64),Z6930,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4823 u56 56) u93 93) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5564 u93 93),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u107 Z2438 107),(R Z6236 u16 16),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3500,Z7112,Z3500,Z3500⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5086 u84 84) u90 90),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1657,Z5670,Z1657,Z1657⟩,⟨Z2674,Z6488,Z2674,Z2674⟩,⟨Z3753,(R Z7360 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R u65 Z845 65),Z5261,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1962 98),Z5772,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u121 Z2951 121),(R (R Z6783 u16 16) u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4128 u84 84) u90 90),(R Z7568 u28 28),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨Z141,Z4648,Z141,Z141⟩,⟨Z1123,(R Z5397 u90 90),Z1123,Z1123⟩,⟨Z2318,Z6008,Z2318,Z2318⟩,⟨Z3319,Z6986,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z363 71),Z4847,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1430 91),(R (R (R Z5585 u56 56) u93 93) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2500,(R Z6305 u16 16),Z2500,Z2500⟩,⟨Z3533,(R Z7168 u108 108),Z3533,Z3533⟩⟩,⟨⟨(R u14 Z609 14),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5697,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2722,(R Z6560 u28 28),Z2722,Z2722⟩,⟨Z3789,(R (R Z7413 u16 16) u28 28),Z3789,Z3789⟩⟩,⟨⟨Z889,(R Z5294 u117 117),Z889,Z889⟩,⟨(R u71 Z2018 71),(R Z5819 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6817,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4276 u90 90),Z7618,(R Z4276 u90 90),(R Z4276 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4732,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u7 Z1149 7),(R Z5417 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 Z2360 62),Z6060,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3372,(R Z7031 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4880 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1562,(R Z5613 u117 117),Z1562,Z1562⟩,⟨Z2573,Z6358,Z2573,Z2573⟩,⟨Z3595,(R Z7236 u75 75),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 Z1851 99),Z5726,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u126 Z2815 126),Z6680,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3861,(R Z7458 u16 16),Z3861,Z3861⟩⟩,⟨⟨(R u91 Z961 91),(R (R Z5329 u90 90) u93 93),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2061,Z5842,Z2061,Z2061⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6852 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨(R Z4380 u93 93),(R Z7674 u108 108),(R Z4380 u93 93),(R Z4380 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4464,(R Z7729 u108 108),(R u1 Z16 1)⟩,⟨Z1047,(R Z5355 u90 90),Z1047,Z1047⟩,⟨Z2159,(R (R (R Z5870 u56 56) u117 117) u120 120),Z2159,Z2159⟩,⟨(R u126 Z3206 126),Z6895,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4794 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1210,(R Z5541 u93 93),Z1210,Z1210⟩,⟨(R Z2423 u43 43),(R Z6180 u75 75),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3439,(R Z7077 u16 16),Z3439,Z3439⟩⟩,⟨⟨(R Z514 u27 27),(R Z5066 u84 84),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1638,(R (R Z5650 u56 56) u120 120),Z1638,Z1638⟩,⟨(R u99 Z2642 99),Z6440,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3708,Z7314,Z3708,Z3708⟩⟩,⟨⟨(R Z807 u78 78),(R Z5234 u93 93),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1921 u117 117),Z5752,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2938 57),(R (R Z6749 u16 16) u75 75),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z3987 u90 90),(R Z7518 u108 108),(R Z3987 u90 90),(R Z3987 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4577 u56 56) u120 120),(R Z7837 u108 108),(R u65 Z63 65)⟩,⟨Z1103,(R Z5376 u90 90),Z1103,Z1103⟩,⟨Z2260,Z5968,Z2260,Z2260⟩,⟨(R Z3258 u123 123),Z6953,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u71 Z331 71),Z4828,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5571 u93 93),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2446 107),Z6252,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3506,(R Z7124 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z589,(R (R Z5107 u84 84) u93 93),Z589,Z589⟩,⟨(R u98 Z1749 98),(R Z5683 u117 117),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2681,Z6510,Z2681,Z2681⟩,⟨Z3759,Z7383,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z853 65),Z5270,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1977,(R (R Z5776 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u121 Z2959 121),Z6793,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R (R Z4180 u56 56) u84 84) u120 120),Z7582,(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4683 u56 56) u120 120),Z161,Z161⟩,⟨Z1127,(R Z5402 u90 90),Z1127,Z1127⟩,⟨Z2334,Z6020,Z2334,Z2334⟩,⟨Z3325,(R Z6996 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4856 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1461,(R (R Z5595 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2504,(R Z6326 u16 16),Z2504,Z2504⟩,⟨Z3547,(R (R Z7184 u75 75) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z5704 u117 117),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2735,Z6578,Z2735,Z2735⟩,⟨Z3806,(R Z7428 u16 16),Z3806,Z3806⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5300 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z5824 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3029 57),Z6827,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4292 u90 90),(R Z7627 u108 108),(R Z4292 u90 90),(R Z4292 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4760 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5514 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6084,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3382,(R (R Z7043 u28 28) u75 75),Z3382,Z3382⟩⟩,⟨⟨(R u14 Z447 14),Z4884,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R Z1579 u27 27),Z5625,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2585 u34 34),Z6378,(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3610,(R (R Z7251 u28 28) u75 75),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1860 98),Z5731,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2836,(R Z6700 u108 108),Z2836,Z2836⟩,⟨Z3866,(R Z7477 u16 16),Z3866,Z3866⟩⟩,⟨⟨Z974,(R (R Z5334 u90 90) u93 93),Z974,Z974⟩,⟨(R Z2077 u120 120),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6871,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,⟨(R Z4400 u93 93),(R Z7683 u108 108),(R Z4400 u93 93),(R Z4400 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4488,(R Z7754 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5361 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u98 Z2171 98),Z5898,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u126 Z3210 126),Z6899,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4798 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5547 u93 93) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2428 107),(R (R Z6196 u28 28) u75 75),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3446,Z7084,Z3446,Z3446⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z5071 u84 84),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1643,Z5657,Z1643,Z1643⟩,⟨(R u99 Z2651 99),(R Z6456 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3725,Z7330,Z3725,Z3725⟩⟩,⟨⟨Z811,Z5248,Z811,Z811⟩,⟨Z1926,(R Z5764 u117 117),Z1926,Z1926⟩,⟨(R u57 Z2942 57),(R (R Z6760 u75 75) u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4004,(R Z7529 u28 28),Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4588,(R Z7844 u108 108),(R u65 Z67 65)⟩,⟨Z1108,(R Z5380 u90 90),Z1108,Z1108⟩,⟨(R Z2265 u43 43),Z5978,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨(R u126 Z3291 126),(R Z6961 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4835 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1378 91),(R Z5575 u93 93),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2475 u64 64),Z6276,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3517,(R Z7132 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R u98 Z1753 98),Z5687,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2694,Z6524,Z2694,Z2694⟩,⟨Z3764,(R Z7392 u108 108),Z3764,Z3764⟩⟩,⟨⟨Z864,Z5276,Z864,Z864⟩,⟨(R u7 Z1992 7),Z5782,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z6802 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4243 u56 56) u120 120),(R Z7591 u28 28),(R (R Z4243 u56 56) u120 120),(R (R Z4243 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4700 u56 56) u120 120),Z165,Z165⟩,⟨(R u7 Z1135 7),(R Z5407 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2345,Z6029,Z2345,Z2345⟩,⟨Z3337,Z7004,Z3337,Z3337⟩⟩,⟨⟨Z387,Z4862,Z387,Z387⟩,⟨(R Z1471 u30 30),Z5601,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2512 57),(R Z6340 u16 16),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,(R (R (R Z7198 u16 16) u75 75) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u14 Z657 14),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1835,Z5709,Z1835,Z1835⟩,⟨Z2745,Z6592,Z2745,Z2745⟩,⟨Z3825,(R (R Z7440 u16 16) u108 108),Z3825,Z3825⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5306,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2035,(R Z5833 u117 117),Z2035,Z2035⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6835 u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7633 u28 28),(R (R (R Z4304 u56 56) u90 90) u120 120),(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4771,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5524 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2382 126),Z6108,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3388,(R Z7051 u75 75),Z3388,Z3388⟩⟩,⟨⟨(R u14 Z457 14),(R (R Z4891 u56 56) u120 120),(R u14 Z457 14),(R u14 Z457 14)⟩,⟨Z1588,Z5631,Z1588,Z1588⟩,⟨(R u98 Z2592 98),Z6394,(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3615,(R Z7262 u75 75),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1876,Z5736,Z1876,Z1876⟩,⟨(R Z2848 u56 56),Z6713,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3875,Z7490,Z3875,Z3875⟩⟩,⟨⟨Z982,(R Z5340 u90 90),Z982,Z982⟩,⟨(R Z2082 u120 120),Z5852,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 Z3191 62),(R Z6878 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩,⟨(R (R (R Z4411 u56 56) u93 93) u120 120),(R Z7696 u28 28),(R (R (R Z4411 u56 56) u93 93) u120 120),(R (R (R Z4411 u56 56) u93 93) u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4417 u93 93),Z7720,(R u1 Z5 1)⟩,⟨(R Z996 u28 28),(R Z5346 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u121 Z2119 121),(R (R Z5860 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3199 126),(R Z6886 u16 16),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z289,(R (R Z4785 u90 90) u93 93),Z289,Z289⟩,⟨Z1193,(R Z5532 u93 93),Z1193,Z1193⟩,⟨Z2401,Z6127,Z2401,Z2401⟩,⟨Z3425,Z7066,Z3425,Z3425⟩⟩,⟨⟨Z481,(R (R Z4901 u56 56) u120 120),Z481,Z481⟩,⟨Z1606,Z5637,Z1606,Z1606⟩,⟨Z2608,(R Z6410 u28 28),Z2608,Z2608⟩,⟨Z3620,(R (R Z7287 u75 75) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z791,(R (R Z5204 u90 90) u117 117),Z791,Z791⟩,⟨Z1893,(R (R Z5744 u56 56) u120 120),Z1893,Z1893⟩,⟨(R (R Z2872 u117 117) u120 120),Z6735,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,⟨Z3880,Z7500,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z4528,(R (R Z7764 u28 28) u108 108),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨Z1082,(R Z5367 u90 90),Z1082,Z1082⟩,⟨Z2253,Z5947,Z2253,Z2253⟩,⟨Z3231,Z6920,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z320 71),(R Z4820 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1244 57),(R Z5560 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2434 107),(R Z6226 u75 75),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3458,Z7101,Z3458,Z3458⟩⟩,⟨⟨Z561,(R (R Z5080 u84 84) u90 90),Z561,Z561⟩,⟨Z1654,Z5666,Z1654,Z1654⟩,⟨Z2668,(R Z6480 u108 108),Z2668,Z2668⟩,⟨Z3739,Z7351,Z3739,Z3739⟩⟩,⟨⟨(R u1 Z830 1),Z5257,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u98 Z1951 98),Z5769,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z2947 57),(R Z6779 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4121 u84 84),(R Z7561 u108 108),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4639 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1116,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1116,Z1116⟩,⟨Z2310,(R Z5992 u28 28),Z2310,Z2310⟩,⟨(R u126 Z3306 126),Z6977,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4843,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R Z5582 u93 93) u117 117),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨Z2489,(R Z6296 u16 16),Z2489,Z2489⟩,⟨Z3528,(R Z7159 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u14 Z603 14),(R Z5121 u84 84),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u98 Z1758 98),Z5693,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R Z2716 u84 84),(R Z6546 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3782,(R Z7405 u16 16),Z3782,Z3782⟩⟩,⟨⟨Z882,Z5290,Z882,Z882⟩,⟨(R u71 Z2012 71),Z5788,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6812,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4263 u90 90),(R Z7596 u28 28),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4724 u56 56) u120 120),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u7 Z1145 7),(R (R Z5414 u90 90) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 Z2354 62),(R Z6044 u16 16),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3355,(R Z7027 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z421 65),Z4867,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1555,Z5610,Z1555,Z1555⟩,⟨(R u121 Z2548 121),Z6350,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,(R Z7221 u75 75),Z3591,Z3591⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R Z5169 u56 56) u84 84) u120 120),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R u99 (R u98 Z1847 98) 99),Z5715,(R u99 (R u98 Z1847 98) 99),(R u99 (R u98 Z1847 98) 99)⟩,⟨(R u62 Z2789 62),Z6666,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3858,(R Z7455 u16 16),Z3858,Z3858⟩⟩,⟨⟨(R Z943 u27 27),(R (R Z5311 u56 56) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z2054 u56 56),(R Z5839 u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z6846 u28 28),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩,⟨(R Z4371 u93 93),(R Z7650 u28 28),(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4444,Z7725,(R u1 Z12 1)⟩,⟨Z1041,(R Z5350 u90 90),Z1041,Z1041⟩,⟨Z2140,(R (R Z5866 u56 56) u120 120),Z2140,Z2140⟩,⟨(R u126 Z3203 126),Z6890,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z296,(R Z4791 u90 90),Z296,Z296⟩,⟨(R Z1205 u56 56),(R (R Z5538 u93 93) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2411,(R Z6172 u75 75),Z2411,Z2411⟩,⟨Z3433,(R (R Z7072 u16 16) u28 28),Z3433,Z3433⟩⟩,⟨⟨(R Z490 u90 90),(R Z5060 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1633,Z5645,Z1633,Z1633⟩,⟨Z2631,Z6428,Z2631,Z2631⟩,⟨Z3691,(R Z7295 u16 16),Z3691,Z3691⟩⟩,⟨⟨Z804,(R (R Z5231 u93 93) u117 117),Z804,Z804⟩,⟨Z1899,(R Z5749 u117 117),Z1899,Z1899⟩,⟨(R Z2876 u120 120),Z6742,(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨Z3886,Z7510,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4560,(R Z7791 u108 108),(R u1 Z38 1)⟩,⟨(R Z1098 u30 30),(R Z5372 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2257,Z5960,Z2257,Z2257⟩,⟨(R Z3235 u64 64),(R Z6934 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4824 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5565 u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2439 107),Z6240,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3501,(R Z7114 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z583,(R (R Z5087 u84 84) u90 90),Z583,Z583⟩,⟨Z1658,Z5671,Z1658,Z1658⟩,⟨Z2675,Z6492,Z2675,Z2675⟩,⟨Z3754,Z7364,Z3754,Z3754⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5265 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1963 98),Z5773,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 Z2952 121),(R Z6787 u16 16),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4168 u84 84),Z7572,(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4663 u56 56) u120 120),Z158,Z158⟩,⟨Z1124,(R Z5398 u90 90),Z1124,Z1124⟩,⟨Z2319,Z6012,Z2319,Z2319⟩,⟨Z3320,(R Z6988 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z364 71),Z4848,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1439,(R Z5586 u93 93),Z1439,Z1439⟩,⟨(R Z2501 u108 108),(R Z6308 u16 16),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3534,(R Z7169 u108 108),Z3534,Z3534⟩⟩,⟨⟨Z615,(R Z5138 u84 84),Z615,Z615⟩,⟨(R u98 (R Z1763 u97 97) 98),(R (R Z5699 u56 56) u120 120),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2723,(R Z6562 u28 28),Z2723,Z2723⟩,⟨Z3800,(R Z7417 u16 16),Z3800,Z3800⟩⟩,⟨⟨Z897,(R (R Z5295 u56 56) u120 120),Z897,Z897⟩,⟨(R u71 Z2019 71),(R (R Z5820 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6819 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4283 u90 90),(R Z7619 u108 108),(R Z4283 u90 90),(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨Z194,(R Z4751 u84 84),Z194,Z194⟩,⟨(R u71 Z1158 71),(R Z5509 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 Z2362 62),(R Z6064 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3373,(R Z7032 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z436 u75 75),Z4881,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1563,(R (R Z5614 u56 56) u120 120),Z1563,Z1563⟩,⟨(R Z2581 u34 34),Z6359,(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3596,(R Z7242 u75 75),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z720 7),(R Z5178 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 Z1854 99),(R Z5728 u117 117),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u126 Z2816 126),Z6682,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3862,(R Z7474 u16 16),Z3862,Z3862⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5330 u90 90) u93 93),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2067,(R (R Z5844 u56 56) u120 120),Z2067,Z2067⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6855,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R Z4383 u93 93),Z7676,(R Z4383 u93 93),(R Z4383 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4468,Z7732,(R u1 Z17 1)⟩,⟨Z1049,(R Z5356 u90 90),Z1049,Z1049⟩,⟨(R Z2161 u34 34),(R Z5871 u117 117),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u126 Z3207 126),Z6896,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4795 u90 90) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1222,(R Z5543 u93 93),Z1222,Z1222⟩,⟨(R Z2424 u43 43),(R Z6184 u75 75),(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3441,(R (R Z7078 u16 16) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R Z515 u43 43),(R Z5068 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1639,(R (R Z5651 u56 56) u120 120),Z1639,Z1639⟩,⟨(R u99 Z2645 99),Z6442,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3710,(R Z7322 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R Z808 u78 78),Z5241,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R (R Z1922 u97 97) u117 117),Z5761,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u57 Z2939 57),(R (R Z6754 u28 28) u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z3988 u90 90),Z7520,(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4579 u56 56) u120 120),(R Z7838 u108 108),(R u65 Z64 65)⟩,⟨Z1104,(R Z5377 u90 90),Z1104,Z1104⟩,⟨Z2261,(R Z5972 u16 16),Z2261,Z2261⟩,⟨(R Z3259 u123 123),Z6954,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u71 Z332 71),Z4831,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1368 91),(R Z5572 u93 93),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2451,(R Z6256 u28 28),Z2451,Z2451⟩,⟨Z3509,Z7126,Z3509,Z3509⟩⟩,⟨⟨(R Z593 u75 75),(R (R Z5108 u84 84) u93 93),(R Z593 u75 75),(R Z593 u75 75)⟩,⟨(R u98 Z1750 98),(R (R Z5684 u56 56) u120 120),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2682,Z6512,Z2682,Z2682⟩,⟨Z3760,(R Z7384 u108 108),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z854 65),(R Z5273 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1981 7),Z5777,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2960 121),Z6795,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4184 u84 84),(R Z7584 u108 108),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4684 u56 56) u120 120),Z162,Z162⟩,⟨Z1128,(R Z5403 u90 90),Z1128,Z1128⟩,⟨Z2336,Z6022,Z2336,Z2336⟩,⟨Z3326,(R (R Z6997 u28 28) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z368 71),Z4857,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1464,Z5596,Z1464,Z1464⟩,⟨(R Z2505 u108 108),(R Z6328 u16 16),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3550,(R Z7185 u75 75),Z3550,Z3550⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5147 u84 84),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R (R Z5705 u56 56) u120 120),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2740,Z6580,Z2740,Z2740⟩,⟨Z3821,(R (R Z7430 u16 16) u108 108),Z3821,Z3821⟩⟩,⟨⟨(R Z913 u84 84),Z5301,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2030,(R (R Z5825 u56 56) u120 120),Z2030,Z2030⟩,⟨Z3071,(R Z6829 u28 28),Z3071,Z3071⟩,⟨(R Z4296 u90 90),(R Z7628 u108 108),(R Z4296 u90 90),(R Z4296 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4762 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6092,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3384,(R Z7044 u75 75),Z3384,Z3384⟩⟩,⟨⟨(R u14 Z452 14),(R Z4885 u117 117),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u91 Z1584 91),Z5626,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2586 u34 34),Z6380,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3611,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1863,Z5732,Z1863,Z1863⟩,⟨Z2839,Z6708,Z2839,Z2839⟩,⟨Z3868,(R Z7478 u16 16),Z3868,Z3868⟩⟩,⟨⟨Z976,(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),Z976,Z976⟩,⟨Z2078,(R Z5849 u117 117),Z2078,Z2078⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6873,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4404 u93 93),(R Z7684 u108 108),(R Z4404 u93 93),(R Z4404 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4500 u117 117),(R (R Z7755 u28 28) u108 108),(R u65 Z22 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5362 u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u98 Z2180 98),Z5910,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3211,Z6900,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z315 7),(R Z4814 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5548 u56 56) u93 93) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2429,(R Z6200 u75 75),Z2429,Z2429⟩,⟨Z3451,Z7089,Z3451,Z3451⟩⟩,⟨⟨Z546,(R Z5072 u84 84),Z546,Z546⟩,⟨Z1644,(R Z5659 u117 117),Z1644,Z1644⟩,⟨(R u99 Z2655 99),Z6460,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3729,Z7337,Z3729,Z3729⟩⟩,⟨⟨(R u1 Z814 1),Z5251,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1927,(R (R Z5765 u56 56) u120 120),Z1927,Z1927⟩,⟨(R u57 Z2943 57),Z6773,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z4012,Z7533,Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4624,(R Z7845 u108 108),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1110,(R Z5381 u90 90),Z1110,Z1110⟩,⟨Z2295,Z5980,Z2295,Z2295⟩,⟨(R u126 Z3293 126),Z6965,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4837,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5576 u93 93),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6280 u108 108),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3519,(R (R Z7133 u28 28) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R (R Z5113 u84 84) u93 93),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨(R u98 Z1754 98),(R Z5689 u117 117),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2695,Z6526,Z2695,Z2695⟩,⟨Z3775,(R Z7393 u108 108),Z3775,Z3775⟩⟩,⟨⟨Z875,Z5285,Z875,Z875⟩,⟨(R u7 Z1993 7),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u121 Z2964 121) u123 123),Z6804,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,⟨Z4248,(R Z7592 u28 28),Z4248,Z4248⟩⟩⟩,⟨⟨⟨Z166,(R (R (R Z4711 u56 56) u117 117) u120 120),Z166,Z166⟩,⟨(R u7 Z1137 7),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2346,Z6030,Z2346,Z2346⟩,⟨Z3341,(R Z7005 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z389 1),Z4863,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1472 u30 30),Z5602,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2515 57),(R Z6342 u16 16),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3568,(R Z7209 u75 75),Z3568,Z3568⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R Z5155 u84 84),(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨Z1836,Z5710,Z1836,Z1836⟩,⟨Z2772,Z6600,Z2772,Z2772⟩,⟨Z3830,(R Z7442 u16 16),Z3830,Z3830⟩⟩,⟨⟨Z917,(R (R (R Z5307 u56 56) u117 117) u120 120),Z917,Z917⟩,⟨Z2041,(R Z5834 u117 117),Z2041,Z2041⟩,⟨(R (R Z3094 u28 28) u64 64),Z6837,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨(R Z4308 u90 90),Z7637,(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4774,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5525 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2386 126),(R Z6111 u16 16),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3390,(R Z7053 u16 16),Z3390,Z3390⟩⟩,⟨⟨(R u14 Z458 14),(R (R Z4895 u56 56) u120 120),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1589,Z5632,Z1589,Z1589⟩,⟨(R u98 Z2596 98),Z6400,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3616,(R Z7263 u75 75),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z746 71),(R Z5195 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1877,Z5737,Z1877,Z1877⟩,⟨(R Z2849 u56 56),Z6725,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3876,(R Z7491 u28 28),Z3876,Z3876⟩⟩,⟨⟨Z983,(R Z5341 u90 90),Z983,Z983⟩,⟨Z2083,(R (R Z5854 u56 56) u120 120),Z2083,Z2083⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6879 u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨(R (R (R Z4412 u56 56) u93 93) u120 120),Z7699,(R (R (R Z4412 u56 56) u93 93) u120 120),(R (R (R Z4412 u56 56) u93 93) u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4420 u93 93),Z7721,(R u1 Z6 1)⟩,⟨Z1023,(R Z5347 u90 90),Z1023,Z1023⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5861 u56 56) u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3200 126),Z6887,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z292,(R Z4786 u90 90),Z292,Z292⟩,⟨Z1194,(R Z5534 u93 93),Z1194,Z1194⟩,⟨Z2403,Z6148,Z2403,Z2403⟩,⟨Z3427,(R Z7068 u16 16),Z3427,Z3427⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4902 u56 56) u120 120),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5640 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z6412 u28 28),Z2613,Z2613⟩,⟨Z3663,(R (R Z7288 u75 75) u108 108),Z3663,Z3663⟩⟩,⟨⟨Z801,(R (R (R Z5205 u56 56) u90 90) u120 120),Z801,Z801⟩,⟨Z1894,Z5746,Z1894,Z1894⟩,⟨(R (R Z2873 u117 117) u120 120),Z6737,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,⟨Z3881,Z7506,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z35,Z4536,Z7782,Z35⟩,⟨Z1083,(R (R Z5369 u90 90) u117 117),Z1083,Z1083⟩,⟨Z2254,Z5950,Z2254,Z2254⟩,⟨(R Z3232 u64 64),Z6926,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4821 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1245 57),(R (R Z5562 u93 93) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2435,(R Z6228 u75 75),Z2435,Z2435⟩,⟨Z3491,(R Z7103 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z5081 u84 84) u90 90),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1655,(R Z5668 u117 117),Z1655,Z1655⟩,⟨Z2669,Z6484,Z2669,Z2669⟩,⟨Z3741,(R Z7356 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z840 65),Z5258,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,(R Z5770 u117 117),Z1954,Z1954⟩,⟨(R u57 Z2948 57),(R Z6780 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4123 u84 84),(R Z7562 u108 108),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4640 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,(R Z5395 u90 90),Z1118,Z1118⟩,⟨Z2313,Z5996,Z2313,Z2313⟩,⟨(R Z3315 u120 120),(R Z6978 u108 108),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4845 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1426 91),(R (R Z5583 u93 93) u117 117),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2490,(R Z6300 u16 16),Z2490,Z2490⟩,⟨Z3530,(R Z7163 u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u14 Z605 14),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R (R Z5695 u56 56) u120 120),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6548 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3783,(R (R Z7407 u16 16) u108 108),Z3783,Z3783⟩⟩,⟨⟨Z884,Z5291,Z884,Z884⟩,⟨(R u71 Z2013 71),Z5817,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6814 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4268 u90 90),Z7599,(R Z4268 u90 90),(R Z4268 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4727 u56 56) u120 120),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1146 7),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2356 62),Z6052,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3357,Z7029,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z422 65),Z4877,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1556,Z5611,Z1556,Z1556⟩,⟨(R (R Z2556 u97 97) u117 117),Z6352,(R (R Z2556 u97 97) u117 117),(R (R Z2556 u97 97) u117 117)⟩,⟨Z3593,(R Z7232 u75 75),Z3593,Z3593⟩⟩,⟨⟨Z705,(R Z5171 u84 84),Z705,Z705⟩,⟨(R u99 (R u98 Z1848 98) 99),Z5716,(R u99 (R u98 Z1848 98) 99),(R u99 (R u98 Z1848 98) 99)⟩,⟨(R u62 Z2790 62),Z6668,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3859,(R Z7456 u16 16),Z3859,Z3859⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z5327 u90 90) u93 93),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z2055 u56 56),(R (R Z5840 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3121 u108 108) u123 123),(R Z6847 u28 28),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩,⟨(R Z4372 u93 93),Z7654,(R Z4372 u93 93),(R Z4372 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4448,(R Z7727 u108 108),(R u1 Z13 1)⟩,⟨Z1044,(R Z5351 u90 90),Z1044,Z1044⟩,⟨Z2149,(R (R Z5867 u56 56) u120 120),Z2149,Z2149⟩,⟨(R u126 Z3204 126),(R Z6891 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4792 u90 90),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1206 u56 56),(R (R (R Z5539 u56 56) u93 93) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2415,(R (R Z6174 u16 16) u75 75),Z2415,Z2415⟩,⟨Z3434,(R Z7073 u16 16),Z3434,Z3434⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5063 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1634,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1634,Z1634⟩,⟨(R Z2634 u35 35),Z6432,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3696,(R Z7301 u16 16),Z3696,Z3696⟩⟩,⟨⟨(R Z805 u78 78),(R (R (R Z5232 u56 56) u93 93) u120 120),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1919 u97 97),(R (R Z5750 u56 56) u120 120),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R Z2877 u117 117),(R Z6744 u108 108),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3984,(R Z7512 u28 28),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4564,(R Z7792 u108 108),(R u1 Z41 1)⟩,⟨(R Z1101 u30 30),(R Z5374 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2258,(R Z5962 u75 75),Z2258,Z2258⟩,⟨Z3246,(R Z6940 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R u71 Z326 71),(R Z4825 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5569 u56 56) u93 93) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2440 107),Z6244,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3503,(R Z7118 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z584,(R (R Z5102 u84 84) u93 93),Z584,Z584⟩,⟨(R u1 Z1677 1),Z5680,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2676,(R Z6496 u28 28),Z2676,Z2676⟩,⟨Z3756,(R Z7366 u108 108),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z849 65),Z5266,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1966,Z5774,Z1966,Z1966⟩,⟨(R u121 Z2953 121),(R (R Z6789 u16 16) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4172 u84 84),(R Z7574 u108 108),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4664 u56 56) u120 120),Z159,Z159⟩,⟨Z1125,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1125,Z1125⟩,⟨Z2320,(R Z6014 u108 108),Z2320,Z2320⟩,⟨Z3321,Z6990,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z365 71),Z4849,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5588,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2502 u108 108),(R (R Z6312 u16 16) u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3545,(R Z7179 u75 75),Z3545,Z3545⟩⟩,⟨⟨Z625,(R Z5140 u84 84),Z625,Z625⟩,⟨(R u107 (R u99 Z1796 99) 107),Z5701,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨Z2726,(R Z6564 u28 28),Z2726,Z2726⟩,⟨Z3801,(R (R Z7419 u16 16) u108 108),Z3801,Z3801⟩⟩,⟨⟨Z909,Z5296,Z909,Z909⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5821,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3019 57),Z6823,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4284 u90 90),Z7621,(R Z4284 u90 90),(R Z4284 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4752 u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5510 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6068,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3375,(R Z7033 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z440,Z4882,Z440,Z440⟩,⟨(R Z1574 u27 27),Z5615,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2582,Z6360,Z2582,Z2582⟩,⟨Z3608,(R (R Z7244 u75 75) u108 108),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1856 98),(R (R Z5729 u56 56) u120 120),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u126 Z2818 126),Z6688,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3863,(R (R Z7475 u16 16) u108 108),Z3863,Z3863⟩⟩,⟨⟨Z971,(R (R Z5332 u90 90) u93 93),Z971,Z971⟩,⟨Z2071,Z5845,Z2071,Z2071⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6869,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨(R Z4391 u93 93),(R Z7678 u108 108),(R Z4391 u93 93),(R Z4391 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4472,(R Z7735 u28 28),(R u1 Z18 1)⟩,⟨(R Z1072 u117 117),(R Z5357 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2162 u34 34),(R (R Z5872 u56 56) u120 120),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u126 Z3208 126),(R Z6897 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1229 u84 84),(R Z5544 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2426 u43 43),(R Z6188 u75 75),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3443,(R Z7079 u16 16),Z3443,Z3443⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R (R Z5069 u84 84) u117 117),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1640,Z5653,Z1640,Z1640⟩,⟨Z2646,Z6448,Z2646,Z2646⟩,⟨Z3713,Z7326,Z3713,Z3713⟩⟩,⟨⟨Z809,Z5245,Z809,Z809⟩,⟨(R (R Z1923 u97 97) u117 117),Z5762,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u57 Z2940 57),(R Z6755 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z3995 u93 93),Z7521,(R Z3995 u93 93),(R Z3995 u93 93)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4580 u56 56) u120 120),(R Z7839 u108 108),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1105,(R (R Z5378 u90 90) u117 117),Z1105,Z1105⟩,⟨Z2262,Z5974,Z2262,Z2262⟩,⟨(R Z3260 u123 123),(R Z6955 u108 108),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4832,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u91 Z1369 91),(R (R Z5573 u93 93) u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2454,Z6260,Z2454,Z2454⟩,⟨Z3510,(R Z7128 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R (R Z5109 u84 84) u93 93),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨(R u98 Z1751 98),Z5685,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2686,Z6516,Z2686,Z2686⟩,⟨Z3762,Z7386,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5274 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),Z5778,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),(R Z6796 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4208,Z7586,Z4208,Z4208⟩⟩⟩,⟨⟨⟨Z163,(R Z4696 u117 117),Z163,Z163⟩,⟨Z1129,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1129,Z1129⟩,⟨Z2342,Z6024,Z2342,Z2342⟩,⟨Z3328,(R Z6999 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z369 71),Z4860,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1469 u30 30),Z5598,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2506 u108 108),(R Z6332 u16 16),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3563,(R (R Z7188 u16 16) u75 75),Z3563,Z3563⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5149 u84 84),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u99 (R (R Z1814 u67 67) u97 97) 99),(R (R Z5706 u56 56) u120 120),(R u99 (R (R Z1814 u67 67) u97 97) 99),(R u99 (R (R Z1814 u67 67) u97 97) 99)⟩,⟨Z2741,Z6584,Z2741,Z2741⟩,⟨Z3823,(R (R Z7434 u16 16) u28 28),Z3823,Z3823⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5302,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2031,(R (R Z5829 u56 56) u120 120),Z2031,Z2031⟩,⟨Z3079,Z6830,Z3079,Z3079⟩,⟨(R (R (R Z4301 u56 56) u90 90) u120 120),Z7630,(R (R (R Z4301 u56 56) u90 90) u120 120),(R (R (R Z4301 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5519 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2377 126),Z6095,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,(R Z7047 u75 75),Z3385,Z3385⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4886 u56 56) u120 120),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u91 Z1585 91),(R (R Z5629 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u98 Z2589 98),Z6384,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3613,(R Z7259 u75 75),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5189 u84 84) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1871,(R Z5734 u117 117),Z1871,Z1871⟩,⟨Z2842,Z6710,Z2842,Z2842⟩,⟨Z3873,(R (R Z7484 u16 16) u108 108),Z3873,Z3873⟩⟩,⟨⟨Z977,(R (R Z5338 u90 90) u93 93),Z977,Z977⟩,⟨(R Z2079 u120 120),(R (R Z5850 u56 56) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 Z3181 62),(R Z6874 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨(R (R Z4408 u93 93) u117 117),(R Z7691 u28 28),(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4504 u56 56) u120 120),(R Z7756 u28 28),(R u65 Z28 65)⟩,⟨Z1076,(R Z5363 u90 90),Z1076,Z1076⟩,⟨(R Z2185 u108 108),Z5918,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3228,(R Z6911 u75 75),Z3228,Z3228⟩⟩,⟨⟨(R u7 Z316 7),(R Z4815 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5549 u93 93),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2430,(R Z6212 u75 75),Z2430,Z2430⟩,⟨Z3452,(R Z7091 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z548,(R (R (R Z5074 u84 84) u90 90) u93 93),Z548,Z548⟩,⟨Z1649,(R (R Z5660 u56 56) u120 120),Z1649,Z1649⟩,⟨(R u99 Z2658 99),Z6470,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3733,(R Z7339 u108 108),Z3733,Z3733⟩⟩,⟨⟨(R u1 Z817 1),(R Z5254 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1928,Z5766,Z1928,Z1928⟩,⟨(R u57 Z2944 57),Z6774,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4024,Z7552,Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4632,(R Z7850 u108 108),(R u65 Z69 65)⟩,⟨Z1113,(R Z5390 u90 90),Z1113,Z1113⟩,⟨Z2299,Z5984,Z2299,Z2299⟩,⟨(R u126 Z3294 126),Z6966,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4839,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R (R Z5578 u56 56) u93 93) u120 120),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6284,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3521,Z7139,Z3521,Z3521⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z5114 u84 84) u93 93),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u98 Z1755 98),(R (R Z5690 u56 56) u120 120),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2700,Z6528,Z2700,Z2700⟩,⟨Z3776,(R Z7394 u108 108),Z3776,Z3776⟩⟩,⟨⟨Z877,Z5286,Z877,Z877⟩,⟨(R u7 Z1997 7),(R Z5785 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2965,Z6805,Z2965,Z2965⟩,⟨Z4252,(R (R Z7593 u28 28) u108 108),Z4252,Z4252⟩⟩⟩,⟨⟨⟨Z182,(R (R (R Z4712 u56 56) u117 117) u120 120),Z182,Z182⟩,⟨(R u7 Z1139 7),(R Z5410 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2347,Z6031,Z2347,Z2347⟩,⟨Z3351,Z7022,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z392 1),(R Z4864 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1541 126),(R Z5604 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2518 57),(R Z6344 u16 16),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,(R (R Z7211 u75 75) u108 108),Z3569,Z3569⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R Z5156 u84 84),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1837,Z5711,Z1837,Z1837⟩,⟨(R u62 Z2777 62),Z6656,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3833,(R (R Z7447 u16 16) u28 28),Z3833,Z3833⟩⟩,⟨⟨(R Z938 u27 27),(R Z5308 u117 117),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2048,(R (R Z5835 u56 56) u120 120),Z2048,Z2048⟩,⟨(R (R Z3097 u28 28) u64 64),Z6838,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,⟨(R Z4309 u90 90),(R Z7639 u108 108),(R Z4309 u90 90),(R Z4309 u90 90)⟩⟩⟩,⟨⟨⟨Z247,Z4778,Z247,Z247⟩,⟨(R u71 Z1175 71),(R Z5526 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2388 126),(R Z6112 u16 16),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3413,(R Z7058 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u14 Z459 14),Z4897,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u91 Z1597 91),Z5633,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u98 Z2598 98),Z6404,(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3617,(R Z7278 u75 75),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z751 71),(R Z5197 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1879,(R (R Z5740 u56 56) u120 120),Z1879,Z1879⟩,⟨(R Z2850 u56 56),Z6726,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3877,Z7495,Z3877,Z3877⟩⟩,⟨⟨Z986,(R Z5342 u90 90),Z986,Z986⟩,⟨(R u57 Z2089 57),Z5856,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3195 126),Z6883,(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨(R Z4413 u93 93),(R Z7701 u108 108),(R Z4413 u93 93),(R Z4413 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4428,Z7722,(R u1 Z7 1)⟩,⟨Z1032,(R (R Z5348 u90 90) u117 117),Z1032,Z1032⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3201 126),Z6888,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4787 u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1199,(R Z5535 u93 93),Z1199,Z1199⟩,⟨Z2404,Z6152,Z2404,Z2404⟩,⟨Z3428,(R Z7070 u16 16),Z3428,Z3428⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z5057 u84 84) u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5641,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2620,Z6416,Z2620,Z2620⟩,⟨Z3689,(R (R Z7289 u75 75) u108 108),Z3689,Z3689⟩⟩,⟨⟨Z802,(R Z5206 u90 90),Z802,Z802⟩,⟨Z1895,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1895,Z1895⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6738 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3882,Z7507,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4540 u117 117),(R Z7783 u108 108),(R u1 Z36 1)⟩,⟨Z1088,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1088,Z1088⟩,⟨Z2255,Z5956,Z2255,Z2255⟩,⟨(R Z3233 u64 64),(R Z6928 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4822 u93 93) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2437,(R Z6232 u75 75),Z2437,Z2437⟩,⟨Z3498,Z7105,Z3498,Z3498⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1656,(R (R Z5669 u56 56) u120 120),Z1656,Z1656⟩,⟨Z2670,Z6486,Z2670,Z2670⟩,⟨Z3750,(R (R Z7358 u28 28) u108 108),Z3750,Z3750⟩⟩,⟨⟨(R u65 Z843 65),Z5260,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1957 98),(R (R Z5771 u56 56) u120 120),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 Z2950 121),(R Z6782 u16 16),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4124 u84 84),Z7566,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4644,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R Z5396 u90 90),Z1119,Z1119⟩,⟨Z2316,Z6006,Z2316,Z2316⟩,⟨Z3318,Z6980,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4846 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1427 91),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2495,(R Z6304 u16 16),Z2495,Z2495⟩,⟨Z3531,(R Z7167 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u14 Z606 14),(R Z5130 u84 84),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5696,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6552 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3784,(R Z7409 u16 16),Z3784,Z3784⟩⟩,⟨⟨Z887,Z5292,Z887,Z887⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5818,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6816,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4275 u90 90),(R Z7601 u108 108),(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z4728 u56 56) u120 120),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u7 Z1148 7),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6056,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3359,Z7030,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z430 65),(R Z4879 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1557,Z5612,Z1557,Z1557⟩,⟨Z2560,Z6356,Z2560,Z2560⟩,⟨Z3594,(R (R Z7234 u75 75) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z716 7),(R Z5172 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 Z1850 99),Z5725,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u62 Z2792 62),Z6672,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3860,(R (R Z7457 u16 16) u108 108),Z3860,Z3860⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z5328 u90 90) u93 93),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2058,Z5841,Z2058,Z2058⟩,⟨Z3124,Z6850,Z3124,Z3124⟩,⟨(R Z4376 u93 93),Z7673,(R Z4376 u93 93),(R Z4376 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4459 u56 56) u120 120),(R Z7728 u108 108),(R u1 Z15 1)⟩,⟨Z1046,(R Z5353 u90 90),Z1046,Z1046⟩,⟨(R Z2157 u34 34),(R (R (R Z5869 u56 56) u117 117) u120 120),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u126 Z3205 126),Z6892,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4793 u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1207 u56 56),(R Z5540 u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2417,(R (R Z6176 u16 16) u75 75),Z2417,Z2417⟩,⟨Z3437,(R Z7076 u16 16),Z3437,Z3437⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5065 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1637,(R Z5648 u117 117),Z1637,Z1637⟩,⟨(R Z2637 u35 35),(R Z6436 u108 108),(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3707,(R (R Z7303 u16 16) u108 108),Z3707,Z3707⟩⟩,⟨⟨(R Z806 u78 78),(R Z5233 u93 93),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z5751 u56 56) u120 120),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u57 Z2933 57),Z6746,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R Z3985 u90 90),Z7516,(R Z3985 u90 90),(R Z3985 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4576 u117 117),(R Z7833 u108 108),(R u65 Z62 65)⟩,⟨(R Z1102 u30 30),(R Z5375 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2259,(R Z5964 u75 75),Z2259,Z2259⟩,⟨Z3257,(R (R Z6942 u16 16) u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z330 71),Z4827,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1312 u28 28),(R Z5570 u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2444 107),Z6248,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3505,Z7122,Z3505,Z3505⟩⟩,⟨⟨Z586,(R (R Z5105 u84 84) u93 93),Z586,Z586⟩,⟨(R u1 Z1678 1),Z5681,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2680,Z6500,Z2680,Z2680⟩,⟨Z3757,Z7367,Z3757,Z3757⟩⟩,⟨⟨(R u65 Z851 65),Z5267,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1974,(R Z5775 u117 117),Z1974,Z1974⟩,⟨(R u121 Z2958 121),(R Z6791 u16 16),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4176 u84 84) u117 117),(R Z7578 u28 28),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨Z160,(R Z4680 u117 117),Z160,Z160⟩,⟨Z1126,(R Z5401 u90 90),Z1126,Z1126⟩,⟨Z2325,(R Z6016 u108 108),Z2325,Z2325⟩,⟨Z3322,(R Z6995 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z366 71),Z4852,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1459,Z5591,Z1459,Z1459⟩,⟨(R Z2503 u108 108),(R Z6316 u16 16),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3546,(R Z7182 u75 75),Z3546,Z3546⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5141 u84 84),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u99 Z1797 99),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2729,(R Z6568 u28 28),Z2729,Z2729⟩,⟨Z3803,(R Z7421 u16 16),Z3803,Z3803⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5297,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5822,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3020 57),(R Z6825 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4288 u90 90),Z7625,(R Z4288 u90 90),(R Z4288 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4754 u84 84) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5511 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 Z2365 62),Z6080,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3380,(R (R Z7038 u16 16) u75 75),Z3380,Z3380⟩⟩,⟨⟨(R u14 Z446 14),Z4883,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R Z1578 u27 27),Z5616,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2584 u34 34),(R Z6364 u28 28),(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3609,(R Z7246 u75 75),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z723 7),(R Z5181 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1857 98),Z5730,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2825,(R Z6695 u108 108),Z2825,Z2825⟩,⟨Z3864,(R Z7476 u16 16),Z3864,Z3864⟩⟩,⟨⟨Z973,(R (R Z5333 u90 90) u93 93),Z973,Z973⟩,⟨Z2074,Z5846,Z2074,Z2074⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6870 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R Z4392 u93 93),(R Z7682 u108 108),(R Z4392 u93 93),(R Z4392 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4484,(R Z7739 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5360 u56 56) u90 90) u120 120),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u98 Z2167 98),Z5878,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u126 Z3209 126),Z6898,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4797 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5545 u93 93),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2427 u43 43),(R Z6192 u75 75),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3445,(R Z7080 u16 16),Z3445,Z3445⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1641,Z5656,Z1641,Z1641⟩,⟨(R u99 Z2649 99),Z6452,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3715,(R Z7328 u108 108),Z3715,Z3715⟩⟩,⟨⟨(R Z810 u78 78),Z5247,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1924,Z5763,Z1924,Z1924⟩,⟨(R u57 Z2941 57),(R Z6758 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z3996 u93 93),(R Z7525 u28 28),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4587,Z7841,(R u65 Z66 65)⟩,⟨Z1107,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1107,Z1107⟩,⟨(R Z2264 u43 43),Z5976,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R Z3263 u123 123),Z6957,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z334,(R Z4834 u117 117),Z334,Z334⟩,⟨(R u91 Z1372 91),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2459,Z6272,Z2459,Z2459⟩,⟨Z3512,(R Z7131 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨(R u98 Z1752 98),Z5686,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2691 u56 56),(R Z6520 u108 108),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3763,(R Z7388 u108 108),Z3763,Z3763⟩⟩,⟨⟨Z859,Z5275,Z859,Z859⟩,⟨(R u7 Z1987 7),(R (R Z5780 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z6800,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4240 u117 117),(R Z7588 u28 28),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4699 u56 56) u120 120),Z164,Z164⟩,⟨(R u7 Z1132 7),(R Z5406 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2344,Z6028,Z2344,Z2344⟩,⟨Z3333,Z7003,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z370 71),Z4861,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1470 u30 30),Z5600,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2509 57),(R (R Z6336 u16 16) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,(R (R Z7196 u16 16) u75 75),Z3564,Z3564⟩⟩,⟨⟨(R Z651 u93 93),(R Z5150 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1818,Z5707,Z1818,Z1818⟩,⟨Z2744,(R Z6588 u108 108),Z2744,Z2744⟩,⟨Z3824,(R Z7438 u16 16),Z3824,Z3824⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5304 u56 56) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2032,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2032,Z2032⟩,⟨(R Z3092 u64 64),Z6833,(R Z3092 u64 64),(R Z3092 u64 64)⟩,⟨(R (R (R Z4303 u56 56) u90 90) u120 120),Z7632,(R (R (R Z4303 u56 56) u90 90) u120 120),(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4768 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5522 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2380 126),Z6100,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3386,(R (R Z7049 u75 75) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z456,Z4887,Z456,Z456⟩,⟨(R u91 Z1586 91),Z5630,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2590,Z6392,Z2590,Z2590⟩,⟨Z3614,(R (R Z7261 u75 75) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1874,(R (R Z5735 u56 56) u120 120),Z1874,Z1874⟩,⟨(R Z2847 u56 56),Z6712,(R Z2847 u56 56),(R Z2847 u56 56)⟩,⟨Z3874,(R (R Z7485 u16 16) u108 108),Z3874,Z3874⟩⟩,⟨⟨Z980,(R (R Z5339 u90 90) u93 93),Z980,Z980⟩,⟨(R Z2081 u120 120),(R (R Z5851 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 Z3182 62),Z6876,(R u62 Z3182 62),(R u62 Z3182 62)⟩,⟨(R (R (R Z4409 u56 56) u93 93) u120 120),(R Z7695 u28 28),(R (R (R Z4409 u56 56) u93 93) u120 120),(R (R (R Z4409 u56 56) u93 93) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4516,(R Z7757 u28 28),(R u65 Z29 65)⟩,⟨Z1077,(R Z5365 u90 90),Z1077,Z1077⟩,⟨(R u107 (R u99 Z2226 99) 107),Z5930,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3229,(R (R Z6913 u75 75) u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u7 Z317 7),(R Z4816 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,(R Z5550 u93 93),Z1235,Z1235⟩,⟨(R u107 Z2432 107),(R Z6216 u75 75),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3454,Z7096,Z3454,Z3454⟩⟩,⟨⟨Z550,(R (R Z5075 u84 84) u90 90),Z550,Z550⟩,⟨Z1650,Z5664,Z1650,Z1650⟩,⟨(R Z2661 u123 123),Z6472,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3735,Z7347,Z3735,Z3735⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5255 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1934,Z5767,Z1934,Z1934⟩,⟨(R u57 Z2945 57),(R Z6775 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4039 u56 56) u120 120),(R Z7553 u108 108),(R (R Z4039 u56 56) u120 120),(R (R Z4039 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4636 u117 117),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1114,(R Z5392 u90 90),Z1114,Z1114⟩,⟨Z2304,Z5986,Z2304,Z2304⟩,⟨(R u126 Z3302 126),(R Z6967 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4841,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),(R Z5579 u93 93),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6288,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3522,(R Z7141 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z599,(R Z5117 u84 84),Z599,Z599⟩,⟨(R u98 Z1756 98),Z5691,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2706,Z6532,Z2706,Z2706⟩,⟨Z3778,(R Z7398 u16 16),Z3778,Z3778⟩⟩,⟨⟨Z878,(R Z5288 u117 117),Z878,Z878⟩,⟨(R u71 Z2007 71),(R (R Z5786 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6807,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4259 u90 90) u93 93),(R Z7594 u28 28),(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨Z185,(R Z4716 u117 117),Z185,Z185⟩,⟨(R u7 Z1141 7),(R Z5411 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2348,Z6032,Z2348,Z2348⟩,⟨Z3352,(R Z7023 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4865 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),Z5606,(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u121 Z2535 121),(R Z6345 u16 16),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,(R Z7213 u75 75),Z3570,Z3570⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R Z5165 u84 84),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1838,(R Z5713 u117 117),Z1838,Z1838⟩,⟨(R u62 Z2780 62),(R Z6660 u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3837,(R (R (R Z7449 u16 16) u28 28) u108 108),Z3837,Z3837⟩⟩,⟨⟨Z940,(R Z5309 u117 117),Z940,Z940⟩,⟨Z2052,(R (R Z5836 u56 56) u120 120),Z2052,Z2052⟩,⟨Z3115,(R Z6842 u28 28),Z3115,Z3115⟩,⟨(R Z4311 u90 90),Z7641,(R Z4311 u90 90),(R Z4311 u90 90)⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),(R (R Z4781 u56 56) u120 120),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1177,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1177,Z1177⟩,⟨(R u126 Z2391 126),Z6116,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3422,Z7062,Z3422,Z3422⟩⟩,⟨⟨Z464,(R (R (R Z4898 u56 56) u117 117) u120 120),Z464,Z464⟩,⟨(R u91 Z1598 91),(R (R Z5635 u56 56) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u98 Z2602 98),Z6406,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3618,(R (R Z7279 u75 75) u108 108),Z3618,Z3618⟩⟩,⟨⟨(R Z754 u75 75),(R Z5198 u90 90),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1885,Z5742,Z1885,Z1885⟩,⟨Z2868,(R Z6727 u108 108),Z2868,Z2868⟩,⟨Z3878,(R Z7497 u108 108),Z3878,Z3878⟩⟩,⟨⟨Z989,(R Z5344 u90 90),Z989,Z989⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3197 126),(R Z6884 u75 75),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R Z4415 u93 93),Z7718,(R Z4415 u93 93),(R Z4415 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34696 ok34696)
