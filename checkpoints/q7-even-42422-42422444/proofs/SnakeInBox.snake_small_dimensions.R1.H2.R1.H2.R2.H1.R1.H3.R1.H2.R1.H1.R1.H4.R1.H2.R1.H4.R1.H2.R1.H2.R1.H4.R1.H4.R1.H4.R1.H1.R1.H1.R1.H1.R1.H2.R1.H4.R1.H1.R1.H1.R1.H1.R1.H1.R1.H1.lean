import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s39325 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277151) (lf 765688905285681164) (lf 90117)) (node (lf 88859811120685952419553286) (lf 125354526933016) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410282221763) (lf 864791191127326774) (lf 120410282221763) (lf 120410282221763)) (node (lf 109412288176133265261412394) (lf 1103503963892465676) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7379382255801213173892) (lf 83571943882776) (lf 12349243412) (lf 7379382255801213173892)) (node (lf 12819226795) (lf 119852807700520) (lf 12819226795) (lf 12819226795)) (node (lf 48933972369429) (lf 1026940568519524410) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523817079) (lf 16845832224) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 14630871130) (lf 11140382752) (lf 1812127763)) (node (lf 12953559213) (lf 7822338316140471222316) (lf 12953559213) (lf 12953559213)) (node (lf 123709622395033) (lf 954873079279550536) (lf 123709622395033) (lf 123709622395033)) (node (lf 17249018081) (lf 138000521101360) (lf 17249018081) (lf 17249018081))) (node (node (lf 14832279693) (lf 918844284475113544) (lf 891809488611885104) (lf 14832279693)) (node (lf 125907571876035) (lf 136352327729216) (lf 125907571876035) (lf 125907571876035)) (node (lf 1843297) (lf 9371972933313251541088) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 666607513118081032) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597573) (lf 3408231) (lf 738667310071709708) (lf 1597573)) (node (lf 58827026571307) (lf 8265006119719660945432) (lf 58827026571307) (lf 58827026571307)) (node (lf 100344827939107644646129676) (lf 9371864823832450269238) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911055) (lf 1130514567077117972) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017446539126980612) (lf 327691) (lf 765702099425329174) (lf 81000834017446539126980612)) (node (lf 12953460911) (lf 136347495776296) (lf 12953460911) (lf 12953460911)) (node (lf 119311307415701) (lf 1144050653250650170) (lf 119311307415701) (lf 119311307415701)) (node (lf 2039929) (lf 134702523777060) (lf 2039929) (lf 2039929))) (node (node (lf 117108257235077) (lf 17046683655) (lf 7231871364596804927524) (lf 117108257235077)) (node (lf 140200686117047) (lf 8412697176895033917484) (lf 140200686117047) (lf 140200686117047)) (node (lf 122610245066955) (lf 9371981927318366765128) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 134705074077790) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 1117004867103031372) (lf 1507408) (lf 6375596055)) (node (lf 8412634141899923931268) (lf 13691076684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564942040) (lf 1130484879457419272) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408183) (lf 84671522357256) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 7453340366678639755276) (lf 1409392645)) (node (lf 11068532859376786292772) (lf 9150566928849641881624) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731147) (lf 9371981917422762115126) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 138001460477974) (lf 974931) (lf 974931))) (node (node (lf 81605370723245044590002182) (lf 94567328596012) (lf 108857020432406) (lf 81605370723245044590002182)) (node (lf 65425170161703) (lf 819749694074175532) (lf 65425170161703) (lf 65425170161703)) (node (lf 135254830153938) (lf 8412670166292385923136) (lf 135254830153938) (lf 135254830153938)) (node (lf 2056411) (lf 1130496976098770982) (lf 2056411) (lf 2056411))) (node (node (lf 18143619751945) (lf 1144014369366392843) (lf 891802891542118436) (lf 18143619751945)) (node (lf 106115691421881) (lf 9372062976718496792620) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101305051) (lf 1008918473831350348) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 134703328395332) (lf 3244303) (lf 3244303))) (node (node (lf 2885984291) (lf 1026943867054456843) (lf 13288210502) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 125359358771296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13134604257418382426180) (lf 1103486371437723656) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3522881) (lf 828755799051681800) (lf 3522881) (lf 3522881)))) (node (node (node (lf 73735) (lf 3359103) (lf 972858889278242836) (lf 73735)) (node (lf 1433647) (lf 475176) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292496) (lf 1026930672914726970) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023603) (lf 138001058578458) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 12214919222) (lf 7305676349792728727578) (lf 1187857)) (node (lf 136902151184537) (lf 7527136367765052981292) (lf 136902151184537) (lf 136902151184537)) (node (lf 14564368585) (lf 9371981922920320254016) (lf 14564368585) (lf 14564368585)) (node (lf 69826438225983) (lf 134702523826218) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 7114014731) (lf 111061815083046) (lf 1269787)) (node (lf 14161584323) (lf 14227767354) (lf 14161584323) (lf 14161584323)) (node (lf 15101321435) (lf 9150593983432754987092) (lf 15101321435) (lf 15101321435)) (node (lf 3162395) (lf 1130534361910591562) (lf 3162395) (lf 3162395))) (node (node (lf 125905692565637) (lf 7084324427007554584600) (lf 125905692565637) (lf 125905692565637)) (node (lf 118760746303684) (lf 918834384642457654) (lf 118760746303684) (lf 118760746303684)) (node (lf 135805726941383) (lf 1130488178260787212) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244369) (lf 7969876220142187741192) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548871) (lf 3408225) (lf 693631310576697356) (lf 548871)) (node (lf 819750800901554310) (lf 139648178307096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981897982156300426) (lf 8043681236124437119030) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315742797) (lf 1103512759985618956) (lf 7315742797) (lf 7315742797))) (node (node (lf 1138699) (lf 918817895927611416) (lf 7305793440084505690132) (lf 1138699)) (node (lf 16040583343) (lf 109958276907048) (lf 16040583343) (lf 16040583343)) (node (lf 51133264076821) (lf 1144034160575987770) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523800631) (lf 138002265882656) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 15301640203) (lf 1507360) (lf 14161191059)) (node (lf 35738356244535) (lf 8486421102795223040044) (lf 35738356244535) (lf 35738356244535)) (node (lf 1794139) (lf 981894677043822664) (lf 1794139) (lf 1794139)) (node (lf 17248821441) (lf 134702926594110) (lf 17248821441) (lf 17248821441))) (node (node (lf 120958896783500) (lf 109960223342664) (lf 11811815472) (lf 120958896783500)) (node (lf 117111747322053) (lf 119860189937736) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332690018337) (lf 9372063005305799114848) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522857) (lf 7969660047360073564168) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597575) (lf 3391851) (lf 747674509326467084) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 7822320290746845429784) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120960038027460) (lf 8486457137089800208438) (lf 120960038027460) (lf 120960038027460)) (node (lf 1144045712428351662) (lf 1130525562193559572) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 11610988677) (lf 105562176487464) (lf 891806189405683734) (lf 11610988677)) (node (lf 12953460881) (lf 11543199788) (lf 12953460881) (lf 12953460881)) (node (lf 9002984002601856041108) (lf 8412616123096857378880) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 206716307144792) (lf 1130511269615927332) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 84022336846697872777953286) (lf 100064618299446) (lf 93469494558756) (lf 84022336846697872777953286)) (node (lf 140200551833759) (lf 9371927868729675431980) (lf 140200551833759) (lf 140200551833759)) (node (lf 9224371956933029675210) (lf 8265096220299510841420) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211529) (lf 134706147819630) (lf 3211529) (lf 3211529))) (node (node (lf 14966841503) (lf 116555346771979) (lf 891817185193279550) (lf 14966841503)) (node (lf 1630279) (lf 123159530176596) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 1130488177992351752) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 891787497707929608) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3473785) (lf 909804095912099852) (lf 4630814725)) (node (lf 103915728511147) (lf 9371981900930087698456) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893198023) (lf 954868679756480570) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 134704670638102) (lf 811091) (lf 811091))) (node (node (lf 1433745) (lf 954857688331354156) (lf 118753162035222) (lf 1433745)) (node (lf 101717107957927) (lf 8264961094718503436332) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 8265123235300205346880) (lf 1777753) (lf 1777753)) (node (lf 2105595) (lf 1130507971215212582) (lf 2105595) (lf 2105595))) (node (node (lf 10330573015638421454868) (lf 109955995090955) (lf 118758262374436) (lf 10330573015638421454868)) (node (lf 141300197744817) (lf 112162400469046) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101305045) (lf 9150611993433217990732) (lf 15101305045) (lf 15101305045)) (node (lf 3178773) (lf 1130534361507938372) (lf 3178773) (lf 3178773))) (node (node (lf 12013838499) (lf 1117015861950873696) (lf 130855172161606) (lf 12013838499)) (node (lf 40136939708425) (lf 139653010145376) (lf 40136939708425) (lf 40136939708425)) (node (lf 125909316706469) (lf 1130512367248523272) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227975) (lf 855785093397463048) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122439) (lf 3473791) (lf 891794094777696276) (lf 1122439)) (node (lf 7449485359) (lf 14227767336) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 954875276826345530) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 137999044706330) (lf 1859795) (lf 1859795))) (node (node (lf 2214731785) (lf 12885426187) (lf 93468823470106) (lf 2214731785)) (node (lf 136351858475160) (lf 8412580083304722071596) (lf 136351858475160) (lf 136351858475160)) (node (lf 16711950553) (lf 7822338331533634011208) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544365527102) (lf 1130512369530224682) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10404368998033136959498) (lf 139646432919563) (lf 130853024677926) (lf 10404368998033136959498)) (node (lf 15235342531) (lf 15435874362) (lf 15235342531) (lf 15235342531)) (node (lf 17114603743) (lf 9371981933915436531796) (lf 17114603743) (lf 17114603743)) (node (lf 3293467) (lf 2056272) (lf 3293467) (lf 3293467))) (node (node (lf 125355399856260) (lf 8412490000317058220056) (lf 125355399856260) (lf 125355399856260)) (node (lf 118760746303624) (lf 1026920777309962294) (lf 118760746303624) (lf 118760746303624)) (node (lf 1108016365720846502) (lf 1130493675819008012) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391829) (lf 7969885227341442498568) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286739) (lf 3539297) (lf 7453178237092054122508) (lf 286739)) (node (lf 8486322024707295297670) (lf 864774695634288664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 9150485880549023481910) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315497005) (lf 137998641659924) (lf 7315497005) (lf 7315497005))) (node (node (lf 614411) (lf 1035911486239457304) (lf 118757188632596) (lf 614411)) (node (lf 35737416605737) (lf 1026937269984591912) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974708232082422267924) (lf 1117015860944044090) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2040055) (lf 138003608223776) (lf 2040055) (lf 2040055))) (node (node (lf 1220629) (lf 15436177510) (lf 107757508788256) (lf 1220629)) (node (lf 69823350956087) (lf 8043735273822407524396) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232909905995) (lf 1008916274808094792) (lf 52232909905995) (lf 52232909905995)) (node (lf 3219847) (lf 134703463465030) (lf 3219847) (lf 3219847))) (node (node (lf 2214846491) (lf 1144024264971190283) (lf 891820490707484740) (lf 2214846491)) (node (lf 117111478853765) (lf 13422641224) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 1117019159479009382) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391789) (lf 101164196741128) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335443) (lf 3285391) (lf 8191120057635816423436) (lf 1335443)) (node (lf 95669055742090) (lf 9150485864056349065240) (lf 95669055742090) (lf 95669055742090)) (node (lf 120960037978252) (lf 9150566945342316298294) (lf 120960037978252) (lf 120960037978252)) (node (lf 1949872) (lf 16844587030) (lf 1949872) (lf 1949872))) (node (node (lf 7527046280383705464964) (lf 136348502523944) (lf 108863999754262) (lf 7527046280383705464964)) (node (lf 3959840803) (lf 116559775957036) (lf 3959840803) (lf 3959840803)) (node (lf 14564352199) (lf 8043699256020504772672) (lf 14564352199) (lf 14564352199)) (node (lf 1153058410315284664) (lf 134701180911652) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10256632915856606773254) (lf 864791188308672523) (lf 855785095276511268) (lf 10256632915856606773254)) (node (lf 1144019871287591070) (lf 9371954890327439704108) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 9224371956382669815962) (lf 9150539935839179931724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 138001460625470) (lf 3326217) (lf 3326217))) (node (node (lf 35736342700049) (lf 1008926169741606923) (lf 12751339582) (lf 35736342700049)) (node (lf 98531217785703672605851654) (lf 136353669906516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504023779) (lf 1130493675550572552) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 9127067656) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 9395896332) (lf 13221568645)) (node (lf 97318390243469) (lf 864785690750451752) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 1035933474257109050) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 138004682096662) (lf 2023669) (lf 2023669))) (node (node (lf 1695883) (lf 1008900883859898412) (lf 765696601867157530) (lf 1695883)) (node (lf 9076653869361651925158) (lf 900814488306401324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865737) (lf 8412724209487914467392) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105565) (lf 137999850012710) (lf 2105565) (lf 2105565))) (node (node (lf 119307280490633) (lf 116557561364538) (lf 96768163708966) (lf 119307280490633)) (node (lf 1153027620231151800) (lf 125356540198966) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1810645) (lf 1117004865827848268) (lf 1810645) (lf 1810645)) (node (lf 3211543) (lf 16443293766) (lf 3211543) (lf 3211543))) (node (node (lf 15235080355) (lf 136348502524010) (lf 14898937936) (lf 15235080355)) (node (lf 48933703852101) (lf 139653278580836) (lf 48933703852101) (lf 48933703852101)) (node (lf 134155788124324) (lf 1103500665089097736) (lf 134155788124324) (lf 134155788124324)) (node (lf 3195211) (lf 101164197216264) (lf 3195211) (lf 3195211)))) (node (node (node (lf 40134926082057) (lf 112159246352395) (lf 9932374036) (lf 40134926082057)) (node (lf 4228243495) (lf 15435874344) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 1035940071326974010) (lf 14295916739) (lf 14295916739)) (node (lf 2007157) (lf 16845586458) (lf 2007157) (lf 2007157))) (node (node (lf 5436088337) (lf 13690830859) (lf 7453340374375221149722) (lf 5436088337)) (node (lf 34638576115739) (lf 7527172396562072010796) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711884953) (lf 8486421118188385828936) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099734106302) (lf 1130522265135022122) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14698143899) (lf 1035933476472012864) (lf 108863060230186) (lf 14698143899)) (node (lf 1613893) (lf 109964048269376) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 8486511200076538052698) (lf 14967070927) (lf 14967070927)) (node (lf 3244321) (lf 16846094424) (lf 3244321) (lf 3244321))) (node (node (lf 30239321546787) (lf 100065759117336) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829979623499) (lf 1144014369366425654) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870067985174806694) (lf 1130507969470382092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539285) (lf 999873890375827464) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 765688905285763084) (lf 1106053)) (node (lf 26940786647049) (lf 1026904284635545624) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710789) (lf 8265060179407863906358) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438324303) (lf 1130496974890811412) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1663115) (lf 1143997877296545816) (lf 108856349032470) (lf 1663115)) (node (lf 11215908654132681342992) (lf 119853881704488) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530389) (lf 1117019159478976570) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114783927) (lf 1130494776941264932) (lf 17114783927) (lf 17114783927))) (node (node (lf 117108257235091) (lf 1138794) (lf 655392) (lf 117108257235091)) (node (lf 69823216672815) (lf 954857686116761644) (lf 69823216672815) (lf 69823216672815)) (node (lf 104576584825608357357961242) (lf 1026930673317609544) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3285391) (lf 16443179088) (lf 3285391) (lf 3285391))) (node (node (lf 2080595991) (lf 1008918476045942860) (lf 108863999836230) (lf 2080595991)) (node (lf 125907840311429) (lf 119860458373196) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025212121) (lf 138002266234954) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211569) (lf 999873890375352328) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3391859) (lf 882806691430170636) (lf 872488965)) (node (lf 26941055131685) (lf 8265096191712208519192) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 9150593966940080570422) (lf 6376005711) (lf 6376005711)) (node (lf 958563) (lf 138000118136854) (lf 958563) (lf 958563))) (node (node (lf 385035) (lf 11543863340) (lf 972881979022753814) (lf 385035)) (node (lf 100067571941522) (lf 126455380754476) (lf 100067571941522) (lf 100067571941522)) (node (lf 14967005383) (lf 9150503900445091135552) (lf 14967005383) (lf 14967005383)) (node (lf 1007723) (lf 1130525563267301412) (lf 1007723) (lf 1007723))) (node (node (lf 48929945346069) (lf 1026920777309929483) (lf 999900283352629284) (lf 48929945346069)) (node (lf 35738356162593) (lf 1035922479409578028) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241869901) (lf 981896876067078220) (lf 6241869901) (lf 6241869901)) (node (lf 3260685) (lf 16443228222) (lf 3260685) (lf 3260685))) (node (node (lf 10625756950164884619280) (lf 1117012563415990362) (lf 909834882237677636) (lf 10625756950164884619280)) (node (lf 13893181639) (lf 126458467762266) (lf 13893181639) (lf 13893181639)) (node (lf 15504007331) (lf 1130496974085505032) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 828753600028393480) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 101165002047508) (lf 11074183301)) (node (lf 792728653582860428) (lf 1008900880973791272) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750395977) (lf 918844280247222330) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007219) (lf 1130494776270176282) (lf 2007219) (lf 2007219))) (node (node (lf 1433759) (lf 94567328989228) (lf 6494019610548032061466) (lf 1433759)) (node (lf 1107989974220161190) (lf 1035922479140782124) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287234073) (lf 1026926275271098432) (lf 53332287234073) (lf 53332287234073)) (node (lf 1810621) (lf 16443031590) (lf 1810621) (lf 1810621))) (node (node (lf 118757524668552) (lf 123154631229498) (lf 12349390886) (lf 118757524668552)) (node (lf 5033730115) (lf 139650191573046) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701903) (lf 8412697198885266473044) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326231) (lf 1130522267282505802) (lf 3326231) (lf 3326231))) (node (node (lf 1351717) (lf 83566776352792) (lf 1351717) (lf 1351717)) (node (lf 119310502125765) (lf 16643981418) (lf 119310502125765) (lf 119310502125765)) (node (lf 13208400242012121219110) (lf 16442785800) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3440973) (lf 855758701360300040) (lf 3440973) (lf 3440973)))) (node (node (node (lf 79791760605869320014209030) (lf 774702701744422923) (lf 93468420816916) (lf 79791760605869320014209030)) (node (lf 11879702695) (lf 954863182198259752) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 1008922871206674490) (lf 1728659) (lf 1728659)) (node (lf 2040053) (lf 137999849668640) (lf 2040053) (lf 2040053))) (node (node (lf 11879456905) (lf 14228217940) (lf 118757591285786) (lf 11879456905)) (node (lf 11585104751532957909018) (lf 8486403088396713525292) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136903762026697) (lf 8043735289215570313288) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105599) (lf 1130534359763107882) (lf 2105599) (lf 2105599))) (node (node (lf 12684845205) (lf 1144019867529101376) (lf 118758665027626) (lf 12684845205)) (node (lf 55531042054213) (lf 123158187999296) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202699612319) (lf 1144034160576118874) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309861) (lf 16443621486) (lf 3309861) (lf 3309861))) (node (node (lf 56628003266595) (lf 112160387203096) (lf 56628003266595) (lf 56628003266595)) (node (lf 99740291233317385855918090) (lf 8043645207327418089526) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 1130514566540247052) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473755) (lf 130851011411976) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 792710503452557324) (lf 155653)) (node (lf 88859811120685952352403462) (lf 126454038577176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416439491) (lf 9150449851752004452406) (lf 120410416439491) (lf 120410416439491)) (node (lf 109412288167125515646877738) (lf 1130525561656688652) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 900799099506311300) (lf 83566776221707) (lf 855765298430066708) (lf 900799099506311300)) (node (lf 16040452267) (lf 136347495383080) (lf 16040452267) (lf 16040452267)) (node (lf 51132995625029) (lf 1035947767908483130) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147495) (lf 138001460477984) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 15033491552) (lf 11811553312) (lf 5570256915)) (node (lf 1581245) (lf 8043699245025388494892) (lf 1581245) (lf 1581245)) (node (lf 136904298930329) (lf 9150539933640156676168) (lf 136904298930329) (lf 136904298930329)) (node (lf 17249018049) (lf 1130522265537675312) (lf 17249018049) (lf 17249018049))) (node (node (lf 103364428988556) (lf 954873081225707592) (lf 108863462883376) (lf 103364428988556)) (node (lf 117111747289283) (lf 139650862661696) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690051161) (lf 9371981940512506298464) (lf 53332690051161) (lf 53332690051161)) (node (lf 3408169) (lf 666607513789169672) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1138823) (lf 3424615) (lf 90169349013516) (lf 1138823)) (node (lf 58827831877675) (lf 8412580072309605793816) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939109294114897932) (lf 8043735279319965663286) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911023) (lf 134700107169812) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797121270329483274) (lf 1138728) (lf 792723697592205334) (lf 9887797121270329483274)) (node (lf 106114751766673) (lf 139646433312808) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510330671253) (lf 7822320312737077985344) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693419988264583256) (lf 138001058660388) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14295408773) (lf 17046757502) (lf 7305658340891777351716) (lf 14295408773)) (node (lf 140200686117039) (lf 8486484153190006341676) (lf 140200686117039) (lf 140200686117039)) (node (lf 122610245066907) (lf 1117002666804592712) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 138003608961118) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 1144026463994478603) (lf 14497022040) (lf 6375858207)) (node (lf 8412670170696942895236) (lf 136353133035596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140752589668572) (lf 134699301388296) (lf 140752589668572) (lf 140752589668572)) (node (lf 3424567) (lf 747672307484590088) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3408249) (lf 7453376395475658784780) (lf 2483134469)) (node (lf 11068532857727317475340) (lf 9150593950447406153752) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989319) (lf 1144014369366818870) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 138001997414422) (lf 974899) (lf 974899))) (node (node (lf 1187979) (lf 864785690750451723) (lf 972886377069330454) (lf 1187979)) (node (lf 11437512784544503578662) (lf 7084369473998944649260) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135254427451590) (lf 954868681233039424) (lf 135254427451590) (lf 135254427451590)) (node (lf 1007725) (lf 1130500274633703462) (lf 1007725) (lf 1007725))) (node (node (lf 48930482233365) (lf 105562176487482) (lf 108862657576996) (lf 48930482233365)) (node (lf 106115691421873) (lf 12214288438) (lf 106115691421873) (lf 106115691421873)) (node (lf 14832853205) (lf 9150593979034708475980) (lf 14832853205) (lf 14832853205)) (node (lf 3260687) (lf 138001863278660) (lf 3260687) (lf 3260687))) (node (node (lf 2886000675) (lf 1026943869671735392) (lf 8191327255104513048646) (lf 2886000675)) (node (lf 1646665) (lf 126458870415456) (lf 1646665) (lf 1646665)) (node (lf 13134604257418382426148) (lf 1130507969201946632) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3547567) (lf 93467615510536) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3383707) (lf 999880487445118996) (lf 188423)) (node (lf 3288719403) (lf 12885426216) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502259728) (lf 109958276907066) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056419) (lf 1130507970409906202) (lf 2056419) (lf 2056419))) (node (node (lf 1140957193) (lf 12214255627) (lf 7453250302382673575962) (lf 1140957193)) (node (lf 105565532897432) (lf 7822284272944942678060) (lf 105565532897432) (lf 105565532897432)) (node (lf 16711885013) (lf 1116998268758081600) (lf 16711885013) (lf 16711885013)) (node (lf 14093884496544902529118) (lf 138001058709546) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 50031738740763) (lf 9329000506) (lf 11140726822) (lf 50031738740763)) (node (lf 15235326147) (lf 14630469690) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195727) (lf 9371954912317672259668) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195163) (lf 134704670638160) (lf 3195163) (lf 3195163))) (node (node (lf 94569074278532) (lf 7379472332187444281368) (lf 94569074278532) (lf 94569074278532)) (node (lf 972888033719779464) (lf 954863182198292534) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 135805726941351) (lf 134699569905676) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260753) (lf 8191237149027105013768) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 155659) (lf 3440993) (lf 6272586616372495335436) (lf 155659)) (node (lf 1035923583015338118) (lf 819738698957897752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981896882577490058) (lf 8265042165009354391606) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315742765) (lf 134700106694676) (lf 7315742765) (lf 7315742765))) (node (node (lf 106507) (lf 954846692946640920) (lf 108861583835156) (lf 106507)) (node (lf 1450033) (lf 981896874993221672) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 1026943867054456890) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 16442327072) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 15301959780) (lf 104458973855776) (lf 12013756563)) (node (lf 35738356244527) (lf 918828889097732140) (lf 35738356244527) (lf 35738356244527)) (node (lf 52233044189259) (lf 9371927884122838220872) (lf 52233044189259) (lf 52233044189259)) (node (lf 3162371) (lf 138001461477438) (lf 3162371) (lf 3162371))) (node (node (lf 990895282450497676) (lf 109958276907019) (lf 118759067680816) (lf 990895282450497676)) (node (lf 125907840344261) (lf 123158724870216) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332689952801) (lf 9371981942711529554020) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 8191020976244990836744) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3441003) (lf 828755799320117260) (lf 1204363)) (node (lf 90068884532267570048622602) (lf 8265042148516679974936) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713499443340) (lf 9150539923744552026166) (lf 112713499443340) (lf 112713499443340)) (node (lf 17248936113) (lf 16442884116) (lf 17248936113) (lf 17248936113))) (node (node (lf 13758472325) (lf 109960223064104) (lf 11408850966) (lf 13758472325)) (node (lf 864788446912544912) (lf 105564659515436) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002017000365523092) (lf 9150485886046581620800) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775325369) (lf 1130512369127571492) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10256524826167014998022) (lf 100059450884107) (lf 7231916400593078714404) (lf 10256524826167014998022)) (node (lf 864796144030826654) (lf 8412724198492798189612) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224371956933029675162) (lf 8412670172889455689804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227913) (lf 1130512370872401982) (lf 3227913) (lf 3227913))) (node (node (lf 122058542669978) (lf 116557561544788) (lf 108864402407486) (lf 122058542669978)) (node (lf 56629748359235) (lf 125358553464916) (lf 56629748359235) (lf 56629748359235)) (node (lf 6913040483) (lf 134699301470216) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 74772159660040) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 8191264172823892541452) (lf 9463472261)) (node (lf 97318390292621) (lf 1116976278525526040) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 981890277923356730) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 138003608223766) (lf 811059) (lf 811059))) (node (node (lf 1695889) (lf 981879286095626284) (lf 655382) (lf 1695889)) (node (lf 105015777091751) (lf 819749697295401004) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332425) (lf 8412697187890150195264) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056413) (lf 1130511269750145062) (lf 2056413) (lf 2056413))) (node (node (lf 10330573015638421454856) (lf 112155286781963) (lf 122056797306916) (lf 10330573015638421454856)) (node (lf 106115557171377) (lf 116560447045686) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101305037) (lf 9371972922318135263308) (lf 15101305037) (lf 15101305037)) (node (lf 3227925) (lf 1130514570432561222) (lf 3227925) (lf 3227925))) (node (node (lf 15235063971) (lf 1144037459110920203) (lf 13556645962) (lf 15235063971)) (node (lf 48933703852103) (lf 126459138850916) (lf 48933703852103) (lf 48933703852103)) (node (lf 134155788370116) (lf 1130514566271811592) (lf 134155788370116) (lf 134155788370116)) (node (lf 3260743) (lf 882806691161735176) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 3506559) (lf 81369229426708) (lf 1368199)) (node (lf 3154468903) (lf 14630469672) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 981896874993221690) (lf 5704933395) (lf 5704933395)) (node (lf 1859763) (lf 1103500666297057306) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 13422878792) (lf 909828290133966874) (lf 3288473609)) (node (lf 1116998273120780440) (lf 8486367059599694495788) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101272217) (lf 8043699260418551283784) (lf 15101272217) (lf 15101272217)) (node (lf 140204310388927) (lf 1130514568553513002) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10404369013426501148682) (lf 900825487650652224) (lf 96768432144426) (lf 10404369013426501148682)) (node (lf 14161633475) (lf 868410) (lf 14161633475) (lf 14161633475)) (node (lf 15101321375) (lf 1144030862041235540) (lf 15101321375) (lf 15101321375)) (node (lf 3326235) (lf 138004682096720) (lf 3326235) (lf 3326235))) (node (node (lf 1026915284114751620) (lf 8486276976612030644248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118760746287240) (lf 1035927976698921014) (lf 118760746287240) (lf 118760746287240)) (node (lf 1071983720075411622) (lf 1130494775330652172) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424597) (lf 108860778528776) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548883) (lf 3375461) (lf 693631313797922828) (lf 548883)) (node (lf 26940786663461) (lf 900803493190123544) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162635) (lf 9371846809433940754486) (lf 59928820162635) (lf 59928820162635)) (node (lf 1957999) (lf 1103472078591655956) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 83571944275992) (lf 765696601867108374) (lf 1155211)) (node (lf 35737416605713) (lf 116555346772008) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726246480931749908) (lf 1144037459110920250) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130743) (lf 2007072) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981044251920580612) (lf 868359) (lf 972886377069330464) (lf 10182981044251920580612)) (node (lf 34638576148527) (lf 8265096202707324796972) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909905947) (lf 9150593976835685220424) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227907) (lf 138001998348358) (lf 3227907) (lf 3227907))) (node (node (lf 2214846487) (lf 954875280517398604) (lf 909834889216999492) (lf 2214846487)) (node (lf 125907571875973) (lf 136352864600136) (lf 125907571875973) (lf 125907571875973)) (node (lf 12986944728738600517664) (lf 1144050653250650218) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457325) (lf 891787497707847688) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3309935) (lf 93467883945996) (lf 1597587)) (node (lf 94569476931722) (lf 9371846792941266337816) (lf 94569476931722) (lf 94569476931722)) (node (lf 1695823) (lf 9371927874227233570870) (lf 1695823) (lf 1695823)) (node (lf 17181819056) (lf 134701180551190) (lf 17181819056) (lf 17181819056))) (node (node (lf 139275) (lf 136348770959400) (lf 118759604551702) (lf 139275)) (node (lf 3959840787) (lf 119858310889516) (lf 3959840787) (lf 3959840787)) (node (lf 14967054535) (lf 8265060184905422045248) (lf 14967054535) (lf 14967054535)) (node (lf 9445854497302812229816) (lf 137999715794980) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1253401) (lf 900819990092513334) (lf 891813892295540772) (lf 1253401)) (node (lf 9371810785588483047582) (lf 1026915280154820652) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1810525) (lf 9371900864724097204300) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 1103500668712976446) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293657) (lf 1008926172627337306) (lf 118760007204926) (lf 53330676293657)) (node (lf 12027736546106405347334) (lf 139652204838996) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15369789635) (lf 1103473177297993736) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 828752500516749320) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 118756651761676) (lf 10000375941)) (node (lf 103915728511117) (lf 918828887084204072) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 105560230330426) (lf 16040845519) (lf 16040845519)) (node (lf 2056437) (lf 137999044313114) (lf 2056437) (lf 2056437))) (node (node (lf 1302663) (lf 1026915282100977708) (lf 84667764310042) (lf 1302663)) (node (lf 1107989974287311026) (lf 918828887084318764) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 48933972287513) (lf 8486511185782886891584) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105533) (lf 1103500667102363686) (lf 2105533) (lf 2105533))) (node (node (lf 119309428007061) (lf 119855827861562) (lf 855785095410728998) (lf 119309428007061)) (node (lf 1153027620231151792) (lf 126456051843126) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1810637) (lf 1144026463994724428) (lf 1810637) (lf 1810637)) (node (lf 3227927) (lf 16845946950) (lf 3227927) (lf 3227927))) (node (node (lf 12013887651) (lf 136348770959466) (lf 15972810832) (lf 12013887651)) (node (lf 44535120437257) (lf 15435907174) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 1130522262853320712) (lf 1892455) (lf 1892455)) (node (lf 3260747) (lf 972878683709308936) (lf 3260747) (lf 3260747)))) (node (node (node (lf 79790579942186610048679940) (lf 123154362793995) (lf 6272631656766815633428) (lf 79790579942186610048679940)) (node (lf 7449468967) (lf 868392) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 112157300195386) (lf 14295916691) (lf 14295916691)) (node (lf 991349) (lf 1130534358689366042) (lf 991349) (lf 991349))) (node (node (lf 5436219409) (lf 13691347020) (lf 891797393983979546) (lf 5436219409)) (node (lf 34638576050203) (lf 7822320301741961707564) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622493385) (lf 918844282260521032) (lf 123709622493385) (lf 123709622493385)) (node (lf 9445881521099733975230) (lf 1130525563669954602) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14698111123) (lf 105560230330375) (lf 111062083518506) (lf 14698111123)) (node (lf 55531042021443) (lf 112163071557696) (lf 55531042021443) (lf 55531042021443)) (node (lf 17114587355) (lf 1008926170412744794) (lf 17114587355) (lf 17114587355)) (node (lf 3277089) (lf 1130534362850115672) (lf 3277089) (lf 3277089))) (node (node (lf 30239724216359) (lf 10201022488) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 7379562420672666271798) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030211084331) (lf 1103489670241091596) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359067) (lf 9127460872) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 909804095509102604) (lf 1138821)) (node (lf 1333091880732508196) (lf 1143997876692008984) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 42336231399437) (lf 8412634131997808754742) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291535) (lf 134702523645972) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1155085) (lf 1143997876691730443) (lf 5368971286) (lf 1155085)) (node (lf 11215908654132681310224) (lf 1117012562409111592) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 117112149942421) (lf 1144040757645852730) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023655) (lf 1103475378200330276) (lf 2023655) (lf 2023655))) (node (node (lf 14295408787) (lf 16644104312) (lf 14496235552) (lf 14295408787)) (node (lf 96111964126363120197550110) (lf 9150539918246993887276) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 104576584825608357357895706) (lf 9150611991234194735176) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3318163) (lf 16845832272) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 112157300195339) (lf 13289062470) (lf 4228112411)) (node (lf 125908377182341) (lf 123158993305676) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345490649) (lf 1103458883646619656) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244337) (lf 9126985736) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3424627) (lf 909828289194442764) (lf 1409359877)) (node (lf 26941055131661) (lf 954846691000483864) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 9371954895824997842998) (lf 7449747535) (lf 7449747535)) (node (lf 958547) (lf 138000520839190) (lf 958547) (lf 958547))) (node (node (lf 647179) (lf 819749699509993516) (lf 12751192086) (lf 647179)) (node (lf 1499191) (lf 11543593004) (lf 1499191) (lf 1499191)) (node (lf 16577716423) (lf 9371864829330008408128) (lf 16577716423) (lf 16577716423)) (node (lf 1007707) (lf 16443015204) (lf 1007707) (lf 1007707))) (node (node (lf 18143619768329) (lf 100064887128118) (lf 12349374500) (lf 18143619768329)) (node (lf 175926223028272) (lf 9371981911925203976236) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321749) (lf 9150566957436944203852) (lf 6510321749) (lf 6510321749)) (node (lf 3326221) (lf 16845881406) (lf 3326221) (lf 3326221))) (node (node (lf 87046201075363972919787536) (lf 1117012563684425818) (lf 972885277557784644) (lf 87046201075363972919787536)) (node (lf 15503794375) (lf 14630600794) (lf 15503794375) (lf 15503794375)) (node (lf 1035953273856082082) (lf 1130500272620437512) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408193) (lf 7305658325498614562824) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 855765297221779476) (lf 13221666949)) (node (lf 846773498580123788) (lf 1026915279751708712) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53331750363153) (lf 954873077803057210) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056439) (lf 1130496975293464602) (lf 2056439) (lf 2056439))) (node (node (lf 1695903) (lf 1116987274916986924) (lf 828755800259641370) (lf 1695903)) (node (lf 106115288719513) (lf 94565114003500) (lf 106115288719513) (lf 106115288719513)) (node (lf 66526963769369) (lf 9371972915721065496640) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058959936684220) (lf 16845684774) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 118759605084308) (lf 125351036928007) (lf 882796791798988838) (lf 118759605084308)) (node (lf 5033746499) (lf 12885426234) (lf 5033746499) (lf 5033746499)) (node (lf 12913153249393756454942) (lf 8486484175180238897236) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3424537) (lf 1130525565817438282) (lf 3424537) (lf 3424537))) (node (node (lf 55528357437477) (lf 864774695634141208) (lf 55528357437477) (lf 55528357437477)) (node (lf 110514274869385) (lf 17046683754) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407143526599) (lf 16845438984) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457357) (lf 104462731952136) (lf 3457357) (lf 3457357)))) (node (node (node (lf 84122371432581) (lf 10201653272) (lf 96766955749396) (lf 84122371432581)) (node (lf 12819243183) (lf 981884780365135912) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 1117009263874179130) (lf 14698569923) (lf 14698569923)) (node (lf 2007269) (lf 138000118136864) (lf 2007269) (lf 2007269))) (node (node (lf 96766755176584) (lf 14630469639) (lf 101166075904032) (lf 96766755176584)) (node (lf 11585104751532957843482) (lf 900814490588217388) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 119311307448473) (lf 8265096218100487585864) (lf 119311307448473) (lf 119311307448473)) (node (lf 17249067233) (lf 1130507971886301232) (lf 17249067233) (lf 17249067233))) (node (node (lf 12684845197) (lf 1144019866924613643) (lf 972878686393663536) (lf 12684845197)) (node (lf 55531042086981) (lf 125357211287616) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114587343) (lf 9372063002007264231514) (lf 17114587343) (lf 17114587343)) (node (lf 3162407) (lf 16846274670) (lf 3162407) (lf 3162407))) (node (node (lf 88858040197222780681601030) (lf 116558433779736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 8265006136212335362102) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 58830516477995) (lf 134699570298892) (lf 58830516477995) (lf 58830516477995)) (node (lf 3490139) (lf 81373255860236) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 891789696731103244) (lf 286725)) (node (lf 127005875298467) (lf 10201415704) (lf 127005875298467) (lf 127005875298467)) (node (lf 8043708269824413548682) (lf 7527172402059630149686) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176132714901618730) (lf 16442818572) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 900803497552822404) (lf 864774700399067160) (lf 7969849205141493235732) (lf 900803497552822404)) (node (lf 12819226791) (lf 1008911876090232872) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 119853881704506) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 134703328296992) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 15033524320) (lf 104465953177632) (lf 10403094675)) (node (lf 1548461) (lf 8265060173910305767468) (lf 1548461) (lf 1548461)) (node (lf 136903761928345) (lf 9371900862525073948744) (lf 136903761928345) (lf 136903761928345)) (node (lf 2105569) (lf 1130525564072607792) (lf 2105569) (lf 2105569))) (node (node (lf 120956615032972) (lf 1008916276754251848) (lf 111062486171696) (lf 120956615032972)) (node (lf 125907840311491) (lf 112163608428616) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690051105) (lf 1117015860944126048) (lf 53332690051105) (lf 53332690051105)) (node (lf 3424553) (lf 828743704423596040) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1204359) (lf 3457383) (lf 7305658327697637818380) (lf 1204359)) (node (lf 58827831894059) (lf 864774698452910104) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 8265096208204882935862) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718415) (lf 137998642053140) (lf 17114718415) (lf 17114718415))) (node (node (lf 11611021453) (lf 3892641799) (lf 882795691481792534) (lf 11611021453)) (node (lf 12953460909) (lf 1144050653250650152) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834406084) (lf 8043681241621995257920) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 206716307161204) (lf 1130507971080994852) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 954846693886673028) (lf 17046683659) (lf 91270471270436) (lf 954846693886673028)) (node (lf 140200686117023) (lf 981879283881033772) (lf 140200686117023) (lf 140200686117023)) (node (lf 122610245001371) (lf 9372062992111659581512) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 2007224) (lf 3383707) (lf 3383707))) (node (node (lf 12819095707) (lf 981901273039798283) (lf 14899675230) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 139651667968076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140752589668568) (lf 137997836271624) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522871) (lf 101164196823048) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 891789697402585100) (lf 4630618117)) (node (lf 11068532859376786243596) (lf 9371954879332323426328) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731143) (lf 9372062982216054931510) (lf 7449731143) (lf 7449731143)) (node (lf 1007715) (lf 138002265882646) (lf 1007715) (lf 1007715))) (node (node (lf 1187975) (lf 900814492534374444) (lf 13288128534) (lf 1187975)) (node (lf 11437512784544503578646) (lf 7379517379178834346028) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135254830153926) (lf 9150539929242110165056) (lf 135254830153926) (lf 135254830153926)) (node (lf 893021) (lf 134702523793446) (lf 893021) (lf 893021))) (node (node (lf 48929945329673) (lf 105557411708939) (lf 972867685371740196) (lf 48929945329673)) (node (lf 106115691389105) (lf 105565330604086) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832853197) (lf 9371954907919625748556) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 1103500669115629636) (lf 3293455) (lf 3293455))) (node (node (lf 11208532131) (lf 123152416636939) (lf 118760544075846) (lf 11208532131)) (node (lf 44535120453701) (lf 15033253984) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076771388835266596) (lf 1130511267736879112) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162439) (lf 828759097586614280) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 3408255) (lf 9932292116) (lf 319495)) (node (lf 3288719399) (lf 13422362664) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632368042000) (lf 1117002666804314170) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056403) (lf 1130512368456482842) (lf 2056403) (lf 2056403))) (node (node (lf 2214731789) (lf 1105978) (lf 765696604417376282) (lf 2214731789)) (node (lf 136352328261814) (lf 8043645201829859950636) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564368537) (lf 1144019866924957760) (lf 14564368537) (lf 14564368537)) (node (lf 14093884496544902529086) (lf 1130507971483648042) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50031738707987) (lf 136348770959418) (lf 118758396592166) (lf 50031738707987)) (node (lf 13624729795) (lf 15033172026) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862875) (lf 9150611997831264501844) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244315) (lf 138003608223824) (lf 3244315) (lf 3244315))) (node (node (lf 125355869642914) (lf 7822194189957278826520) (lf 125355869642914) (lf 125355869642914)) (node (lf 110514207752328) (lf 981884780365168694) (lf 110514207752328) (lf 110514207752328)) (node (lf 131407143297191) (lf 137998104789004) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342673) (lf 107761266884616) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286731) (lf 3490145) (lf 7010456379322219577356) (lf 286731)) (node (lf 1035927981061849222) (lf 7084369463003828371480) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982089117834) (lf 8412616117599299239990) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315693645) (lf 137998641578004) (lf 7315693645) (lf 7315693645))) (node (node (lf 221195) (lf 981868290710913048) (lf 972858889278717972) (lf 221195)) (node (lf 35737416622125) (lf 1026932871938015272) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632900) (lf 1035951066443415610) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114800375) (lf 16844980256) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161240211) (lf 15436144742) (lf 12751192096) (lf 14161240211)) (node (lf 35738356244511) (lf 9150503889449974857772) (lf 35738356244511) (lf 35738356244511)) (node (lf 52233044189211) (lf 8412724213885960978504) (lf 52233044189211) (lf 52233044189211)) (node (lf 3187075) (lf 134703329247300) (lf 3187075) (lf 3187075))) (node (node (lf 120958896734348) (lf 1117002667811340360) (lf 972881985465417790) (lf 120958896734348)) (node (lf 112713432342661) (lf 125357748158536) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332555800609) (lf 1117018059967381604) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244331) (lf 81372987424776) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3457387) (lf 7010528436916257636364) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 8412616101106624823320) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120960038027404) (lf 9371900852629469298742) (lf 120960038027404) (lf 120960038027404)) (node (lf 2097390) (lf 16845537300) (lf 2097390) (lf 2097390))) (node (node (lf 112711552835717) (lf 123154362794024) (lf 11811553302) (lf 112711552835717)) (node (lf 1466419) (lf 109962706092076) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 9371846814931498893376) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303956054201) (lf 1103492970386636836) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10256632912558071889926) (lf 100064886734902) (lf 7305703376888051138596) (lf 10256632912558071889926)) (node (lf 1144019871287656622) (lf 1008900881645305900) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 9224371956933029609626) (lf 8486457149184428113996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260681) (lf 909831586185822270) (lf 3260681) (lf 3260681))) (node (node (lf 35736342749209) (lf 1117009264881107028) (lf 111063425695806) (lf 35736342749209)) (node (lf 56630151028807) (lf 126458065109076) (lf 56630151028807) (lf 56630151028807)) (node (lf 7181475939) (lf 137997836353544) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 972852292208558088) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 8781559983183671934988) (lf 10000343173)) (node (lf 95119232770189) (lf 9372062965723380514840) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 1008911876090232890) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 2007062) (lf 679987) (lf 679987))) (node (node (lf 1302667) (lf 1008900883591462956) (lf 14496235542) (lf 1302667)) (node (lf 135802102669479) (lf 9371765739143089799212) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769429) (lf 9150566950839874437184) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056381) (lf 1130512369261789222) (lf 2056381) (lf 2056381))) (node (node (lf 10330573015638421438472) (lf 112159514787898) (lf 130852890460196) (lf 10330573015638421438472)) (node (lf 141300197695665) (lf 119858981978166) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843421) (lf 1035940071595622476) (lf 1843421) (lf 1843421)) (node (lf 3277077) (lf 138001997496390) (lf 3277077) (lf 3277077))) (node (node (lf 11476983971) (lf 1144039658134208523) (lf 118760812511306) (lf 11476983971)) (node (lf 44535120453641) (lf 15301689444) (lf 44535120453641) (lf 44535120453641)) (node (lf 134155788370084) (lf 134699301863432) (lf 134155788370084) (lf 134155788370084)) (node (lf 3342663) (lf 891813890416492552) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 3539327) (lf 972858889278324756) (lf 1630343)) (node (lf 4228243499) (lf 15033172008) (lf 4228243499) (lf 4228243499)) (node (lf 1745107) (lf 1008918473160097850) (lf 1745107) (lf 1745107)) (node (lf 1728691) (lf 1130525562596212762) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 13422362635) (lf 972878684917268506) (lf 5435957257)) (node (lf 136352328261784) (lf 864785693569187884) (lf 136352328261784) (lf 136352328261784)) (node (lf 16711885001) (lf 8265060189303468556360) (lf 16711885001) (lf 16711885001)) (node (lf 140203773386943) (lf 138000118448170) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85232590957989897410068490) (lf 981890277923356683) (lf 12349423658) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 16643981370) (lf 15235375299) (lf 15235375299)) (node (lf 140202833862863) (lf 9372062998708729348180) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178785) (lf 1103503968992739416) (lf 3178785) (lf 3178785))) (node (node (lf 125355869642884) (lf 9150359763266782461976) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 100062672142390) (lf 1663051) (lf 1663051)) (node (lf 1108012517094375590) (lf 1130496974353940492) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3473749) (lf 111059801817096) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548899) (lf 3391845) (lf 8191048000041778364428) (lf 548899)) (node (lf 22542605918217) (lf 954846689523875864) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921869) (lf 7822338321638029361206) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324327) (lf 1130493676355878932) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1269899) (lf 83569997447179) (lf 891797393312530454) (lf 1269899)) (node (lf 91880723694654925561987088) (lf 1117009263874179112) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974726248130400518164) (lf 125351439925306) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114783975) (lf 2056224) (lf 17114783975) (lf 17114783975))) (node (node (lf 1243039678253408274) (lf 1106026) (lf 13288128544) (lf 1243039678253408274)) (node (lf 69823216705591) (lf 8412670155297269645356) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232909840411) (lf 9371954905720602493000) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 134703731900490) (lf 3252619) (lf 3252619))) (node (node (lf 4228128799) (lf 981896874993221643) (lf 107764488208452) (lf 4228128799)) (node (lf 125908377247941) (lf 139651399532616) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600452128) (lf 137997837049864) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522861) (lf 74772159578120) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597603) (lf 3482023) (lf 7305703363693911605260) (lf 1597603)) (node (lf 95668988559498) (lf 918817893981454360) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436465227) (lf 8412724203990356328502) (lf 5436465227) (lf 5436465227)) (node (lf 2097328) (lf 137999715434518) (lf 2097328) (lf 2097328))) (node (node (lf 385041) (lf 11543830572) (lf 1507350) (lf 385041)) (node (lf 12282388643) (lf 123156845821996) (lf 12282388643) (lf 12282388643)) (node (lf 16577716441) (lf 8412634137495366893632) (lf 16577716441) (lf 16577716441)) (node (lf 2056315) (lf 1103500666968145956) (lf 2056315) (lf 2056315))) (node (node (lf 18143619768341) (lf 918834388870463542) (lf 101166076264484) (lf 18143619768341)) (node (lf 1144019320927797406) (lf 9150611975841031946284) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510321755) (lf 8265123241897275113548) (lf 6510321755) (lf 6510321755)) (node (lf 3195149) (lf 1130522266477199422) (lf 3195149) (lf 3195149))) (node (node (lf 53330676293649) (lf 1026940571136852058) (lf 891820483728162884) (lf 53330676293649)) (node (lf 12027736546106338197510) (lf 123159932829786) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789603) (lf 1130494775062216712) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 7231862342004387381256) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 693635708220522516) (lf 11074117765)) (node (lf 103915460010125) (lf 954857684640038952) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412365) (lf 1116998268757737530) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007267) (lf 1103472078994309146) (lf 2007267) (lf 2007267))) (node (node (lf 1433735) (lf 1035922481624170540) (lf 10335027226) (lf 1433735)) (node (lf 1107986675685277862) (lf 981879282807029804) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 66526426865689) (lf 9150593972437638709312) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007261) (lf 1130522264866586662) (lf 2007261) (lf 2007261))) (node (node (lf 119309428007049) (lf 119852807700491) (lf 891813892429758502) (lf 119309428007049)) (node (lf 1153027620096901296) (lf 12214681654) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1826911) (lf 9372062994310682837068) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 1130534361642156102) (lf 3277079) (lf 3277079))) (node (node (lf 15235113123) (lf 139646433312779) (lf 122060286967896) (lf 15235113123)) (node (lf 48933703852041) (lf 136354877866086) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029808136231) (lf 1103503963624030216) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 999900281473581064) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79791760533807327459983364) (lf 83571943735320) (lf 6493992585651732906004) (lf 79791760533807327459983364)) (node (lf 7449600047) (lf 16643981352) (lf 7449600047) (lf 7449600047)) (node (lf 1794259) (lf 1117004865827602490) (lf 1794259) (lf 1794259)) (node (lf 958565) (lf 134701180551200) (lf 958565) (lf 958565))) (node (node (lf 9731940489) (lf 14228185172) (lf 108861986488346) (lf 9731940489)) (node (lf 32439015923739) (lf 8265042159511796252716) (lf 32439015923739) (lf 32439015923739)) (node (lf 136904298930389) (lf 9150503904843137646664) (lf 136904298930389) (lf 136904298930389)) (node (lf 9445881521099197104318) (lf 16443064362) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 981871590588432522) (lf 105560230330379) (lf 972870983906623530) (lf 981871590588432522)) (node (lf 46734412161093) (lf 116561118134336) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 9150593986731289870426) (lf 14967070879) (lf 14967070879)) (node (lf 3326241) (lf 16846143582) (lf 3326241) (lf 3326241))) (node (node (lf 56628003282983) (lf 105563317338136) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829979607107) (lf 7527136373262611120182) (lf 58829979607107) (lf 58829979607107)) (node (lf 59930565173291) (lf 1130512367516958732) (lf 59930565173291) (lf 59930565173291)) (node (lf 3391835) (lf 118756383326216) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 9395503116) (lf 1204357)) (node (lf 1333091880732491784) (lf 7379562404179991855128) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 44535388872717) (lf 918834386655871030) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503516619794991923246) (lf 1130507970007253012) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9887652990688889487364) (lf 94567328481320) (lf 118753161642006) (lf 9887652990688889487364)) (node (lf 106114751783085) (lf 1144034160575987752) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510599237829) (lf 136347495776314) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781943) (lf 1130496975964553252) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876933) (lf 16643981323) (lf 14898937888) (lf 10268876933)) (node (lf 106115691372719) (lf 9371900847131911159852) (lf 106115691372719) (lf 106115691372719)) (node (lf 104576584816600607743361050) (lf 1035937872572366920) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326211) (lf 134704671424600) (lf 3326211) (lf 3326211))) (node (node (lf 6375596059) (lf 112159515033676) (lf 111063023091786) (lf 6375596059)) (node (lf 8412670172896167502018) (lf 125358016593996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214564942040) (lf 1130480481410842632) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260721) (lf 6272586614173472079880) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2483101701) (lf 3473779) (lf 101164465651724) (lf 2483101701)) (node (lf 24741897609229) (lf 9150539907251877609496) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 8486529194683838267446) (lf 5302214727) (lf 5302214727)) (node (lf 1007735) (lf 16443179030) (lf 1007735) (lf 1007735))) (node (node (lf 385055) (lf 94561892663303) (lf 891820483057057814) (lf 385055)) (node (lf 34638307680295) (lf 136350985551916) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568621060294) (lf 8043735284817523802176) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1007675) (lf 16845668388) (lf 1007675) (lf 1007675))) (node (node (lf 48930482233367) (lf 1116992772475125814) (lf 7305766427282834440228) (lf 48930482233367)) (node (lf 175926223028256) (lf 1116987273641803820) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510321741) (lf 9371927886321861476428) (lf 6510321741) (lf 6510321741)) (node (lf 3162383) (lf 1130534361105285182) (lf 3162383) (lf 3162383))) (node (node (lf 1335331) (lf 1144034161180262490) (lf 13153992772) (lf 1335331)) (node (lf 15503777987) (lf 136354072559706) (lf 15503777987) (lf 15503777987)) (node (lf 1876069) (lf 134702523547656) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 747672310303211528) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 891794094777614356) (lf 13221798021)) (node (lf 846771849111306380) (lf 1116987273641295912) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 101553310987325458780586000) (lf 981894675969933370) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 1130500273828397082) (lf 2023651) (lf 2023651))) (node (node (lf 1695919) (lf 1144008871808172043) (lf 7010528444612839030810) (lf 1695919)) (node (lf 136902151184567) (lf 1144008871808286764) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426767385) (lf 1035933474525855808) (lf 66526426767385) (lf 66526426767385)) (node (lf 2089087) (lf 1130534359494672422) (lf 2089087) (lf 2089087))) (node (node (lf 972878684850651272) (lf 125351036928011) (lf 891803991053746214) (lf 972878684850651272)) (node (lf 13356277955) (lf 13422362682) (lf 13356277955) (lf 13356277955)) (node (lf 105785658228184424664121374) (lf 9150566961834990714964) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490073) (lf 16443326538) (lf 3490073) (lf 3490073))) (node (node (lf 88255274378863047984037892) (lf 94568200896536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119310502125705) (lf 139654620758136) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407143526567) (lf 1103512759717183496) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490125) (lf 7305793433487435923464) (lf 3490125) (lf 3490125)))) (node (node (node (lf 110511187435657) (lf 10201686040) (lf 855785094202769428) (lf 110511187435657)) (node (lf 16040468655) (lf 1116992771199516712) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 1144030862041055290) (lf 14698569875) (lf 14698569875)) (node (lf 2007253) (lf 138000520839200) (lf 2007253) (lf 2007253))) (node (node (lf 1204243) (lf 14630838362) (lf 882795691481792544) (lf 1204243)) (node (lf 11585104749883086422042) (lf 9150485875051465343020) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136903762026649) (lf 8412670170690432434248) (lf 136903762026649) (lf 136903762026649)) (node (lf 17249067201) (lf 1130512369932877872) (lf 17249067201) (lf 17249067201))) (node (node (lf 14832328845) (lf 918844280247222279) (lf 12349472816) (lf 14832328845)) (node (lf 112713432342723) (lf 126456722931776) (lf 112713432342723) (lf 112713432342723)) (node (lf 17114587295) (lf 8486529217773582450784) (lf 17114587295) (lf 17114587295)) (node (lf 3227943) (lf 5682227753418909384712) (lf 3227943) (lf 3227943))) (node (node (lf 88859811084653856798556166) (lf 119856968712216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813212455107) (lf 8412580088802280210486) (lf 113813212455107) (lf 113813212455107)) (node (lf 109412288176133265261609034) (lf 137998105182220) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539291) (lf 693631310174011404) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 548869) (lf 3375457) (lf 9395421196) (lf 548869)) (node (lf 127005875364007) (lf 136349643374616) (lf 127005875364007) (lf 127005875364007)) (node (lf 927853687049044106) (lf 7822320307239519846454) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742821) (lf 16845471756) (lf 7315742821) (lf 7315742821))) (node (node (lf 900803498022609030) (lf 900803497418096664) (lf 104463537258516) (lf 900803498022609030)) (node (lf 16040452263) (lf 1116998268757737512) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076869) (lf 1117012562409111610) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800679) (lf 138001997414432) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 15301927012) (lf 118759604551712) (lf 12013707411)) (node (lf 1564735) (lf 8412634126500250615852) (lf 1564735) (lf 1564735)) (node (lf 9150593986187708924056) (lf 8412697192288196706376) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2105537) (lf 1130534360165761072) (lf 2105537) (lf 2105537))) (node (node (lf 120958896783508) (lf 1035937874518523976) (lf 972874282441506864) (lf 120958896783508)) (node (lf 125908377182403) (lf 116561655005256) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018385) (lf 1144037459111002208) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457321) (lf 666607517010395144) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335431) (lf 3359083) (lf 7453232280287582666764) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 9371810764144247308312) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793800333) (lf 8412670160794827784246) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718383) (lf 1103500665894404116) (lf 17114718383) (lf 17114718383))) (node (node (lf 13758505101) (lf 3892641803) (lf 792726996127137814) (lf 13758505101)) (node (lf 11879686289) (lf 100067101294636) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406036) (lf 8265042170506912530496) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693419988264583256) (lf 1103489671851704356) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 30238247673875) (lf 17046790270) (lf 7453250307880231714852) (lf 30238247673875)) (node (lf 140200551833775) (lf 9150566939844758159404) (lf 140200551833775) (lf 140200551833775)) (node (lf 120410684874907) (lf 8043735291414593568844) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 2056376) (lf 3178761) (lf 3178761))) (node (node (lf 14966579355) (lf 1008922873824018516) (lf 15973417070) (lf 14966579355)) (node (lf 8412670172896167501956) (lf 119860995244116) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 140752589652184) (lf 1103466580228128776) (lf 140752589652184) (lf 140752589652184)) (node (lf 3359035) (lf 855758700152094728) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 108861046964236) (lf 4630683653)) (node (lf 97318390292645) (lf 8486529178191163850776) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 900825483422728250) (lf 7449862223) (lf 7449862223)) (node (lf 1007699) (lf 16844980246) (lf 1007699) (lf 1007699))) (node (node (lf 1302673) (lf 918828891312324652) (lf 13556596758) (lf 1302673)) (node (lf 105015777091763) (lf 7527091331768779194412) (lf 105015777091763) (lf 105015777091763)) (node (lf 135254830104774) (lf 9371900858127027437632) (lf 135254830104774) (lf 135254830104774)) (node (lf 1711434936395595868) (lf 138001058676774) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 48930482233353) (lf 109960223064122) (lf 11006509092) (lf 48930482233353)) (node (lf 141300197744825) (lf 109963377180726) (lf 141300197744825) (lf 141300197744825)) (node (lf 1810651) (lf 1026932872340865100) (lf 1810651) (lf 1810651)) (node (lf 3326223) (lf 16443277380) (lf 3326223) (lf 3326223))) (node (node (lf 11476967587) (lf 123154631311456) (lf 122059079008326) (lf 11476967587)) (node (lf 48933166964805) (lf 136354475212896) (lf 48933166964805) (lf 48933166964805)) (node (lf 13134604257418382180388) (lf 1103490769484300296) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3211591) (lf 96766150443016) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 3441023) (lf 101165002129428) (lf 581639)) (node (lf 4228259887) (lf 13690830888) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 1144024264971190330) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 1130514567479771162) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 475147) (lf 8191120065332397817882) (lf 5435957261)) (node (lf 1116998273120780440) (lf 8265006130714777223212) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101272265) (lf 9372062987713613070400) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902398014) (lf 1130511270018580522) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10404224882845061103626) (lf 139647037456442) (lf 122056931524646) (lf 10404224882845061103626)) (node (lf 14161600707) (lf 15301640250) (lf 14161600707) (lf 14161600707)) (node (lf 15101321423) (lf 9150621005030519259220) (lf 15101321423) (lf 15101321423)) (node (lf 3277083) (lf 2007120) (lf 3277083) (lf 3277083))) (node (node (lf 1026915284114751620) (lf 8264916047727113371672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972888033719779464) (lf 1008906378532044854) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1108016365720846534) (lf 1103472078054785036) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3375445) (lf 891787498379329544) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548875) (lf 3514795) (lf 7305604284502109274124) (lf 548875)) (node (lf 1035927981531652230) (lf 9371765728147973521432) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 8486403093894271664182) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 134700106776596) (lf 7315693613) (lf 7315693613))) (node (node (lf 352267) (lf 1008889888475185176) (lf 9932767252) (lf 352267)) (node (lf 35737416622121) (lf 1117004865827602472) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400632852) (lf 123152416636986) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 134704670638112) (lf 16712130791) (lf 16712130791))) (node (node (lf 945853788618653843) (lf 15435874315) (lf 891820483057057824) (lf 945853788618653843)) (node (lf 69823350956091) (lf 9371864818334892130348) (lf 69823350956091) (lf 69823350956091)) (node (lf 51133398212635) (lf 8486511190180933402696) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195139) (lf 138001864130628) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 1144024265575612488) (lf 12752191550) (lf 1302559)) (node (lf 125908377215173) (lf 126457259802696) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332287299617) (lf 1144039658134257764) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326251) (lf 74768938352648) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597579) (lf 3506539) (lf 7453250294686092181516) (lf 1597579)) (node (lf 783720904639398026) (lf 900803495471939608) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990904631520952460) (lf 981884781439172662) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17181819056) (lf 137999044263958) (lf 17181819056) (lf 17181819056))) (node (node (lf 13758734477) (lf 123151745089547) (lf 104465953177622) (lf 13758734477)) (node (lf 3959873587) (lf 112161729380396) (lf 3959873587) (lf 3959873587)) (node (lf 14967054547) (lf 7822338327135587500096) (lf 14967054547) (lf 14967054547)) (node (lf 1153058410315284696) (lf 1130514568150859812) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10256632915856673923078) (lf 864791193073483830) (lf 96768029491236) (lf 10256632915856673923078)) (node (lf 1144019871287656606) (lf 9150593961442522431532) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 9224362949183415074970) (lf 954875278302806092) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293449) (lf 1130514569895690302) (lf 3293449) (lf 3293449))) (node (node (lf 53330676293663) (lf 1144030862041055243) (lf 972881979022901310) (lf 53330676293663)) (node (lf 12027628456416746422278) (lf 14227947604) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7181492323) (lf 1103472077786349576) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 999873890375434248) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 972854491232206860) (lf 11074084997)) (node (lf 103915728511141) (lf 11543085096) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972615) (lf 1026926274868150330) (lf 14966972615) (lf 14966972615)) (node (lf 111830139851395718072385586) (lf 2056214) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433739) (lf 1008900880973791243) (lf 14898937878) (lf 1433739)) (node (lf 855785096552530086) (lf 864785690750566444) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 53332287332377) (lf 9371927879724791709760) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105589) (lf 1130514568285077542) (lf 2105589) (lf 2105589))) (node (node (lf 101715094446217) (lf 116553870163979) (lf 7305703377987562766374) (lf 101715094446217)) (node (lf 9445602264933595545776) (lf 123157516910646) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14832804045) (lf 9371981929517390020684) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 1130525565549002822) (lf 3162391) (lf 3162391))) (node (node (lf 12013854883) (lf 1144040758518464614) (lf 14496235600) (lf 12013854883)) (node (lf 48933166964745) (lf 136354743648356) (lf 48933166964745) (lf 48933166964745)) (node (lf 1099004218327990436) (lf 137997836746760) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457353) (lf 909828288926007304) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122313) (lf 83571943604235) (lf 999880487445200916) (lf 1122313)) (node (lf 7449468971) (lf 15301640232) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 1026932871938015290) (lf 14698586323) (lf 14698586323)) (node (lf 9224480056518695862450) (lf 16442933274) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604689) (lf 13691314252) (lf 12349292570) (lf 3288604689)) (node (lf 34638576115755) (lf 9371810775139363586092) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564270233) (lf 8412634141893413404744) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099734106334) (lf 1103500667370799146) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10671579283) (lf 1008911876090232843) (lf 891806190077001770) (lf 10671579283)) (node (lf 8338874188302428700867) (lf 17046683706) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202833862815) (lf 8412724223781565628506) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211553) (lf 16443441240) (lf 3211553) (lf 3211553))) (node (node (lf 1368103) (lf 9371720692151699734552) (lf 1368103) (lf 1368103)) (node (lf 58829174317131) (lf 1116992771199549494) (lf 58829174317131) (lf 58829174317131)) (node (lf 1108016365720617126) (lf 134702523580428) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490133) (lf 972852292208951304) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 8781343810401557757964) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 1008889885857628184) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132458688581) (lf 8043699250522946633782) (lf 51132458688581) (lf 51132458688581)) (node (lf 61030076833871) (lf 1103473178103300116) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1400971) (lf 1116976279532273688) (lf 12348293142) (lf 1400971)) (node (lf 11215841098488869093392) (lf 1144030862041055272) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307530437) (lf 1144039658134208570) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089207) (lf 138004682096672) (lf 2089207) (lf 2089207))) (node (node (lf 10268876947) (lf 868363) (lf 118753162035232) (lf 10268876947)) (node (lf 69823216705583) (lf 8486457131592242069548) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584825608357357961290) (lf 8486529204579442917448) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260675) (lf 138002266783818) (lf 3260675) (lf 3260675))) (node (node (lf 6375612447) (lf 981896878281670732) (lf 13154844740) (lf 6375612447)) (node (lf 117111747289221) (lf 116561923440716) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944727638820388896) (lf 137999716098084) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3178801) (lf 972852292208476168) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 96766418878476) (lf 7158066364012550996100)) (node (lf 1417261) (lf 9150503878454858579992) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 8486511180285328752694) (lf 5436465223) (lf 5436465223)) (node (lf 974965) (lf 137999849668630) (lf 974965) (lf 974965))) (node (node (lf 253963) (lf 11543085067) (lf 104458973855766) (lf 253963)) (node (lf 12282388627) (lf 125355869110316) (lf 12282388627) (lf 12282388627)) (node (lf 16577667271) (lf 918839884214009920) (lf 16577667271) (lf 16577667271)) (node (lf 1040507) (lf 1103503965503078436) (lf 1040507) (lf 1040507))) (node (node (lf 13745439023113) (lf 981884783653765174) (lf 972878685588357156) (lf 13745439023113)) (node (lf 1581121) (lf 9371972904725949218860) (lf 1581121) (lf 1581121)) (node (lf 6241869909) (lf 8412697194487219961932) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 1130525565012131902) (lf 3244301) (lf 3244301))) (node (node (lf 10625612834976808763408) (lf 119853881704459) (lf 108864805060676) (lf 10625612834976808763408)) (node (lf 13490512067) (lf 125358956118106) (lf 13490512067) (lf 13490512067)) (node (lf 15504007363) (lf 1103475376321282056) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 90169080578056) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 81366008119316) (lf 13221601413)) (node (lf 846773498580123812) (lf 981879282806915112) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53331750412361) (lf 1144019866924613690) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007251) (lf 1130493676758532122) (lf 2007251) (lf 2007251))) (node (node (lf 1695879) (lf 94565113888779) (lf 6272640667264605274138) (lf 1695879)) (node (lf 1107989974287311014) (lf 1008900880973905964) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 66526963769417) (lf 9371954901322555981888) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007229) (lf 1130525563401519142) (lf 2007229) (lf 2007229))) (node (node (lf 101165338624136) (lf 119856096297018) (lf 972878685722574886) (lf 101165338624136)) (node (lf 1597507) (lf 136351656640566) (lf 1597507) (lf 1597507)) (node (lf 69825498701915) (lf 8265123246295321624660) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 138002265931850) (lf 3293463) (lf 3293463))) (node (node (lf 8338730055520019054755) (lf 10200875032) (lf 130856380121176) (lf 8338730055520019054755)) (node (lf 12101460473106039078920) (lf 139653412798566) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13208400242012121219142) (lf 1130525561388253192) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391821) (lf 12349145096) (lf 3391821) (lf 3391821)))) (node (node (node (lf 79791760605864921497911300) (lf 83565568262155) (lf 6494019607249497178132) (lf 79791760605864921497911300)) (node (lf 11879702699) (lf 17046683688) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 981901273039798330) (lf 1728707) (lf 1728707)) (node (lf 958549) (lf 137999715434528) (lf 958549) (lf 958549))) (node (node (lf 11879456909) (lf 14227767307) (lf 972862187813601306) (lf 11879456909)) (node (lf 11585104751532957909034) (lf 8412616112101741101100) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709622493337) (lf 9371864833728054919240) (lf 123709622493337) (lf 123709622493337)) (node (lf 17249067257) (lf 16845717546) (lf 17249067257) (lf 17249067257))) (node (node (lf 10403094669) (lf 1116998269764829248) (lf 11409162282) (lf 10403094669)) (node (lf 55530505183301) (lf 119859653066816) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202699612367) (lf 9371954915616207143002) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227941) (lf 1130534363252768862) (lf 3227941) (lf 3227941))) (node (node (lf 56628540153895) (lf 109961363914776) (lf 56628540153895) (lf 56628540153895)) (node (lf 99739700883462732043010058) (lf 7822284278442500816950) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 59930564976683) (lf 1103492968776024076) (lf 59930564976683) (lf 59930564976683)) (node (lf 3440987) (lf 122054918258696) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 7305649320498383061004) (lf 1335429)) (node (lf 1400875) (lf 7822284261949826400280) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 9150503894947532996662) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718439) (lf 1130512368053829652) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797105876965343236) (lf 1105960) (lf 262166) (lf 9887797105876965343236)) (node (lf 11879702701) (lf 1117015860944044072) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237781) (lf 139646433312826) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023607) (lf 1130500274499485732) (lf 2023607) (lf 2023607))) (node (node (lf 14295441557) (lf 16644137080) (lf 15972810784) (lf 14295441557)) (node (lf 106115691372703) (lf 8265123224305089069100) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610379350219) (lf 9150620998433449492552) (lf 122610379350219) (lf 122610379350219)) (node (lf 3449251) (lf 138003206307928) (lf 3449251) (lf 3449251))) (node (node (lf 4228112407) (lf 1117004866834595916) (lf 13557497930) (lf 4228112407)) (node (lf 7822338331541218279556) (lf 126457528238156) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709958095064) (lf 1103463281693196296) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359031) (lf 828747002958528520) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 12349177868) (lf 4630585349)) (node (lf 26941055082509) (lf 9371900836136794882072) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 9371972910223507357750) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 16845832214) (lf 974947) (lf 974947))) (node (node (lf 647215) (lf 94561892663307) (lf 107757508788246) (lf 647215)) (node (lf 34638307581975) (lf 139649520484396) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060287918278) (lf 8265096213702441074752) (lf 122060287918278) (lf 122060287918278)) (node (lf 2089211) (lf 1130534359360454692) (lf 2089211) (lf 2089211))) (node (node (lf 48929945346057) (lf 1144014369970962486) (lf 107763145932836) (lf 48929945346057)) (node (lf 175926222913568) (lf 1144008871808679980) (lf 175926222913568) (lf 175926222913568)) (node (lf 6241820749) (lf 8412724216084984234060) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 1130512371275055172) (lf 3211535) (lf 3211535))) (node (node (lf 2617548835) (lf 1144034160575987723) (lf 111063962566726) (lf 2617548835)) (node (lf 15503843527) (lf 139652607492186) (lf 15503843527) (lf 15503843527)) (node (lf 59930162520133) (lf 138001058430984) (lf 59930162520133) (lf 59930162520133)) (node (lf 3506497) (lf 91268592222216) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 3539325) (lf 81369229344788) (lf 1105927)) (node (lf 846773498580074636) (lf 12214255656) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12396576851988690042896) (lf 1008916274136809530) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023635) (lf 134702523695130) (lf 2023635) (lf 2023635))) (node (node (lf 7600842271574581133446) (lf 1144008872681259052) (lf 7231889373497756303386) (lf 7600842271574581133446)) (node (lf 136901614297241) (lf 7379562415175108132908) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101272277) (lf 9150620994035402981440) (lf 15101272277) (lf 15101272277)) (node (lf 69826975096895) (lf 1130500274902138922) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 118759605084296) (lf 9060565050) (lf 108862791794726) (lf 118759605084296)) (node (lf 13624713411) (lf 13690830906) (lf 13624713411) (lf 13624713411)) (node (lf 12913288357382577569822) (lf 9371927890719907987540) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3522841) (lf 16845979722) (lf 3522841) (lf 3522841))) (node (node (lf 125905692565667) (lf 774702702684110872) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502109321) (lf 900819985864540214) (lf 119310502109321) (lf 119310502109321)) (node (lf 127008828350631) (lf 137998104707084) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178833) (lf 882780299124572168) (lf 3178833) (lf 3178833)))) (node (node (node (lf 684626317392527492) (lf 819738704125280280) (lf 972878684514615316) (lf 684626317392527492)) (node (lf 11745452199) (lf 116553870164008) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 1008926169741606970) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 16443179040) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 14630469643) (lf 11006148640) (lf 1543675923)) (node (lf 94905178124557991190806554) (lf 9371846803936382615596) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136904298930377) (lf 8486457146985404858440) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105593) (lf 1130514568956166192) (lf 2105593) (lf 2105593))) (node (node (lf 12684796045) (lf 918844280247222283) (lf 104465416306736) (lf 12684796045)) (node (lf 117111478853827) (lf 12885770304) (lf 117111478853827) (lf 117111478853827)) (node (lf 9371954918371161129118) (lf 1026943867457142880) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260711) (lf 828739306377019400) (lf 3260711) (lf 3260711))) (node (node (lf 88859811120682653817520134) (lf 123155503644696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410416455883) (lf 8486367065097252634678) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288176133265261609002) (lf 1103500665357533196) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3211615) (lf 738667307118805004) (lf 3211615) (lf 3211615)))))))
set_option maxRecDepth 524288 in
private def p39325 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dd4933937910c94dd63608bbb0cb619942aa855726ea2f129bdc6890d6a19cc352884326f3215c3d49360a5f70a2497d53778d7e2f6a9bac4e909814dce987878ca6e30a2c931c6130c5d1e9e93187a6a6df211c422536b8e8a030264fd34303191fa642b87e898870cdc621936b193d4db635f8adb167e0c3c5764c438d7e310c184831519c9310e35f8c43061e3002934c33b24d21e9a9b5c31117d94da679784411e794d9604a9364a6cf069419a5365846608c401880d925194d8e01c803b1be205dc70e5361855e0c5417c535f827604dc708535d90c6218493b535b9cb617e4733529d818e4a72906d20d1b514d66229857ea6af0d6c00b53558bca131a9a9c10525954d460e281e2a6931afc9a4534f85be0cb29a6c28b26971b2431a5349866a0b6c19853279d12064c7224e2fa64e38bc0c88e30a68f39ec0c98e388e2308a406087110f154d1614592faa68703d403f53418d823bac9188ee8a67f084c10b8db0a67b1dc499dc83f0e554ce63608dcb24623722992c065042e4c9299bc2bb26114cd6031812aa66704ec0db530980c64c22998c0f301814cbe43187a6a65b036c19a532b8d8248c47a6532981de03ac6d65327832606647295325807601ca95bcecf0baa3d2a39ac8510e6947e695b82968e4b193c36391f9106d1b9e39286e6a64721443c553078e7a213c39947158e820302386c0c10e7a1d0438687150e4e1f249838076a64320fc3e4531f837a08d298ec35b07694c6e0188234a63348c47a7531780fe013470c531582024c2a989c073000604a2988c04d00fd4c3698680c0a6174c2c060530f907e1d4a986c753107e1d02985c743245204a2984c0c10e821c543a98130a60f001c1d853058bf23912981c08d011e396a980c61515714bfe427874ea5a7018c96952fd850a01ac16582088ecf20c43b3529b8d9a1b2435f80c725354bee36486329d533aa46d883c91d554be619b81b6a5ef1afc1a292c385960cb23bdd2c30ef54bd60cc8128a5e70a1416a52f18e1a1d3c09552ef909e1dea976c06900fd4bae4288762a5d304cc0db52e78d9a096c12f809705024b960e38234a5c7213c3e247d3886e019c0ce80c10e821c543e483ae8e331d8c388c8510e7d00260b487630ece1c4438c873f0fa6030400483f6a5c31c3496fc76d03714b3e0808063259d4a7636686c90d7e4a7296ec6bf0662037c19b843325b706dc96cc0c1256b4ad43b652d78cce196c03582d5255d4b5606382aaa5a70404968c0c1259f1d04966c7150ea604aa965c1a525194b263aa88310efd4b1e0948073258b1d3c961c84f0e4d07b604b81eca4430264910471b8e361e02960d231098d4afe025807ea57b2194414c85710514aee3c080c10e361d120f6c281046107960f2801f03d94ae60e181faa56f03043cb92b5909e1cf2959c6c1088610fc958cf5524623d82957c6bf01a6035419a52ad84f618ba955c14f030d4aa635f92a7818e032419a52a580d60a14951c1c5041102160348084a5431284092529f80d60a140e2820aa53b032407c929b86aa0cc294cc6810dca4a5e8f486a2a52b0084949c03503c54a46343928f8dca1c96430872510a7214c363528d8d824a2e04a8174a3d71a048f552898cca196c1e0844f09810cbe364862c865b0cbc06c832ca50f1afc1448629250b036c19852838df2187c37852818d3e0b6c15a82d28f4b19f41c4854f09491c8e39187a4a4ff19f427186b2839f073c0e8866ea4870c0c2a992428e43123c3f786a70e42212a93ec0a7086149ee1b88430a4f31a0c35152778d024972926d24d0f4d1c7e422871f0f7a0cea93ac2b5006d49ce34986790e060b743595271901a1c843df833ca4df1a7c936c6790dfe1aba935c1cb006d49a639287b8a4cf1a24373526583660cf2931c7250f720cf23cfc8630f3d49862c887e910ae202292fc67d08da13942a8811f094d497635b86e6a4b71c7c3de52598aa21b6a92bc3bd06dd4956381924a907720ec32747eb908e1faa929c6bf0d1a1bc23aec7210eb949463fd880f0f5d493e3f387f390c61fca926c8631081492e33c86aea4931c7c3d182c4a48f0aa415080dea48b00c401985baa487029c0c452018cc61954900524186061b6a91fc27f045d48f62c8923b908a211c40552398cf6172a91bc6f70d6148d600e8033073d48ce03480f900fd13161b284c4a46302642248365081948be35f86fd06021b6a916c3cb1fd548ae3e5922990621d52913c0d101ae00da912c6c7102e211c42c41cb8392072c33752238132375c910c44b0819487e34886aea43b18b431a827d2437114c06f52198a9610b290bc65d0cd2130290ac43508c1484e2a58430993f1afc64f521180d203e4041520f909e1f7a262c0990892101225fc4c50cbe12fa906cdcb0a2a375a905c6c70676215442b87baa4131a1426d86a6a40f154c902c3050db5480e332865724030c0c8ffc5530db547f629c86bb07e218248fdc5170d8e1fcc8fcc86310a547de1418230a3eb19cc35285c323e7210c40ac857102947c612086c70f2620d442d51ef8a961b6a8f6c6bb0a720fc428e51eb8d4a1b948f4c84123cf218c43051e58cd2197c2f685e7050e08228f1c67309ae1aa28f0c6730d0a1a9a8efc47108e600da8eec6bd055e0c2417b51db839a09fc10851d983ee086a351c6730d45) (ReplayFast.packedGroup 6 0x3d326efc1a51e764f2c6ef8ef69c1b09d477c4ddf9bbe1f2441f8741031e0184047826d27d603026efcddf0576036c06c80d3019a1b041048035081a3d7a6efd3cb02c2086c6ef85f91ded377e15d80d901a6018410785d3263a3dec2f28f5297e3162c231429b815e0972100c1610436069c0d2818f01b6036403086670cb61afc0f782d925f208047188e411c9603a413893e505364f9c70680c11bbe1cf43a08039109e20fc399877d263e085471a93c51c72070c10185d30c52027472882230dc22fc298fc0d9019a4ae40fd931f1c710a6e0d282011c8209c471880e925f2199c32d81ef05b2018436686c906a638ec10b833912620a6a100c06f04024e7c07493291cf94e7e10092f902c2086c0d3818f01b60364030939f042e085473e8e9f27c220c49f9539fa5f2069c0c78061273e09c496393a50276384474881771bca022c9f793ad0f014fbe06c80cd257207ec98f8e7aa58f018498988030f0207ec0088005258d080697c81a7031e0364066806127de4e7c13893f704023a4409d931310061e0495c81fb263e3bca989c0610e5e1d5c98953f7a7de4e7c13892f9031e036403080e901c637940bb87b51c2239ec09b80ff25724b240944201a7de4e7c13892f9031e036c06c80610d7e4fdc41887430efe07ec100800d0ba60304314844725654fde97c93f6a73f4be40d2818f00c24d8c74180e902764e7c03953ef81b208549f592f902c2086c0d3818f01b601849f793e110624fde9f98e9498671b0435f8c33061e2f929face8924623a1a9f9c755031e4fc6030813b025d4fbe75e93eda78a3bda9f5c0e91d294cce0c79332a7d34f844188773036d4be60d292f9057e3cea95ac0c1256a06ea97cc1a500c21b3435f86c91c623904074827125f20d4c9bd821706720a6c4a2831512f50a6e71881a51c820ce40d38e4b27ca063c060873d109e1e5c14d52f9834e392c9f281a51c8209c471880e9031e036c06c80cd00c21b049f380c10e7a213c3998e0d1bbe00e404f840f0812391420a8e469c1b069c72593e5034a39041388e3101d2063c03080d927ce030439e884f0eda1c9c0bb8e0d00760504039821525f14f9e047808b1c721ed46ef53e58d8210fc2218e452462390a9f1ce1d01fe04aa9bdcefb057e38ea97cc18f1c6a38c497c937aa7c309ac0e1808f0d7e1d0c3bf80c10406174c30b862925663dda9efc6bf04f64d9a9eec1010332023c17982bf02ce4bec9edd30f0ec93a7e74f8edf25cb025c97253d984fa18a29e2c1c727894f5e2068efe8ed3066c0468768a7ab07940f481c704b54f4e3db87cc8f6b024c12582308ed30c6c0b387b510061da2983d30701814f4602a824d038e078a38cc0c10e32059a907c0c108c6483c39e53cf84fa18b29e6cedf05e63bea961c6bf25854f2e04b9396a7934e6419f53c781ee0aaa9e2c097048e08ca9d2c13727494f0e99e81b6a7830b2c1a953bb854a096a97ec1c525f94ed608093a382764ea29bbc2f302cd4dce03080e3013a01d49a4d33b0e6d4bee080812890c30bcc11347bd8d7e0a3a3c3c06b25450a3e0d2822b84f60cc210dc6670cb64dd4738822b05b2069410d422b94e64dd43de93771ce24ed403793a3275e0b6c11581ef051d1a9e1878b6a851f4f0c9bf422b842e3b6c74a82cb1e760ce45bf421b9ce21a9c9ba806f27464ebc333865b26fa086c16c92fb2691086e9dd86a714e64dd473887bd26ee1b34365928d020a063412680fd00de4e8c9d782db276a4dfc5bf8849106a1e1c0998237057601840f782cb043603ac14788611c6239ec741808f033e0c3c0949373045521869bf884110c6218433986b50672390477291eb24ee064c094808f088e4c329bfc67326fd365e310832e8d4f1ef46cb8e7127764ddc04a937514e601bc36686670cb64e8c9da93af0d024f0416c81ef272e097412b81770516056426486a72787212441a878704354f0636681a526920a0413d8256a7771ef4738937514e601bc9dd93a3275e0b6c9e082cb034a4d2474c827b042e3a7a9e0c6670cb60b64752936d277e3a7c1488b7ea77f1b3436582790556031c07b93bda51a04140c653bb9ce24dd492d81e30cce196c01881c525960b629dcc291067d496e36686cb00b201540c64785a4b61e12422c6210c591ef69bb93b50ce629cc10c8e7126ea01bc9bf8845108e1ef49d193af05b62dac5bf93b7861e0cea9dace7126ea01bc9d193af05be2f629d9c6630ca617329d8c4c902b14ebe333865b02ae4d4c16953ad90061d140608439087e110c9958e88a6ab4d5431453ab90ca1ea642b87a8a75301840748193036e04a49d3d30f0ee14d7e946810526be38349d2c1411c614e8e5028e950276393a9d0c7e50e771edc39d539f8e4e213c3a7812ea73b395c9cdc0f704a20aaa9ccd36f0f794e5e0e6827f04694e5613c8208a7271a949c8c6c71086215c42a538f836e4e369668770a717196c33284c6a713012c0c653878cca13029bacb5516d64dd435f831517b54e1636686c9029e0d42988c0c701a64c42390c67308d2135429b8720a54709e49515383a476164a9bad37516d54dee36686cb01b2031c9bd82aaa7031afc1a2832ca6eb4dd45aa537f8d021a929bec0950d8205d436686cb0062007408281e326f709440c6537990ca1fd642b87f4a6eb4ddc9bd8bd90d6a)) (q (ReplayFast.packedGroup 6 0x6ae197934b000a08040d592f724b6036c06c8f7b1e254ac636092b0a6b71b047958f37246214547975355a68214547795333a63a39022afc6e10abd4c7e09b812aa63b018409d812aa63300149e582012627086c9ad8e72a5e317e41fd4ea9840200149e58e5b031e018471c813b25f63aa418481b69c1b09b470652cf8d9a1b2c0c452cd8576082292dc32f000a4f2c100818f00c2496c22184371eca3bb473481a91d1a3cc472382f31e09496e06d86bf01b218a42e9800504024f2c981818f019a0184360925b1dee3da413683cd01824b1c3a0845f107e103c3e4840907620d6c7af52c78d821f843f2883f0f6e1f243a383b101820d5c1ad826d2577103477552b3a606396c734826d241f162c907525ba6960014100925b1cc64bdc730525b81b61afc06c86290ba6063c7b483cd1d2a393c0808061027604ac91583b29ef71afc9594f7784da0bcc009801502da0fd41164f0582763aa2386c0610e193b8e1168ebf8022059a74ec73d01813a6697c82671dc9395e39f88510ec605a2667c3cd08c509ce667827304ea3b22667cedd04e23cf2619d3191eb50b0611b8296857b0b0415e872490734aec0fe479b802605a2002c0051c9d1c4e3608441088a4fd214ac8571072193a002c0051d29089e0e3825e83ff070c1798237044d07ce36086bf18660c241888c8883e31b0435f8bf9199e0c546254005800a0a540f8934b0f360aec9c08ec683e306a409d80e90402063c06d80cd00c21b040ff8e571d321dc43b9883f10621c4c39587530e863a74039821703e607c472e8f05011a04040608017087e0d5c9eb4e9d8276063c030800302553a6609d80e9031e06da72bc1ff057606a409d80e90402063c03093811cc23c8c0808e571d463afc3ce4e5784023984046813b01d2063c03093c51dc64b3c13580c1087210fc221932b1e2d07fe0d4813b01d208040c780db01b2018473b93b5043607fc72e8e57278a4fa472d479d80c2085401e8072852b0a543cdc00502761e6c1008e708f3704049d4431b85e60c6a14ac0051d3a0a547644313a6761e6a14acf771bd6080472c8005027603a40c780d9019a01840db8ea90ee60c4c17988311d821e7411a82310f6a071c11b8ec31d32086414a4f77840239640468005027603a40c780d9019a01840db8ea90ee60bcc4188ec10e7208c411b8e9e9d5304040468ea49d3b080409d80e9031e018415f8e6302024e3a002c337000a3a747544ebfa5e21c9a74ec2010d7e0aec19682bf1cc6040409d80e9031e018474e938d03713a7610086bf05760cb415f8e63020206ac09d818f00c204ac3a7884f0e4e3a7475f8f3509663cac1e68f309d7f163c7984e9d8d9a1b2c10081890d7e0aec19682bf1cc606ac2aa813b01d2018403a8079007a085c74e937a9d530cdc35f800505760cb409d8201031e018472c8ec9011a04041848ea582ce1d9696687649d3f00e404e41ff827603a4100818f01b6036403086bf042a06fc963931304e6200c739878103fd39de09d80e9042e099496341ff83fe377e2e9862886173be49e28ebe800b0cdc10086cd0d9606241858e77011a1b3436582010312018409d818f1cee4bec3a7884f0e4e1d54418877f000a085410b8753107e1d9408080d91bbe05a40b385151d3a3a7c782821f03524f3274ec0d90f6a4e6c75c8e9d03524f747524005827603a40c780db01b2018435f92c700e609941358273000a00f474f81ff0f6a174c3148ef89cef04ec0748201031e036473b92c704ca09ac72e87b51cb539de10080d9042e08547544ddf8276063c0308ddf10621d540974ddf827603a43968e771bbd3aa69ce8e5c9cef1dfc3a186cd0d9608040c480e9031e036c06c80cd00c21b0401f8e772462102421280af1e7e3d0c11884371dce09ac0604e77807a001406c8eaf1d52085c73b4ea981b6036403086bf03fe174c314832e9bbf1b3436582010312061c06c806100de01cc03a8217042a377c7578e77a7363bfa6efc05301b603343609231081210342128ea9015e4a4a185c6cd0d9608040c4813b01d2063c06d80cd00c21b0472c808d02024bec3a787550ea6213c418883f0e4e1d0c3b2816702d20c2c7679231081210947668ed11d960f3401f8074861702340c786670cb6145476b81a905b23b24621830b07e60302100cddf040138a604e8dea9bbf069c06d80d90d7e4f2c7148e111ef6377a708c6c10cb61994047809125823baa6efd3cb034e06940c780611c223b9473d80e91cee377c0604e77a796036c06c865b0d7e199413a93551df1377e72793cb1cf604ec6ef4e119c9e06940c7806127d63ddc9d2813b1d063844136803901821cf44278733013a08dc11e925b1ced4be613682631df53dde0d381a5031e036c06c80610cb61afc33293eb1bbe0304136826f26aa3cf26efcddf1c9e063c0308f770e8138466f281771c21496e0e2925b03c53dde41f8753025d38a69e58ddf1c9e069c0d2818f018e03640308f371d223bcc074813b011e09b47bb80c10e7a1d04427883f0e661db43a9933302520cdc19c800301fe3c1471482ab02ee08dc04e8e029eef069c3608f771eb648c47a784371ec93dde06d80d90d7e10f42208f4f1eee4ace2f286289bbf377c0d38f749bbf377c100c2011db5377e06d80d90d7e377c7bdc4470872110c95986290bca) (q (ReplayFast.packedGroup 6 0xf243e2884f0fbe117477642c19df20b0421d84411ead0b0677c82750336058c046806101821d0441f87c90ea60b049e58eeb1c6a3ba471c8101096604ac09f8ef09c6b4f2c1ad8e2980c23bb46f4c3cd075d0b0677c827503364d5c6f48e2902c6066c13a808d00c203043a0883f0ea60b043cbc0611d9a38dc08084b3025604fc76a42c1812e09d403080c10e8220fc3a9873d109e1e5c1838e9f01aa3d242598f03042e38d416082329c6b1d0441f877d0e7a213c3938061006a06f40e381fd03f6174c15f92891c6a0f0c7434f0380c24dec7818e3b027e04ba7a4c0970e8220fc3be873d109e1e5c13a80611dfa085c7a48237046606f40fd82bf1c853d2613a82969d3f025c00286cb0d821afc3648231046e3a7c39e884f0f2e09d477e8217052d38a613a808d033601840608741107e1df43e483a91c523b3c95b8eff042e07f400a83b49c53023403080c10e8220fc3e4835b1c520ebc1e68ed09c530d6c03080c10e8220fc3e48f489bd3025c04680610182058c0028277278a1ed41188235046e06f46f48e2926d31b2c36086bf0d923a7e22793550afd38a639e884f0e6602347558df5007a02726f4c08d00c2030439e884f0e6637a401e8e2900c2175410a88389bd31cf44278733011a3a7c6f4535784ea02340cd93691d813be60b193571ec23be49cfc4351ed53be677c8097272e3b741838273033602349998e5086171d0441f877d1df2025c9cb8edd060e09cc030830b042a06fc0fd82bf1ca14d5e9ab939da7963bda9c6c4351e994dde21e84371ead3b0e13382711d854d5e002935726954da69998e38a6af1b0435f84530afe1b2c331865b0d9209f431485ed26ab12cc2d3533382024c6615f93088f6b09dc3da4f498baa0ed2783cf311d534bdc78d4e87807a01da706c3451e251f4e754840c8a27018476e8f551e0e3d2410b803f079201da286c0390141058e19781631ee9080621a806106b6080215ec06104030f341d84165814a097a0b1c1650512098406e80cf0a2a1b040b1935b1e5e3cc420683571d0d058e0b2828704fa098406e80cf0a1a144c28a819d02c6023403086c10fa60af49188409081a103c1ab835f1c1a3b447808f4d1e86085c0758443007e0f2410080c09c1b0674046806101da10e474380c11e7e1cf41e98d99909e1f7c22f42bd80c21ad46cc8f571dfe3b3c07684390386085c06088390e7a1cfc3a0884f10a220fc3cb878b0efa0a5c11681fb0c1616bc15e47d382ca0a0c06a8515033a1f4a0b2c0050d961b04364931902ca026470641658d7e4c640b181650a2a001436586c91e5e3d5c198934b25ae168c744858b12b14b5e923834525ad4c6632d8665257711442634165800a1b2c36086c902ca02642268e0d8812103401492ba82cb05941368515033a058c0468061260a3d5c08080ed08721c620b2c515033a023436081651c1a0264226802908194aee06f835f086203dc31a4f3d887201841e683b29d73004c1d74e0d8a2a0674046816524b61f4e706934082cb3d5c7758439012e4e5c11a8765037a071c79e416382c605943e992bb05123ae479b52bb9c96001435f8eb91e6e0cd419882bb066e4e8c7484ea98052037a3e9cea9011a1b0495d8099089a10341ab931904c20a2479887d326b54c6695d80990d82113420486cb081a0d7c218802926314aee754851502ca001435f93051e5e0a2419a833105760cdc9d18e889d53145436082f31d52009c011802901aa035c11a92ba9d7302341798ef3012e4e5c141925b046a3b5c7ad81bd038e09c475c8215007a3d9403086bf01da10d441c80c10ba61cfc314885108a21c3c9ab8f4ea633001405380de9d5314540b1808d05e63aa49aa8097272e0a0c11a81bd038e3cf492dc097050608d401a86c1089a103279ec0610d7e3d2c7ab8ecf1d5e1144076843904e2085431485d310713aa617981631c193a5e2f686289c1b110c28a808d000a1b2c360876501321134204840d006a0d5c1af84311c1a3a1c776828304693a1e04687d381da0f343e94e0d84c2099c06f823501ee3b7a3b2c0611d123bac7ab80e9012e4e5c1418235079a3b3c0e382711d5e030410a803d04031d0499d807683573dec7a64005a7d6001410080db01b21b0492d81ab1cca48c47bd93188e27394479e810105e605b20d5c71324b6080400293cb2606063c06d80d900c21b0435f81ab03523834999876524623aa49bb876310a21cfc0608f0526d20bcc6448c851d0e186474b537782d205ac08082f31c813aa606c80db000a496c0d48e0d04024f2c981818f00c24e3475480c0a667036406d800503563dec3b247478e8e0302982ce4b0a2a3912389d25b000a063c06d80d90d8206ac0d48e0d260a4ccc3b292311ef64da41798f051d0e1c4a782ce5108823912743c0611e091d960d4925b040200149e59303031e01847438e4326ee040409d8764a6674f2c7748f7b27193836706826d04de3cac7bd8f3c9c1b4f2c7728ee91ef63832982c1ab0352496c100800527964c0c0c780db01b2018436080c10e7e21443b1878b26ee48c47bd8ea92666059c0088101045a4c14728533383563aa43a0883f0ea606a40c7816505e64ccc7414ea98e8220fc3a9873d109e1db40d4800527963b947548e7aa6ef390c7748f2b02024dda389c7131d2d4e369a084411df1) (ReplayFast.packedGroup 6 0x3cfc185455f811a066c03080c10e8620c4400873f10a21d8c0b1801302da0bcc743855f06151e6e39f88510ec6066c0b1808d0f363cdc41c4d0ba5e23d2241cc6c1246201b43a1883110021cfc42887d10336058c04680050d7e0c2c70186e10aba342c2c3883926823bc41fb83d908223b9a4dec6c10d7e3d3c7aa86e1191226f41798ee9107309dc75e4015800a1b0435f82c104fa18a403692310ba63af400a8edb0336058c046800500c21b0413880c10e7e21443e88f5f1dee0fdc20a82f31c0e255c07b80de802b066c046806100260054760883904da030275ec0970462395e15380de9073058c0468e56802b00540cd808d00c209c406088390e7e08544288f5f1d7a1d8c3c58f7727d937d639d8df51e5611441974f498dc23d6a79fc6cb0d821afc70186e10aba11641fb8d3d26821ed42164e039eb63bcc1fb87b5082a380a6fac73b00c2058c6fa8433011a066c13980c11e7e1d0c41888011e92066c2198e870abf157c7254f49833610cc76b855f1db93cfe39f88510ec6066c0b1808d06163cde179816a8f371cfc42887630336058c046879a9beb066c21980dd01a2023422684511e963b3413880c10e7a1cfc42788510e661d8c3c587d103fe0fdc0038f771bd73ba43da82311bea08dc05041ff84e2032c068808d081e104420a8f3f1bea1ed402b8ee903fe02c23e6c19b011a01840038f7700ee3ba410a93c51d551cee0468061075210dc1e6873b058209cc6f58f37033a1f326f5c3a90e760b0413983cd086e0234030819b0f9b03043a0883f0f921d961d483af07660d5c1ad8efd256e3d8239dcf3b086e0234030819b0e7609cc0608741107e1f2439f88510ec6066c1e6843702c60234030879b075d1cee226819b01ba03441e68437011a01847a480c104da09c43b28ec106b61ed411883af1bd608dc3e684150e7614327a4c0610e7e1d04428883f0ec61f241d78ed58336058c046801306b605b4179876482c74fac0b14e2981be08b6049818882c708b47148ed502c6383619780050d7e1b241438ccf1e560cc4706863482c7058c1974f439e5612cc7208f350202066409f92d082c7058c714934b1e0f00143cb4ed59daa4d2a781c0c10e7a1d04427883f0e4e1f2403a8007075d3b8e1438ee29dab08b476a8f031e0d38be0b08e2e9e073b5413c80050d82058c35f8e290afe160403083cd065e3b8e21b86bf0c52174c7714efd8d823be604c840c9dc73a941d94ed5875238a4765c2c1065d3a963e28e9f909e1f7c2314e35879a01841ad83ae98e318546384e2982c61cae229832e845b4fac116451380d609e406f445d9bfa1ed477642c18cc6196c35f8e34845b058c00286c10d7e08b4225857f08ba0b042898c432695144e04c86c102c6112c206835f24623cfc35f80050afe1604204840f1d9a144c3cb8efd2656085c01f806107a601dc395883f0fc21192289c6c124620fb4958843b1e990b0622e86c102c61afc002822d089615fc16086c9088a10dc7b58513188618d2289c0990d82112c206835f06ae00143cb808d00c23b447808f430386085c01f83c900ee1c9c427870b002e0404723445d8d82058c35f8005045a112c2bf8581013210341af83570812103c91882c104da066c046806101821cf43a0884f107e1f7c3e485131e7e4cac1e9845c98870264360840d06be00a4204827901be03dc909451380c2144c1d783c91e8508b616082f30336058c0468061045a4ddc6218f4b096639147ac8101027e3a92667c2871ef5310e0b182c1045a4ddc21982f3088210d41f98c431ed60a1c0d54c43800a10cc18386670cb6310c3cb8e511dba0afc16c8bec98870c1c36686670cb61b2416c8c4306a6314a3cbc6630cb61afc13e862926d217b203cc079267a06ea116c2c104da066c0b1808d00c2030439f874110a220fc3b1878b0ea6333c1168e291e96391408084b3025604fc7ac422d999e0b04136808d033601840608741107e1d4c0b18de91d3e3b2c3cb822d1d0e3912765ce9726953a7e0308f551ca212cc080812b027e3dca74bc2791ef63d4a116c6c102c61afc0028de90afe1604160826d011a066c03080c10e8220fc3a9873f10a21e2c39e884f0fbe0bcc3cb81c3045a0fc474392151c8d3a1e0cd808d266537a622784531ea9333e160826d011a066c03080c10e8220fc3e4873f10a21e2c3b182f3199e38a47438de9075d3a1e1e68f569bd31d8c0468de89c530bcc136819b011a17e47714de98026059a667c6c90c6a0b04136808d03360184060873d109e1f7c0b180050d821afc71482791bd23d84229857f1eae16046674de9858209b4046819b00c203043a0883f0f921cfc428878b0ec6058c7bb85131bd138a61d481630cc6196c35f8e291ec2114c71ac27d1d2d38a6160826d011a066c03080c10e8220fc3e4873f10a21e2c3b181631eee144c6f4827d1ed537a603086bf1bd20ed42e986291ed537a62298f6a8a2701846f442c18336058c04682c107da144c714925b1c6a4ac421d932a9c6b111421b8f6a9c530fb49a084371dd9144e360844b013210341af8357006a48c418380611c524e5c92d823504e609dc060873d0e82213c41f87270f92144c71a8f491d9938d603083af076a0f242ea8eca9c531b0435f8005089615fc2c08099081a0d7c1ab8409081e0fb49a08ee71c52)))) (q (q (ReplayFast.packedGroup 6 0x4c4a0ffce39274639ea0b5c16b065d07ce2fc8e3882d7005400286cd0d961b0413e93eb03e6398c798809502ea00940828201002a390473186c1012a00140ba81051c3a04dc9b18061086611342288f2f1e560d6c0b541f384fa005400286cd0d961b0439d84430e7607cc00a845d03fe0af400a800500d6333c28992471cca0a9c9df42bd8e7607cc00286670cb60b04036924705b207c20ffd3eb075210dc1e682c1057a07fa22ec6cb0d82025404980991bc210b418b8e6683ff00540ff93cb00d64fac00280610a26491c15393bf1cda4acc72943f584e23b020f9d3eb04fa005400286cd0d961b040f98e631e6202540ba8025020a080400a8e411cc61b0404a800502ea041470e813726c6086c0308433089a114479787d11e5507ce9f5827d002a001436686cb0d820fd40f984439cd2102604a8175004a0414100c44301bd07ce9f583f5002a001436686cb0d8207cc1008ccf1cca02540ba8513020a110a100c6c127d60fd4160923103e60804136808f000a01843cb81ff0aba030439e884f0fbe3d7c9f5801504360fc490a8f750b163a520f9c6bf04fa4fac1fa86290ba60804136808f002a018436083a9086e0f3416082bd03fe03040f9873d0e82213c41f87df0f923cf422f8e6d1eb6103c04a840887eb005422981ff08a2113421980d701a20804136808f000a018436080c10e8220fc3a983f50eca117473481751c8e03f4082931f1c491d9600a800500c21b0473281751c8600c407e81051c3e04dc09482bb2729117600a800500c21b040f98e6702ea391407e8105263e38821fac201011e09b422981ff08660184060873f10a21c3c228844d01a20fd422e87c51ead0fd604780150436001403086c11cca3b347a5817503860fd407e8105002e00ec70f445d802a114c0ff844d0866034400286c103e6399c76781751c8a03f498c420184fa005400286cd0d961b0422e879b27963bb472d8765012a05d408282010a26110e07b818c8403005472d8e390d8202540028175020a386409b803b043601842268451088608043e8c3f502d70f340b580748f9b4b8c393479b84fa00143cd82c100da3af477b479b88ba09f4068844d08a611443cd8201088607fc13887c488bb038c076845c8f8b10cc0f98f688403005400286c11cca0804774479b802a00143608e5904023b02221c015000a1b047338eeb04034c6c0ba41f3802a086c1f881f283ff067c0d18e4a83e702441e6806102c703046cc873c802b005407580ed1e02058c00a80e903fd058e0028163002a03ac07180ed03e61b04331865b0d7e3c047988f6b08ba0bcc1008c8519123d942fc86151eae320c918844b0f3617c20f9c01501da038c07580e102c600143608f011e6237f422e827d05e6024c4a9873b01bd07c60f981f0881b0bcc15f8be4802b00549a5416b8e4e213c3e283ae802b001400a827902d610cc3b2840d0eca10cc21e84430f371b0435f8f651eae310c2bf476588661b0435f8437087610d42ae92b10afe333c6218f4a82d738bc0b5440d83560cba100c6c10d7e0bcc3708c8882d7080400a8ea902d50df606083f90e7d05ae10080152796058c030808d1e6205ac77642019c5e1d9400a8201060e383410080150eca0df419792f7057a3c8a1bec3a90cb619942aa84c68403080419787651d2e0052100c76504020cbc00a8f75057b0f3400280610d821afc2bf85811dc5080619783cd002a4f2c0b1808d00c2080415e8e82862f10544cb42bd8aaa0af49074201802a09e43b286bf0c52174c9e58555079a0ea40b1808d00c201bc36586c10d92168c3cd83171cf60304179820112ae3174204840d06fa0f923cdc6c10b162fc44d992c68ecb1cec197416b85e609b4060873f10a21d8c0b542bd8d961b242c585a305791cee228845327150c5e741826d1cf50af636086bf18fe35dc6b98225062e3b92100c741107e1f2439f88510ec6080415e8ed51e5d005600286670cb61afc00a871384f60cc419a8273868a0b520ffc0050d7e09ec19883451d0105b613592b8802b3da400a816d086610dc21d84351e0e4ac20b6c16d002a023400280610d821afc395857f1e0e16041398f43079a3a940ff470d8f8e0fe642887d082db0054002816d086610dc21d84350f2e4ac20b6c015000a1b2c36086bf0d9205b42bf879704e64d541fc455f812e09dc06f43f9800a1e5c046819b00c203043a0883f0f9207fc7668e871c850c2e04c840883ff01841e6876482db066c00a808d00c2113c229844b04e603043a0883f0f9205b47668e351d9d05b6046819b00c2030439f88510fa21e2c39e884f0e66112c22780dd01a2058c0b683cd1bd23d2c0ff83f907ee17e40038dea82db02340cd806101821cfc42887d10f161d8c39e884f0e4e114c227844b02c605b47a581ff0f9a0fda0b6c08d033601840608741107e1f2439f88510ec6058c18582f31d7205b2185c08d033601840608741107e1f2418593570baa4f143868201042a3aba00ac73b0aba005479d455d8d8210e421a8c32802b066c6fa873b02c602340028061002a09cc0608743106220044de855f1dae3b74370855d0b1639e22afc6c1246202340cd806101821cfc42887d102c61afc3cd855f10720bcc6448d0b033602340b1873f10a21d8c38948398e8620c4400873f10a21f440cd8163011a) (q (ReplayFast.packedGroup 6 0x1a436686cb193d0f76082814f26224a320f8c1f102c24dd41f980911d861cfc0028dbb265236946d6819f0672030439e884f0eda4ba4171421b81fe04d40944011802206ac1ee8f2f1e1639040028dc3081201ac07c807f029e387407f81551e6a020c1e18e830326018c798821b086a163c357939500620cbc946871901b63b8c79546af8266018c15d81291d3e1d3a1eec01104f24f2c03581ab0d9a199c32d86c90d5e0d4416993bf25464e54107825d0e76007c01885d302ee03dc9a18083251a056c1e180db031e069c1ee8f1702c24dd40f8809501220fcc39580631d023c6c7898f2301e24b1c5f8472b812a391c7188e4b1c8603c45f88067258d1abe364862d0e761024008806b01f201fc0aa86650cb61c642614015800a36fa008c0111e5e00146e1840901f201a436686cb00fe00543da818d029e3c2a00ac0051b86102403480f900fe02447418e4103261cfc00a8f31043610d40608741107e1d4c7858133032600146e1814f27c5088611081f0802300441974409809a1b34365938885df10a4058401184fa06ac333865b05b21cec07c806902c24dd404a86cd0d9600443da8235085a007c03f818d270a053c0f88f1704430fc471f840905dd004613e81ab0cce196c16c873b01f201a436686c9002208841a882ab04ba05dc025934302b613bc0414409857e3b1a177c40917e9088639d86530cb61b2417781550442172e35782e484431cec07c8069012a1b2c2e5804b01060a94058842907b608822e5c6cb0e760bbc0a786cd03190bbe07c80690d9a1b2c03f92bf009a0632008c1ab0cce196c16c873b01f209f400a8011011e05849ba86cd0d92013c919921102660f0c2e5835105564e6c11b8f170f3607c439f83f307e238fc0cf80c10e561cf4001884f05de1f7c22f8dfc8b971cec02792330cb61b240aa85cb24960b9239fc06300ca38da395c0c10e7a1d04427883f0fbe1d4c22f8129057e3b422e5c04f2422194c331937d01b60b041ed82a50b960792008c0691dd63b0473d93471c723bb40488065057e10d407880c10e8220fc3a9877d002204a40998135262d004603286bf01fa0044946820301b6377a0d5c1ab1ce11c4e1ee85e6863707140f441aba69606ac19742258776130a0d5cf3b1ebe089413c872b08a61c649e593030e7603e418d82ab273a1cfc3898e9504da08dc38c874d01f209e435f86290ba601ac07880e50f2e06ac3a2804b06b60704041886107861e3c9e983b08e2708dc38947459d6609446fe473f8e32018c0338e428e270bcc136874d0336030439f88510ec61e2c75f88608637089438c874d27964c0c39d806b0d9a194c33186c9066e0d4415287130b9a4e74179874506361e043cdc7971d1a039c6f2479781e203946fe478181f21d9636686cb25564afa3a6c43d27190c6e18d8e948e8b019c452895b117a076c755431b84da03e40cd806b01821cf43a1884f10621db43d9831b05764e5400f92e900fd1cee0028dda8e570cbc112938b0e331144667471380d6013c91982db2545157604b91f68a270a0c314445d80d2013c04144098d7e10241878c20844b08949a5440d886a4cc21fac435018203cc0788e7c844b39c41128f3a862f01949ee4225865e3d7c36686cb062e199c32d82d9044a0fd4046818f002a4b3c20682f308ba38dc7688e7900c6040421a80f10e31117606c80db0d7e18a406380d3000a117415f8da500960eec041445d8386019406c80db0d7e18a42e9818f0d961b042048bed17ca080c21483f30f02015c4018745018205ac1ed9210881b3bb473d8ec11c7210d40788e8688131b045f68be507e22f821fac22501b63b2a18bc7b50311089619782250e76025c13b8235004e3af2177d3070141089619782251ce10af636f82ef08b90896112822100da0ea4228936904fa199c32d82d90d961b0415e80f901be024c21683f51e5e4d6c79883171be10fd636082f3125a255c4b1894d260a0fc415f8ece857b199c32d82d9000a1b046da8da51b864834206422584fa199c32d82d9000a1b2c3608db91dca3bac7608e3900d203e415f822108a2037c049893b126e10b41f889348443196c332806f098d086e79880f11d0505ae0028dad01e2373a00ac01504da09ac764401587ea3b92002c71302d6005400282850d7e0cc436486cd066a0b2c1aa40158eca05ac38980050d7e0a1419a82bb06620cdc204872b002907fe418874c802b1b0404a800502ea03f400a81ff2746068474841ff9c62065c725406f88a60b0200ac0150a260cba00ad3eb02d61c4c00286bf050a0cd416593cb0aba4d2c36082bd012a00140ba80fd02d61afc19a82bb06620cdc00a821b00de4d7c9d781ff044a088415289de857b05ac00286bf0662005410d82bd1cb6098c11282211cba1cec96b82a5118115760b58713000a1afc142833505960cc436686c90eca0d543608095000a05d407e803102d61afc142833505760cc419b93cb00d60184204935f03fe032c219808f25ba03042ae8e308ecb05ac38980050d7e0a1419a82cb002a3982139c7bd04e64f7a389d34b02d60014333865b0d7e1c4a2aec0610e8220fc3a992cd0251144e00a8005089a3bf4019928d1ce11446220939e83e707cc728445d8a22142c392416b82d64d2a221d2f91d323b7a204c6cd0d961b0420442bd802a) (ReplayFast.packedGroup 6 0x1bba3bbc7770f1920e63be87d10b2120de3e2877c8eff1cd404e41318efe48a409842d78d3e0b62167c2cf0cc20b5a41ac101026106760ce92d280130244004407980c201e2373c6b70dcd20ce0478860906310e45f8482d8aaa3842413c2711d0d20960459372904701b4944481f8d6e47aa40cc679243d086e0c9821a902f064c98e480f832639da286c08b0a19203635e9360900b0014906480380b2078a400c6b725311fee35b92668fdf032494d47e587aa48b23efc6c1244501de030807680e70184039407580c201d2302c6b90c09180635c86008c071ae430145ff8d7217fa2fec6b90bf9146e35d851a8a2f1aec28b45c58cea17120b3c08d02cd07ee03281fa8143022c0504229811e08a20b4c08d02d10ec603383b0813b022c04e43af80ce0eba1dac06707690ece03383b28407019410141fd80ca07f2098c063026104b6031812c825f018c097412980c604a21fbc09107ed027e045809e8147022c05144918cee124224ac6770929124e33b8492891f19dc24743fb81220fea352c6730d491b8e35b86e285ef1af417b451d8d76147228cc6bb0a310bfe35e82fe85fb1af417e42fb8d7a0bea17cc6bd05f11aa633986a8891b19dc24646e58d6e1b92374c6b70dd1171e33a85c68b8319d42e045c38cea170a110c67904411f76423883a8fb7211c41147a3908e1e8a3adc8470eb51f5e42388168edb215c3b647d590ae1f5a3c8c8570f211dde41f87768e9720fc3a547c3909e3a72385c84f0e151f063e187c08f631f0c3d847958f861e523c4c7c30f111d7e3e1875e8fa3203c40647cf901e1fea3e4c80f0fdd1f1640787dc8f7b20d441647b7906a20923dac8350fb51ece41a87ce8f3720d440c471d90c61c723cbc863104d1e4e431881e8f1f1edc402478b8f6e1f923c0c80310651de640187788ee720c43b9470f90a21c3a363c85f0d8d1df642e86c68edb2154363476590b61b1a3b1c8590d8d193e41e864e8e3b20dc32740178e3a005a38bc717002d1c3e38780168e171c2c00b432f81d201841974761850208d20b6c06502d91d56080806325e91d4e07a804b25d91d3e03593948e9b1a4493f47458d7e4a0a3a1c097247d1d0633c9236880b026420240b1812602c22e6c67b0b9908260358208880f0264203440b8132102a108c06b04210836035820c841701ac105420f80d6083a11ac097046908be04b822e8463025c1184233812e08ca37ac6bf0de91bc635f86f08ddf1afc37746f38d7e1bca253c67d094d14ae360852a8a5b1b04296452f8d8214ba294c6c10a510f0603683c0810301a4040408780d2021a2e8c67b0ba1173e33d85ce895b19f425644a98cfa12a2252c67d094912ae33e84aa810701a404146b18cf21ac2359c6790d6514c6360853080ff0fb403f473f800a4ce239ec68f24d91cae02792108e3301ac8ed4713800a374a35ac0051b9d1abe0028dca8ca700146e445fb800a37122fbc0051b75172e0028db88a2300146da4443800a36c2206c0051b490fd60028da087e700146d443dd800a370a1a7c6fb0db50cbe9e1807285df08dc0f140798b1e0f5403c42c1906a1e4a15ec0eb264909ce3828634830b0c0412b4183830a1b640c1422189da487a0f9c19b03e24e9c0db41f18336019415f92fa835715fc23a852e80ff0044333865b04e6004403f9381002a4b3c02592af2552020c197804b002209ec35f833501b6033419692a90d960b041ed82a505dd01fe03f865b0cce0b520bac7b70fa904ae02792328183213c3b0407f8e764b3c008827b0d7e0d1419880c701a61d92008c0c11e2e030478581ab0022030400a8175081201a40b086670cb60b4c9ba86c90d9a0d3c04a86cb04424f2c0f8928d01b2031c0d3820900fe071412b80b1031a054409541f1881201a4331865b00620414104820d07e6056c06482870e26020a0bac1ab081201a406086cb02ea031c041807f03e605dc0f8815a83e71b2c21641758356102403480c1012a1b3436586c102ea04140c683f302b603d404181f187be10a2060c1ab000a07c40608dc307ba0fcc0aa8f351c823a0c70e813500223bec797819300c64f2c22183f4818300440d580050182372c77f8e8907ba03bc19c8e451c4203fc0028dcb07e604cc0318e89264e4e3a060c01103e24f2c36486cd06a606ac15e83dd07e6055406081a70257196c9c340c18356004436486cd06a64f2c22182bd07e604cc0f9819f00c6025436586c102ea063407e80f5081a0304095440d80d610cc06f82870a2103063aa88310e8603020f9c09100224f2c22186c90d9a0d4c7188e3b067207cc357843d1e0a1c6472141f3a796019c4b98e430e3207ca15ec0051b764ca46d28dad033e0ce415e8da101fe04d40028da500c64e3a15ec0051b7236ec6ca86cd0d821ad435f8177020a367412d928d04764db457281a715de2b3c2fb85fb057a375a0f8c011035600140f88e411b863cbc77d83dd07e6055479a8e831c3a04d4764826503261cfc1facf3101de0244206858f25c21cf20f8c1ab0e7e004400281f11b963b3c77f93271d1239141ee82bf01de0ce41f98e21043604cc0aa874f1eb2213c3b681bb0b1e3d5a0f8c1ab0022199c32d82d90d921b341a981f107ba0fcc0aa86530b95030604883f501823c040778e8c8d5f38c471d819501de0ce496d43f38812))) (q (ReplayFast.packedGroup 6 0x2344464853b099a1a8c42187e9012602540c481830a8e044494888caa5b7182446c52d78126006c04b802d03d20972969c093012e096a967c4f3094947de18091f69cbb4a8c48f8e5d125a0c0c8218959259a4b4442192cf12a14b4604980950aa2062c08f82e8a0870c0c82152cf8fd20c0c95c86730a7613343b68093012a1aec3238957091e151c088818aa59b1a1435252c788da4afe34d8224a573182c4b14ea58a923a923c0c78126d539769518e5d123d4ade3398315103d4ace45181db12154ac604c809308594abe2d685c2a557033c06680990d7e0cd400852a989be169a4cec60b1339397618180d1019e03340118093012a0ba48218183031237a4088811f0a66151c47cc6bd0ce6241447988f91202184472e52a385c20c0c6d6529b87e2145a94cc4cf252311a424752898446180293dc099012a150c93d52838a7a1d8a893c3f1224d49fe2d6822307e2180a6d6c0930056006c04a8dad030549ee237852ea4cf024c04b825ca493006c91fc02d03c548de37e86f2a45b0c04049801b012e00b491792239ba6097290fc60b04460bf42ff921b8f7a1eb290ac7650f361702909c7bd0bfd48462d8866ea41f0974906c01b005a07a2710ce210bfd47de0498097277547ae04c809508ea15cc29851db8d7a3d5a831c68520c5454e9248866a0c70b1435187238e46213282ec5570a31413604c809508ea14ba4e3c03900ea4d242864993933213344c949ab935613344e35043812602542a681889ef71f744334f7786020a941aa4e5d899a11a472e87629eeb3acc2464f738ce61a8c42188150eda19142e14f6b8d2213c438186b29ecb09fc0e6820a9ec34b140944f5f84f21c327adc05701613d6635b860b0c2a4a427abc60b0446214c99782f69eab074c0ea866e8e1b071410543fb887a0d6c1da870d07f51c2e03281bf0e153d4e2038ef90a8a38e27a7c6870dc93d368ba8277230d3d2e02780809e934d744204f43a3e61a9279fc5ad0b891f363e683ae9e7b0b8c3594f3b80da12fa79bc4510ddd3cd620a809e9e6301640924167833204040b34f2f84f60caa795c27b05553c8e11d872905793c6e3e8877c9e270a141044f0782164a2a394c77f0e513c1603192d09e03017401b4eff8df61bba77dc5b70d3a19ba761c4491d853bde830906309664172778c193261a04ba776c4df09ce0e7a774c31523c247a492e4ee78aa602bc0c64ee584f60cd2771c1f722a53b7e2d585c29dbb1f444354edb8fd6219a76bc7030db53b562a486da9da315242524ecf8d263b3637f86b09d9748e41b8848c9d9311bc3d24ec788de129275fc6791d7d3b0e1b283c09d831f5c41543a7815e097a1cec39d00420e9a75fc6ff0db53af602b84251d730d7c1cf4eb38f921df2757c54308de129a70cc6071c313aae3f488150b8219242464ea98a7e0dec2104ea588da137c2534e9f88de12aa74ec30f05f53a6634f84c69d2f0e3c254c46d09513a4638285a69d1b1d943de86029d1319a42e6923900ba0d841cf4e8788da129a741c3950b9d3a0638286da9cfb1a7c1694e7b8aaa14aa73cc8090b2139de34f84e5098139c61c792389cdb16d401b4e698da618b2731c46d1cc31544252451b8aae146a72ec7eb091d395e32682fc9ca7182c3014e518d021a8a725c2810661391e38386da9c8b06cc2cb4e43824612aa720c5b50b6600da71fc4cd24f6123271dc46f0a5138e623a852a9c6f0a7c72b4df58a6e37d271ac62701bd38c69cc833c9c5f137c2d04e29823e129a712c6970de538863de87649c3f054c0c34e1d89f249b270cc091011e380a708c6750ec938369c886a29c0f1fdc9b786a29c0716b43014dfd8e121b6a6fac4690a3937c614093669bd700740f14de98aa6490c1818e289bcb06440808515001137862a2852e9bbf0c2c77c835f2425376e02c81e89baf010403180e5013a086c399d2ff0e65374e33d81e89b9f15340c647cd8f9a01d26e5d04d0baa410a2b8c5711b9311d429445a58d2e1bc22cfc5a50da2167a1a4c3490db51dbe04e876f0371371633781cb006e16cc0f545e1833e0afc09440a188ea15042b08528808b039c022841d0141176e2ed85e10cdd370e2dd866e9b7f094c36d4dbb8ea6060a6dcc553016136d638086da86d315a42ce436786d20d9c33741fb8a9610a20f8c2bf03e24b240fd4db1907a0e7a6d6c1250aa206226d4c46d0949369631286ee8ef706fc3ce877b03f536861a586da9b3b1a5c37d85690de5366631586da9b2b03e449bc04d126d342e29a8762999f09f41554c9f8dfa1bc2644c54f0db5066e179819b02cd32160d48c328eef0704114877703b9320e270846d0f49310e182825c8edf1cd43b74c338512486a5fac85100e52fc61ef808497c3163c0dc425584aa1b6a1a3c34705d92146428872693bf0d741cf49bd806a0e824b9c72d0ee606e24add3a72669254e144862e92771f0c96f4937829e4bb249ad33527b605a2430c861065522f601381e2914b0bd43924863839607aa430c2890ddd217e34b86ee90bb010404e485b871648e242cd2250b89215e1c5920124711ce63f98516836f04040c887370e724c3c3b98129036e0aec19b832a90ab064401d832e90a34bfc40b484f86ba0e8a423c14f030520fe36387c1067920f61b183610cdd20ee03992c50ea91e3637d86970ad2) (q (ReplayFast.packedGroup 6 0x49e434188411096479c3e885910a6a22342b9889924ee1b8c30d8ef09f2b0fe41e491bd079e17bc22d83f9078601bc7e791ce8bdf0fe484745eb8bde19742f5445ba3420fe603683f908b6466a77bc525084a060a22dcf9507a60f541fc83c300de01b422d8ef721863f3c85e813b221d3e8633d86da9def116c7ca83d507f23e840a0813b1ded3e860369099026e41a222dcf9507f2116422d8fa100da01ac00c802722be431484580ff222a205c3a892290e6a1cb43ce82bd2286460c0f1823704a214348234dbf884e36fa9bdc69b2769444e34086e29f433e541ea83f91f4221ea129c25305553bc615f82711de13e86036815323893e5603683f900d23faa413c0af08610fe61e683cb08ae116422d83c300de035c069806b00d2444c7eb8ff527ea3efc7ca850702660fe42bf86f90c5a3e643768fa1104e3f6a7cac3cd00d201bc1e183cb1fea0f147f28fcf1f1a444c9fa80d701a63e5437c857f062604d41fc4f9580de444c03483cb079a3fd41e28fe507864fd47e78f8d01fe01ac7df80d701a618b41898193026a3e541fc82710afe1bb47ed43f9879a01a403783c307963fd41e28fe51f9e3e349fa911307f20c4a7e7c1530942141a1fcc1930a1203fc9bd93351f421d4429283f91f9e3fb29eec69527b90df61be83f6a7f70c3c93b4fcf86b60fda7ccc0d3004a4a2a6f0c5451bc205ec2164f7f8e0e4902438c069011602444388f7f084a3f3a7cacf0509ca21ba037d3ef1f3201bc27684e31f294fe60348fd6a5c701a47c64f95826601a40128019024a23ac9718f94a7ef14ec2c953f580d23e6a971c06d079a431409d9114862701a47d8406fa7de13c49f7834b0d5a3e64189806f111e116431a888909c6035406282ab004a00640928ee686971bfc9704313a7de13c41a593ee80df4fbc18992e305c201bc1a5c4ed110d01be97182e10626223c3818f990cf201b4035911308b218d43168889069601bc8ff52f18c1e4bc2837c06920dd495629a86e686274fbc43a84ed062521d634982dd12590c4e38193ef1f3223ac970889f10ea0f340348f9b078a3f94355802900320c4c9da83a309423e348a7c1351f610c4e034887500d60f341898fbe90eb01b40348feb026601b403888752189444e0368069238e0f347fb50c380da0f34861813b2225448e34892549f7701b403580691f76448c10c914ea7e701b4261431391c207dc486429786260a5a4d3d3f327d6269a9f9c88f110e4fac265888aa7cf035c069806d27ce15fa7cccf9927df1a4493653ed8d224fae036846d0985269e4d384d3099e26124d3c9a709b2260a9f4c70304414f9e23a84c2a7cb3f4c09e8f90a0df419c8378f8500d2433e09a8f90a0df419c0348fa4a0cf419c09d814120b1419e8338137212d3e667cc93e49f2b3e340348f951f6104c609882029f2b01a409a8f9a9f0f3e5409a8f869f5f009400c81249f334f5c88c813b21953e2e7c590cf026e04ec8374f8b80d23e647d781351f154f96278887aa7c70cec9f0c7c110d93f1e1098fc69dcf0c1477353df82760504832505f8276050482f53dd80da01ac30f85ee90eb21d40128019027604dc271812520e14f5e0348ff2a79b1bdc110535fa6be22d29e1c5470db54efe03580691fe6458c10a91468e831a343a053bb842a3fca9dac06d00d64ebe2d885eca26701b40348fcd042a44ca9d6c06b06420b3a911c6d72445001e39687cb079a0ebc0038074a7534b1409753a78216041c0c353a58a8e06329cfce6102494e7602580f501012fc60288bf0a72f11441e05395a206085c8804da58df236929c7c0cb01921bb4314538d884a4e2e1af8404a70f1a6437845238a464a2a9c2c1cf041120d60cc8834a70311dc1b6866ea6fb15141ff8570a6f70664080813512691e0607a80828c3b1e0430e537783664dd671886a8a6e7139c2ce536d860a06246e7936b820a4a2a9b4c44d06da101a9b3c5690df638ba9b1c7650f7a17f29b0c16105f14d7e48381db113d4d7642188150b814d6e30f86950ddd4d5e23693498d3e19ba995c60d26554d1e0268084a68713e43d2534186f24cf62d685c0a6731a7c4689330a66715342d152378d320c8491b533188ea14a476184c6a6570ddc2e044858c9212142e253278312061c02980b0a64b16c491c531f8f8a206a75cc5cd2472017475c531d8eca1ed4211531b8d3e12f298cc5350aae145a98bc305015e096a989c381072600da986c60f03b60a44122530786220cf2974c1f722b14b362d892b9877617b24acd1f700452546347892d8e061ac2460c38f07cd008e01192e912ca19cc49688c12572410c4ac92cd12a2210c3b693058d72258a4a8c53b0a6a254493d8956a5f745b481f823b22f91d1634a8744a5f314ec33b92f7855e0c548ed48bb8e0e18ba011c8bb00464ba446d809713a64bd6111916ca5e3076c2e3527f8c1249fa974c8bb25c71c0c970c6910d614b7e2d586750e494b7604c809525a3151c29652ab9e36164a011d2ab004622e2464c54b2561008e82188c900454a8e3e4848c9cbb024c015801b012a04940c548c98aa20c0c46448f98aa610b2011c0d1019e03340118093012a0c0c0c481831bd214cc2a3811111f12676308899c91a313bc26048bba546247c72e91f71175232e1838d9c919319f472348bb91761a14181904325a2) (ReplayFast.packedGroup 6 0x1fa424641f982260f241e6806b22b6064c0748249007603fc06b805f0052151c20291b9012210f41ad88171e0a1d443ac870f27a607e41da45998b323d021e3c3c702251d2e08881828e8f1be436d442780520064213883a8e5b064c2f0c0ff2669128e0cb81b8857b15443a341ffa36e0f4c8e04113822601b488a411380da044c0ff8193218907fe7c98249028201b403581ff22ba43048c0825381fe21420ffcf9304920504074806d00d60fe40dc8771267607fc15e915e83ff01b48c1411384a63e4c0748249007601b40348653022203540358f9507f2044c7889155216223340c984a30a9a373c8998dfd2735044e7ca83f91f260f4c124814101d200ec08883c301aa0314036802900323c8c07f819303fe0d140dc877105561d2c773811308fe0e7c8db43f98b020fe20ffc2531f263e641248f2301fe0504074803b0222035403688bd066e3ee423f8551022606343a481ff27364bfc39685e10f3a44f27dcc3c304923e4c7ca83d31f323c8c07f88bd066e044406a80c500da00a400c91b7073e3b9c1554f9980da01ac8af4f2380da431245ec06d27460afc8d548ad8aa20e7a428c851057920ee24e839e8edf151421642539f2609240a082530db21b4c2d1858101d200ec036876f107601cc39687730372064c0c8909490770c0c18280d5018a22f23b7c5611f3109561878fc484a723343b782490222060c3b786d90dae1b4c7c9806d00d2194c124825510760fe44568fb9069a094a41dc14101d200ec06a80d300da01ac8ae90c121e645040c98215065e20ec19b82bb057e0cac8d4476f9f2601b4035817b0ede411481283f91e46450c81a4f2380d601b481286d90dae01a432980d5018a0d3445682ab042a093c80f48cd9f2609240a0811100da01a48cc815707f2223a3b7c24902f623347c9814100761dbc1fc806b00da457406a80c5004e0c14181822f22de3c8c15591809e470504074803b1e451dbe0c980e901aa03143b784a3046e0c0c45ec2ab117a3ee2466c06d2162430480283f901aa01b40138305045e2334854823b047a1b6436b806d00d2194c45e8fa922593eee07f881684a7035406282529f733ee40368fbb042a44b245ec01911793ea606a80c5069a0aaa7c9c06d00d209247d490bd1fce1604034806d1f26064c07f8135266a4c3c3b880f1037142f6034806d1f2609247d4819301fe04d499a930f0ee23f9c07881b907f3162c1fc5089811e070c3874ff180823fa6072809e9fc7154474342558032009c12a81e29fc319a42554fdd8a9e1d1e23684aa84931d1c124806d00d24ffc7f54fbd80da01ac34d85ec8923154c255424984920f4c2488f9492e70afc40744a3827625ca235c69b098d0926248874709460924036919121123ef4887806d232246d421c908902a642f409d846a9f7b01b48da8153217a501c2c5813b111d1e3e42486a889231d1c1e483cd237911ae0d084c90b0213a426f889711161aa442187e9092211ac23493350ab61e3c3ac47479f96128c012801928061d1a6d0c06b00d23ef40788fa28e8f1d1c847434d869a36823a3c74700d20f347c6474780da3f7484544618e8e1e2c2304fdd9f9650042514fd5844647727e6c06d0cd219742634fcba3423f2c1e693f89f9701b48cc806900da50347e647c38cda198426344a38492155479d445b81d6085c13287c31e0a1c9c0018072878f01a41e783c707963fca1e7c3cf27f90f1e0348ff484930f0c8e1845b04920f1c3828fcb079a0f241e785a7094646ea4b9c97300e53f2e12483c700da471a3bdc2150ef53ee614582171f750f1e124845b23860f0c0368069078e3fa47f383d11f723f721e3c06907860f1c7f783c51f723f821e3c06907860f2c1e38fdf1f731c147dc4fc59e924dfa7dcc5a7094700a400c84a30a960e7a7d7c46d1da13e7e346924a90e301a4a0985f68b3704f40c981ba8b3300a400c867d0cf60e8a124d409238601a4a0782491fe23f541e28153280a3f8a124d1c308b65024a0780d5018a01ac03485990b363ebc1e292a10266054c27b80151f723e446de8fa50db605e47cf810110e209ac13882651f823f247e2824906860aaa438c3c500d23f2c1e1802900320e7c207887101e23e440c984371e094a860128019254201a47f25415804a006433e8124a827035c035806900523bf47e8c07f0d5d3ebea0480692386116c7d78fd0a81f502422d940f2385504629b9290a81f01a40368fcd1f5f054c7d75409a38650240a991a1281b01b4a05c3cd233550268e1845b1f5f137c7d75407a21e0f34888540589423ebaa00c4a12801500e2508153024950060a98faea7ff3f941e28ff2a7fb0f348e752e38a9e36a222dc45b1205471e8e083d52389470e8e1806d2115470e97183cd211d450e10b88aca18721443ce50998d2213a4380924a9f8f1f2c99092290e2a002c99a445b8b02116a30dc5ad0c0e170a22dc45b0c353efe2d885cc935b19a432e84c290df3f1c7df461b80d20fe47f945ef8b56170222dc5ef08b60fe4037861b2132430c43784d7099626b434d93eaa1870f3c8e75099878601bc7e78f9520d30f248de4f9580da4702437c06d23864f7434d93e68c3717bc22d83f91f2a01bc30d84d7099613644d6811f112d186e03690c500d6457c8e3806f00be47140a9911501d204ec448889710de))))) (q (q (q (ReplayFast.packedGroup 6 0xbbe1b6835f05dd516e1458256a8b318243038cb4a8af18545be54558c12181c69f52a19d564a82a29c44d0c655006306883a9d671824a0044959d661252a07d40f17b511261b28449080d29c65388a7714e618547a7545187c201441f4540d88d25032a27c6b90b5a181ca26d2250b85512e35c85ad0c0e4d8aa24c5b10d3619baa23c11b006d28b626b84db145948ee2c9923b0d4551160198ef89c87153c1cb8e42a8870c0476b54418ce619d45e74e258df2389299ac309266950fe37b91c6931f017c4c7543d80be2632a1dc05f12d550e618893349313017c4c454378ce6246aa1ac031006608d406e8ef8a833036406d9418a8670a04a18c1a5066150be0198021024938fe2668e3f0d5150b61c588269b6b19e46da542b897a19a44664e038c0e380aa14c2ed1d41509e34483110dc950961b68ef89c7f154c42187e91c7d508e382862ca8431bf4377540d8d7216bc3418295281949469288df4a83f11341419418a83b3be4a0dc36d06be48e20eac1d5038e1732a0cc235006a3be2703c681099a381c98c5305a60a219aa0bc479006d504e1c59324a81f0c445aa52cf8d6e4b3aa06c8430d4940d634090351055502642186a8a80f1134a02d3811df1500e2d8868f0bcd50062d78e8ca63311a498c53ff88f219ba927c469249e37d29fec4c9097d493e927848ca7f311e474c53f59d56210a9f6c669021d4f5e23c810ea77f01740f45377804207a29b6c7050b454d7632886daa6b70eec7ca5357804e035411a53518546097a76bc6791dad3d267a486a2a68316bc30a8604a673035401b533780ba10c21c6c38d08614cd671891e087cb0e2c1f25305a6de4dfa981c6730cee2ec2977c2a511754b6e1cc8430a59f1db4962c84326fd3a3635c8e8ca543210c728529980be23aa94bc68123e9496e42186a29307017c4c152538cea46e2904c2830c5d471e34686f2a387323430a8c92a3774eac37251b98d72181c2d68e8ca36b1adc8d4c6811c1946669c886a8a3231a043428b58a3031af435c8b6aa2df0b9478e515f899613345c9515d8d6e456e35c8bdaa2ab13342678a06a287194c7bf50b18a9a4db2844c4db26ed3ba63448ee880f303b403c400781da001a7bbc475267107c613881f09e37181c78d4c33812630ca4d3c4c9134d3cfe03290889ce714dc94c4e678c0e4d0242ac67d26ad0da637d83688a3714d428d483382822152418c26d106520960788830807300e4412481f8ce6207a732c549259d0fde21a83f69393069c4e448278aa6209a72dc7071eed39663038f3e8fdf0c443fd421b80c6086a286c0e30a191f7e07b87ee800b00143ef4871811a1b040488e67246239940478e5b2796396492d8e730cc6196c8584653804e035411a802501a64a349818069081a0fcc080806d0ca600a436080d71df21abc21e887100d6144413286bf033200449949337066945063399208a00b1bf48024523834e148a89ec4e327d93e7e37b8f9ea267184496d512d8d7a4c12887c6f926b51e0602587809ed70b847b550c38dee494a860c0dd080d42f62708da8a16317542f8890ea1531adc3b250958d6e1aec4df504589e6167281ad36f0d4940a692584b30bcd40960e28208a04313d439e501f89e611bc768500586424e1a7f4c4ef097d3f9e0ed860f1dbd3f2e13c820e8f0720543c14f03806200740f440019e06000400787cc993f1a5c64f4fbb838a08327dcc66d05a93ea696280749f47013c9a84f9988a606a4376857e9f2b1a5c23a857309793e4e2b98e389e831bec379448f8fd2123a791d19f234e17e48b64f1b86f63cfa778c549094d07fe1e681fe8fcb1a742d885e6879f0f3c7f987e51fe90f3e1e791c69bfb1a7c16a4073807201ca291c10d0a4530ce03480f5186536e6237852a9b4319bc41e87438b7200da0fec68103f90fde1ac841107ed1ca60e6874280e7038c394807297eb0434293928a9393112c292857e92b715341828e80919b1a6c2f348bd8606223e37e835090e709e410548518c1a170241dc6830b564d74352470b8b561a944218815052a1b0c2e043f9911e01b42668897097e155403743b5818a00646dc41138aa6063202fc05f27ea044c02f83cd219509262a884aa837714dc234848c80bf06ec1248069076a017c09b8faa878f0d1431a43b5849204d402fc05f10f50c4e29b8469076907f694b86e2837709240dd813507f203c40c981fc837706ec08941f982223a920ddc3cd0625017e12481f927ae01ac034805f1b423e8c1fc806900d63e8c0c9813303f9017e1e384eb022609241e381f927ae10dc09984c901fe017c2788313032603c41fc933510e627249878ef11e0a1dc413281bb0e3e1aa22cccf1b0b2d109e32b8651098d0eae163866e85df078c2e742538aa610ba0fec1b9032603fc4ad41f982260f341248fcb026601ac0fc83ab03fa458c12980e9079a00ec07f93bf17e9094e12983c307920f342cc8005231209447d441fd879a07f482880e9007600640138fbb0ea21cd4177809c83fb0f3401d80ff00d6109c8b181fd228d109e07483cd00d640a4861902087570f3488c41fd837e085404580e30f3a1c9c97f92ef0e164cd41d580bd03f907e608983cd0266446408983cd078e092407f83c303f212742138817005200641cf840f00761d4439a8fe920a107e62a981f8876b) (q (ReplayFast.packedGroup 6 0x527c6b155c58156044a3e9c0990fa5570e1718740ab8314ec29a8d5eab7f05840c355bd89c63a1aaddc6ff0d1e56e616f86b0ab6f1a44adac4e324951f161f887c4ab6714eca6055b18c2a2baaad7c5ad0bfd52ce35c94b2ab5b1e5440e55ab8a7614d45d355a983b6275a3afc75f1021484e3b285ad2425569e0fb85d8ab4b007c0188124ab47497c50255a186f253faacfc379170952de26594b6a8c314149364b0ba8c22c2aa27c675289d567626084c3089e15faacdc1870312014c0925599a472565e02e81e2ab2b1364681559389a62e2a814c5b120515646309855528e9563e30983072185563633991b4a91306cca4486c6ab171bfc110558988960c2aac3c4770cdd142e2859034ab0b0fb41b88428ab0706cc9554e79899639e2ac0c37508b2132cabfd26103751fde3fb87eb037555f62a38ebeaaf70dd47ba5579a62648e2abbc05d2aeb4a4c1cf55738aa63afaab8c1d9048955be29e853b172d55b635b86b91b2555ae3b688650dd155a623a866eaacf112c20355658d721db2ab1c53d259d55862d89552aabf1894316555d8d364ae2aadc8cd2ab30a1c104555787760fa2aaad5052369554e1dd88ccaa9b15543794d3583660cfa693cd351a4d39e6234837508b255340dd83f10fd2549c73c555188d20fc4aa7c4cb2a9b0dd422c848d083e1ed43f6554b8aaa443aaa4d5490c2218245655549983a182c563523da47a1a8aa8dd51b0c22182458c551b9a5e182c5804d479a8e546c55d51ed88d247b2693d5490a7a14d469355499a5214e46ab431386265412aa3c6411ee9484633d9210aa8b0fc470355018d725402a82d5050c12182c581505d88d24172aa1d5430c12182c58255439a82184459655418aae2b92a9fd06f00be055c4435535aa6a28c2a9ec4cd09a21354515553b8d0a1a0c61455398b6a078aa9bd23109794b6e2a980ab25b554d626784d31a2554ce6b184d71a0928fe6b184db147d54c661c84cb182135d629d85371ae933266648cbeaa5f1a0c5eb515f85220cea669ccd317262f1c2658bb099a7334c8af84d7170d334e5c584d11751332626b8ca2950b2fec54292e919a5290e61284d1181528f629b8cc89463290c51884cb147951de5e28bc9178e51dc0fe552d80be221a927c537249d54ae8e7911b0b164752620c6810d0a1a0c620552989ae27daa93cbdb0aae2eeaa92c4dd1715548e185952188961134a3a551f8d761ae45dd4fcd81a615fc7e6551d8ce64662a8dc6111741546629e85351731545e04a8093031530be35d86b9185d545613b822eaa2714e4582551190a61fcc8f6550f8cf61d1aa86c3952a170d7c2035509aa1218243058b0eaa132cfc3088d529467136c26b925f14654c5603193149aa33544304860b1619354659e86111aa1541e2a8811f09f612b2a82cb250c2234e29f1d3e30dc953b62a8846d29d9142e9bf92cf1082479c28594a8aa07072c0f155018d6e1aec6bc54ff8d76529aa7ec5b10b9d53ee41d8b38a9f30d7c20554758dee51d2a7bc68329b153d6306877ca9e714f429a8d38a9e3183c41d4d378a7a14d469b54ef89c61cf2a76c4e3094953ae13c862ea9d353a429c85351a8553a66ba853d1a75539e6188ccd062235eaa72c69d0b7219baa71cb9b0a722ed2a70c0710299537e2a780ab072e10c26a2c707266534f66a285350a7a34f26a2cd450a7235daa6ec4590b2132c66588cb30a723322658c5350a7a32c2a6dc60b164153663398e0ca9af0dc4a5d54d5a3e61a8aa69c1db14cd40d681a94629b431a6c6d04ae98c0e2ba2a4bc0dd292d534622686308b1b0c44a68858d0b060cf49f087faa9a30c448f09439108216148f387faa99f1a746d054cd9b0214f46a554cb8a8611bca64c05d00b212aa6adc291241534b66ad85391a594af630a9463257a3d3aa63cd5f0a7234ca695c6090c0e34aaa62c30b0816113497782eea9871c1c31654c1962214d458954bf8c161db238fc71f0d4952f691e8e50a977181c7a1933ca973183c3b654b786f24a8c99e54b586f2399c951d2a3103549f62a9927ca967489499e54b18a6e14fc5cc54af89960de424654ad8a6e14fc69e54ab8a9a1672a54c6150d0e1b8aa53c4691ee952961bd8eaaa947076c8fa54a18a6e14ec5da4d358a6e14fc29d8d34a93f14dc29d8d76a93b133461a4ae98c162ba2a4dc44d0c59526629f86b90f89525e06582ab0c6152562648f9ea92716ac34191f4a923181c3058ab696a71a0c5a9548f899a2f0a736c5d10b9a0e64736548d83b629a278dc6131e354f3e9e78634a7b34f6431a548b8d3a0b52a44c7c12771521e2788818a90b19ac91c548388ea4c6a908c69f24213dd633b8f74a90311d4a3fc69f098151f634f88d0a8f72f7430a8bd4a8f31a6c1dd84bca8af515c5c15301a6022afaa3bcbc90c2a2f0aa3ac68d0ddd4d8e3099362a8e71a2c33a9392a3730bbc8dc54718c2618b2a37c68d09ff13fc936546d8d061a928dcd45d080d3c6e14586308f8b0dec30486770efa1d8c8dc87c50fae108411e8f1aa8d71d943de9462a8d31bfc31654679f7e17ac31887e50f0d51960ec8fbea8c3181ca3042ef806a0084177545d81ba032ca2e54638b5e18542fe4d478c1618245574b33851618d2585cb330c1e18345854b33966618446a354618c161824583545f8cbe14aaa2ec2ab28a5) (ReplayFast.packedGroup 6 0x842514c7051d0218bc156d2870021084602b839f06ba0dc410885070f0218c41e78613055a28c422dc45b1452136c67d445b89aa1334515421180ae0e7c1ae83710f0218c431a86130d921b4410883cf19a60ab2210c4530356036431442ad81362e54156855526365942156c6b703fa11542108d128423184c02b839f06ba48d42648211055a58d474c832d05ca0ae441e867f08b61a8c6258bef231d116e693884123ce2f94b1742ad8992184c02b839f06e21e0404d855508a612d4314883d01b20a1c0d5816102ee0ab222ac6e30dd21a1c64c830f19bd1086432886b0faa1f445d1853d19c2164421084590c12348a156d477260a2e0498286b702660ab404784550dc61ba4343830f1931115643587d1174614f467085910b2645847f69185218e11540d7806508b5338643587d123ce14f42c884590826340c33b88528423015c1cf835d0136338498e8e99050e084298ec35d19c23a64172963099c313241b88555263a2f2262bcc5719c2339a98ecba52cb24c745d995332cbe598e320848ca63b364c692956d263a35b2b2fc6a310962e543e894dc915b02bc02b8093115a3af41af85512a1a102c06b844b08de14ac0b980372c8316d42e6559585da0052a9ac55108de14bc0bb8eae915b54d414f824b2c820e1cb2f8057015e22b43c080930b7a565425082ed0b9a16d4105916d22b23f5c79191a7210244ec137821500761ddaacac5cd0cba16d49f59648aa6b015c05788ad0c61339662a8315180532ee2aa9634946354d451895951ac1315e6738c571976335c67286730d7a14f43048e0cacc30c3c92e93ab05f5597e92f9640acbb1824659565ba6fe07f47e2884b061e1f446388c750a7a59742c8564180ae02bca2bc39f0b6617329d8c1fd1f8a2ffc18a91c297ff300430a8bfea387314c30a8c509acf515c5bf42ffa6fe3f14420830f0622479c5f694a917d50ab615693b105fe51da63ad1c3191d0bfeab78c752cb61644b2e9641061e0bfc3d587b10fd621b492e86410d0e12346b3565d8d6e1a047e2830f29b231c422c860918c531c66388c72acb7202440587a926de4dfc17e9641993a185464c4c758d6e4c14b208c7b193a319463a931d8c1219dc22c931cacb314ec29e8d32aaa31824aa8488780be50f44c2896b128e221cb2bc30f211159560b88186915b0c1433d965304ae18ac2e686630b6622b436d5653850607560ea8234a3f3085c8fc565185ca468ab27c16f022e060ab26d3132c971a7c23c82b70cdd2f963728be50dc525ce8848fd7216a463c8be897322b159262a891df006e046c2534c4b9a4e312c66a55338f92212c68acbc923c62e52666cd15199a54cab21cf9905ad58feb1f8c7a97cb509c1878be70aae2f92b1fcc7506ea3192a98c0af11f146ee18791bb05f530aea988c2a999333246558cc509963352664ccc909a213346534d159a4a35b42658d88999b13442668d1499733944b1f88009897333465c4bf9ac86394442187e903762fe495b8c4aac8f0c3c17b4a1b8612286a000c0670001591602d812497ef312418a8bf697df0c441878beeac872fdc95b8c48992331ec6438c75192256046325641861e0bdc9d586e8999b33342ab8cd4986330c460f8c2b1822560461c563fac46210c18787e917c606ec5f2563d861e251ab1dc107021219bab1cc551031958de9458182ac6b151c2945633a3363f5c8d0903f079a00e2b18cbd716b24ba453b436f88ee0dba15fd18f22b242d415f8929125e0c3c49f4cb9997233346629581195558be5bc8b7116ee2dcc5ba85572b0133863418ce09d031534740562d81a60cc4167562b88fa14aab14c6a526fe54bab13cb45062a2d6a982d30522255896052825aac470c4440054c7860a0294151825aa95b52b4a63562188f6101ab0fc6810cea52ec24392ce87fb0ff490c4a3b885a0ff66ef83fd2441278e51d84d109aa278a51dcaf309ba2792517ca3b09a213545174a3b9a02137451d561786f252ca764cec92c2d587634d85e8ac372dc4b0cc5ad26555826a8f8bbb2c122e82b0bc54d07121e9423884292442167ab0acba50a722efa462c05f1189584e10f83ed0c05584617682ceac1f03240638332ac1b0bb416a560b8b5a17f23e9c44d0fa5305e29b853f182d582629c8e0cac0f09ec19956058d6e1ae46b5560386220cea41dc371107557d61bd95f4ac03140474855ff8ad2443aad0c5372b4157f627385a6abf70b8c35855ad89ce3a4227fc69309fd0916ad68244abf34f843724d5d8d1e13fa69dcd3b0a6e14e46984d3b9aba14fc69d55f78aaa4db2afac37919e957ce1bc92f0abe30ddc97855ef86f657ba37ac56d0de957be1bc8ceaabdb1bec99955eb8aa2129aaf4c5570b25579e2d785feabcb1c1c1a952578706495a960d5892581578e383924706a9578629c8d40aa231ae429c9510abbf1a6c33787438b6e1d0aaeec6852945576e50295d9a4be2ebaa51c5ad0c0e528a7a4c6811e91575e3c785c2a55f181c95755d589923a1aae9c7d70b8957462708e86ab9f1a7c2f447918f221eea59ec60f0c0e2cf29bcc53b0aae41749bc87faab9b06cc41f55cb8df21bcaae4c6f90c3e18b2ae3c6f90de11e3e3cd878ea70f1be49c351f3a3e61aa258cc60f0c0e2c62957c6a323e747cc95747398e72204aa4fc6ff2b6d1f1635c87c49ac7))) (q (ReplayFast.packedGroup 6 0x8442e84ce58a8e3392689c2112471339623e817319aa338eab3852e99ab151cb1a852b080e05cc9134cc5842232ae2d99238982305c42954c079ace07f25efd4530615260ea3d8bd8879f549c2ab8615177109c66038c0b099a3042108c2111f7e09c43828bdf04a218d2138c2111f7e015c049867b079e08dc1388cc500ae33541cf80a7079e08dc1088fbf0cf6078c01380310392071465582ab0c6218d430986c91d7a015c1b880930d36368423384752a02260c5d88cd32b81260e4c18cd3055b1a04728884123ce1b9418382d90559260e666898299ab0f3c11b82111f7e015c94948ebaa0208dca848d3d0ed90f3e1088fbf00ae024c33d8271079e23ac662c551072a0e1c7ad80c5018e032c07b96490c6a00c40e486c90da65434a9a928b030e126c6d048eb84e20f3c10885b11f7e015c33d81e3006a0e7c0538cab055623aa655cfbf038a16c4311961c91d7015c0f181c506e218c431a86130d9223ac233865f0bda12e423a8cab198a4c6c45691d4998b334c8b04cab96822c7466689852a661232475c05703c607240188027012636821e7c2111f7e015c3c0809303be32ac1c3964900da0f3c4754cab842202bc02b839f1d122fe61ae84978d36130a138c2111f7e015c049867b04e20e5424b8bf91eb6031407b86350d92078c01881c91b412fe61388497070e084402b8bf898071a74126866e97df2fbc6724bf99f7e094431a86c90b62077c182867b0aa2024c7de869b006e4e9c3374271842216c47df869b04e2094407b82ab0c4609e42f4427184221a6c2d88fbd1f7e015c049867b04e2078c31a8031039207143648dc5096217b2138c2111f7e1a6c2d88fbd0a0e132402b837101260c1405780a503be0e7c744835d0bce17b430986230c42082406f84730c6a069c0d485550aea1b4470f8d2704e232445ee8c4b061e463a138c1fd2a663152108c211046e09c43828bdf8c6a4f3c9e3463b861e2f7a156c1fd0aaa2fe2138c211046e09c41ca8f5b01ee337c3184271842208dc02b83710f0219ec75e827101ee02c4155838501aa037413c827b07823f4415681e3039218ec66991a305ae0b9231dc1c919aa0b5c601863a855b1e0404985cd1cda19ac32e82d905ca26b4b16850684e3084411b863100ae3af466f80b1070a18d436986d1128e0ab46628cd3046e015c0f181c519be02c41c29397081e184c75e878119c60f3c1388d131a46340c6558d1f18ca14ec33b966484e31e0434081fd0d4621048f386e5034647347fa91cf22ca462c048843500c203ac138816299c708dc02b81e3038a072475e837119c60cb4601c2e51806463a671c50705ae37f414494311c3d0ab611b80571d7a337c0588385272e0ab41b887810cf633140f1863b19aa0f3c5ca4cd5896a28aa662d397055a024c9fe463b999a26144c1863b0c8233146b684691af53316a8086a91c1a210c30587e91ad606ec6bc4c55976606ec5df4c03a7622fbc6628c0319aa315497c8ce2a763334c65c85550dc22fe65158bf899730bfc9d84bf999722fe2b33c46f2c69597e26b8c5aab8335d46b1cf750c162f62662ccc5061e31ea4c1d501130a260c6c9965f1ad9260e33986a91306210a4c2d5c11ac5260e3f4848d0eda182c6b5496b8192031c19849479306263ca1b805f12d6251c4c38985131214ecb32c30f1eb1597e3058f74acb32db41118bd8a8ef4c14b2d8d6692e754243bbc6730d52210c8ae94772cb21db2108c057042225cc07b80b1055610941c280dd04c209dc13e827904f60f043bb81e303920b5c172965e896b12bc25a81caacbf3c8c8cd9159234e175459c5631861e1c7a3bbc7810b7a1734335865d05b20b943bb562d822e055a3bbcfd722b245b489d8f23007a08543bb51f98d3e4ffa4b9c2110c6218d436491f91d7a10949b485cd1eb60324063833100ae078c0e481c50f0221541728972a81b19cca0651f98422231431a87050da21b2431880570f02024c66f80b1072a0e148fc832d05ca58b47dd897295e72bd42668af2ac5b18c49cb86350e0a1b4436493fd8b9a39b4334865d098e10862108453034e05cc2bf51f9918a184c02b83710cf658b42e681e3006a07249cb963114561a7c337846727fa47e455f56318842148c34f81caac5b015c04986690cd616cc2da9397006e338474c842102e6590a12ac25503f9093615a824cab6301ac06a962ca4eb4fe493a8854a6372bf459784cb1635095698d8255263954fe34f959d0986036c1e0531d95b2185456d531bab622bb2943c0ff274547e655e91618d0207f4351881f10861fa48b08ad7061e2b9a8b0d5b30aae12345884cdf8192032c3144a2b88ea58d2456cb2f0aae2c9a108c8ad04a2084475e94d12a19221e8eb91b30dc24752239c39f06ba3a62126c2b7006d0846456824d0b9209440ef830500ae024c33d8211070e221c23991df244e0354514c6290c61221e514855100ae1e04049925f05da00544439649094e034c06b8f3b02ee06aa443d25f05da154402b8781094228ac1768781012618c49cb8cdf19c2221c8d24c9980be22aa443c887193200dc9fc832c99c30a1c1054cdf8126263c01b93f91f7658c264ccfd7233e45b48be918f22b201840758091087e098c0d191f89457005404984b50cde4e9ca9f8036842319ec18288ad04a228a40ef80af1d12) (q (ReplayFast.packedGroup 6 0x1e644a392dd05de2fac7368d93110e001455584310d8219ec2e486310c2620049448f8897d70bbc3ef888719221e6400286350da62faa3efc887192200149a6842d0fbd4ec6369862e8fbf1e6469387dea69b0bbca688ef8a5ab1b0496a4f8986220c3c5604d13861e0be264ccd1315ad2fae0c49567193211241f685271a3e3a645f54d1f9002347c9808aba99333e2464c5349829e0bb2994cb83234b4d245b749738186033c15548878f322c3464880050cf625cc44393251f7e0e141cc8d911b26078c013802d265210b2443c9731922001421686a9110e0fb47cbc8431052394e5b78bd717b62afc2d782231ca5221e0028c9112e61e647ab894705de2c3477c91a51b223e5c7348886a34b026473681731cd20622443c11303123cc44e4888702a646929a4c30916b14ca677c8efd25cf11d46d051a5a34a469c370918e92e71e645868fad192200146bc906d1eae4b9c7448e6912e54c769e48e5092e706240c68105251658d42aa965b12e54c6e2aa8a2aa5cf1e646bc8f57161a41b47d68c91000a3a247348c5703120634082928b2c6a301e2aa8c06a5ab093494452cb82e658aa949c27704614a2623a9348a44f1b6c9de8188a13b06ac296506d85de101a586c0dd16193e2623a963508923a6264cc47517d9285e3398ccd142e32626bcd3252aee3efa3efcc530fbe35e2648cf8920d91f7e98187df061e321cb2d86e11921321e6a88c7b2c7e53fc643506d8da218d2830c291043924ce4c7943b287a017c40f831112653eb606c92d49f131e642a985510da23e243168f572aee4c927cbc96b1e553e263cc86d11f7e18b47abccdf199d2c3606582aa8f331c1c18180050cf61e642a886db1eae1c1c2a88b0c9cf30bbc77c4b0d8cf60c0c36d86631aaa39e42e747998e0e0c0c002867b0f322c3436d8e791eaf0a9497383529e7f172c75ec1c7046539e61818189031a47a44014c91992232626c9c66b03925662586c7990e0e0c0c0028d93054a077c586825a9bd706949454d938aa61e646c88d931e6204740f180350b6a0e7c91c4d938a8e154c3cc8707000a060c6c8928b01b6069c06c8e890c5a18a4992869b00ba0e7c1ae84c69b2300c46f54d7b80ba48e23ccc7070606001433d87990db6198c2e78d558ca606240c6809523d204149a9805b002234961af80369933550c9674c9183fa155ca8292ce915b22b462f84d118f122b6266965e8fbf4c0c3ef9543236a2f1a3efd3030fbe35444564a17899a546c96740479ada011c6c448ad97622e8c5de8e7917251f7e7e285572aa91e6600294c31f7e154c2a387070b9a174431a85b3246a0a841cf862901b6016cb1b41a3834641b47c4813b20c10f7610a832e878f0a9412f4211942e133450a41a382d63e5c0a0909c82d704d409b8fac808f364c6928d552aa235ea002c2110e0e19ec18180470aa21b6c3608663000a3a0ca6282110e0e19ec18185510db6004433185cf00ae3a0c0b58e5b0fbe02c20b5c2110e0e19ec18185510db61e043cc400584221c1c33d8303008e154436d8781002a0f1c383867b0606154436d93d10b96023c36083dd002209b41f694c50e7e1ad420780af072a019c21b82ef0bf600141e281a302d6058a411cd51115a155c64886e70c861a1c7ab8d90808f084402388230aa6174402b9456964f1c1c1528257161b1d841a948ad961a2c9c58d88ad1931344e98e8ad50aae4c1262ad543236920ce10a88329487596455e48238e0e0c0c3c0867b0db6198c00a85cf1d7a1e660088345062f4d342fb404784220c0c3c0867b008e153474083171a25011e02a82110e0e1e0402383170aa60e7c01a83f503c50c5e75e8707060619ec36d8015078e0042023d3d104221c1c18187810cf64c94023818102ee1b6c332865b002a172c18b85071e6200cc41184c2862f1b0432d866507e604cc16d81531f76103428883172b3a13040d483dc808f4c9410887070f02011c2a98a4307eb0a9431a42998fd231545d98b9506ea2e92023d3d100aa1c1c18183370cf61b6c36085fb002a172c1fa8047244e078c11b80af054a53142fb80110d5e098c97e83590a22061c99492cb053203f479f8798a44f0c0c0c391e9806a00c4360928b2596036c61ccefd00210dae1b584049487015405880f719be22ea138ca4309ae09c2618cc4b1a4e539c1888c390aae30c264cd58115f923164628c9922be50ea4c3c615130d475659286151645470e2b0936ca2c337f473e8fcd850a082a6e2c2890c51347e9bf8841109a479c3e08a71a2be29c24a3c9471189331622783c0994305bc08742119a3e0154662821103c616d491c43cf879e2f1a622cca106123112629cccd18a535e6693962e997355045734c53930a5404a84951d17b93146187833c98032af48af8a7497ff21343e0833b14ee0a4455f4bed8a8e4dfc65c88430aaa1ea4b1a852b07da05845f68bff101a470a5f6d37f108620a45f68acf18a2314c2d7860b0bf92fb69bf884310524adcaa48c0125122b0a5f5c311061e55245f6903517d52f96340937f23d22f92662c2110cf60c146628e811a27198c91c4cc59a2616d466280a9015e024c6bc8ce5253200da6bcc0af1a2633142da80a904224c940498d1f04a218d436884219a46102c32e86630cd235e426384210c6135e69138fcd006d348e9cb86309a3f) (ReplayFast.packedGroup 6 0x130c2aa84c9145351c40fe498384aa0c140028982942f45247fa821522c9269e5d481bb1769260e1cf801f03c21fde12e825f053e08d2156c7f726310956156932504aa3efc02e8c91000a19ec6c881e31b26009c0168beb1aaa29c212ac255192213247488cd291d71c1474086c1147616723dcc22304811ece2b08e38855b0ab43828255099232442d3450b89aa13444fb43cfa27640fc11e916c85ff52c45d38539172d0ab615682550992324417f8cd304a90bfe1ca8da8855b09541568ccd17ba28cc5e442ad84aa132464882ad05fe3b1c66942ff855a1b043cc8255099219ec17f943d1702334c93d846f070e0e6cb2485b516da0c3c52885cd13061ee40e5966723ce19fc2aa925c85ff0ab43cc82550992334c93d8eaf070e0e6c08f89832cce155417f84c90cba16d44d3964885ff1324757811f05da1b0433d85cd1b26078c0e2928905fe2a1426b84db14390ab63cc8255099232441e78da905590f3e1e787990da6142a1e7c79904aa324400282ad07360e1c2648189012a0f3c334865d0b6a129cb24811f134d0f3e2e68d912516036406d8fad14510ab66648d27142e0f3a12acc910f32001415687050f6609547df932500ba19ec1568c91000a55dc6c881e31b26009c01688eb17d71b345384ad9a0ce3e948678f8494e311b46d048eb9aaa3a0212ac2ad0e0a32443cc800504aa1ece90c945d2386377a285c6371cd10956156825522b65424382879923722f74050850a8c6f3d5c31a450b8ce658548cc42558f320ab438291b904aa35440508b8116da0c3c5de8bd517462f641f892bc84ab1e641568705237218dc12a80a11ca221343e0850b11d619cc44391b516be14e45b1450b8ce62fac8da8b770a722dca12ac6810ce609542aa966714e21ecc3398adb15aa2b4c2858ad894e319cc5758ae515da2b84285c6090a1518de15687050f3218dc8dc80a091d70c3c400937106751f7ea588b748f670c3c4008d472602582231bc7990c6e4c0c69d8d510d6e2e043638c870f82294231bc2ad0f321c148dc80a10d0219cc6a391b52c1252c4696850b174d0f5e11c833a855b0ab431b932507ae263c7df839b072a19ec6c88d9303c600b43d98bdd22b65424538867311d6210c68a463787ae0ab464880050fbe10c45ee95090c6e11bc25592390ba2048ca9c4a718ce62c3c598853d23311f7e1eb8799055a263c6488bdd072a315ca84839b070e19ec31b86c124f611bc4c1852f02e600dc2da85cd039619fc3518bff0d3e4ca231bc6732a0234f4a978e0c87af0ab43cc867b07ae4c947df8395073636446c981e3004e00b431b87b38d8211bc6d046378d6e1ecc6a88b81177a53a45b68bc7061e29442ab87bb0f721db48f3863724b91ece35b86731ca21a0442687c10f661f7c538830f22be351c5368a6b0a6a3832538c673110e38344118c7f0a7231b2443c6110c1631ca411c5350a7a31aa3efce511082479c554830f24ee2ad42ab8ab28f67394442186730d6e32c45558beb0ed90f5e1568c91000a0f5c1ca843087af1e641eb8b8116da0c3c52887b923ce2f545ec947b1e9d0f5e15687991ca221048f387b310460f5c3ef96670aaa07f493b830f0ce61adc53847df910e41b21ebcc9107ae0ab43cc87b308de12ac091811b24f61b04728884d0f821f7c60082ef0892559c01b8bed0b6a49d2600cc072ccd208e64883d7055a1e643d9846f0956048c08d927b1ca221343e087df0cf609542aa966705de00dc2da92d517da3e2468f47b38f66208c3398cb118951ece3d98cb904a90f5e156879919220f5c5c083cf08de2db41878a510f761ee43d491e71306599c297855502c20be4321925c879f354435b94e916da0c3c52887bb0f721db48f386370dca0f3c92e4a51861e30021ebc2ad06e21e6452883d72cce1554a3b4a7198e231d4308853d23510f5e1eb87b31047394442687c11082479cb2d8823061e29c2411c6731046550c6478c7f0a163232411c8230aae31aa3d9c67304aa3264187880123aa155ca898c5487af394442487b30ce632c41eb8c4ba36a2fae308860b196d29463cc82ad13075434443c44d292d208e33986112ac50f5e5708adf14a22b9c22c83d700e2497c4f044558d364ffa156c2ad17ba1154156956d287a19ec44393251f7e0dc41cc8d911b26078c0168abd17d6208a443c2ad0f322af49818bb117022f1c29d8b6d17aa59945ec4823976235d46b18469177911561568bdd055a55b43cc8d51260623143b688651af2221c74488232c6a15544c18454904723149818c4b190e2ef45e3830f1045314e369818c928f0c3c8af48c5918a358429e8d30918b14ec29f8d42910f0bbc205879920da559c5868946906f116429d954f083e191c41b47dfa876017cb1e88c48eef026469242ad910e324400282ad0eee35e42168fbf1af24c941cc81e3005a364c6c8898f25b91dde1568c91000a1f7c2168e892a12314cb1a85550eed1f7e1f682ad1f2e1aa2156c8870f321f7c9928fbf0b6235e41cc8d9303c60714973961d0c260dc434d82aca5cf3efc6bc93250732078c01680271b26364496ec67b269a2fae36092e6928f3a24b1a94d120d91f7e44387df0aaa07f430986308fbf1f7c5158c910fbe4b2c96e8799128e221c00282ef1d862fac7368ebd277a11d474c82e525f54ef664887df2596)))) (q (q (ReplayFast.packedGroup 6 0x1eca692c5472595348e2a18ec68d671a4c38082df0d65347e91880108e1719d4385481780c64c2a21fc43f1bc90676046819c8f9b018c7e340078d1e40a2001c13b000e0f3491488170026000c3e64d158cea52e2673c5911dba497224ac67709290a76151829d01bd32e637d85690b45326629c8762992315249b34c8f8d1a1bbc14491c6991b01340404c8789d60da2359c5030d6531d602d839e98e715bc2d14c719c621a9262bc6251c6931561ff8528989715b46d24c45864a0c8c06f4c31a7b218b2615d07f1fa604dc8594c078aae1fea600c0a526a12ffe028808497f3015c02d8182845b02541164bed812602642174be5812a02642974a85849a47e2538c66d1cf929461df8621119928ce07a80b094175464a71498f8b660e1c91c42558a8e09524c4d4570ba1261e29b94fe92670c3c5ae48eb819e4ce2462c69f09851e66335865d05a5178e2a388c488e7178c33743618606373a189c30f14150afe42183132a3509c60d4833084ab58d42978571034e037a086c69d0bd900a61388c2a800b09540868fbf03be00a4992839b070e16c42a88305000a108415f84a11f7a592215fc30503190a66039825a821b00143cc8255060a00a414c836114a2077c0f0855108420434ad882be821b1e640868255000a0c1414c8a5103be00a421081e10aa20afe8ef84ab023632ac01b4299805209541828799000a0afc14c95b106c30bb408f96388533095418280290842001414c42bf8f32095418280290842062c172832d041a0afc1b044218aa2545c08f8dac86c309540028305053315441c3818b073600dc08d818c831716d40ef85cc821b24cc4c74047a79601cc2f4402984aa0c1400280471f7e16c40ef802904b601cc9e5961c80e7188c11a4029808e4c9401483850aa63efc12a83050f32001447c818b1f7e1cac0ef81e1060a19ec04c810d002a1b6c039806d146648c2086cfbf03be078418282e503121a749da8037049a593c0868e371b2e4842014c255008e3efc0f093250f3219ec7448029060a021417680151d02141c5fc839e8053011c99282551f7e07841cf835d1d12077c1828799000a19ec014842117ca096c3958bff002a1b6c039c62b28cd00a609980470b624c9412a8fbf03c20e7c1ae8029005e3a2491a81df060a08dc3cc80050cf61b443658bed0e5658cc172869d299e0b242f6404784aa0c14002804700e6154c14c4073808e0954182800500e60a664c3818b831a06240828f3080e71e6402382ed04aa0c1400286d10a66151c2a6850706c2077c5f6828b234628c414c86812c5e58c4456404784aa0c14002867b008e154c475800504aa01cca1e804706c2077c0f08553060a11cc12d8097046a03744c48253247216cca12803702e6045c0c5498984aa0014182847304b601cca1e804706c2077c04b81e1070a00dc08b8ee688e7001402385530862011c002879904aa0d8439581df03c201cc2a9943d060a08dca988ec30eee11e46004047800a0954182804704be096c0e38be4808f01cc12a83050f32001433d829f08e626242e881e103be3d7c21092390cd616cca1e8a711bfa011c462d04d19ca00da023c8c5180e011a4c4c47300e609543cc80050a66151c2a68989008e48e460385b30cd6077c542916093131744239c073287a095418282370f32001433d9235131207840ef872b1ebe0e7c3bb8e8906ba3f447408473180304cc600447380e60954182867b13123d7c395943d03be48d40f087771fa23a0446287991d120a7c3688547008e30c42398c0785ca0cb46034c318c5a114c3144c079862463a22ecc4519cd0d86182898680e70d8412a8305000a26240f081df180e096c04b9357046a03740398253247219a433585b3284a00dc0b9898280e70d844c4825503be00141828c0704b608d4064845d26ae3d9404b867b189607842a98133046e1e641c28d23006e11e45ff9159207e45f40398fd6980f0d842a98005086200143cc825506c2262433d8305189607841c28c069897154c475c4eb11d5301e7af872b053e154c0998305046e301ca988ec32c65301e172818914e2301c04a806d0499301e538866d17fd2f969e28235050618c2210c7051d02373c0c492270d82045c6f580db061600421b0c36104aa0c14002867b08421c1427585a10ad6489a210c0050f3209541b08305130e077c0f08be5247219ac32e85b30842096c14f8f5f14e20b54196918f180e41346728037131e50ec02f963c980f349c14c8beb2c5d29c61728a710311108604b93c526ae00dc672842097cb1e64002825506c23a24182898703c204cc11b839f06ba2f9412d872b180358cc5ffc2e50d3e130c7e7818c97cb4f14b298630946711d401b8173022e4e9c0874073842e01ca1b0c3610f3215342a385330da209541828005131207840ef82992c5e2fb47af8a3317ca52146fe4be5a8e22f92519c39f1d120d74519832d231e2fae188830f1685262612a8305000a261eb2087f69267017c499898713110d861b08cab17d52fb612d920904692fae3cc800504aa0c141b08a5105ca48e4542c54d0a8e1b44334866b2a7e18d40a9829f1ebe060c538d43105ad294612e825f0b9e0a7c2da823494771a7cac34983822e043a1b0c54d0a8e0d8414ccccd053250221b0c79905ca1b444c1802106ba0d84519c69f08e6) (q (ReplayFast.packedGroup 6 0x1534ad6553f8c0e183c46c524da3c249348ee49c3920254fc29a88c9120926d64648957138614d44da49b3812602542a892bc92c713cc74849578a9e0e545f6434f8a9a0d3a4a6c957129a0fc44b149998d761af44ab49979366266429a8996936714e429e89b2aa7f240429c88f2aa6f024c04b8c429de313cc7785307a60e1fbaa9ac38f217954ce04c8093071610aa84ec6c101a2033404c8095213954be1119028aa4f09b440b5075847a08ec83a544b8cea512aa8cc54d29a1545e28083e8a0fb04dc83e5513860a36b2a87c6ff18611d9e3b38168aa1b033c06680230655541e0aa92ecaa0b033c06886289d9b1a3c76654ff806a00cc15c54f38aa20c0c69e4fe18a9e0e547f08e82a9ab5354696434f8d7e0d3a113c305015e05cc0b8803729e6089c98b54f3853a0ffc2164d73a9e657846b9485f8ae6217aa74c30f2bf23142a73c6d50d9e13ac2d354e386f634b2a67cdd9299e3d9aa68c4e706d1533e1e68f50a98b00b404b801b0126488c01154678772130aa1ec0ff02594ffe21b83b28e172f3c53a81db1579122e5368bc103b62ad2178c2f102663a4c7268f670e5a064c244d30f0ee22f82240c65127fd0bc6178848909aa136c0a281430222120433e8ba8891305140a186790cfa1224a338bb089130444240c67929a20d843a98daa85e30bc433c8a0685e3132433d86790cfa27ec8aa8a0113fe122c240848909a253144fb8a09299e1a042aa856113fa50f4501937f1f8a1c2c42187f513e60bc428c54d185da3c92a67c6d50d9e16729c8d39128d9531636a83688bc3067c2f054b98b564852a59c6d50d9e15ac2d054b18c0e52ca638c68518e1525e2bd8da4a8f719ec33e884ea8ef036c367921ca8cf19e42678bc6a8bb159c9b953f38ca2195c9f9545b8d9e18b4a2bc45107d150f632883bb27ff195c26142018daa1b5c10053fd898e13042709396a7cb1a2cad353e1a08a3f2c31753d9aa42506c20353d18612477419d821f28b54f2635e920aa4b319f41829258a78b076c30d4eab9d56496a4dec01f13794cf699e8e868bd74f1425985eaa78b0a1416593848d2b187c34a93bd8776179a9dac1d923e9001e37b800728e94a862a7839509492a165428036a2a31a5c2be86f28e470c54342886f0e464dfa892c3750a7e18349504fbd88ea0daa437c1f71f79085e10b886f1f6d085e8928217042a44ba892d125043245421a3c6ad068d4eb655c8b6904462f4a9d3c1c51bb54e0e23688c4a6cf19f436085430db54d862ab9112a6af1b6412d51a98aa246a2519c04b14654d4661c835f002139de2368e768e7314dc23485ad06f621441f88738a69b399c26894d4a67b016c2525339862a0abc17b53298cee27ea98cc6d70daa061a874c08f011a43a2141c283046936a634581f71b5149a68ee830924d14c2e37e8c450de54c1e9f093068e031c0427a924aa603076c5e752fb96a2076c55352e7807a01d2859d3e5028e04ec85952dd841e082c16681cea59704040b452bd8606062293bc35b087a0ec293ac3ed0a51489e15782f883d7017401b838703d5402e047808d20154866027923903d12f860788be0a427073413f8208a3ab409402780c925d9471e0268124a3870db4297852b0b9e0d7cab351b98a8215942955045850e083a14bc5431f2503ae075829700ed3dee21a845e83d701740f54f738a921c148224b338b6e0ef42f64b2f8cea3dcc31f863d28992c6e34186150dc50db6334852b0a5e0db4ab349e79ef649723f8c6c12af90cfe3f887c116660cfa3ffc7ff13ce13344f249ed96362cbc26789ec8fff136c26a8b128ab7156c0b492eb0ffd46a68ef84a490d31edc434516188f2130a6d0c5ad0f361ef46d085c2a2a70c0415295e4a29f4884a9b50cf80ba1dda833c573145540a633a92128bab17548cd4fa98d12454c3fd471786b2012438b4f3b839e083244ec0970126096444e41a1834217826dcc43d06b60eba4b3c2db275924a62a18db8920f0c8417448e5860e553201dc0e9043600ec7d443338d22240c199891b09b6133434d9299121a23d443d89072a0d0cce19986911235221634889768667239401280190d4224a42aa833312ce2214a1d869f1e7613841738fcf824a41ba4b3c8e5066624a42aa806d1fd250ea199c9290d42239434f929906663f3a4a1c2af26c10cce470855512060354069806d0dba0c441998fe910f60b9c0d99104927f14f43b6492991ca1a7c34b8929125e25e47a48315128524a634f86970cfe1a8c42091e72052259c49f830f1251259e3f7830912cd40a67a489229f9f1a5c4914e298aa238a24afc6bd0d72257a7e3c2230c053ef615782c29f2f154492043f58e0e0fd2771c4d7270649e2483c3712532320c1c788ef2802241a472c0d70d2e034c4728f3b1f2e15fa472c6970d361a7c34880d501a601ac4708923121a4a64277833511ca0c5444f82e91dc53e5e18186510ca6151c7234ec78d2e01b4718c4751c6138d627093ea9c6315cc2634e0d826e453a6f2c66b0cba0b526e7c4ed1e7536a61578309058536866a181d9043e095a6cbc66b05b135e67f085ce9aeb0e3c9924d639eaa08d26b0c5e519c11cb609a872c84a702bc1294d518c0e582a6a1c6072b5d34f635f950e9a771bfc31a4d2d8c0e4cf2619c1a918652176072885c991f1bdc64747b38a82) (ReplayFast.packedGroup 6 0x122412e41b9832603c4049824b02ee36dc6d3808f02021d5440b930f04de1dc46ee81b9190a162c6ea41698182018433e8ca1054a030401c86d50dae0a9c9c4812f8ee65872060c061054a030409781cd0cfa471c0b4455fa5723c720e6c6cf0daa169c060812f01ca194432c82a7053e0a940ad804d090254dc0e6824b02ee157c169916f1e323b8472f8f090b1e0bcc5f3455f8d9e195c2af820f0c5a01ac3f0455f8d9e194432b862d0bca130a0e6c4810dae1b3cb05825d039a1226039862c825f00e4152815f2bf1030607280390cf6194436b86cf0cf2195c15282ed05ca0b2c09980c11b4605646e093a71b5e04bcb0582052576130a097c237049636dc0bb81c10abe369a060cd95054a19e40608e0b0326389c17681331c46122409740c19b2a19e415282ed0266039417282cb00d608dc1788e490ece3ccc0c980ff0436092c12887810ea21d647778eb507864c8c3c581c1106239ac7b180f1104a1c5c0608f6c890319ec18d40e580720a940728db309023b4c7628d951c2d12060aa8ec482d319e4176962b05e23c72072c0610cfa0a9411b872701ca12040b481551c7a375c3988ca182a2471a0aac67902aa0bb2398d62b02aa386a0b4c16902aa37ba240c7310901039639887270072194432c82a5046e57e43f18da31b8e366c09982d5032603946eb8d9f02a6374409787590f1637344e3c4370b1e0f2c23147318e4e00e436a86510cb21b5c33c82a7054a08dc036873105da0b9416c89c71b46366c6eb8d9f045a054c36786570fc218b24e3c2a50cf21c9c39882ed1b2a055411b876705e238aa3f0cc8528fd1d9e6ff8e491bae389a398c03900c21b5432886590cfa0a9c152823705aa1f8c6f78e3d1bae386c02691c702a2020c78e960107b63c642188f0d0b1e107460c47278ca2196415287270e62196432886cf0cf20a9417282d90c5a00e4036845103e206946ec8d9526311c9e12580390cf20a943b382ed0266376477a8e4d1ece3d446ca808f04d6064c07884370e4e38aa3b3c6510cb21cc616a94ce8e4f03fc40b40399d2639340748039054a19e479282e505da0aec099819328f64ea4973455f8abe1d5238bc08f2a4d157e3a893231061117e09d8e3c87a3064c0974247889a101a03ac67900e905a633c82ed1bdd01d61768f0c808b19e4a14403f8d9e18b201cc29f054a00e407480e31cea4e6c6f14039a8f600fc03082a5046e011403a80391d0a1d9c6f94039848e488c33d86790cfa0a9411b805d074a103c01c8de307a2271a01cc061054a1c5c11b80391c09030621981a703e101d66f38169007101161288eba807f0a7c152823706e200fc2af804504a23ac41e9816900ea4cec39887e10182382475640c1854a09440b48eb10f16209475b844b0182209c18540c18a1214940608e5482d319e465040c1832201d439380c102d204047194045846e0a9414f855f007e0dc403086d50dae10c40228dfb1bce0f4c1238717244601d4398878b104a380422f84531c1237dc2028525031138262088f7a88bf382421d956708be10446fb404580c20a9411b947b007e19e43b38eb1008a1cdc99d8075194304cca14476780721c5e33e813302823cc4b15455f807e19e473a8e8b27360f4c6f180450e6e4cec03a83d182660bb473f41f18cf61b5c1538e370abe024c90740618cf20a946508061022e0bb2030c3d100c203a473f4061804a00ac0308e370866328471e81051cbe066404683d10cf63c0c75080fd00621b5436b829f054a39fc09d81f10312092c77083310656189415d8f2904de205a030c3d11c7a018409d8e7e80c3036c6508e3d020a397c0cc867b1e063a841e8806101fa00cc00e80310daa195c14f81f103523c842958e5f011a1b5433d86d70cfa062412580af1dc20e9420281c11e1a3c5438b85150ecd07c671e86510cb20b4c78482091d8a08540df81f0a57735843164ca1a576196432b8ca0a577195c012802b1c6e194436782a72c2a4aec316516f8cf245bab15c67905da386a95cc2f11c350f46153801d07a2020c152961d004a00ac32a86510d9e0a7c316962b0c42037c95c86cf0c5a00c432886570bca1d3c26186510cb2195c0aa815105a60694087562b854a0a7c153801d2c3a0f4401886510cb2082ca6782d51b2a055471582f11edd385e1788e168ee713bc04143d187a23732251cdd105e2367a1e8c3d1054a0a9c3b984a28fc719e41728dbc8ee7007408b961c89470a9415396151b5603c400e961d02663754412858b0fc61dcc251561da5da57e2b0ac025005619643678657243a069c08753a1a742117ab05cf651ebe0972b04c2ed1cf957e633c82ed1b79533e33c82e51e49488e01a802124451cce399812ea8f73d9c1e8c3c328f60f441e98f6f1bb25554792547b878657e43c094cf1e8e015ca3d55f987861b5433d86d70cfa0a7c7a3839d2bf210b412e835f0746007c11a55f98daa19ec33e839d00ba10b4af2c35f0745004e78287cd00260ebaaf0d13b22b208547eb4313862628329cad3951f615706308876cab73364c0f255b1861e0c445f355af862a339aad6c57f213a037aad3c20b05b118ee188863aab3330b463e8309198d561e7f38a64aafb1a4cadc4edb9db606eaab1c3cd078a3f92aaac0f902aa021aaa7c0f9010d553600f8035074554463049510aa83))) (q (ReplayFast.packedGroup 6 0xc3c5c88913122e1a0426e8f4910021a8c223884d0f824dd49db81b1035a09a430e5097a1322f6282cc1fd1fed3fe63e08ff8a0af39445ed503783fa3512819c4e7205307f42cf4599899213c42cc902383662812801d283178935de33e8d769fff4e646284ff998a22daa7fbc7050a96168a7ded125000a2f320fec7050c5a42645ec85550c263ef474884c90ad207f27dec4530c2614cc2a585412a3e3ef20fec1fd17b53ef684c8bd90ce615543828915123215a42b58bdb2226219431a8e371a8e1db27d2c39526493e46268912490c7532c4314aed8c0e183c5764f898b5e18542ec4f85832e06547a44f7b8cea19dc67e4f6d8cf21a447de866e9e6716e411a4dff8a9e12926fdc4a11bfd1c46047871082d337ec0b490009e531b049e14f1d8dfe521a780c54d0b4d3bbe0bf84309dab0b4c16a828500253ade2d58c4e9d5f11b474384a500b60e841ae84c29d5b1a14742c673272539f62b99480852b1af415782949cd71f6c9f24e47861e56347288f49109a16147234e4989b63942723c7c118a1389e92387070ffd388e172948705c509c622982890dda389c0d48e4904e20c0c0c68e6b1c46391c04a95e3248e19f4082833505b6471c07d4e47851206a43768e271c9209c4181818d26a6391a73dc53d29b939ae14481a90dda389c1388303031a0cd48a1806b0cb2505416d8dfc84e30a2437682709cab1bb42298dc4800710dc0014e49a57a0cc2713c5470a9a3e62711c6ed03520a24642809506624af4821854726b1386e0a18be09c2f19ac15b82b52af1383e303961688af135c22b85592979382e62280c118ad38261c585d09c03112c5f44dff80b650bc1d14dfb813605a4850823f214d37de5c28df386f62e1a6f7d6630d4510ae21885451df210aa6f1c2db06a1218643086f2995b0c2418a8cac8833104420c883880a7062402981869bbb1d8c32285c09bab17fc90d82f69b8f1bfc3a64dc186024d9a112c4ef044936de34b95c69b671334a6c45c3809e0212122c2450b85369e2a78ebe9b3f1c148f74d778e0a3b526b8c60d0c0e34e266dc607205132868b4914d042a3fe264bcc9721fe452c2c59146992f325c65082152202162c8b34ca19f62162c7fb4c97a776458a629cbb714d62acc7f38bb8989f0dec4284c4d872e1242608c64523e92f9e6088be70f1930465f38681284635da5fec5b7077a179a5f3cbe70d022efa076c2c9040a4bf49a891f901d92fee8c7916d05e643ba5f3c61f17cd2fbe218842d17d30d7c77c4be78d0635c45a0c5692bd91de63bc9037204608e48194145834e4a2a09fcc2b027e41640a28f90827f04fc09c8f8495df1c241818350959f01ac0ee4433a16610ca561c46f0d023abc25584c906e2535251cc0050a8e1a5c7c985730df2217c37981711eee189c1954a3188da4a8250dc4e51d0d283e32e8e7093db088c99c49c7901a0c540b08e7b1e9121761b88826906304ac31a48258706092221cc06907be5922189c31308720c4418a8a108fff0c0c1a947798ef245ac11e912e8ef308fc11d91288e5f1b4462943cb838a3d7c0f2959726490ebe064820883bb07140764077842a06fc01e807703ba1de43974013839e082a007c437032604f41e583af001e004a1d7c13d0796064c1d747e3856e4f5a3f0cef9080e151429544738bba11ca38ac031046909d621d82750e291f362b0928a8f17174c1d943af8f9a0eba3b9c75927a60eca1d8c19f0ee50d6e07883d1138e1e2c3ac413186b60ec2006c3670781002e005800d0261080e10192c910691dd603480f901bd1dce047826d0e2903b641e8f0080ef03b403b47678a4a4a2a39bd3210765059e41a93db02cd1cc637c8c570c65116e518845b2a7a137426b8a388e4f183c3068b0e896f11b49fe4489987e336c1848c9688cb11945fe8315189d1196188830f17d1118e25b84b10cdd117622e8ac3159e0c54577445d9f122b341848adc88730c4c50d8a2686270c4c5074433a20e3e9409f909685e32fbc22e425d97f60c54626424b96822cc42668b1c83e304fc0a2814720ad07462ba80e4839b13bc17641b9a40e3eb20b4c169047a08e480141699ffe08ec85141558ffe27b2097c24d1cf903962a38c1081831be48a8409d8aa610a2030c03503a217341d2404d81ce105421a93a1013900e601c804b1b56013402582a500c2055470782f11d1d01860258e7e809b012c15389371cfd012e01c80610cf219f415382a501820aec17287e300d2012c02691c7010604cc0a88e3d078645bc0c98f1901e2163c5f087750f1620944e3846308ca3c847888433086a103c0f88f150aea1312025c2a50cf2030415d82e51c3608dc0258def1c7a217439b930f0e59012e152867901820aec1728e1b00721f8c153804b05e204bc8b740c180720a9411b80e500d605a4afc87e31b9a368c09980f1032603040ab8d9f0596375c07f821b1b82366c3a8824b04a24c8c6db8daf03821c5c41884330872369c0f881a71ba90306152803902d257e40998da31b9a1f8c06080e500d6194432c86d70d9e0a9c14f815305a6073412e960b041606e401a843309de0f0212ec205257507363288659054a00e40b487e3018257e40a982d30266368c6e680e500d61b5c1538dc7086e06e4b058205039a01646e941cd81ca0a9401c81690fc61b5cb0582050d9e) (q (ReplayFast.packedGroup 6 0x2eec29a8ee3172248ec2668baf19064e4c48a89192046351a0d7c22716fe1a9c1138b7f05de2f6436e81af00964dd20d7c2ef17b228a4025822716fe07f45e284cd09b62ebc5028e7716aa503c638404b85de2f641138eaf00963d240258bdb05de2f647578e5110861ea4514915d03fa2f1451c8baf0a7612f45e6822716fe06bc0da89130ab2155c5dd84750a8e14ac68a8b6b02c20c3c6898e9d10020ac413787108097012c0fe8bc514722ebc29d82ef17b246046d995c90d062f4a025c6f90d7e12f45e6822716fe07f45e281b3140a18343078ba115763b9c0579207060a047402593d504bd28e61138b7f03fa2f140d995a290df2054339853d26561834322876c897b3e543fa87e91d5e089c5bf81fd178a06cc50282ef224a497c5d784bd17a639cc42687c110de1be434b9057172228e45dd846903764a441b8837502222e847738abb22261554379830722be29ca889c517212f0fb404e505790de1a5ca4b86f91d5e07f45e2822716fe06cc502925f175e44947ca87e9123213bc76590570afa15cc5dd81bb0c6a4f3c1b8877507d5415e27786970981408e71b863490df3abc25e8bd31ce621048f381fd178a089c5bf81b3140a497c5d791251f2a1fa43d482ef17b22f6c514800509de3b2ca3f8b55281e301c5dd854710dd3b2e23386691d9512f60fe8bc5044e2dfc0d98a0524be2ebc8928f950fd23abc1778bd92b924c9434d8a29000a0dc41dd84ef091a119c25e4f959d5e0bbc5ec88431ce62f4cae490569d5f089c5bf81fd178a06cc50282ef22862f62739c2ef24f22f6271dd3f50d511efe2b985431f2a112471d459989c63aba177c6ff03fa2f141778ba10b321164ac58b908b332064adb8baf03fa2f141778ba10a7a39cc33c822716fe16643df8bbb08d213b45c88375091a1fa440484f12046165a2ccc2ef174256dc5d791810cee07f45e2853d044e16645bf47bf8a8e1b049028d4685df0bbcadb8bae85df08845c882ef179a154c739867903fa2f141bc87bf0c1e2aec18280af240e1fc435f8bbb17b60ab41f6842c8f7f0bbc5e6822117220de40fe8bc50a76460433a8e730eca3dd43cd86490b810cfe9a1865f1c390bbe1108b6b0cf207f45e2822716fe245448c8f1d140a06cc3d18baf067e1a4484b8bdb061e0cf43df87d1214e15542ab8bbb25b61b0423a96351a4a481c1778037039639b284bc919122a1e8c5d785531ce657248598bbb25b606ec1b885531a7a48e4334866b212e10c4720817b021d42ce34885732661425e2a98eee8f470e544c792390cd216d41248e43288d0b0e3d182c29ce707f45e2958b1722136426595da90df14ac4a18b6a8d171a2c4374def89de4d6a48bc20b1ebe59023d2c7071bdd089e3d2855506061c1c88981fd178a245448c9097122e2f647398bdb0aae2eec36084751456151c2958fa1179a42cc55d91410c1a2e840578401044e0f1c02c8ee6a283444cac650b39f422f345ed86730c1e46d2739c91717b2425c3d285550606444c48a891923f247bc8878bd3230253da48bc7a50aaa0c0c383891512321a4448b9497261637be1548634922f07f45e28bdb0aae245a3d2c7a517b23dac502887516aa37bc5ed86891ce537be3d28bd906061a44539887516aa1c1c48a8919292e5724a348bd327c2382c0fb82a906a64e3c8b347a5a12e0fd48c08abb0606444c33987a51bde2f343078d15108646d4a6c927917b61a145e98b552007187c8024def8d42460400291ef2b9253dc5e947a5a12e0fd43d28baf0ce6460455d8707222637bc5d08857179a183c8cc4def83fa2f143398abb0c22400c3b2876d26de1fac16088090b2237bc1b8837b083a2f3431a85d1051655c23d2c1fd178a19cc8c08915123211b42a8925f09c21e942528e87140a2e846a3837f0722046c801964926de450493c8b5517a608141dd87430219425e0fe8bc5212e2e44ac590b317b147e61818697292e454c1918c4518024b94a6351ef9576351c30785531a7a2f328b5c1c7050536962bb8da4a2d30a949ea83c6a2c7154485e509783fa2f1426b84d9212e2f628a6c68f28064ebc7df8287204928a62aa8bdb0d0228a28a5c3030e0e4d9a7fcc3051d7d378e1818de294533fe45028f1d17b228a40fe8bc522871334aec512583fa2f1429d95d8945328a47a4cb7f1e922f6a514cff9140a2f6c3838f6b14522f627fccff91ce71c1c5ed81fd178a39cc5ec84db1451444e383830303fa2f1429d8535175e4d9c5dd4e7383fa1c1c5e2869110ea492c5aa84c909c62ebc889830316d60c54157925d1f52219409a87e90fe239cc5dd511383fa2f1429d8593100e479c92e831516d53fe60fe8bc516fe06cc5ed91130dfe20642718baf214e3fe4408511396fe07f45e28bdb17b2136c7a4c6a71e9142ce26684db2bb50e9e18283a6a14f06cc26793f6a12f3dac50241d7840a075a780c7091e01146623492910a320444adf50598d360eeca1550338a7e5292814c673259d3ef62d593e48c3b4dd45bf41fd83fa57b482c8ba120662e445ed861d140a42645ec9029099213dc7de8baea06f1c142d0461d96d6187481b8b7e8c3b187484b50a38cea16ac30692252655425e5e9909717b641645d0903317221a8426e8e511086001440a8bcd214316ac995461d8ba640cc30e9096922f1fc45dd461d97b6) (ReplayFast.packedGroup 6 0x2d61e183db07be02fc084800f0e1a41f434e85d3057603c40c980a3009e01a418d8381071604a4976813302b64bf489280ff04361d649e98195016a11343608404832b4ffc8b891ab237e10d438b4129846e03d403e825b0da60c0492582ed207e375c840400f87860f6c1ef80bf02120aec07881930146013c03480c901ba0984143828504f24bb49a8827f224a04cc05a800f01fe47348e29179236610f438b410981e2064c03181c524261e1c10492a51f76098414385d304fe003c8e291792366475c21b808f0e6e09d2007c0f10326018c2c7800f22e246ac8e4808f067210ec96c859a817f064c05183db038a423c8e0813501fe02fc9098787041245dc8c48261050e023c0778f05088a474a05fc3c307b647041ef80a3211e1cb43ac93d31b72472c7b4804f00d20aec05a812b0ea641446eb82370e52436205ac1c50eee0adc24081e902b617241c582cd0cde11f4a7c40a387be11cc80e8195014600ac0198109017e02d4094814f234104a67b48109056e071402792ed0192077438640bf809e12040e28069026604f497691a31ee203246ed870d059a415205ac0a301fa11cc0ca8193203a0aec1ef83db078604a49878771016a2f848e240b581fa064c15d81290eb24f4c0788105038a10dc3c58f6521d21092051c069038a433c0ca901d057611cc1ef83db0786013c13392ed02664cec04a80cf0e1a174c05191c1239610f405a40a38146022404a804f25da04cc49b8195203a0aec23983df07b603c440b919a8147033c38685d3019a024c04b8095009e4bb40998195203a0aec23983df07b60f0c05f80b52382028c11b8fa2816b0ecc3e5922907a21d5487c40a3816a45c482391bf21ea09b420a91ab036e028a40bc193086e003c40b810121f109fe74a918284cf013c0e2806904fd06560ca826684ff030c99d4267a15a365485a41dda42207a20cac19521764bf485a419588e60ce4133819501de40741ef83db009e12040e280691c9e432c862843700ce42d413f8ddb126e1c3416682c90b62030cb1d81dc84ff013c064827f25da42ac0999217011e4ad280ec3db038a01a48ea8fbb23ca089274ad189001e462a239c473029e4422239c3db222a446421b8e95009e12040e2806902564754976875322060aec06180c901c24074386808b267603f415b81050212427c86a84730332447c1349308a6774c4c0f4507da0fa0c6a892d0872122423c845907b04ce003a18dc04f063541f63f283db264941567df85b12249015602a81e88453070c1358228828304ec0a090549f9341f47e4532b80d600dc105820908fa484298cc44d19c24e2c23e8472a60311f40874c898cfa322290bd0cd0b1e432a8a0d141242d4b9e26884cd15e9161e97391190b0e54aa1d7c3af01054bce9808a82a5cf1624a9552cf94ee4b260ed8abea57711d426052b98d6e428a950d1a70baa456283ad0751ff543668bb9051047646226c4cd6d099e36226c6d0d903164c4a122c60f0522076c1224b3d834e112c94680331df92cd659e8b350c163632948c6d31f7e093c31a52898aaa47f2935c5571451489693592252b262ea2935c9f713fe132c4fd523b843e0bea912c4d9099e2e1a911c6752961483e2718a3097df1b645f747a786121e9c7ff520589b253828fcc69706ba3aac1e04c678c76319a8f7c6831771459e266941091cb0c3c8b3459390121eec0d9926511ca164a67fd5c919fd116e2648e8708b52fa62268be8a36b0b940ad51998ad651fa7c0c13d1f010a261448330a2cf0cf49cc937ea1b3436491c51438cd64fb28a0ccc513594496b1d84bca1b339040f085d0a0bb062cabc50578d420b92819c06d07d250ea811c4c506d6130a805c0cf049a1a7c979812e9fff0c249134fb9861e49927cad1e71e9d3e26a4395fa9e9341c4706909e98db19ac76a4c6998d213346364f3d8cd60adcabc4f37a1b2434486b9093101e3e72771c6d906da173a764cfff1ca10a5e2b982970d2e1bcc0d2886089130ccc9f5446588ca1222757c6610cb2199c3368d629d5715ec79b4e738cd61984333866d1eaa011a6e0c3150ff5048608c8121006d3556306903299cb1a1c7c442258d360892007c0f1001d0f4609e83d09803064c9f84bfd8a7652ba3dcc60b0f7129ce0188a7297cf0c0c6004bdb89e63b225ecc70929552f4e3838dc0979b16045f34bc58d362ff25ddc4eb296506161528184975f13949c14b338d362cca0d0c13903412e862708e969723022c8054b7f8cc6196c9de4b6b8c0e587a41bc677106d095623a825496ab1bfc79e47c58a6e1f1255dc53b296d29ce00e8ce494731b346aa4a298a7656021fcc4c907f101e60a3807882d704e40b54a058d824a221e3c301078d24662a595fc922b151cb2a49138b0256ca400c5372aa11c4637c955e8d4f14dc82e461d856a53922acc1e503d2071c9ab44bd80b249aa212c20d04160aec13088168693015c1af842507410d0e1a183488833197c7dc42ef8246046c3a1426f871610a2113c285041d07f629e837b099a3aaa0dac673099a11a40d7c77d130e1f3c20c851680970bbc5ec81fd178a06d45d784cd035e0c1c02582270c3906d60d7830705de2f640fe8bc5044e2dfc92f9089140906be0d78bdb0d2e525c37c804b05de2f6433981fd178a03043a286f317a615542b986832a3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc6e0628333004a00641b581331c6a3f3a013c027018a0eba06ad0fb2272162c89a402780be0c0c062890301a6009400c80270636566c09282e920de225c445887f07f2035444c8ec725150c6e02f80c508321bf4181865309de4fcc36d42cd8a76155c28c40d5a3c2210c3fa805f060601b40c381610d4e223423a88810e463ba4448855508d5009e062805f004e259c20c40278032009409282bb00be0c0c19b865300d2006401387071f4207a406a935f0db6384c73a8daf250e38ca06ac3f500bd031627383d080df01bc2aa8dcf253101ae2a18e9e80bf009c00c82cd00be01ac03480c501aa0aac0f18216859b109402f80d507620ecc32982cd088a11cc21b806f0aaa0c6c9cd872f24b23b9c19c806907ae068c0368019004e0b8c0f484ed1d123a62239c3b106360094798913d05d91116035806921fe3ec410a9100884b0c1421242cd860a0b3419c81b3120610961d980390ca63a021d9c05f0ca601ac0348019004e085c1d98dd312b50ece19c805f059a01ac034890303664e5219cc3b306360ec4a96833905d90ece84c843680bf017c45583b3084a13b4458443787620bb418d4425a7de0ecc45843d780d207c47c781391f050ce619c806e87970c241eb91dc87670c6c35082ed0763227c1d9831b05be246c212802700320ecc1e581e925320b3406a806b28da1a0c42687c1086e1a7c1d8866d05b20c1c8af871f11a60a2c182823504ad10de212946d108620547f385ab0fd24a641d9806d1fd22ebc1d8847507ca240c45a88f511fa148c62791670e9602bc4774425886e24321f2d54125310f2e1d9869f07664a641e5866907610f2e1d983e507960c6c16f92990cf650dc329806d0cde48e4233838b133e3fa423a8555137247f44e843cb87660f2c94c43e5886e24343419299084a23d4036806907ca23bc29f895f087b012c21dc6091d0910de94c806d00d24f74a8b8418879719b41d843b380be0f2c1d98f1d131910ce35d8c98884b01b403484fb11811066199806d09de4f9c7f441fd8c1a07f21e8c06d00d20fa21e5c31b00da01a4172850507d10ece82b831a876301b427788c4875f1384244431b86364a641b5c87b00d20d6e277815e86374a64034831b09c210ca18dc13300d2009400c812515b10b3618d8971059a0064013937b03d10b36166806b00d25784454431b859a0c6c036806b25410c6e166806b06360c1c167835b125d0c6e30982cd00da01ac1b5892f059e106418d86ed1d310c6e18d881f12f10dae166806b06b74ba4454431b92ee1bfc16688850d610b3618d82cc867315546e7431ba87613b40e642cd80d240ca14cc54912c507fe0ff8ff320d24702143c2811d5d07fe0ff95631fd509fe1578b4e84eb13ec74b42678cfa58ec24d84bc84c316d40e285cc81830ca406042519c1631146db423b899a2ac210dcd2d03bb3b046a8412f9afe088c64540ed8f2a1ee205fd11d0b1e4742026cfbf0745003e034804f038a12040078083075e030c06480cb0e1a1a7402685df017e0d7412680ed016a4a74097404d809e0714007808301921c34026872b03d2078c3c0929105310136027800f0106032438681c5009a0eba0dbc1050ecd067e045809120210656046931482631484225836a825b1a7c26189ad0cca19b405a4129a3be12aa05aca3b1509003e00781c5017e071405a40f38d8219bc23e80f28213089423b941681e711ec01b40bf809e07a42d89218816b21cc051cce10c6101360e287e503d1003e00790cb009e07140f493cb009901060208f34809b071405f8ce10ba6013405a83c307b6028c00790c5086e04240499065218e42b48559007026203cc020823b0efe1f1a084c0bf050e40940e2800f009e1204034931319c21774727964a817f013c24081c500d202fc83e820b1f9a033c06e935103d21724b2640bf838a3eec1ed804f03d2172446640b5838a013c05a8109041203740f4835f017d04261af81c5009e41f410580dd03d202fe1c58406816b0d7c0278069038a1ddc04c8481050e40949a5824d26320e2c18d404d838a013c0348f5f0f0e09e40f4907d07020e2c02680b5089a3bf2026c00f01460f2c11b82510786419480390c700820132007c0a307b60f0c0e2800f017e484c3c3820923aa4a947dd8287026644542e98063025a10dc09483b32642065483c907b0212421a0cac5e1221904b684791b123a617842228772817f028c1ef83db0786013c24081c500d20aec05f908f239e47047b48139287a07a43ac838107164f4c6dc91cb01321ddc79e93190fca430410540bf85760f6c1e181c5009e01a405f88731eca082c7e68ce1019e032406e92ed026607a41c0838b2626101c07e812d2392460c8b891ab087603cc0cf8716825b04b421b80630eb24c3c9e98db922e646148d6810981e60ec205fc3c30ba602fc08481298eb24f4c9ff41098576003c05183df20e2446c07f8139025902fe00783db222902d604c844d080a3cf4995400f81460f7c1ed83c3032602fc08482bb001e3d942e980b504361d6498793d30ee204a470d91c48253174c9ff40b5a122422c21b877307a1003e1e183db07be02fc08482bb01460714027800f0e1a174c83e80b5025604cc0f4815b07020e2c97e8621080e04a4848835b211504a6078819301fe04a205ac0b51f4504a610d922b0329) (ReplayFast.packedGroup 6 0x24a20cec0ef033922b638487fe915714fc8144025804a3f1231dc63b17e618ec6568c468c77319c184863b182522a67aa823287f319d490a401787f2005c452c6f92b6d227e307948888d70c2423548998d1a1c023f2c6f90f4719f47cb43f987f21be400b867d0d7e3e5a287c6bf0df249621fcc7e513ee1e8c1fc850f002d224e309887b8446350a428cc0b0a6a3022287c6f90d2e21ec428906710be15cc200861f096d10662878e0287f31e8c09986f9002e1afc92c83f908322264449860f15fa136c57a48999132183c56f8afd15ea164c56848999952346c6868c610b2706cc99a441987f204cc2c988931726136c20c4593a8820c6c3b6884323c22e4a1fcc6bf002e1be492c83f908270f442098af687f30fe45c984db17150fe600b94410b260c6c3b6884316e22e4c93c86bf0df2496418d8b8b16ba06cc955855507f1164e37c831b1952303468686990b25225e40987971a85224e68d8a2d1a1922462a486fb0aca1682446c2231c0510762bd80de8837106c20e8415082240e220ed193083a40ea20dd03d233a106c8ca488b8642543438f456f9bd64a2c2b78f409113154425384ad08e20e8402b818c910b1ffc4838354910337ac8a8928a90ff37ac3ff44a986e212a22c9c76d0b2521ee5c58535171121465c5853d1709205e8f9804a8fcb497c00b429b860a0a6a3e3c0f901011ee60e593be8f47324400b479d834a061a3cac55109ee169a37ac6fd0ade0d4c15486fd0de91e2e15482518e22094237ac5170e2e1bd2133c1db1fce0a4440e878923b1006600c826682530064094412d803204b2079c01901e502d600c80b48213006408444bd803212f2090c01902411e1e00c8d8c8eff0064805477b80324172177c01905dd1dde00c87a28ee7006470b474380321d0a3b8c0192bbd1d9e00c8e2684a30064128473180321cc23acc01918051d5600c8e408e730064ad642018032080239bc01928ed1ca600c930a83d700640f54725803246a214ec01905391c7e00c8c448e2f006462b45e38032178a12ac01904a91bbe00c87768cff006496a465380325922126c0190499193e00c95e28bc3006473645dd80324c4a2dfc0191c6d166e00c8de88a33006464245178032491a282c0192439037e00c80de806f006401b4419863651cc20c44fb8a6e14fc67544898aca46e4b10852c802f005c2a386970ae6443c99844818c1a181c67944738aca57b2235c2231ba9111629f837b03fa18fc32092a310a110de6aa925a87af13541eb44258d7e0dce1819572802f2e1c1b98679002e1be47bd86bf240e2e345c4853706362ab4ae4860f171e1d8c3eb958688335724687437386e62e1a1fcc31b221e0fe457c8d1d0c2654ba1fcc6f9221e1bbc34c8c0e86e72e2400b83f906e63dec6698b8d07a22e4c29b84690636261c429876306e21fcc9b79279171e552c88944138c1634621fcc01707671be435f92070ca200e40e3c3a7262e071c140c23505060a043784373802e3dec1d98b8d1712152c1b983d1063614dc23486f91eea0dc404e83ed01a60f8e2aa933287a3183c3038afa87670ecc00b43b58aaa168a1d9c6f90d7e481c05795310072514c6ef437389920da2076c0ed0c350bd614a85bf0375005e5c28017170d0ac67f381db052203b6076881c802f005c7bd82b105ea34241bd853f29610bd61bd860d07650ac668384690562443c2aa91fd1a310ac668384690a7e345c68c85af05624a24a3a42b187e2182418d9362802f3dec17a8ce9003233ac29b8cef18b2260467a831b002e187c8878745060e06a4679860710a64cbc1da86430d0a0bdc8ed8c05043e2bc41938711060a38dcb1280de802f33d4234853719de25fc4be831b19e216ac3418cf30c0e513ca58877d10a64b7c1da83e300920dcc3e7879305660ac430980170a3a175c9e98db885eb3dec17a8d0719f257bc29f94b11a110bd61e88f7b0a720fe430682f51a06104c67f42f5ab923dec37c846906f6183429c831b084a0fc42d687391a5a10642aa88130f36184c37787f30f2e19fc8f6860305ea193a212c31b2972347220cc3f10435104e18d939087f314e41e88f7b063633f468d84691a3218241f8951123fa15548878d170d0616bc4528eb287a331846328c5d18b60dec29f860d18c60fc44c383d128950f961f8853906f611a47cf84c903761fb43f387bd0fe63544ac8851687c716b418d83b50e4a184c17a8cda87a3184c1e843d79aaa50221e8c78d11590ed618d8db30f1a33b21d9d495130d0ec668195f51a350ebe2b28efe86d715cca1f4339864222f2199c57309810c6e35e86b918c5035e938859681a71aec8fd40bd81c61dec3ce80bd1ec103161c18dfe80df0814ae7401987ca01bc00c889e80db1c1c31a40698c1a10ca02fc70906060d52013c70724b100962aa8bd880334a64062801908323b1c06280190636017c16d8333120638d448d88f511c223f426691e110861fa40dd837109de01b403483e28033006418d80c5066650dc013853312060ba444b8e350672222c44683f90aa6222401288990aae1a04703958d082648f2012c46900be48dc2aa91fd1125006618d80c50666009c02f80d3004a006409982e91c6a049419c928b01ae0c8436c86d100be060c1a982a50769035e47e890301ae034c491857f0aae3e2a19cc547004d)) (q (ReplayFast.packedGroup 6 0x36ca21cc051087120de1ba8836964f0c04593491784f2245a361c6c31821002e05b800a80c3007c03049b5a4f626d255dc60715751dde4ab87768e6f034439b4eb393ba3f544f94e9f9faa2d7a74bc29b2c26094a74ad19723360f148d04af395e64b9c26b8b129cdb4d3432094b49947328c26a84d11439328e50f84dd1945393e2248af49c93547c693951c874b016c1d24e41932e547222ec4650c1e117238ec6730b5a52ec241871c9c0300449188e01098d10661578fd504460bf420c8cbc9c6f08e46a14e3589ce3c02717c4f31f5d2bc60638af09ad7346caac9560998f2f0c29d8bac98fb35ac63e8cc71faa2c72714cb9f0a7e2eb2512ca25198d389e53684cd14d1386e5a784cd1695385e2a1953495471adc5514e0b8776062c2d8955b1a3537a61c785d09bbf1fdc0c091429baf2f042668baa987b1a143418c3c9ba716bc90f4dcf86061c4412880c70c9d372626083d9098d36e63d282509b43334429d8cc090c307442b9886096a71a145a946f58dda1bd26a6c60b1a99364e70492db2a72216a6c7c4692535361e35c9605099a361a6b4cd69099a360a6c6d48f175930a661b84cd1851336633d8f7e942355bc5d4853f173528365088a0c984b336460c853f1849336629e853b1829330e61d84cd18592bb606480c701960cd43b34a2595da2b8a508ca2513c227b45084aed989227b46614ae995da2ba466c4d1d8c92171268dc69b2599346630886091671345e648800499bb34f40024aeb99ba182c57541278d42049a687cb850a722e22686c54f085931be645853d18dd342634086e48adf15bc0b8856510c1308e61185391829341e025860b15611236323848c9a0757240024cff84463dd43248e2099fb088c9264c0d981a13446134cfb82a60d4267ac6bd0d722b6a489c913298214dc58f4ce99eca33a21f3c3e7275d33ce2a8953499e317749924cef8ae6150c9984327864e189c9c34ced8ae6372248dc117123524be2a68709248102860508449125d33aea31855524e92a8e35c8aa299d3082c13c825699b7139caab4cad835215fa654cb65061e2de2652c5dd0eaa48e264cc20b19c253aa64ac4ef28cd32160258609172d31fe08b8158840f1a7431182070bd1319e1ed800f275d3196aa184cd2a35318e304804a98c351fc66288c4851306941444c5d849a2152604c66b1811315e3358c5698b7170c5ff85d0981319746044c59870a48e22f0c5d1070a178262bcd930b99302616a8c0905a504862da8120988f13945184c458d420012609c5b32281303e13c92dc981309847e64c058e0a1e52601c60907e251aa1f3c00f07cd2fce922964a97c34d643164bd99402595c5b34afd86fe194a57dc60d127d2be62a086da95ef16fc31a48fd8d7a23f257ac46d098d2bc6181854702e2014c05892bc83a311d40e84adf86064e92562c30122d12a1622484c6947719f4360846f0cdd28be7e88316945b4cf401b4055851601524e8d3b100a9271e19380de93731d4c621499f8d9e18d2253c5510cd20bbc253405584ae015412d498d8cd212e42f349818a6e14ec63f497f80723eb24bec27b0c6125e6a48804a92ef4d1c00a45df8cd2177c26349718d0214d42ab923c92cf1534748486388de218a4b1d23708a640124afc6bd1a29250e16d8338925f1584a4145018a023c022b1c5631a89248e102810c923705cc9804497877611b42708496921b046c01b48638cfa1b044314129823604a2483c6b7251d240e35b86b91b1d23f635c8c9491eb0c7c06f48efa84e4dc4b0148e1874e54c4413805d2bc91dc623b877091a72e1c29b8b88916302a41d04889824e2e4a428c3710f67137c7d742f588d20bd23d3c56125751c8638285a78a96169a0cec05f15de3b940d48d44824f049c1818707033a1c843d384c917161ecc08f8e291112199464447b389b627da3d3c303119a394442091e70f4e2d7418a8b8b180e22c45c447a79ca2210c383831b181a302c3d386c117a632245628c050a7a34523d3cc0b1ca221048f388430636302442893611a2a184c9778ac48e430674669819d168e2334728884123ce2d7418a8b8b180e2e242a38e511082479c18a8b8b180e2e2442187a908ea271a2cec6071b41156e2648f0089f7153438392a8833b049c5a388cd16ba153438384fb033a3ba2240c21f030906762aa8d44824f2d1c09388cd16ba06742408ca724be287426d8e491dd221042ab88b11949120692f89f72cae2e2a0cecb4716ba005c31d8127119a1c143ca8b710e0a0abc2a8819d099216742aa8fa9260e04f44fb419d8e0a3ba42aa8e2e824f2d1c34280170c7623345ae8481024e33246538ee90d4615542ab8843194a1ea42a389431c71049e0938cfb2cae06747e285550b12155c3d38cf9088f05842a38e38824f049c2668b8a824f0abc34291e11dd2588c7649063033a210c2238197026a595c09387a90e42156c689448196ba005c31d8b47119a2e342408b7089f713242d34481970e153438284810266067426485a10aaa3f120cec2af23c23ba4b118ec920c6210c42684470f521f0499c8d13276e098c0ce448189022dac5174481855e1a1418d91e11dd2210c2aa87a91fee344c24081610f6613eca6c48cd802e2e52460c305117b02bc2a9818891630c548f3932f0ff615544589226916b155c92a48b182c2) (q (ReplayFast.packedGroup 6 0xb141578b5c9197136c26e9535171521462a8806109ba1a844198851111120ce26d86850d4a210c40a84c908da12941b88d2d17810b9e35082e700c220cc4658a1f194613345109519065a0c4c7848f0b12b5232e35082e70d0a232c33e850f12b60cb41898f0a9197154451084d7143a54d48b194d7144520ce03084d516ea018426d84dd0d421544419875d0aa20c144288cdc9067018426e86a1111220cc428cbdb0cfa143c4ad8f73065a1b04ac480109067018426d8b788ebb54d4653459390a252ea0b1c3c302c50a5e1968f0a827f30443238e2080c3012c03089f1027e018414b45078c162a9a14bcb450d5221343e08a5f154e2d0c14893b922be4edc0d9830716b236745a7413f852e0184350813f0c122d241e7c3050aa60f3a09fc6a100c20a5c175813f060a36b40948faf060a14cc61283cfa85a337214bc061052e2d4435488431052205430385ad2bae34b45a581d906e2355476342978d420bac03083cf060a0a5c2878b4f16b2595c5a143cf80c22d1203bc843102a21446964075a73a4d1c0c6406180ea1a1435082eb0d46210c3d48061027e01dc6c883cf1e62141c75985930b862b622c9c4e72345141e34286a310861ea45ad8aab055e27b41118b8311960bda1e7c6a105d6141c1e78d771a2d141e75e86a105d6298c4fa8b5b155635dc11185c316e201c47e0407780ea018435082eb027e1a1435188430f5201dc0028593079e3efc28345938d4201d41758061027e01dc0028fbf14c6141e3c6904511c10f3e5278fd514c101de7df8705284609cc9f08ccf0aba01dc07b83ce827f19ec793895a80c31a1435188430f5201d435082eb0b2620cc3ae8d9118563acc6db8f3100c2141c2e1813e80c33af48b688ef264a504c68d80611ad536de33d86a105d635dc00286bf0aa211b434b81cb2992078a6bbcebd1aea45b4477cfbb25d24eb23aec0750d420bac4778d770d420bac3ae4d779f7e19ec2e68f270ba23824334865d0b6a16cc1c98f3b0bc601dc3058e4897b3048c08d875491df01d46f486a10aa2337436680051f7e20cc33d82eb08da1a5c79d88e1185520ce2c986a105d620cc75e8b5b25ea2aaa419c59300ea1a841758fbf10662f640028507226e298c4779157041e41141428db697b317342e88e090b6a16cc1c98f710bc63922419c59300ea1a846f4800510663f8474181230236255c3aa48338d723dc4a8e8e4f1961164e34286a3109a1f0442187a900ea1a8417583051b5a04a44198bd90eba30ac7058fbb25d22da45018593178530ae53089d70b2629b25ecc3051f7e4f445ec8cdd0a0e44dcb2087f7041a1d4c0c091571fa630ac10a89d890671a8403a83051b5a04a417588330eba01d435082eb1c163eec53192e916f920ce1828fbf17b2337428391372c821fdc1068753030205f48ab8fd320fe441c41990ec97b33efc11b807703160832094c3050aa233746f48787071e062c0f0812891df08541098fd32a9e45ea03bc5bd0786468c2e8913b22b22fc47eb8077234123868d185d117e2578214bc5491aee3e5c14b8f1e8ebb141c8d14483904e1bbca98412781920a9c757825680eb049c7d486850d46210c3d484831e82280435082eb0eba2f0480384e700ea209c4708bf1007200544ad4075971a2eac5ce839d06ea3c3c03a895a8ebb06cc99a8b668907049c7d486850d46210c3d486a105d63d04182850f1efe2f445ec8bc0852f2fc400a41278d0a1a8c42188151a5a186c2d686071f5221343e0884123ce1ae433982970eba54747b08e670a76120c093848b052a3da43828a6111de4b223aecfa9052e1a14351884310523bfc42687c1102a186c0ec87a9060a4f445b0843716bd0a5e34286a31086205469683711f5220a423687b322c6092414b81111dfe143c7e7900b0eba27e4b0c89f68ebb212c3ae81b3240a50e45ca500b971658645cd4fcf94ce58645324faf8d7254727d4c6a105d62dec34286a3108620547d488290c0e16b430d8d2d03b20dc474b8fcf200e139c7d75007a2de3c7c4ad4fcf9a5a0dc43428faf22c62de45b981fd16e93ebeb0d8b729f532dec30d8fa394c6076c5554f979aee199400a84ab1cca4d1a6a1c2230c2a350a7c5c53b169d3dfe6bb84df1e3d3dc6305860915c1393e34b90670ae6393a51ed4d9182228f27b4d1e110861ea434294d5086e16b435c86731d3e3044a6c85530906534414a8b6499530abc5ad4c4999522f22512c8290f522b8c5128c490446257c701853308320fb46764f618d0a1a8c42187a915623f545b042978d0a1a8c42187a9052e3d0655b8fd516cd28664f48fd514310a5e34286a310861ea440a86b90c0e34b475683711d661ecc14b8ab51faa2d9214bc1b3211214d42c69335234a2d8c37c82969d3f3a7c5574f3d87da419a20ec57d08393bfe3038efe9e6b005c6824effa55e16b4a6a8ee983b20dc474b4ec98a7a3ab2763ce971691304e2d88c128bbf19742ef498d8d362632222c4cd0889010607380409ce7196473946c38c7a1b0a005c0b9001501860e28060800703a4001406f8b7201ba755c6971d551cde065873694e700cc5394a398d9628e262cc5b318b1067e046819e904b11c44124ec18d9a1fda71fc5352225388629d8e3e836b14d40da4ddd8d7238826d9c6751bb9279e35b89e68b331a442cc4c118a76) (ReplayFast.packedGroup 6 0x2d22243d25f1849106660a84cd18310ccea4e8c268627181c3048c1a85eb1a94421936f102a36ca162c7e905e90a560a9813f88ea1a5c199410380960a5403085a1027e311c34283130d4a21043cf88430f521ae409986a11066214431d82c50da6001442e8419090e3a143058af302062b5a243c9131faa260220cc6850d4a21043cf88430d721334608860b1552040e3d483091ffe4cd40c88102858b0a5403085a1027e311c419868506261a9442187a913c21ae435088510c761b4c002885d058a341c74242c5922614d47ea8c76852b16841d9813e82071ea434282af1ffe0a54162810308d224d21d9c6a1079d04fe09f897900c21684189813f1066497c34286a510861ea435c8ead0766304420c8c8b1faa2caa20cc685090e142a1d9c0610b4220cc92f8313027e1a14352884310521ea44f0858d0a6a31f437c885d18ee2c4420c8d58827f168418980610d0a02bc92f883310c20ecc34286a51082479c5d58bc116ce2f44266813f249a17cca1348618c0e1a944218829102a1c762d694bb1dd2186a189c0610b421c7462383130d4218ec4198851000a332436995c910ba32a435c868510c228f43058aeb281a2b92430c6b915c632fc65e860b0a6a3ab242ec69710c11c761898ae90b421ae4342806124be20cc3528ca91d0a210c4208da10e3a2892189c6a106260f3c2d048518aa618ec66e43138b420184342925f10662144352884310ba33446658cc108d20c4a42ec81510ba34b2428c30525ae1a140e8937d0b7e0e9c0ec86a51086205430d8b7a906713ac39045a191961c14419806109d61ae434286a10a9a497caa08c870b4200142aa8561161623bc352884123ce1fbc42848efa4be23ba4cbc5af0c2a4f92419c9d9132e232c03085f50e0a1a14352884123ce210c40a936f09d61534aa083690b4215542b087ef13b620cc6a58e6719ed276e3398d5f1a5610cc6994997932e276618288cb0d42153466e95411195265e46585f500c25164477c6b90a9a13ac38285a10ac21f7c75648cb91de232c342806124be265c35288430f52276c4f0883313b22c124f0cb131faa31e24edc6850d4a210c3d484cd13b62c044eccfd518d123be030925f119627644f088ef10662e6a477c6850d4a4dbc35086731a52182421988ef1aad278603088cb24be13345cb89db8d72182476449d98d722764a2a89e093b31ae426689e2932f232c030925f0d0a1ae4352899710861334b2e89da9197018492f89d91196478442187a91d3e1ae430489e093b3018446589e5060a4784420879f0d721a1435089d919ba001429995c929b218245338b9f1b522d7a4f2c06124be279441989e90c0e2e724f4c6b913c120ce35c883293cb1ae44f1cd2b13c3284475648cb80c2497c4658f710d0a1ae435189971086276e339876d182214fc65949d989de59424cbc6b9197e32bc30489298a7a3a12465c68511961ae435088ef196253643048b7282cb54dc2df816501bd23be53983050a8e4134470c78719b9232e2fa86b90d0a232c6d0843b1969232e34286070d722844a6c45f5a4be0182243c6b90c0e121ca5d456f8df615ba14ac6850ce649342fa8294850f198414182870de120ee93d89969067182429f8eac8ebb2ac429d8ab48c77216c70485b525b60f3c0f14487890e3a12285c6850d4a210c41488410d72284477f834f055e33f438e8ab0869f2d8429d8b64862702bc71042118c123042094c46f19c624a2030c04b025227c403084d5042204a45a5421180c204a426e8551042254d45a3421180c2154409484dd09b608443d9837119222d44173d4bb0d022d62108cc351816181c24b90bd107630da0aac6b91d0904a628582e702521a14030834f0d4a210c420884d0f52479c3e08155042218ec268875d1faa284c2a694d10626457c4ec475d93c654644f794270c261854ab089ea8c7727947ea8a148423018409482e70a160d3c0aa86850d4a210c3d488150d72084431d860b1d5a121c6968a188c77278c4f4951916d627ba108c2e70a1627ea0aac6850d4a210c3d486a102aa3f54108434f8a160b9c0308ca3069e5464513812926fe210c3d48a0c8a170b9c28580610c7613545b0450b80c213545ba82e78a160b9c094868500c2132435086730aa2232c352936f1a2e0e3c5ed8d2313fa351c21989f88a170b9c094850b0d0a1a9442187a91d65142e173812913c2288caee89da85cf04a403086a109ba136c173850b0c761d742a495351a2d1d7635c84c91462550c62f95350a663ab2285c2e700c2136c26e81290d0a142c2a4953516e1142e35c8ae70eba182c2998e8485cf1a1428586a51082479c421881500c2137417387b319220dc46968b8d17a2125ca13861517950b9e17380608a17018426d8b790d0a1a9442188150f660dc46968b7a869f287c2668a2085cf136c35c88330a66153ca2a8eac82531a1403084c905ce1a9442091e7069e04a42c9854d13f60da42858a090fde509c2aa86130c2a4164501459393f613344ff41298d0a1a842a888cb10fa164c0948a0091971a143528843102a13244ff84d708da27dc252838f06e234b4500434f85ce018426a834f0c762d82428d4ad1d5918ee34286a510821e7c1578309058a04f4638434f80c2137434282e70d4a21043cf83050cfa154442888cb069e33cc31d8c71027a)))) (q (q (ReplayFast.packedGroup 6 0x304a079c52f19e6174454083130d3214bc1c9837118322fdc35085cd2c8219a433580f3057e132437c85cd0726326444089730c692206388866b064e1be434c867b0eaa2a9c06f863501f231fc60940f38cf629cc2a38be501e50c4e60c852f07260dc42e696410cd619744408d2706260afa440c67b14e6151c84e80f28a5f311429786bf0df24964b2083050fee02a44c4452f9502311434c8c190d42220454b852f2a3e2f6c2e78bd91076231c53d8a5c97b72a044408bdb184613246064c238d422fdc176839b070e311460c8a8114ba093434c86bf0cf611b476a4bdba4be220252ec8c717b514be539927b0a5e1d5452e8a3b070e0932440c5d1184630646228a810df219ec1b891f9057e48d437c86990d7e132446288810cda2fe46d842bf8d520afc7244c23988a2a0434c8da520da419a610d1812a3930665a08c1898371d8412b4c198a9a1a8400287050c5a30c4229937294f73a143418a7a981313946044c1385da304a246c673091a210c351863d2a8d12363f4848c942715cc7bb4313862631945098e84982f03749424bf79f7e2fda60ac30305b60d525ecc66917b209225fbca8117ee01b41a28b4297ef2a0434f870717ed304e334866318d93036236838718c1302e1cd83870b19302673b8baf198a304c1c385ce97ef590464c8d970b992f8e2a8812303192f6e93d912d1c81075e15a81d696d711b4272869f2b392d0e60485cc911f0c84447493f927e299a59bd25f2a5227fa596c2e900292a063508a8100520c0c54b4b118a7a40a2540c02907ea2c4433d80290e0e0c0c7948c2f1f7e2a046129549143d2c4601483f500522c4418186a1152d2c4654086851a8e2c42589c6c119b12c468c08a111d092c1615782fc95032a041818028953b15442e78bd91af12a663048a1e952f15446f48cdc934f2ea45cd8b8b06ea269a549c04b0d72287a540c67b27663a0221dc6b9087529fe07c825e94f72e3c26b8bc294f311e434b84c2891b12343b64a0d899a283252bca7b15322a7452b89ed1501295653c8a9714aa29fc4f68a9294331c1450c4b018e12286257cc4d10375294e306860f14a52bce34086b726fe3a144218a5b1a2a18345294a5b94b618445464ac78e462b1a575c711083a16fcb124aa78d322a9a574cb2d0c0e2caa571c307270d1de604b877881e71d54079477981261de244ec6d106d91de63bc821711392b5e016802f0b752b2619489c6954f0ca416c4a418d320b6251bca4107e228da3a3c6bf0e8d05663ba8158848309043c8915e912f225c30d4aa58396370a54dc68b1f7a0c1c3098c9e8f431db43d08da8943f287ca8e4a8383b6513a50fca1f1d0929f60ed8a14942f45948a48a17042636548c543b192ca0ec242cc67510b1297677185cf012a1d52526d05f1f0d291e35e86b9193920f64de883d0b7529162ae81ed0de128f62bc80e4944f41d48394a218d06291a393c7271441040e8f58102944b18fc50a4a238b56176250fc6830d0a30a212eca1f2b62097206bc1b301ad28866a58611166d260633a94b88ee3421c85d8135221912563b889811f190cce7568332890b1d9424a8f750f36121250fcc9319ae0c2461d42c38d121b941618866943b3f6c8d883cd235525964b28a1d1ac92676acc8bf7061e0c445f148c7933a44cc4634a1d86ea0de46a4496586ee0de469848db91b6088c4b245318a62526c3f04a198d822be250ac6752899284e35b8d86828f051c8844a0d89aa29124f7c7a7195a131a201cd89149909560e8840304a927ae7eb9109027642d24f4c367098527967e490ae91971b2c360801126a2232a4f1ca7d152a2a7c5418a5d25f22a924f0c4b30892599a4edc56b0ace145a42ec85d15411dc69ef8f4888ab11543b880368beb0f4c2fa49d988523b0c0ff49819c1a3e6a49ad33f0a21100e20180de885f153c21748ef8e9e3c4c1a9405b80b60e8a465c431061507760ee861a90c33f5ca0591a090bb2a3c1f88a9a90a3088c6ee483383b603b2244c54109111e9e06e932c8ebf19d4707463b9f9a0b522fac3c921e505363af814c8be719dc3b2879b06f217043248f7489d71a7c27587a68b431b042a38fa08b1b1d5462e452f8736048c035450b93f214e44fe45078ac2167a243c815105234b4ac28d50825311bc094835f0a5d0da677d87430eb10c4e34186811ad10b9e362946329520fb465d410399da3e4c2008173006d018634c95ca8053012c014806102061a84275854d2a820da4002410382062d44030802910660184081802906260b9c2758487182e308a243c5330ac240da173cc910f660dc4173431380c2040c014848710660c4c35c86730a9a141c8148e850eca18fc3cd9519185a30846278c3e8a0f0c4c35c867320523a14a8e87650c7e1324606879b06d230b46278c20890f040c014848700c213dc3904487862619ccab2884326fe32445ac40298052040c030925f08333e2c5a543b39dd234b2014c4870bea106408186b90d42141c1d98ac90c16547474280290d06504c61445078bea121c20c81030d721a8428585072a3a3a1401484cd282654ea283c1030a0d142e182848708321a8442844878bea040c70d81030d7219cc35488430eda181c5a844198206018424386b9020617d428584190c12040c74290290d06330cae48c288a17040c35c951d0c12) (q (ReplayFast.packedGroup 6 0x164c16282cc8c7f1c1c901855307fe0c4c39b85288b27186c02542c58b7a122c97d82c52b562a4a166c7f50fd21ea48ae8a7714ae295429b82cd1a2a29622b6c70706060cdc174835106aa089c772818f0f3a4c4400a86db1cfe3a847628e3d1b7a085409d803d065d08ee2de8c411e8608ea283c11d2b890f762c984d509b62ea20feceb51da63a3c6e8803d07b906768218a150aa60c0c7fb819d0a0e15b437a81fc833b285439084c90c7e1a8c42188151fee410c2a983030d42012c0ce84871a5a0ba470f861306e2069c45d893f03f5288601a9376942b16f41fa8a1383ca0092162c6850cea183c3518ab115522acc162884292e3183c53e424b8d4a210c35086752a023a1468a8b1d04962b3456e82c51651140618082a50a0124fe2258516926b0de457c49299dbe3e54409463f96a657fc8c8463d83ee2f2a249c37b09250bd633982f50c7e18f490a48abab1a4b3c59747e598c62e723cac6bd14291bee5e48bb3088a2e92283c6fb18e509560178254850f137c28341d383a60a1a094c54302511c9e35f87e488e30adc55341d78b72075a062c47101891b0e360923100221afc2278cad0d921b2c9aa46af8cee33fa327c6b9180516762a681868b0f150c561455d8c4a1d9a2adc69719dd06560cc8194836f069c0db452f8aaa161a21cc37f087106d660782d8825f1a5ca104025804a06d4190915301e600940da8963200a184c80186fd0642378c2ad855d0b3a0c2c097852f01821d9a297c8b900964acc297412faa3e03cc585812f1a6e547474284db144116761818af10a8e1d9c93d8e5c836b009437e81b5054a47dc5f387ff064a12a638b92ee836b156c0798025036a12a4a8f861f12b22c2c3508dcf05d2497c6938b531d0912a630f89590c4a2bc42a387170ece4e3c3758ced08ea2a120dac55b01e600942ce864f00461a8434b8dcf28420ba42aa925f2a3e2c2c02584a91a4e2a0c5358a6d14ce06d4534464f81e61a84012855b0b3a547c0118b0b1b9e0ba492f8d2706670ccca8e412f89162cac69f8d6f1afe04bc893459d804a1bf442f4563a8be50822adc0250f1a410c18186f51a8914be44b81dd04462d7c1f88b6289532ad45578445156107f628b88ba80a713242544025804a014c0798bd114ee2e942978bc9088a2ecc92f8707054a06141e3925927961d4c0fe452f804a03cc5e88ba50a5e28241eb84fb176514be3848bd10c1a1e545d9837b0a7e156c71d4501a5de184c2ce41fd926a17da012c053004a4dfc42483010e0e0a940fe804a886f498c9b041fda4c6167202fc613256d009602980f3004a2e7402f804b0e0e0a941e38bd324b230543a98bb717be0fc4357405f81e62e749bf88430fd22eac02f8bc11bae07f45db8a6f0e0e0a940c283c7182a1d4c18993cb1101104630995e683fb381c4b88411037500960798b9d01e600945e08c631621009607980251739017e2a6904322a64db45f3851925dd00960798b5100be2d9c18a84df0049017e0798c6311562eaa029c0f300a6017c3938a77174a4b240fe8bc90a7a1b0c5128e8483fb017c02984fb14ee2ecc55f8ba506f611149788bc910361f242ad853f06f6598c21b405f80be014c29781fd0c1e4dfc42186b70ce60da449f4343a6fe0d0c42141fd80a6017c297937f1086205428081fd14cd14069bf8843102a158c14c850114c9158e1b4852fa6fe4dbc35b8673155e18342979283156914be557937f1086205414c8aad0a035864025405f80a603cc02f43438d6e345202fc05f06860da69bf8843102a07f69e2804a80bf4dfc42188150d022abc558860d086e29ec0fe84d50a022772029c0f317a2017c079852f156e29745858929173a242c2a8867d26fe210c3d490290a722edc2378af116ce158c36083030ece193c0258a73060e0b1c111836905f605840294929973a2c445e0452f81e62c2c9bf884123ce210c40a8bcb173a012c58d90350aaa0fb41f88a2b18a5017e02f80f30ce624a42978a770d6e4dfc49f8842925303cc02f8a5312522afc5e48a8110862e9429e895f16dd24a6079805f14a61a045098aaf01e6017c52989830d021adc4948ab494a72f445ce86810d6e294c30889291781294e595853d14a507f60fe837b0916171a02fc05f01e613ec53b8343a6fe210c40a834314d2299ca71804a86872a34548853f15e5017e02f8a5b0e121a841a192c9152e0ba475187a2952f301402f434394b603cc5e8405f8a9a03cc52d86a117a24b2454b82e915de017c7508ea306852a5e52d80f317a215345838a9725e22ecc1bd8ba4960f2b345878b1d0d0a10dc268960115fd2a5e3cd8849150346443524a5b89f603cc9bf8843102a296c52e92f11c6a2a04acf8b96950357c46f94a5d973a18448148b9d0a7e2eaa52dca5b1306297253dcf91155929768148ab10a7e2aba52dcb15160e14fc529cb0b205124fe49f8a6c9427528c025423b942608ec7134a139dbe363211dc48b03b608ea4c1c60f0c1a2aba440cebb1db208546ec452f94a6296a246d4ff27010c4e1818f28857f0c142d0428f8a7e13441ba848c81e73efc079416f8a8e284a079c0f30a5e2a04b20828f0b9a54dc3c38305064e34f4388816502de377a147c52f01e654dc3c396410b9a2fdc540867b0d4219743358669060a33a415f898305b20a3c60d42bf8cba) (ReplayFast.packedGroup 6 0x534c557411f8d42071c2de81e5004a0bb489d40eb823e03ac1828303028e1a8417685bd03ca44ec8848fa30b8a06cc3d9848a828f047c35080eb06060bb42de830503ca1b34162867d0936128430e82052276468c7eb81470b8903ae08f811b0246071c162867d0b7a1a840b2849b03da0bb407582d30c3a1bbc16282191ce60b4210ccf23009503ae08f86a10b7a0b140e38165093607b4176867d024612842a886231e4e18746cc8d6303d2081489d916d22fa468c7eb823904c6086401e80eb09ba275a102c11f02464bb404280c3087107b608d81230cfa08b4311862103d90596731811f038e0b142de86a102ca08b41768491005e0812248c11f0b7a126416281650d42071c11682ed0246047c169811b0cfa18745e2803685a72dfc4bb422d804a4bbc0f241658cfa0b14091811b0932071c2de86a10c4618840f6811f05da187c31086230aa219f42de8205006a288411a822d018e25ac0b2861f05a6199c6cc916d227645f48c78fa3259e08e412ac30f155108b63108623024616dc01a83bd04aa0c2c1b742058aa208b408d8123049a00dc102948a83db009490681e5013a28845628c39014a23d20e3c67d038e1b04237914b24f6390c01481ed0eb2100492b41ed838e49ec8a5802908de390c3a182ef02e61f8a0e3c1c70cd216a40f684a705de12441b8848389921e3c1fccd2d009507b62a888c917da10841b883052a7e547c2bb83f8838f11b472185510b7a4ac416281ed038e29f42a892b108da390c2de82c503da071c264867d0cde1d6415b8383104a120c218817f1b3e1d1c3548843102a012c4bc861b115618fc29a848a94fb1b2439d8f270c6a03e4a8346a38d4629920f6c67d006a187410281ed1df248c453dc6210be107b6008953103da07940eb4a71aa2a482252ec6811d09193e9cb862c897714e432741f1865a00420d1c4bb0972072a064c0c9018e0caa0b5c1a303e229740b581431f1d29760f88f811f0509061488240880b4e042024a5b8ea629fc04346378c6e51a252cd06b1f5604dc84d48db91b6274a428c60b10a1295e725822b04b51dfe1c983810efe177252ac38f14a72f6491c4a3f89f249ca512cfcd19c2430a50ac67b0cd2198c2d9869f049a3b523bfc59b0efe082a506c5b503be173a4d9c55724c250422cdc69f0b35261633c86bf0dee481a4a9d45d01bd24fe1c78e6484eb1c1c42b41219ce209d44c78120922b0e2c1c78a10920318545e448bb88d2261c0698371212d223e23786c10cfa532ca81488b8cee2e1a1cccb7b0366280205ad2390b9a017405a4385870a0e6412648458cee2eaa3f0c0832bc11e7633a8afa8e4b2a7c29d8a94855b209ca98837107da0ab237ac6b70d7a2b72351c1db1559194e18287f08c933dd432483f88c8f0c0444746458b7a122c29d948d0eb918fe53581db1565121633a83790909178e7fd9075047e41da2e2d5a913b9166e15b82d486471384191839182460e44124458f89ea49ca256c379172d0e5e0628653072e048c256457b978e14ec5d84485890a191432392a30b8915de4828535120115b659b84db2a49141e802832125020b3c5388d61118910fe3508cd3044a363220ecbc90a762eca1ecc53b0be5043679993cb0219095612a85e2871b030438886f915ed02a60548be285a31d849e582d086a3036406d8628866b513c025432395fa1c92162c04d00510a561d1805b2b89092e2a980ab266d08ee2a980ab071907f6a5095ab175107ce5068a3e838f0314329419d88de058e2bb8c5481e3154c1818113257a045c6f540e5a88a4a2a026c0e5009a28543508c8324be0c0c07889b30e0e2bb46448081165903c609195c481cb013433e8a150606154c3a3404d942a013407883030aa61bf4166922d245e02bc0e382a31dce4af408281f30e3e0392078c04d0dfa28542a986bf06061b6c350819d06aa0ba4078950d064a0c8c0fe81f31116029c089811702c507ce2bd81f283fb1bf4921859b083a07ce7558426833b013407882a90e22222a078c04d0dfa28542a98303066e1a841a8835305d204cc0ce8093014e1afc36d82cd0de61bc4229827d01be57249f08e931db23ce40d38f671c9a39bc07881f2833b0c0c50a86a1009a1bf41a882e90aa6044c95e811701c9058e14a928a81cb0b3437981a725161494216409d944212f2026ca15009a02bc2a992bd054a454c6f89316809b285402687072401019eb1d959a809b067450a870724060b14026830703520394a618613103e2d644c28685049501361818a150aa61c1c166819d058a0364118818f01b61a84207920303fa08ec28385bd03ca1ffc0e883350bda1d3c01a8c391df21b6c04e8e931e723d9c77a8f5d1ea20134078808f04da10d40338162866b07942a992310022027436d884f07b23a4c7b38ebb1ede163c24542cd8cb64d72162c70703fa008c1628ee512a60cd2162c707108a1d9a11dc30305d20d441aa81ed0f4e3b943ce81a9034a50bc98887e12b36005401886db11de39fc7708f211cbe38f46de8f151d8a09ac074843e83fb2854383819d0aa60c0c35085bd03ca15b411d82c506263c943838313060604cc0f2802315da0cdc31f87ff1f960b340c78915126e33ec0fe423b8b7a08ec3078ae9099a2c6231fc7070f4e0d146e2862e859b008c31f8766858b31043518843102a))) (q (ReplayFast.packedGroup 6 0x13c08b92ed025620c406380cb04e61b24368964b2c1e047c25f857f02e606aa08bc07d07be0f6c53c8479001e346cac588c51fd24584330802917aa0b9400791590baa469c229835118621c1448d935880fb01f41a084ef022e056a1a0c00f00fa166c0198d1b009e562c3a992ed0196364421584071cb61d4c01481fd97aa456420d8a8f03ee307a03ec07d09de04ac0278753006600ac007958b05da0ba434f824d06820b6203ec479006600ac0078d1b009e562c1f083b903fa1a7c126947f05b206a472a834f00fa25f406f434f8ea604ac176834180621d841a0825b1b2107f61f083b908f200acac581fd09820d3c2be82e505d2364437e8301053a01f438f8352869f0f841dc800f1a36562c618870705d64d248da41fd8062197490c41df92b628ca0e8c6350e5617320a8c15119190276906809c83230984aac40eb9c5a38ac36d400980120d3c24c81d100963f541119269052203ac3d8886d05160abc37f862f0c26509c0ef85af083a187c66340eb80120aec26e80290e49002620c800903fa14cc84e81910dfe28440e8823709ba03ac24d863685671eec4a340eb8a3e06443f88d3b1cd213740c881d1046e284437f8ccf014e03ac93e876f080208841d14191883a15ec9bf8841109a0d3c24c91e70f820c3c6848f1b276d0026004857b03fa5724299958b216500261ff804b0322210c42688290011064671386a880131ec43e08a1103a207f41a782230a12126420786c508220c1c19d833d05ee0bec14681910c960acc2ff860308820a4c004441183a20d3c11186c508210ffe0e886c5069e126414883ff1086213441487c106760c1c025822308231d149c38411198d0ffe0fe83ff0d51126624c84dd83fa0c0c0e882370bc61c1c79481e51d76074411b864509ba122a310c67b23fd178e0fe86c10a6633622c3c51925dd147e5e084dd8a762eaa21fc2a51a7507460e88a1087ff132473e41d189ba15ec3ae851f015e11f4182853325ae0ffc2c381d9074e07440fe43ff83fa0c1423e92d7015e14cc21f81d9074e074621683ff03a216fa21fc6c5292610fc1ee45878d8a205a21fc475087d15de182937f061e210c42687a90f8222f42bb833a8a3f11f428f8bc08aef0a2c0b0923b262d147e29d851e8adb0c9c06f4531a826001228fc47d175514661d3916b262d137633c86ff09ba14642998ff90d8207f228ccf2912251376182875c896b1b0475f44a78a661b146758b1a89371a4c33c86c1264a16c41c2956889332dd429d8b78864b0c948a84491802228bc97e801488fb19ec057847d240e198c51c923888fb1b241e7c553060a3afc1e7446ba8324a32232c0af078d11762348aba836f06dc0c444398c8222d2201cedb180d074e38393cb03a60b62120c30f04810fee0258e670d450f6617882c508c90f462a29330875719d4422433989ba0f7464188cc85a7178c51342d18a32024c13842638e163aea12ec6bf0f02020c06592a71195092e350824a849f0c0c33d86bf0dfa47fa125c56d19a5091e259914c8477388c3a0422d85ba0ce210cc6bf0dee4962102c1d9004907b618a8dd483bf182c23541b58cea2e3208fd41b0816506c08f82470c6105964998b70823f19ec08f81298e0e0c4a08fc1b50252059408f89c92836026469281c7161a101a0e3c1e103be00da0dac5cd26d2506ca3485b50252149c0b2811f139200142e8839319a904c632e866b036a1e62094c1c702521b4c36c81311c71071ea0d86692ace227429841a383e6100a094c1290c561682094d41b2472026431684070da21c1c06e80cb089604a42958eb908fa1dec15541318a4a04c428f91c30d8218b49e78fa126d215d491c805d049e112c08f80990cf61dd4adc81e31eda068c25a83e900090596382862d26d21134a859238823f38942b9958880db04cc0b2828b231e047c03682ec82cb463c8bf8d950ee1047e8c7811f0d5a0594aaa863482cb13b408fd26f023d04160c68189020a471a0a3cfa316f5047e099811f1b2a0b8c38187fe828713b4043411f823e04d409e9084823f416c0a190b881d700842a980ab085a2c3477e823b29be10c4125811f1df201442de805b07da007400f95c517f23bdc2939333028e00a407541478dae01442de802106e2007c0a395c900c247e434c80170b760eac43041478c5a184c02586750c0e354441587bd0fae396432290a9259d03ae36b862d0c263eb458683710b7a1d3c79782b901d650fc618868f0e7a176c2f684c90b52051c1e881651aa2512c41586452ba505966888c971511051e8ae85bd143a267422e83d904b903ae44482e501d62184ae491f8823f00842de805b0e5d03ae17295e113c62a82054c2c50d3a497c029408580ba015c3fb4053838e16f40298305028e02140128707054a01749ea92590ea61cea042c05301d61a84176811f060a19f44ad8665002a02a47788084823f03ac029811f028e0dc428781c702ca1b040e380530a1e051c1b880eb023e059428486a91086205469686a105da0c142a8867d0b7a1b6cae88e8713c2174c8cd83fb233e0d2439741658d52210c40a8d2d10961f4450582f50c1a35c465b8d41146a354c0d995e8828f03ac15e411f8aa25752029c5bd038e2c2c075811f028e16f402586b900a614f429c848b0c7e161c23992ce80a70bd4029951c828f) (q (ReplayFast.packedGroup 6 0x5624618869b264a16c47df856b086a1c14282863501f2074466d95771d4a263c00c44998ace15ac2df8272892342642b480052846003c66d95048883012c30a8bdc886b152c65c90990e0a2464002442b8446090220ec5b30b9d106e5d18bdd03ba2ef220cc5410ac2168a20ac67b2891104697d8a5e87ff4b3c5e843e18b8a28021efc70b227503160628a2c875f29c4117435181b6032c0688504869b28cc082427da976012a0eec4bb0095075e0dc8a090c0e075c3098615140607745038681269a02a44fd41dd8db21b5c36686d30d1e1ac4a1193b1069a53bc12741d78dae1b34369920713ba27cc11185c5112d021e02580870d8228041ed81b9141218541d7884326fe281c23a8ebf060a17140ee83ed1bc1021e500804b0372282430a8087075e210c9bf81d6810f0f0c0dc85d319be021c1a8804b14020f6c5048615075e2084421899726fe27c450386790dfe34ec13e887513b21cec3e98f571b7e10b21edc54f0a8a152c4fd89fd08ba27fa0dcc1b907731be431a43af902a121c733854f13f506e61dc81b9075e281a1dcc3b90052281cae183b990fa1e2a1d7d5c914061a0c02585af0d4a210c42688290f820ebc152900513ba184c30583db0bfd0ebe4fa804b075e0a2c35f833b060e4e1c2a98613090e28041e7877713ba182c12741b98df21afc33c887503720ebc43a89f5009621f437c862d0c4a184c7cf95c91406275c35f87170b7e03dc4ee860b07721eec8af830700c255cc93e88f9049e2fbc2508ef68773182c2d788290bfa0fb447c43af8a9632e2127c9f5077227ca003c007140227ec37b93cd13ee0de43c6885f244a261c4fe41038b020024287810303af51a45034103875e040c1279005058a2802081c53513fa1604004867d0d7e11bc4548e430a6600a41ef8a0110c601bc3418a0303ae040a1efc53513fa21f42c08009072a2f644478e82875f27e4285853d075e27fa037c6a5108620a402585ad0c0e2774037860307b7088c4f9406f809652ec352884313ba1ae468a853306e20fb420b842913f1013e01486a113ea0bb40278fbf227628042e295c914124dfc42687c103c6184c03789f3061e4edc8c7828b0ec22742027c04b03b2013c50086070b5a4a5cae48a08809f1a841768f251e4e00a44fa887d2b922824027861303c70d044f9404fa64a01742d882070d3a01bc2f385e903c60d740278479038d0ee600489fb13fe1af41dc958b244a4ca44ff800913f6562c1ed43b9a2aa0ee21edc6bd0efa1f444fb83db13f21a4443e83370be6280437f86b107c222ec4fe937d07be15cca87849b05c50f8637f8553066e15541ef89fd130e155c1b88a090ba210c4647939b0c690f7e23e89dd10fa1af4692804b0bc2088c4eb81d9052247c21edc3752af620dc73d898708ce0fb42aa963513f90ee6a8e8a0683a34c947df85b10cb6124463381d08717170c52d436d8e323f2c12b4353a64a3efc8a6805d13bd0d3e37f868f1f110d06187881e842f0c848a941ed90ea19ec39e85b11f7e4534adc8462825b1bf49018a3d0aa6058c5f6851724fa1cc2079c60b04460abc0f640e781ce03cc34f877305a903ce04c919f012640fca9991a1082a23ca073c0a30786071407385d3077635ac15d80f3012a02648cf919b21de49dc3e59229106a42d2079c67b01ce16c405181c51ad6003c00a964b19e1039e0518fbb0e1a033c0e2877f2472028c7dd929f0f31028e7df83531686039c2e685b51f7e003c07980a3042d03ce7df85cd0cd2198c33d8c0f06a6562c70480f317aa0d3c00785d107260e041a0812d01ce197433582d9068a0db46e28ca10c2a361411581a9192d0db6ac58fbf0b9a19a4331867b181e19ac1a9865d05b20d1464a82ec86a7039c2e685b51f7e003cac5820d2bc2085c1b687a50e0e0a94011838b01b614141a9438b86da3efc383834118610db600780e70b9a16d47df820d2bc2562c172435385d2197433488d0869f3824079958b17ba0d0607385cd0b6a197433586690ba20e047df8e0901e6003cac587110df2101c64c95e1042e4f3c316834101820d3c06f851705da0b649c7947c869f025c04989d3134247ac4dd8c4307e2236c8b9434181ce003c7df85cd0b6a1be464c95e11c4607263d2895904a10656315851304ad04b677687052846515c61840e7ab1638240798a7480fb15a42cf404f8eb24e12007c00f0ba217341ed83df1359003eac5800f009e346c096807d012a025c04980990186033c068953325da18a4099923f23d647dc0e482bb108e45648d0919f207e45b487790b5086a039c1358194839302641728029233e26ec4e983f1134101f6096807d001e346c027875524720f6c1ef81c90f4a094438383510a0a12fa05fc52f017e54aa0e4c12d001e346c0e480f90c6a1be466f41c980fa013c3aa923907b632940e480350ef604b4007958b0cf64bb466782730c6a0d0433f96431fd10d0637c81ab85ca0cb4014812a825b01f4007804f2b1604b43aa877b194a0724318862d01f21be43838f2b02e70b5c0adc02905ca04aa096d423009e025406180cd2a664bb4277812d07b648e431686690cba1b4437c836d2b3904b6a11862d09de03440668099012a1b2436886f9035612fa095c2f1231d045e0158031025901f603e83f51b2101f633d807d07be0f6c2e48a790716) (ReplayFast.packedGroup 6 0x3b45e386ff00962ad40aa8b65044656dc02585af156a182c0048ba90cee075c4808ddc82ab012c5e0815516c9075e0768bc71f3e1a3402586ff156a2d94522822314da562c2788b8b000e316c0388fc282ab2ad411185bd0b5e03b45e38a6d09163f9c158889710262de430986150f3e1e4c5e481d7200a2d3a076cab5043203b45e1821102aa14cc12786bf01da2f0c3418ab5009616bc3528b651086213411188290f8217fc3098cd916f200a49c3830722be29b20aac0ed17861a0c0aa804a83ff03b40ff804c849f2ad43508219179203b45e1890520520024116821184222f02116ca5500090866305804a81db08645e082c504322f0455a8a6d091608b48018b7905222d94076804a845b08645368ab517820da45e44219ab924c9455a86a10432245400242198096182c8148bc883ff2f0c0ff82058c0e012a0ffd49303b21a840ff84650b7a122a0ffcb9b040a400c5e181ff06f61c9c5d442059736012c2d6860d178e2f2410292968423122ca4941ff978e1a0c13e41e388da0c8a0eed39d17fe10c20ebd3e52b1e1a2a0dcc2ed0c75040e3ce8842810f4e7495e400780de06e403780871402013c5038f9f045a001c4ff810313e227e429e89f50c1a19d402581ff0d7216b427c885313ee1e7499783770f76143c42c89dd079627ca043c08700de57245018a070d0600644ff89f90a7a10ec025408780de1be400c95b703fd01be50481d700de0774127808704222802043c04f140e07744fb81ff009e281c2de84e9010d01be0eb8a0913f2078c108821900de280a108c01903fd078e50481dd049d075e50481d713f207740f141d786020cfc90789f7140208440eb804a860321f4503824f009e0e245298a00849f281c002804f1401084600c8a01009e281c27a80878e7a280c04389d683c7103c0f189ff00321524500804f0b32281a0f1c40f13ee28240f18a01293e00120ffc9fb009627fc33c86ff06022824ac581ff13ee08444fc86091002093c4fe430193f6012c4ff81b913f218241c289fd10020c021c2c6ff0cf2093e189824e83ff562c02589ff03fe28041ed83c683ff012c0ff89fd2b1648944fb86ff001227ec99493252472280c2d48615070a27e41ba83dd057e27721eec6090d721abc4f943858d8215144f98fa1060a21444ee41ff93fe562c4fb86ff13f6155c51489f903ae28049928c590ba2193c2e181fe84231a440eb8a0113f619ec0dc8a09042227fc43e837107ba27f42ab81bb0fce479ca548a030b623efca348a510c261b8c3748689060e27c49a8964b070a2b3c16c43dd8dfe27ec0eb8a01037228244ff86c10a8a3e844f9830513ba182c97c824f10ea27c20ebc1b9141207744fb8211009e075c50383db09c611b46ff8da717fe1c4a1edc04f140e27dc0eb89ff13f611741ed84b513f90f1e50081dd03c627da108c1dd13ee132410893ef140d084602784d7140200644ff41ddab16281c339804f1402006410884c907ba28c46ba8e1713f2280c0ee89fc8423562c503804f140208444fd846d190613844c78a0f1c2e27e44fe914f00960fc48e64211ab160844503804f140200a417680e68423562c503804f140200644ff86810d6e09d44fc82110095078e4fc853d0b7a1adc0f182199402013c503821929de27ea10cca01009e281c39e89f909d228041e3821913ed0f1e02783c6843327fc10c926b13f9086622c837b0a7e013c503873d09921adc30686750d82151c7fc821913ba1f643eb95f113ad086620f83ed1456155441c406f9402013c503958b13ee27ec29f92b8800f08b4003404f8d42013c35082c500de280c02590031412108c9bf85011091001e10c8a0313f21834810861f000d086610c89f728de08644fb89f90c1a19d4503848128024dbc1bd843313f627f4279889084331afc4fc90a10f36212424086790432256c4ee4481a8da281a10cc9f92142204c3cb821913fa012c93f89f284331a34625856509120864692856e86034f344fb422d8b7a06e418089f884330064239804b13fa2804027822d13f60f9410c422d8d321c02081c5810206012a0f1d0a31405040e4ff86f70d321afc33a86b90c0e078c30990052186040c4fa824f060e08b492c89dc845b356c4eb41e393fe27cc2d686070cea08b412781e31bba14f410cc1b913f1078e111821913b9013e503806f009e280a037c04b140e12044fa806f141218540f1406f8d0609f403781b913f20dec28789fa8903281c341804b0b5a181c16291f528da076442188290902282480286130bfe087c4f9887b030a2772240ca0728da210c414804b0b5a181c34191f503b2108c30a84810bfd108e503868100dd0f1eac58a0686031afc500860d0a26147c0ec83e10602142c4fd852f13ee0ddc75f8899078e14cca7789ff0136280c22c8423263e4282297c50b13f61a3470e451f8a5e280428f850b13f5147e500860d13ee0ddc2e388130f261e7c28989f313ae147c4f88a9b29de280a285c50b2b92280a297c5130dfa088228fc2dd147e163c32389f713fe07941f084592269144e500840f140e0134012821703c9142e2d5860d0a7e313c3cd89f30d7a384226ec5f9009510662378e88803300643828418893318544cb8869284d006638280192665124651b8a4a886b35ec2e641d18c1640a200cc5670ad2124424c8705086a))))) (q (q (q (ReplayFast.packedGroup 6 0xd740dc825704820ad415b8099012600dc3338c0b14420dfc1ae8baf273a0e0c377866b0d3e0c1433e82ed024e0f942a89259008e33a45ea919f2bc24a8442e85710329011e02381c50bcd095e12082b5056e026404980370cce302c1bf835d175e4e7435082ed04ae2e341ae886084af026412082b5056e024c01b866718162884052837f06ba2ebc9ce8305015233a43f0886114c90266236809909be466414390b081330ad415b825704b6199c16893ef18160174066927b23ee2dac04c42d1856a0c143fb824103d1096e182846d0a9e03144ab920d0fed095e182849d0942063204cc2b70cce0c1460580cd05da295c04c4241856a0c1404240ad860a11b40568c4d00b21fda0e6c69f05a2131a0e2cd9904ad051615b81451d3106e634f846d09c6130a040d39d14fe0202060c2b700621a7c0dc960880bb071438881cd2a16419c37c8635017e0f9407b86f90e22030428b8041038a073402e95c90b9a0d8c12d95b707363024120425ba46a31d4b1b405d81821c4435f867b00ba17241dc964b0b7e302caba41cd839a1a647188711038a02fc2e8830b07020f9406080410d7e19ec12d8d9107260ee407b96371d1212f212dc7110df20c142df8a0d014a096a1c9c46d0492048c2c643818b660dba0e6d5c90e221be402091f919560f020e2c0bf07ca5724388804118b20ee41e080f702623be447c413188ea15cc74c40bf8d7e02fc1e781310186006c01683270082020c92482ab1f7e082c3bc4131a3ee400c190802d064e082c92485cd0cd6290205fc0bf0df218d4316861f070221d4abe951312e502fe46383050df21afc9698041005e006c33d862d0c3e4e5c287839f1d1248e474c86ed026101069e680bf038a0c84a99891f039a0e4c46380e705da13bc020850f07d30fa430489aa839b16c434a41c5839a02fc04993cd0e8a54cc1c988c7060a4b4cb0582d7038a19ac0208e7118c60fa64c989a0872702fc9e68381a3d6247c10cc28f13323a1434189108133026404b809517f625348cf41cd817e47dc92480a2817f02fc9e682190642003c07381cd07d5086610c866b0b6a16c437c8c9905ad09061768a14843302fc91c41c589de584205fc3930702093405f86f90e8a18d448b82d6817f1afc33d821907260e0412686990cde0c849e685cd038a003c27783e9097202fc0eb42198b92028a0e2c3930702093435f869f0cf6172405a866f038a039c17683210481045e34f867b0776086468d85b12ac2045c15f80e70bba0b2416580cd140a12fc3a2935887e316ac4b843efa7820d5212dc28104b504163a9810487cf3cc46c8847d1e050976288840904b909ae7818f30845319d4537419b8e2e037c95686f0801b3aac0064199a1fe4404109910282db0a7c313862e81c7387437f865b24b10106866809722f2025487c91a3057620d4080875125d6010484880e30596066c8d940e3812a43e441a87570e361d4439a93230332040404c91cd0126414c04b917901860224016916504d605b450b8803126e08dc7fa822901c614341f7930880830aec04a90f9106a1d4439a8099239a024c8298041239d0f9638880c10ad90f76004876c87b70b7400a43c78d824b0c68f43978c1610aa1c4c5350aae55aa1c2c60714b90da634e8052826f14e46c7403b826e00ea08bc01d022d0cfe360846a864715441cb43018a7e124a15fc5b912450ac60cc92ca833b15140ce41638a8a058a147c83b0011093e1828aea84970f0c4ec42418cda290211dc47713d108661f394fc8423181c38e41ed81da0fd40ebc04b04222e2c0f68bc704322e6c30481d7051e2ea20ebc1ed03ae2f0c482823b17825724116423b83da2f1c0eb80a9178508660f68bc70422012c0eb8bc3171603b423e824b178202a40048e6d175107b61088b8b009603b40eb8bc30e7a13240f6830508fa1fc45e08bb50c0e53bcad08ba883db03b40eb8bc3060a1fc40f6804b17362ed4505860903ae2f0c39e84c904222e2c35c8375294d084602582111782181c2d680ed03ae2f0cae48bc92b162f1c340937f252e09f442181d906e2205441482191d2e2e6a10ccc4f01522ea2108c1d7178603b4482818b0f0e35acac5847901ce089417641d78422075c5e38bc916f2012c30a834116c908465bc81d72b16084437f86932496132462486ff01da2f24343804b0c2a3d3c9f1886505160c143f887e90c5e1464adb89a684231bfc2e98b4f14da4f840fb8e2322b1075e0768211130a075c37c823b0421075e0258b9b04221be407685d3120a29b40eb946903164f64abe8625144a001c10c8b8b18b601c47f683f1057e2ed210cc6f90f0e11c457b41d780962e6c1088bc103ae2ea41f28bb50ca603b2108cbc70ce61a0c0eb80090d4a210c1088b9b00961ae4304876c84232f1c34186a51086205437c80ed0d7e11f41829207015e2f0401c825f03b2164a0ebc50f01d90556adb800881db012c0aa8bc316ca075c5368ab5044603b45e386ff0d1e1ac430582dd16f208445e08fbf2b9207641208bc884232ad453680ed178e1bfc34786b105ba2de4148883283af05545e180ed178e075c0f6d4ef1751075e5a7804b02aa2f0c5368ab516ca088c0768bc70dfe1a3c358873d2b1613c47118b8b03ae2f244f687ab0fae57cc5e093251f7e07b45f88f3e83af0554ae48bc282ab) (q (ReplayFast.packedGroup 6 0xb9c025410d9c8e160c9fd40e38012021c30781ed20522ecc266915d2a39021e0f6860f01c61aa4421884d102a1ea441487c1021a14cc004853d010e02a40938b5f173e3b7c1e5925f1692001c69a9089060e4e1c3098098824f0b1402585931a5a0dc421483ed1c06354411c861315c60cea043c1ed0a6a021c5bb8b5b0096088c79e8e02821b038c3078c2081c7038c42181ed09b6001c266925f0012257c5b040e383da136c00385bd09ae005ca36925f1b1a1324056c3bb135a1a5204cc04b1c6e164a043c04d03da012c35c80870d52210c68a87270011021e26484db000e0b6c2834081a05202045df86bb2a3a132497140819a4613246104033863a23d2013c027006615441828186804f02042878047010e009c19640878102009c18280490aa2497c031850f008e0bac66e83d9231d0206031803324be15442878049008e11b404084df0942021c175802905e20a5a043c0810d82196c043809913de004441392c0813317ec1f986c1075212cc918873f081a2014158876b0d6a05d41fb40818cb6130c36184c080c7026436495b6806700cc08d925f0a1e011c05682e31b8e00a4171832d025500ce0408063006602b65e98707054a21fa04eca4d14b102060238049060a0202031c09d1dce018a04ec5512b7a01241828cdc80c715442368049060a018c0c640818aa256f492f82eb031a4e7456c80068093125c0408049004d02068b1838f01c651046418081013a143c0dc409d860a4d9c37c84e10102497c02382eb065a0bc488290af231a04f40034081808e00a202bc8b325d224f2028c2e503f9012627080470d7e320c36086cb217a53e4008832d0f4e11b495f8dc525dd011e2368047013a012492f8051190613848b1837f00ae1b042058011257e1b0435f869f253e372416a84c3089e06a42bf8f0105d9015e024867d015a01448b1869f08da1ee2028d25f0cfa11b434f8047015a012402880570b861cea02bca21154901462a880510cfa1a7c024846d039602b4a6481e880a3497c02480ad0d3e11b433186cb00a2015c53d810d274e12aa02bc04924be11b436580ad0b86005402b93a705964d4425540578092497c0288047015a015c01a86c10cc61a7c2f88ddb1d4a590c57a405788da0204086805709be2312086c6c10cc61a7c0658f4b002a29ec1658e0081031b2c331869f08da1ecc2558057274e29ea02bc6c10d7e1a7c61c8cad15e90146360925f00920ef41df92311872170c00a82cb145d012692f80ad008e1a7c236867d00a20124016809315ae3b04337404980a201248b1837f08da0e44040811b00ae027434f867d006e04347b281cf05da26e400a410d80ae0274023869f2c1902062708fe280af19f402b869f0092011c2368051015a215456b81e31eaa061202bc04909c2320c34f830508da1b2435f86c10d96499c25294f900222f9c18f831d12a65672028c49700930fd4024846d049215441828051008e02b404e846d0cfa020412f939d00ae04343648efb074e0e82086d5950db5020618280ad0cfa02049ce8349021a1b6c00a8fd105960042086c051015a015c023846d0cfa1b2477d80af074102062368051015a1a7c33e8c4304ee358c62182770d823b0408689bd246210b2031c8b10491014602480ad008e1a7c236867d00c620940288855028a16ea028c04900a1018e024846d04920124056804700a21a7c33e883d10a90146182846d0d961cec255805101010126091830524ce1a7c236867d0092018c09381cf1219049e031804700922154056809d08da19f46f28177024e16ec2ed92ef05d9049e34f804705b2012442a8de500c60c1433e85b9024e45020bbc69f008e0b6402488551bca0c14236867d0986049e24f83470db5018e023804910aa0c1434f867d006a16dc11d849f0db6018c6f2869f008e0c140934063860a012402388550b6e00d46744049860a02040ca87b3057611b436584430bf61034252804900c6071401a83570fee05dc43883f3106a04043a8870f037e070428893cb0b95071600a86c10d9211b40e281cd244200441658e551fa218ca0e6c0150d821a7c23684c7096e48c4008934505963f442fb41c5881a0054360869f0576174c0e284c72462004416593530a223f441f981bf0bee099410141c58d82198c34f84b3244200441658f990be106561829267015a011c34f846d0942130ca3f835d089e33141d081950d921afc3608c390b4e32b20cac2ef10a905167aa829a824f33a41a382d8815b33cc2a8830519ba0276271869f01321b249254099860a154475f4047808e0264a424047813202748b18046813b0264a764047815a026415b82b50cd6199c34f830508da19f42a8925f049201d404e8145024e009417680471d2a33a4af08a64824f0514236809904920adc33e86670d3e0274182855124be0ad433581c5024e011c5ea8ce9032a4a820e2c2b503990516056830524be0ad415b846d0132092433e86670d3e02742a880751cc211244f08145038a073659382ec838b27ac248919e828b009417689eb000d02b604c82b7056a05142a78bed015a00dc1b282528373106c5ea414581320adc15a866b08da153c5f680ad006e0dbc46084010289065623681cd059d026615b82b50cce090404c8093006e302c0ca82b514422c9a0cac241056a0adc04c8093006e) (ReplayFast.packedGroup 6 0x272443880af0f761bfc0598c51036602e6abe800681671bfc45382911a6a55f444140af8d2619e40468091011e1ea43fa8e9d0a36255429088a88017000449288e90002018c4e4808d011e02bc00580b3065a24ac18890dc8167023404790db05be001c0d990d080171554046808f2cc20c3c343868921ba06a4198828521ae002c84940af811e02340008063139202245b2830f0dfe43744b581a90a09018e04780b300c602bc045903102fa3bcc07240638002000c046808f00c602ec05c88cf118622fc74e87a90f761bfca438fb910f102e600180010172243c03180bb0d6e03d44a28b650dfe53bc4b094870012253c30580070cee573207ac0630172243c046808b011e0bec3d682c10f7a03d44e2860b1c32090ca3289c081eb000c00080630176023404782fb0f521eec3d687bd0f621adc37f80f502aa03da07ac9751f7203d207bc091011e182c30186390d8d03d6a43889481770234048808f139625ec46e89690d7a0bec3d687b10f521ef43dd89d50c16180c19e86390b0a1b1a031c0b3015e02dc36f806302f605f405d40b9815e02e40be80b3032a03960bd8ebe8177065475f40b9815e02cc05b86870d22174c000808b011e018c816832d034a2fd42608e9909da3b0a031c6e10176018c05c40bb86220c544a240b992620c3c49540638006000403181c10116023c05c8945000e06cc80c40b9811a023c8dd88e8816f000449240b3815e000c33c93650372149c34888a8815f000c05782310466037401a8f52815f51a4046808f21ce00040018613011a023c87280630b164342031c08d0122023c4b789cb16ca233c4e28e9d0c16486c3004001800619e435f868d0dee018ca9080af000250fc6478a45016612347a940b38652022406f82bb011a023c5c890db01ea03dc1658f368003051486180af0006018c0728b912a421a3435f8679011a023c1b5938d29da4344000940729fe4882000c08f011a2e44a90836b271a437c37b957d0ea63e74047808d016602ec05b80b92462488487085f5285e05040004145815e000c03180e51722548434686bf0cf202240d485732a46501491080a7138e53fa072c6f70d1a2912057c6f70d1a000c5228063015e54840a28525034e03920a2d5210dee19e4045808f287e323c0d2832b038240040728f2902f23fec80c8135000d018e00186f70d1a0234048808f00c6291487140638006018c057c6f70d7e19e40bd817d0db5018e37b868d0122022c0478a45205d000e048808b011e02bc3298003028a40bc0cf8063287e323c38a8dea80c7194c057814500060244045904b00c6406c824858b038a272a0a2c145011602bc0478003172237b432983052ae606fa0a2c0030ca6507ca3a81451c9606e40019475015e02340459015202e40343708924828b194ca0c40038ca602bc046808b0d22051406380db034e067c460818320123ff4262900f204613b40a88f7d0006404a0a2c653015e0734ac486910cf20244045808f1bf240bc0cf928b1e0e148c018866f028a15fc37b8280828b022c048808f205e0374229844f1e66051448741cd930a15fc22588f88383022c04782df205505166e5820b204d02be0a28871015e151c7fc40af83821bdc0a28871015e073492c800911ee23fc04680910d7637d433a87cf29ea23c20e6c90903820514057818b0dee1a340468091011e548c14090e28383249418287f1212a051443886ff24b2002405781c50382201c0e68995134a19dc4298609136d0736474808d0122146c3e7886b0ffa1ec42ab808f1d3a1fbc4a5894f125649ac85386931292518444141c5811a0244047896f13622d945d492511d390706046808f265e07044b689bf1d3a25520e0d32f0fe60234048808f0a36147472b8968837f131433c86910f86131c20280db17e905160be8144830b15340c28145828a3fe20dcd419286a4a2a0a2c0910116023c3608871037237b40a28df8837321c48f486c1015e06543b0823500220374185419590e202440478eeb105a2cf4779418581c613a447488b701160064484873d121e16ac12288a082ef1a24b304145a86a0cfa071c0e3123a23fc0a2912309920234048808f1bea493c3fc83710f7a0c0c0bb88f10aa63b5c02586bf1c3224944849341264a243a0bbd12309920244046924f06ea13b447640e381c624720bacf6b000d051689184e311ed038e18187030cf23ca204cc0270011021e18186fd0b4102060718145024e021c3078237013207fc0ba8371010214d45df8d2309924b3c40b4175858a249c33e860f29e20bd45eb8535177e1b04237861d09060c8a04cc0e324be0514043840f024e038c30782370b7a07b40038b831242249419c90890d52210c426881510521f0469a8293051a02a45eb94f106e2020429a8b6f0096394c04c830d0c2e0d641be4145824e038c043814502ea05dc6a7853d030a210c4af8c9a830b497c52484db0d5105de05480e282eb05140718127010e02a46c14145824e038c04385bd174a53c41bb837122c62332093c6810d6e183c7428145024e08dc07181ff26fe210c414853516c6012c29a8d4301522ee20a2c1272296038a093c0e3024e4dfc42188411052479c1a181d70a6a2ddc237804b094e02a45be41278d021a9442091e7108620a430786b71d0a038c0f68535015204345b18b6908de))) (q (ReplayFast.packedGroup 6 0x4867d6863480b353cc00c805d0052527c48f805902420e1c20e41218d2e11b4ae4817700b2527c38883c10242130c2508a9c824311b4af5801900ba53cc172802902421a5c35f846d0cf6572479d81770e2241b4272815114662ffc028405988da1a5c35f867b0396364402c81eb049105de23686970cf62e8402c8de882433e9435f86f919120e543888fdd1906156c73c817f085d016602c86bf2a05042604588430ce61db481486bb177d02b626b8ba88117022c35484c912cd022e35080ad02ee022c056817702121a9434186a926fe05ec6c184db024105ee35484c9015a05dc3508117000904865248d21139e04820bbc109008e1aa426486a50d064dfc0bb84d702f64b1c59d80811b1505ee5c6808115fd05de6c080811661042635484c90d4a1a0c9bf86a1199a07cc6b483bb257e0afc7f48475131a4d640669451021102b60bb81ed00ba1aa426486a50d064dfc26684d71e6a02b46c641778d5207b426d925f000d05b65ca831516b90006000893a82af0004230415580023c120a8cad902ae001a0a2c8eb0415050622a85b103cd01ce2e983a905761cfc1e38c3900fe14442fb840d04ca05041f98203268a06f40e180730b9505061449344823f3eec1b640f788ea105207acdf701cb0ddc25640bb89fa448a05cc0e501ea18fc05d828b01ca1b7404686f717722acc3078edf103a1e2453591d9169a087403880b8817702ec07285bd16ee2acc0f2863f01ee29aa006c6f70d1a1afc33c800c81ef0a4489740f58e821bdc346924b0d7e19e488787450c3e26342f540bb8e82109407286dd0175039684c86dd0a1e039205dc08d05c22efc37b82dd01762e9c1bc863f0b7a07941e1839d227d03965d3808d06f20024071d223009502fe8918b5481771d3427180b3a2460b8a046cbbf011a2e24ac58bbc815f1be40b640a183160754141829f0c5d024600c8db9017e008a047c02304a10236046808f17322edca8f95c900322ee450586830879023e5b186bd173218342de808f179a1a94742884305fe205428780a918a5023e5cc860d14163a14ae491ee811b023437c8bb72a3e57245dc868328da210c02586071d0a14cca388486811b154c5c4885b04de1c44a12408b87860012044c01903c9018e413953117d218b2005c2a50b0d000604480e500c6266c00088430faa002c04589a88003028403180b30001002e04480e500c6266c306808d011e20543d4800b06e2170432582fd12c1002e3fa8091102a028404480e500c6266c000800b066e00a47688e6509ee262c8508369121d0246072806313360234048846708de26dc29c851c814302240728063133600040058337005202044e288d7088a02ba031c08900023864415936f0fae1aa469684c906e2018c73180ba80c700040448e1910561f5c696837100160cdc014936f0d5213249bf882f0f9e0394046809100c61ecc05080e281cb0224000800b066e00a4046809100963864415882f26de1f5c3e7937f0d4a1aa469684c906e24b8c05d8063135e37d426a8bcd09d6226a05dc091011e002492940b3a6fe018c4ea40af808e26a2044c001001602bc046808f011227549bf88430f523a744b040af81120004057882b26de4dfc35286a9139a1a0c48780e509920004a098a31132213444d740af8002002c04480af121e023404780b301ca27349bf80bb10850396000800b066e00a42d88fbf040e002c19b8091011e4b948b990e92862047a059c001011202bc48780b3139a4b14005808d011e02ee3d48e9d12b902ce00086a10a6102be048808f0b5e4d0430189cd0c16182446e847d13450226484800100160cdc014807d80320172031c0010d52132403e400b80c600044748089009a24e4342800b0d49022600588e900024dfc4929003015d018e005800100c63efc05740638016000405980630016000400c946d121e16c405d89cb23c62644aa984ef2aba188c08b902480c7039400c800b00021a84044946d121e35d403181a30d51022647487a501120942072c00b00021a84a368d03121d02ee00086810175038e4df8df5135d02ee3528000816f19ec18940b3ab9202bea36890e80c700049bf800b91d2002c031408b8122022c3068ea880c7210c41489091c32012a005c843001619ec4148091011e006403190052006184c025890f0b5e1812031c84303da1c1c3fa808d0122249428d831311fd002e3d4808d011e239c58288e28003000448e400394e62382000c0e3030a23a4031800b0002000c046808f11ce02bc16f89251d3a0c3c3d487bb067631440598291119e06cc43c40b3915e499443b40af811a02440458f17207602bc875406380160004001808d0122022c0f8832d00c602cc5b2896912560c4487890411e5a05ec0be8091011e1bfc7d0957312ba2c2c4a589610b5a14f474640b38002002c031832d03e20234048808b01662504184922721e241043d6817b02fa1ef437f8fa1139a38644ea40b38002002c031832d03e20234048808b061e43c482080af82f605f475f4063811a02444a2897b12de24c418a880d0f5e1ec43e7886d0a361fec98d896c801702340318555016e002c0578945126220349d58dc0815f002c05b80630aaa023404788e702ee238a005c00311d222dc05b808d011e002c5b28e9d0f520acc457400b816e000c005800100c6) (q (ReplayFast.packedGroup 6 0x2dc05980cf01921a1c0468077004206d45c6804b0c0e036472d80d081b301dc01081b505ba03460b28906819f2d1c02580cf0192299424c8b70819f174c0598305023e299406480770cf21c0c189804b168e2e240fb825d0f46481c44584bb1709032605d8b94818711a44f340b380ee0084046831b171a29941f88aac815f0c0c3d1855100ea110a04cc02100ed023605780b3017602640468537004e341204cc53300ee1b0404c83051b6902ee03b8021002d02ce0578b950122005a057c0b3015e14cc03b8aad168e030ca2186c107b6234c68780bb03b9030e532807716e200845c68165016e1a1c05fc6c51e9e24a49f1886704261f6c51140b380ee3c7405940b78c2a012a059c0770d220aec05984e9017d02ce00484e30166371a057c07700422e345328fe710261e5c03b8021171a2d746a1804a814b00845c64077972602940578b8d058a022c42188151052164c466804b0d0234b403b8b8701ea08441fd407780ee022a057c019014b02bc5c680a517262e3405ac051000902be5c9867306360b14045936f015e08143b140af9726020455680091726011c16240ad9922015a052c07d000902867d68b0d12e60562047d12f2aaa3eda043c2c500120cca02bc05100fa015a042c4d1015901ee47e876c80af015c18292d70719015e3398b410012022c02b884280e733d404088fc80af46043b6807d12f101460118028806f07941ef402387ea024437e8325006e284c011803700ae0144047405d83124dac0c640578606490c053936b022500de8a98057006e032c254405786064b5a01bc29d0e3e029407d83030dfa0d5401186a1006e03c40a7807b004a15640c64051842e1c9c91b8943200a0c844b1869905760c0c37e86bf066e284c2a98e5d0ffe074c3b38d99034e3bd479c8e4d1cde09b408082f30ed100de18186fd1109008e2b98023246e013404386fd121600dc2a2922f0cae19440b186f328421c7c1518518806f48dc026808716a21a1447e847303da2e7429e87e5182253645d584c90f7d008e2398087246e013447e8037161611d4b1a802300ae05c40b0910f187a04bc3099369089a157402884070dd63044a7f8a3b184e00247564037810e25e491b804d010e11d4b1a840102c634942a38303004623f423986fd0d7e1e8c16680090e52029c56f812d1d0a016c01b964480af151c37e852b0ac614b432f847b089a1bcc20392430e3d01466be8b2b1afe2d9413f8dd2806f37bc61e4021804200dc37f805110ea017406680c700ad0176039802100a221d401b8c570122006433d805d0a8a427424d8a050b6a0282039c05110ea1bfcac5803718ae02440908d3b00ba2c3436084192422543a02bc6351f5a1412028c69100ae008401b80912246091c028805d01b6543a02ec0210dfe00645f040518dfe02da010d58b00a234ec37f8021068a4b82010c6ff25c2014443a803718ae00848918d3b05520a84355805d00e645341e8808501b651a43e9801106e50216028805d006e008461c837280e71bfc32783bf096230e420a405d806e0144010887522461bfc02e864f09c60d4a02ec05122461aac2718e89098d014601b80911a761bfc586897302fa55f43498ecf2496315c2768c5b00420144618867b0b6217b4039846280a319ec48b82610596177c61c80b48043008494a898f18b2262201bc6ff07ea014432e86b1006e0b7c0be403780a2197401583f50dfe1ac417183051b5a00da02bc6ff1f110146a4f847d24721bfc21a82210d223a244ef802b098d00de01b85b10b661bfc110864f27f100de2d9818b038e00dc04285d0801f0fd4014802b03160b9402e8bd5041a015c061832d01921a5c0bb800f02a219a423c8477038e1732007c3f5031600ac02e80c305ca00a41068bd500ae0cb434b80c902ee0694388850f060a34f435f80af0cf60d9c1e08f530f0e028c0078479021e0d6c6e483e703020142061c2e50052389409540af860a19b4330866b29fe48e46e487c30c9e1b4466e405d8056443c70580048057062c1fa80c300ba00ac06680d901b606a42ba941d002202bc0ad867b016a0b5c2d8820a815f1bfc34893ef25c212bc71184152b4d00ae02e80c3003200ac2d88a510afe1b0407b402b80ba030c0c583f5014201741fa81ab060a062c015805d01860fd467482d704563954318402b80ba0c14061818b07ea078405080af005600bc049891f028a295c16b8028815f017400c83f50186062c05080af000615fa057c0dd182e1c340b940a18dfe1a443588c991c460b641158e550c5d01760c583f500321be405780a100ba15f40148e2304120cac3a0874517aa015c12740c381861be40678661292e15f457b40cf8186062c00c802b00ba0ae2061c019020e030c06680cf01a215fc2a38738820f0fd40c18f1d020e0b943b98004820f060c78e800509de1e1c007810702b9060e1fa818305da00143c380e7001e041c014832d05e2279400341838cd610d433083f50dfe1ac4171824d05922ccc0c1419f96ae07dc53a419b8af20182001c6c10a8e0f3c1828002832b143c02c41858d76342a0c1c6ff06a2543a0bec6ff290e1bfc17192e082f70c141c541518afa131a048c07d012200a434b86f91c461ac40a895c917aa45640bd81f716ad05ee0148a7482ef525c37c819a82a3098437c95c91931) (ReplayFast.packedGroup 6 0x5a005d58b000300045de8bbf00ae143c0ca8c91008900060058bbd00522d8c5de800100720204025808b1086205469683710c3608dc41481d1111a0fb420b81fb009d00e602580010c161b745de81d1176e00640028009045a35d43bb82188003012c5de80430002021402e8c8116ca11f44118038810b0004021804b177a022c42091e700162edc5bb847d003223949fd8b9903ae16243048e468003010c0258bbd0116210c41488150d02002c1088d2d06e200045b18b9916ee5864a719657002e2e9c71781d680032d8c0258607000e2ef4340808b108620a440a804304221b74005810900021f7c6028cb080032ef436e81090096022c42687c11082479c47293b706824fec086819704d203bc30c88fb0001010e56a800b15ca012c5de808b1082479c36e88e506824fec3098615164602142c48e47008655840024085977a2c7c00c808d1641013e58181db1515002e5de8085012e002c042804f0b562ef40118bbf0d0200946b893b4809f02645de8085009a022c4218829102a008c5df8681177202a41528707174e305402783d7173208440254099977a021404bc04d011b022c42188150c7e164a042cbb7177a008c5df937f10860fd435b8673003200143838857010a2c946b995c11a7102161fa8bbd00460014383885700322efc5598a0b03a1020e242801680f30de400b4077ab16005a02ec019190101165598081176d010e36286b7070a536a01fc37b1a3a0c0201ec021176d00ee0ed9060807340a43048c6a803f007c4cf403585760cdc711401f803e00d479282db1d26393400386d50dae1b3c09d81351bb23654075401f9e4a00e401a82a9298a0a8432a801f14a2037c0c782510cf6079436a86d70d9e19e433e8657068a0ba40998bbb044a002400b803b010a3aec7268f6f1d263ce420883ff091633ecaaa831908ae03ac6ec80ff01d2055201dc03900ed00d601a803912fe19e4172867b0cfa0794750870b028e104402b960707fe0c44784403592fe196401a827b04f20b5a01ac2bb003e19ec32b8039161a4f1c0f282ab12e61dd407080350266539c11280170076366c6d78dab1b463734021848b03261164399809e807700e44b98b0d0eea00d432b801f044a00ec00b867b03ca0aec14586790cfa00f473a8e8b0e16051c1ea8057263a0ffa01ec657003e089400b867b03ca4f1c33e803d1d62379c71983d507a6300475a8ea70ea2054c1ce87351c26103c7f8403d8cae007c112801729ce25cc586867b0ca219e433e870b010a080408e81531ec6130c1e9884f1e8900ee00b867b0dae19f478c8dbd07a60f347868f11073a0d7414a40358cf6079433c803c803f19ec33e8039003e025c049920d00763aec77a8e0500ae08f4a8288d911be235430a8f78803f007c3678035007e4f3c3ba403f8e6e00fc2134035803e03e401c8fad04a2036c3678c30803f00d400f8044807f114401f40458cf200e433d81e5007b0114afc82ed07c2117c73f401f807219ec33c82a903ca007c01182510e16025c46d8e9a803f19e401a867b0072079400f86510cb200f402e870b1d420d1416c405d807219ec0f28ebb007219ec1ff805d1bb2007c76c80390cf6284c10a8079260a15547fb8127149d01e6309803e80bb00e433d81e5003e220433d8a6e807b19e433d81e505d236f475091590e1608540268a6e806b007c01c867b0cf219f4099803500ba0cdc15494c504a2079403c80171bb2220475d803d0e160ffc0268a9109a23a4c7c2832e80f30174277867b0072079401a94c5066e007ca2d8517031e37647b388811ede01e474940778cf6079433c826280bb00d4a67403b8cf2247a01ac0390cb2007c16b827b1bfa0b6c9e3867b03ca0aec36786570c5a00d4138947e806b04cc0a98ed91bb238ac75d8e051c9a03fc05e401f8072017401d8f5f04f219f4105801f006200d403b84ef024a13bc01c867b1d7612541f040778cf61b3c33e801707463d1c6ec864f07923d4202ec2790ca2195c43980f9003e00b40419233041e0aac9408c95006500ee7af827900721b5433d86510cfa195c107820b1eca0aec00f8031006a13042618cc507863a4402e812502d6128c1f08e751c6600ec709405d8cfa002413c808d0daa19ec36b86790ce20b6c7d693c700ee23e402e8b0b027e45743b6884301161c2c5218e9a811b19f42af815f024901de13c93c70daa1b5c32b947f036e0282033c30f107d005e03b9099002e02345c794ef00ed005e0f68099002e2e540598099014a00240338077016e33e42ab80bb171a2dd44458077063656ec39e8d01000e13243039582816f02cc04c8b8d014a019c44580091712030c18d82050aae01dc3b680b681930c3c2ab86c701a622d41c487b10c86137417b40c380ce02cc03b8b7101770b744a840b79012429cadd8006814b02ec06180b300ee019c05282df05ba2994003888b00120c6c05b80cf0f762e540f68b71036652246288ad08187194c03b40a580ce3b3c03b406780ee03247b58077014a032403b912309c603245a381ed016602ec5ca80770d1e05b45ae82af170e1a24003807722461324381867906260c0c5c4840326f2030c07a81610b52154c0ee873b00ce1252061c6770aae030a067c07706360084a778f7b07b9032603b834f016502de03b8021082502ce5c7808d8192)))) (q (q (ReplayFast.packedGroup 6 0x14400586a1000a008c008801b0052351c015c0451c1100a6028800b0022008c00d86a1000a1b14014808b10861fa401580030f0e00040f684cd1d9606ec1b8932528fa030200dc47f0d42001436280290116210c3f48095005a006c01780932a660fa44638ecb005633540f680010e96459a011c0290d420144008800b000a008c019405788420132019c08b01e2210a011c009009a320c14740118032002e0118b6700660fd450980330606015c1fa805900161c14028808d1fee15541fe80ab00e63f1418388ad1bc600449499233167a172c17983f28067014402b800b004600cc5e840598016015c028802300b20c0c5e8806b006700cc0118b7a80b302cc02bc1ed0016022c42091e710860164028806900ae008c0398b67004615dc5bd4057804619cc040807b00461b1402b408180461f92039c02317a101a6045884123ce008c38382a5016a07b4000843717a10166011867300b2002403480290116210c4bc807a80d3016400480510e0e02d40348979021101a60118051120625e40434059801619cc045936f03da01648a5800112f2061202cc08b108607b442091e700a20164641801709ae25e4011805100d601a45bd406b80462d9a034c0231c8e2f4202cc023120619cc585876d00af14f4a668c6f021a32d2028c051015a07b2028c0570a1e0142029cac90336037a028c05312f2015c02c8051064e022c421936f0d32008c339818500f600044da846f147a06740358e4301be0e0c12680a71a1a28ec1f685a9156e014404588431052008c5b38fc700950166028808b1086008c3398b0b00f614f45ce405380b2015a022c85b1b224b6c3aa40358d42011401a88a3009b06541164045804629bc026805714ee01142c08e271ca24dbc55180090ce61d8c6318a66809b015c53b80450b02002423e8a4f03a2012a022c1ed003200d60118a6e80671c1401a40238066009c0114033858a022c42187e9008a005c0268001126a00cc9b7867300d22e5a026c045002e00cc0728033009a01140458843102a34b4011830501662ea400b808b108621bc697404d808a005c0458843102a399c0254045aa82002401982052052015c37d4035811621343e093b726e20d02019c2c50116210c41488150046012c2c986070b5a0eca011c0230095009605a8000804701cc026808b1086205401185bd0c360ffc039804d0116210c40a861b03b234b41b88829004a00cc04093c5015100ce01a800100e60134045860726de19cc0228073009a022c42188150c3607640128d2d06e2154c5f683030e0e0b3406980351a8a07ec780927d090e48842258b3d006618542ce8cfb1572014ca174035806a01ca06ec3ed0a520002039c5bd12f201cc07780f901ba19cc8ae876d01d2002206ec08101de03e4414881501ba012c69693c506e202a60fd83ed111a2982039c0ef102a154405480731906005c070808124be012ca6f8d2d04e60dc43e3824a81c30384074c0f901d5038607c82c5011621048f380ef0b7a2aa45558abf12f203c408680ec80e703e48ae82c5011621048f380ef01d2038407b807281f303bc40a85bd0ce6015c2a880f9225a49ec07d8b0b13861db207dc093119210c404083711a5a236207cc5bd058a03e407789791682020402b80a9102a03ec1b8927d07c901ae2a880a11dde01aa07dcd2d29f503e6162808b26de03bc2de8673161603e435e80fb0f3a10cc000847303d903ee2de8b0b00ae02a40778815173e17bc55783710f66020207cc2c501164dbc0778b5f0b7a2c2c3398073086602e2039c5bd010201cc5b2879d15a503de0408673157e260c076810d0ed903be421808b058903a605680dc81c30b140408ae701161bd40818ae081bb03bc33980e1015203dc06e8aab16e603a45be40f78ce62e9455f8bd701d351b4a78936f01d1037606e82990d02005c1bb827c81bb03745af40e181de03dc5b98b5f174a0c3c0708a6681ef03e434080f716ea0dec13e40f997660dec29f82f481ef40a429f8b6101bb0c3c06e40f18ce61db4814915a81df183c075c2c5011621048f3854d0e0a2aa45558abf076a4fea074c37106ee10cc00b901f000103869bf884d0f82457c55740dda0523f1429995f681b30dd400b40d38e0e017a068c4690a7606ba067c6c1012d030e55f8a7716b22e0c1338bd6817b46248a3823f20a102ee0a79346817311cc000401f803e050205bc01f03bd004e00f8012816b007c18940b3803e2862052c01f1601028600f8746813f007c5f94099803e24ba04bc01f12b5023600f8d9e810b007c740406f803e187202fc01f0db5017600f866e809f19d444f4045830a07b2021c00b0d4202d2005c00b005100d600f8128801701345a8802317a24dfc42187a900162adc5b389ed0095002e3838023009a2f445a882a50c66017c5b34001806a2ddc0008021176e002c000912309c6010c2078021073a005c1bb804503ca18fc89f4045887e0002021c0011ed62e6400580010606154c1b9803d80ea1cea01ac001007a007c01a800101722efc5a68a6b00861acc27f806f002e01c45b1804515660c144ad838b0e75011601d8785128d010e535800101722efc0258043156618fc1cb8b628087012c000958b004e005c5d380090ebd00d6535800101722efc01a8499009500d65dc80011d9a1bfc01a403989b2) (q (ReplayFast.packedGroup 6 0x4462880570f76017440a85a90b8101ae383809303ca02ba030c00d00d2002c3079441005a014429e80ab215220e43da85550aae037420f4033ab7a011c015401f800600ac016853f004602d43b187eb0eca1e6c429932f003200cc005854d008a012c03587c529320bec1f6801e807f008c01586e70c86029c02540338032002c030804d003a024c01f402f8046028c03b86bb0a66154498188530fe6027c006802f026e012a017c0a30aa24c0c04f8077005e2dd4019830f0119028e2a98050811b14cc37386410119027e2a68077001a00b42ab81ec811b47f402540818146001203dc1ed22aa00d2018c0570119007e0b08080803b3c0400e8303022215340c38d45034e1f3200ecd450222153418181870e12037c1aa836107ea22b4070808d016e0064006904303f200c400e810b01624a9c15d82dd07de139c04f801f012601ea070c317186618ca06fd04313b503560388fb2819f446488a80a91f61029e00585ad0c0e510442c91db014d03260018092818b009c04940b9800600ac026802d103a1f044a38044816b1adc35d80b90059005e1d6801681670f1400b40ad8792005a054c3cd002d02961e9801680e301c400b409789a6005a048c4cb002d022e284857e810b142494540018a560002040c52d000101f62b0800080ef151c00040678a860002031c4750001015e3608000807f183401f405580423372009c47f0025014e29b89b28037153c0624011861e1adc011853500c5000e02280570096028404a801100360004067801b00021b040019441005a1adc1fa802310a64cbc3b68865001616b4026830f03da0c1423a807700a6190c34496470086087c03780552791014e1fa804d005a0c3c01186b7000651043b688650ec61fac005925d0fba0abc021804700ce00d40d985890b162ff40038053002d01de1fa804d005a0c3c320864d24ba0be42aa84468037008c01686b707ea000ca2087650f360134187801b03da018e21c80c880370c1402b86130006002c0138035010a2dfc73380168023006c36080110001015e1fa804d00065104005802d0046015c000807703da1c14022804b00fa14e4031805080fb0c3c35b876d10a6241ca258865265e190c37485151a2501de02b800107ea01340019441005a1adc011838900c30c3c022405780961b041fa804d00065104005802d0d6e008c022830f00361db4429944b120e219499783ed00ad006e11b80970036002202bc6e90c86155405682f8802314dc0084053877613bc46294790086155434495ae8007014c02c800280a7015c23e8051000214e4022802d0d6e008c981803508d20fd400c804d019207b2011c04b0c161824303802b00a211f40054013801214dc18180128037009c0154005801a0012009c0a5000100460138034801f0ddc00b400d8df218d4007807d0026006c00886f9001e1a6492584c9168221d435882df0756002400680010d7607b44bc804b000e014c011807680a729bc55b948916f5008e35d802308d202ca011cb751562013c53440118022006e00782a7060a4b5c1f240138a1e2294008c00b001a00045a08093011614d419a400d801e0c9c34c95c90df21afc6d2800d08de49ec00880c700360ee43ba8517054e004c04895b502de0bb200dc07d001d004634c8da5064e014a006c5730df2003c34c8da50c6a47ac00d807d07560a2c5a08009064e572403083290eea020416582c70022008cac5800c81030794358808b01260352011c131001d0046007807d03ca01841838b41246e0204008808b192e008a048c1e50d625784014401b8df218d400791eb054e1a646d28ac9033616fa007c00f0d1a1be40e48f88801f572437c800f208a089c2d2400f801e572404a80a922b2006c172400f80a202d40078090816b572404a800b2882183406f809307ea02d40148043008a013435e87a081bf002c30695c9012a16ac5a081ed008a14f43ca40b596821be435f9259001101ee00b839d00f6429489591211f6a203c87e40b38a6e52d2056c16125a102ae22c80168047482c0114057860a015a005c00b179d02a6005819e814f002c9794037801600da050c00b088102560058bd48127002c385408b80162f1a043c00b076102060058a4680f7002c4b2407380160bc2035c00b2cb101a6005956c80b3002c48f405180162e8a026c00b170101160058b6c8087002c5ab403580162ec2019c00b1ad900be0058c7a805b002c5ee402b80162af2014c00b14e9008e0058a8680370c0c2a980a08023002c03e8b348017006c011855100162c4c015800b004600440f6847f0036014435080010a6a0fd40028029006500ae005802319e6010a011c00b005616c401180432aa6064468d402b8056008c00d800b04ea010a015c05122ba008c0088009003600d41fa8707005600b401780450c16287a022c00922ba31040228887143d011674295090c221c8c60e402fa2ba00bc59f8acb0e462b6a017d62910921edc004802f15322b1c587402f95ba265c560402d805a2c5c59c8b0916765514012402da2ba002450f8d191a9900ae8ae8c412a863a12011c01b00160fd404588430022002402886a10ce64574025802303a21db445c8d4700560012011c04b22ba52fc55f401b80a2002c35080050046006c014830508fa015c64240299b26231c026951a8037) (ReplayFast.packedGroup 6 0xb7c00384cf005206cc88b40298026001c53180711fde1d4c2e1954f02f6413c8a29187047e2aaa012c0030026008400082df000e13b4012803f1fe61d4c2e1955502f602f4555402580060084013800105be001c26782bb0b02002418781b31c8a202440588110fea1d6c3e08a6100e24ee40a58aa902ce05ec35386b500ee3fe2000c025004e1604004800f0002420c85b8029000e00b407f801d01222d2c08a874925fe1cb40d085951dba1fea016c00309e246ba014c0130079003e0018013060e0004013858100120084007802916ea00c416f80070366035c264802c8063004c36e832c8053000c00986dd00424d3c0018013000e133c36e94330042027401881b3005213b49ce85c32aaa096455582d3026a05a2014c029219100c60018013013a1b74016896b028500be0098036801f000400780071b760272007c00300261b749a780208003000c00986dd004200c4000934f000d000600980270b02002401c8111003a00045ba8a69036601c40174001804e00c41838581001200e4088805300ee010403180010aaa16440078ce68063009c01a80310073007401c4031802600d408880270b020024018855700a616445ba8811036600ce3e08c5116c100c6001802100620aec01a8111004e16040048041008600ac01984ed01763fca019c03f061e06cc72290d31016059c019403f802600fc001402b8026000c885802b03663f6401fc03f14c5010e01a8031008201dc15d8027235e004c87b81332b4a445c0d98043060a05fc555880316b6413c8a282f3047e45d47a6822e8087445cacd810501fa3fbc9d190c8808304cc03b805702f204140208fef222e04ec864404180060084356805e807f13b4038403d826600de1718020806b001c001802105be00c601291b0805f05342cb402da136445c09c813d20d500ae036910a805304d48464027803207b2012c01317d6589a011c4f1000500861a58002803f13a40014019a132000a00ac0210005004e0018703004a000c9f48021224613a40f68013015600545ce8011172e01e453384c903761fb43cd92f107ea2aba00ac00300320dca009c0030042000c43a870306063dac0ba8023013a009c4778019224613a40f693e9002237ec1358013002a12cc64b801e804f0044ad2402380063dac9f487032a9e18d200fc003002229a4181870300f20364537862114cd0076ac580028033000c9f480030d96196c49682e10d9a00f2009c013003246f2009c0131fca02cc7f54019a38202b47f940159fbe42fc888813b000d004e05280a9236d003e4048641091d002e306800a80070044001400b801e2602002c0790c91000e006800b00d2000c00480052606008c016803503da1df43e7801500860b6c03d801308d2155c4c380d106e238fc028401380060c0c0094015801601140f6803500060fd4015800d005a4be4025401380ae01dc069400b8032000c1fa800503ca024c00e83030a9a002c06987211c2a110c0a981048017000c00c83f503ca024c00e800b1c2a0262005c0190006153418183f5000a002c0a98007285e0d341d28e350032000c1fa81e50126021c7da80710051002e7808002800b000c01a80130016000c1fa80890016007c0ec80150009007e022800307ea00ac005930300960794006802d01ce4bdc021400b803e002404080450046003401686b72606000c1fa87650f7a002c01587070096224c316401f8006003400c80c91d46026200ac0350046334c0414003809a00540068003005600b4981802300121adc3b687bb005e011200ac035009a0054981800d005a0114187801f00a2009c29b807d1fed00be4a38028804f00340168045061e000c05a870500320f8c01f401f816a0034001802d003214fc00f8555007d00560268035001a01a41b89303004601140168003061e00ac00a853f1ab600a200ac00d000600ac0168045061e4c0c013800b00324c940048014804f0144017843101360034001802b005a0114187802922be1e449864005800a002a00dc5370062002200ac04b1eb20252008c027002a079492f949f00220ba400d8015293e0fd401b401b8022527c1758015001a01cc19680c52261005600a949f00090056a4f80110092003400d8e711aea16a400a80948037125ca4f8095293e012400585ab001a004400ac04b008600ac0168045014203ca008c0110042004400a838f0009005600a80110aa2458c1818054802b0054091801500220e6c15e401580220014008846d127e2e84a9a80410d96019c00a8e77175e046422783b7011603342c6401588da004449f84e1022e2e841c780c1273d00462a8801109c649ba008c015008e00448b18371001a012c00580931cb202e40144011802a497c008804705da001c04981e5268e035401440158036458c0088303008e005405d8058802b006c8b1830324be00541818074802b005406940598126079422180d280671d6c0a4401b80221284236947f0606016400884a10236006c019805701a5006e181869f008e11b406380db063e069c99393510986320c1c1801b00de3312019c011023613ec04292bd00661c9c0454033808e497c0658f5b190601aa008cea503da56f4006800b0066183c23684ab06e257447528a1b08b6001c02380611c86209403583712882002c34f8059005a0114126804d0366))) (q (ReplayFast.packedGroup 5 0x1400e800117662f5c03c800b002601240038097002e1fb43cd8eb700b62e9200bc011001a00e45d94013801a00040028bd7005a2d6400988130f3e36a45b7401380220004006801d176601e41fc400b802200740068001176601e4002802d157e004c00d804900e2001a000c011003a001401680550092001c038800b00022ac45d680171fcd0006005801d00aa01240038071005a01e400d8aa9000a002c016801d00aa0124003807100f2006c55c85ab0d0e01b401285c10d8a0c3c0008f4e804b00b440991e704aa1b9200dd2f1002f1e0c01d400b80220074002800b175a005c71483050035005e00880171759002e008801d005a0094005830f16c2005e03c80e280171a1c03680250cea081448340018022007434385ab00da219c3ed85d7002e17640fa806500aa0124003802d0d6e53a400581b3035a06c40ab8000804b01b4343802d004a0c3c05f402580222d8429b8002800b007400c800480430134020806b0c690016010804d099200348ae802d03da00140128133036601c40bd8fb0800b0044004804b0c0e001455840258022013400380670012012c9118ee701e90086008804b009a16f401682370522076c0f28025004201c400380470012513a012c011001a4574021802d00a2009400481ed009e001a016c01d005a005401b402d802200cc018803f0b7a017403c81e5227e0104aa6804b075e44a4111802c8067003400a8011006e012c00e803f00f234b440d87c9006a015c026803d00a600ca02bc011007e132401cc1bb0007015c0014033802200dc01c803f00f2086c0208d2d10361f2440987930b5a4f94672803303de0114037800f00fe0c14264805f037601da037c0410c6901b6020947080ab010402a4021811e008202ac055004101aeaaa802080930124010406985960082033c1530041018e0068a770d6e08a4004876d0f7600e46288a608047008c026400380ee000a02dcee72a62209c1af805a8057010401540138026030a030c013073101760098fa280073fe400140599e3a000a02ac0131c45014e0098d6680a33574001404d8e7a000a024c2df0005011e2818002808b1a4c00140438d1e000a020c6ff000500fe0098b74807b004c5be40398026298a01bc01316f500d60098b828067004c5a2403180262aaa016c01316b500ae40c8002805318f45a84025a8c2000a007d26d000500060018021004e000416f80070072004c0108027001e0004012802916ea46bc1878b608053004c00182df000e2dd40d9858100121324722803310210096001802100020b7c003800f004e133c012802b235d0096001802700020094ac580030042) (q (ReplayFast.packedGroup 3 0x4534801d03da0244004800d14ee0054537807900060ab42ab957f0156299a000c01d004e003c0058005000200545e5804d00c2004c067806b0b860662009c005000200545e5800b000e01c4030802f001a2f44016806916ce0c3c0108fa6801f002c0038071000a000400a8bcb003207b40308fb1009a01ac2e186310bca0662005c005000200540118bca800b00140f6801f0ba60054036800a800b005401685d3000200345e8868700da003c0248b5100520c44002400f800200345e8802d00c253a45b3400b8016000400791d7008a41140149164801713240154005a84e0b0c433864b1cd5000600885bd001a) (ReplayFast.packedGroup 0 0x64008802d0002005453781ed00b2001c0d98003149e183c03140038022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39325 : (runProg 6 (evenMask 217) (s39325,get4 s39325 0) p39325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h52 h64 h75 h78 h80 h84 h90 h93 h104 h107 h116 h117 h118 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s39325 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,(R Z6905 u75 75),(R u1 Z4 1)⟩,⟨Z942,(R (R Z4793 u26 26) u90 90),Z942,Z942⟩,⟨Z1902,(R Z5439 u117 117),Z1902,Z1902⟩,⟨Z2743,Z6090,Z2743,Z2743⟩⟩,⟨⟨Z189,(R Z3994 u93 93),(R (R (R Z7135 u28 28) u52 52) u116 116),Z189⟩,⟨(R u71 Z1169 71),(R (R Z5107 u84 84) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2140,(R Z5560 u93 93),Z2140,Z2140⟩,⟨(R u57 Z3019 57),(R (R Z6312 u28 28) u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4284 u26 26) u90 90),(R (R (R Z7421 u52 52) u80 80) u116 116),(R u1 Z398 1)⟩,⟨(R u126 Z1541 126),Z5258,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2286,(R Z5668 u117 117),Z2286,Z2286⟩,⟨(R u126 Z3302 126),(R Z6516 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z696 78),Z4472,(R Z7713 u104 104),(R u78 Z696 78)⟩,⟨Z1741,(R (R Z5350 u26 26) u90 90),Z1741,Z1741⟩,⟨Z2454,Z5842,Z2454,Z2454⟩,⟨Z3505,(R Z6731 u75 75),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3786,(R Z6954 u104 104),(R u65 Z23 65)⟩,⟨Z1027,Z4831,Z1027,Z1027⟩,⟨Z1949,Z5463,Z1949,Z1949⟩,⟨(R u120 Z2857 120),Z6148,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z270,(R (R (R Z4127 u26 26) u84 84) u90 90),(R Z7203 u75 75),Z270⟩,⟨(R u120 Z1217 120),(R (R Z5188 u84 84) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2177,(R Z5586 u93 93),Z2177,Z2177⟩,⟨Z3071,(R Z6362 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z481,(R (R Z4309 u26 26) u90 90),Z7493,Z481⟩,⟨Z1586,Z5286,Z1586,Z1586⟩,⟨Z2332,Z5701,Z2332,Z2332⟩,⟨Z3337,(R Z6558 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z723 7),Z4548,(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),(R u7 Z723 7)⟩,⟨Z1761,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1761,Z1761⟩,⟨(R Z2503 u80 80),Z5960,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3574,(R (R Z6777 u52 52) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,Z7003,(R u1 Z40 1)⟩,⟨(R Z1098 u30 30),Z4881,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1993 7),Z5502,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),(R Z6200 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4200 u93 93),(R (R Z7273 u75 75) u104 104),(R u7 Z317 7)⟩,⟨Z1359,(R Z5208 u93 93),Z1359,Z1359⟩,⟨(R u107 (R Z2238 u75 75) 107),Z5611,(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6404,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z557,Z4367,(R Z7547 u104 104),Z557⟩,⟨Z1633,Z5312,Z1633,Z1633⟩,⟨(R u126 Z2377 126),(R Z5734 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,(R Z6610 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z817 1),Z4651,(R (R (R Z7825 u52 52) u104 104) u116 116),(R u1 Z817 1)⟩,⟨Z1814,(R (R Z5397 u26 26) u90 90),Z1814,Z1814⟩,⟨(R Z2581 u52 52),Z5994,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3619,(R Z6819 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,(R Z7049 u75 75),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,(R (R (R (R Z5074 u26 26) u84 84) u90 90) u93 93),Z1129,Z1129⟩,⟨(R Z2054 u56 56),(R Z5526 u93 93),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2957 121),(R Z6256 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z334,(R (R Z4254 u26 26) u90 90),Z7336,Z334⟩,⟨Z1439,Z5236,Z1439,Z1439⟩,⟨(R u107 Z2270 107),Z5646,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3231,(R Z6454 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z599,(R (R Z4407 u93 93) u117 117),(R (R Z7621 u52 52) u116 116),Z599⟩,⟨(R u65 Z1694 65),(R (R (R Z5330 u26 26) u90 90) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2428 107),Z5772,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3441,Z6672,Z3441,Z3441⟩⟩,⟨⟨Z909,Z4771,Z909,Z909⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5420 u93 93),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2656,Z6040,Z2656,Z2656⟩,⟨Z3691,Z6859,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3759,(R Z6917 u80 80),(R u1 Z11 1)⟩,⟨(R Z964 u84 84),(R (R Z4798 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1921 u117 117),Z5446,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2780 62),Z6098,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z194,Z4006,Z7145,Z194⟩,⟨(R u71 Z1175 71),(R (R Z5134 u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2149,(R Z5565 u93 93),Z2149,Z2149⟩,⟨(R u57 Z3031 57),(R Z6328 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4291 u26 26) u90 90),(R (R (R (R Z7451 u28 28) u52 52) u80 80) u116 116),(R u65 Z422 65)⟩,⟨Z1554,Z5263,Z1554,Z1554⟩,⟨Z2295,(R Z5683 u117 117),Z2295,Z2295⟩,⟨(R u126 Z3306 126),(R Z6534 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4498 u117 117),(R (R (R Z7725 u52 52) u104 104) u116 116),(R (R u78 Z702 78) u80 80)⟩,⟨Z1749,(R (R Z5355 u26 26) u90 90),Z1749,Z1749⟩,⟨Z2461,Z5852,Z2461,Z2461⟩,⟨Z3515,Z6744,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3803,(R Z6966 u104 104),(R u65 Z27 65)⟩,⟨Z1046,Z4839,Z1046,Z1046⟩,⟨(R (R Z1971 u104 104) u118 118),Z5468,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z2877 u117 117),Z6160,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4138 u84 84),(R Z7231 u75 75),(R u78 Z290 78)⟩,⟨(R u120 Z1228 120),(R (R (R Z5194 u26 26) u90 90) u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2186,Z5592,Z2186,Z2186⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6372,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z514,(R Z4314 u93 93),(R (R Z7510 u52 52) u116 116),Z514⟩,⟨Z1598,Z5291,Z1598,Z1598⟩,⟨Z2342,Z5710,Z2342,Z2342⟩,⟨Z3352,(R Z6566 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z751 71),(R Z4575 u117 117),(R Z7777 u104 104),(R u71 Z751 71)⟩,⟨Z1765,(R (R Z5375 u26 26) u90 90),Z1765,Z1765⟩,⟨Z2507,Z5968,Z2507,Z2507⟩,⟨Z3591,(R Z6786 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R Z7022 u104 104),(R u1 Z45 1)⟩,⟨Z1104,Z4897,Z1104,Z1104⟩,⟨(R u71 Z2016 71),(R Z5511 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),(R Z6218 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4216,(R (R Z7283 u75 75) u104 104),(R u71 Z321 71)⟩,⟨Z1369,Z5215,Z1369,Z1369⟩,⟨Z2242,Z5625,Z2242,Z2242⟩,⟨(R u126 Z3195 126),Z6416,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4375 u93 93),(R (R Z7562 u52 52) u116 116),(R Z569 u28 28)⟩,⟨Z1641,(R (R Z5316 u26 26) u90 90),Z1641,Z1641⟩,⟨(R u126 Z2386 126),Z5741,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3412,Z6628,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z845 65),Z4666,(R (R Z7832 u52 52) u116 116),(R u65 Z845 65)⟩,⟨Z1822,(R (R Z5402 u26 26) u90 90),Z1822,Z1822⟩,⟨Z2596,Z6004,Z2596,Z2596⟩,⟨Z3645,(R Z6839 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3884,(R Z7075 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R Z5532 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),(R Z6276 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4263 u26 26) u90 90),(R (R Z7341 u52 52) u116 116),(R u7 Z339 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5241,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2274 107),Z5653,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3235 u64 64),Z6468,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4419 u93 93),(R (R Z7632 u52 52) u116 116),(R Z621 u14 14)⟩,⟨(R u65 Z1701 65),(R (R (R Z5335 u26 26) u90 90) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2433 107),Z5782,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3447,(R (R (R Z6684 u52 52) u104 104) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4778,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5425 u93 93),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z2661 u116 116),Z6048,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3708,Z6865,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3764,Z6926,(R u1 Z15 1)⟩,⟨Z969,(R Z4813 u93 93),Z969,Z969⟩,⟨Z1925,Z5452,Z1925,Z1925⟩,⟨(R u62 Z2792 62),(R Z6112 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4030,(R (R Z7168 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1193,(R Z5151 u84 84),Z1193,Z1193⟩,⟨Z2160,(R Z5570 u93 93),Z2160,Z2160⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6340 u80 80),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z440,(R (R Z4296 u26 26) u90 90),(R (R Z7463 u80 80) u104 104),Z440⟩,⟨Z1560,Z5269,Z1560,Z1560⟩,⟨Z2306,(R Z5689 u117 117),Z2306,Z2306⟩,⟨Z3320,(R Z6542 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z707 7),Z4511,(R Z7741 u28 28),(R u7 Z707 7)⟩,⟨Z1753,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1753,Z1753⟩,⟨(R Z2475 u64 64),(R Z5864 u117 117),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3528,(R (R Z6754 u28 28) u75 75),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,Z6979,(R u65 Z31 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4847,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5486,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R (R Z6176 u75 75) u80 80),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z296,(R Z4182 u84 84),(R (R Z7250 u28 28) u75 75),Z296⟩,⟨(R u57 Z1253 57),(R (R Z5198 u26 26) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2217 107),Z5600,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R Z3119 u116 116),(R Z6382 u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z519 u43 43),Z4319,(R Z7522 u28 28),(R Z519 u43 43)⟩,⟨(R Z1603 u93 93),Z5297,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2347,Z5715,Z2347,Z2347⟩,⟨Z3359,(R Z6584 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z775,Z4623,(R (R (R Z7789 u52 52) u104 104) u116 116),Z775⟩,⟨Z1788,(R (R Z5380 u26 26) u90 90),Z1788,Z1788⟩,⟨(R u121 Z2535 121),Z5976,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,(R (R (R Z6791 u52 52) u80 80) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R (R (R Z7029 u52 52) u104 104) u116 116),(R u65 Z65 65)⟩,⟨Z1114,(R Z5060 u84 84),Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R Z5516 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2949 121),(R Z6232 u75 75),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4228,(R Z7295 u80 80),(R u71 Z326 71)⟩,⟨Z1389,(R Z5223 u93 93),Z1389,Z1389⟩,⟨Z2256,Z5632,Z2256,Z2256⟩,⟨(R u126 Z3202 126),(R Z6432 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z587,(R Z4384 u93 93),(R (R Z7586 u52 52) u116 116),Z587⟩,⟨(R Z1655 u80 80),(R (R Z5321 u26 26) u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z5748 u117 117),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3424,(R (R Z6646 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z853 65),(R Z4714 u117 117),(R (R (R Z7846 u52 52) u104 104) u116 116),(R u65 Z853 65)⟩,⟨Z1829,(R (R Z5407 u26 26) u90 90),Z1829,Z1829⟩,⟨(R (R Z2612 u116 116) u118 118),Z6014,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3663,(R (R Z6843 u28 28) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z161,Z3931,(R (R (R Z7080 u52 52) u80 80) u116 116),Z161⟩,⟨(R u7 Z1146 7),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R Z5537 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2965,(R (R Z6288 u52 52) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4271 u26 26) u90 90),Z7364,(R u7 Z343 7)⟩,⟨Z1459,Z5247,Z1459,Z1459⟩,⟨(R u107 Z2278 107),Z5658,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3259,Z6480,Z3259,Z3259⟩⟩,⟨⟨(R u78 Z629 78),Z4450,(R (R Z7671 u52 52) u116 116),(R u78 Z629 78)⟩,⟨Z1712,(R (R Z5340 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u107 Z2438 107),Z5818,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3471,(R (R Z6696 u52 52) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z919,(R (R Z4784 u26 26) u90 90),Z919,Z919⟩,⟨Z1879,(R Z5430 u93 93),Z1879,Z1879⟩,⟨Z2665,Z6068,Z2665,Z2665⟩,⟨Z3715,(R Z6875 u104 104),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R Z6934 u80 80),(R u65 Z19 65)⟩,⟨Z982,(R Z4820 u93 93),Z982,Z982⟩,⟨Z1930,Z5457,Z1930,Z1930⟩,⟨Z2839,Z6124,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4046,(R (R Z7195 u75 75) u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1206 u56 56),(R (R Z5168 u84 84) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2166,(R Z5579 u93 93),Z2166,Z2166⟩,⟨(R u121 Z3057 121),Z6352,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z470,(R (R (R Z4300 u26 26) u90 90) u117 117),(R (R (R (R Z7481 u52 52) u80 80) u104 104) u116 116),Z470⟩,⟨Z1571,(R Z5273 u117 117),Z1571,Z1571⟩,⟨Z2318,(R Z5694 u117 117),Z2318,Z2318⟩,⟨Z3324,(R (R Z6550 u28 28) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z716 7),Z4528,(R (R Z7749 u28 28) u104 104),(R u7 Z716 7)⟩,⟨Z1757,(R (R Z5365 u26 26) u90 90),Z1757,Z1757⟩,⟨Z2481,Z5930,Z2481,Z2481⟩,⟨Z3546,(R Z6761 u75 75),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3835,(R Z6993 u28 28),(R u1 Z36 1)⟩,⟨Z1077,Z4861,Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z5492,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2935 57),(R Z6188 u75 75),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4192 u26 26) u90 90),(R Z7261 u75 75),(R u7 Z309 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5203 u26 26) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2226 107),Z5606,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6392,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z550,Z4347,(R Z7528 u28 28),Z550⟩,⟨Z1614,(R Z5303 u117 117),Z1614,Z1614⟩,⟨(R u62 Z2356 62),(R Z5728 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3376,(R (R Z6594 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z780 u14 14),Z4642,(R Z7803 u104 104),(R Z780 u14 14)⟩,⟨(R u107 Z1796 107),(R (R Z5392 u26 26) u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z2548 121),Z5984,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,(R Z6808 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R (R Z7043 u28 28) u75 75),(R u65 Z69 65)⟩,⟨(R Z1125 u118 118),(R Z5066 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2041,(R Z5521 u93 93),Z2041,Z2041⟩,⟨(R u121 Z2953 121),Z6244,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4240 u117 117),Z7332,(R u71 Z330 71)⟩,⟨(R Z1393 u75 75),(R Z5230 u93 93),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2260,(R Z5639 u117 117),Z2260,Z2260⟩,⟨(R u126 Z3209 126),(R (R Z6442 u52 52) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z594 u75 75) u80 80),(R Z4396 u93 93),(R (R (R Z7595 u28 28) u52 52) u116 116),(R (R Z594 u75 75) u80 80)⟩,⟨(R u1 Z1666 1),(R (R Z5326 u26 26) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2409,Z5762,Z2409,Z2409⟩,⟨Z3430,Z6660,Z3430,Z3430⟩⟩,⟨⟨Z864,(R (R Z4754 u84 84) u93 93),Z864,Z864⟩,⟨Z1846,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1846,Z1846⟩,⟨(R Z2635 u52 52),(R (R Z6022 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3674,(R Z6851 u104 104),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z166,Z3983,(R (R Z7116 u52 52) u116 116),Z166⟩,⟨(R u71 Z1161 71),(R Z5092 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5544 u93 93),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6300 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4276 u26 26) u90 90),(R (R Z7393 u52 52) u116 116),(R u71 Z366 71)⟩,⟨(R Z1470 u30 30),Z5253,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2282,Z5664,Z2282,Z2282⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6492,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u78 Z684 78),Z4466,(R (R Z7683 u52 52) u116 116),(R u78 Z684 78)⟩,⟨Z1726,(R (R Z5345 u26 26) u90 90),Z1726,Z1726⟩,⟨Z2443,(R Z5834 u117 117),Z2443,Z2443⟩,⟨Z3495,(R (R Z6710 u52 52) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z930,(R (R Z4788 u26 26) u90 90),Z930,Z930⟩,⟨Z1895,Z5435,Z1895,Z1895⟩,⟨Z2735,Z6080,Z2735,Z2735⟩,⟨Z3738,(R (R Z6883 u52 52) u116 116),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R Z6906 u75 75),(R u1 Z5 1)⟩,⟨Z943,(R (R Z4794 u26 26) u90 90),Z943,Z943⟩,⟨Z1908,Z5441,Z1908,Z1908⟩,⟨Z2744,Z6092,Z2744,Z2744⟩⟩,⟨⟨(R Z190 u84 84),(R Z3995 u93 93),(R Z7140 u104 104),(R Z190 u84 84)⟩,⟨(R u71 Z1171 71),(R (R Z5113 u84 84) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2141,(R Z5561 u93 93),Z2141,Z2141⟩,⟨(R u57 Z3020 57),(R Z6316 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4286 u26 26) u90 90),(R (R (R Z7442 u52 52) u80 80) u116 116),(R u1 Z405 1)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5260,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2287,Z5670,Z2287,Z2287⟩,⟨(R u126 Z3303 126),Z6520,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4474,(R (R Z7716 u52 52) u116 116),(R (R u78 Z699 78) u80 80)⟩,⟨Z1743,(R (R Z5351 u26 26) u90 90),Z1743,Z1743⟩,⟨Z2455,Z5846,Z2455,Z2455⟩,⟨Z3509,(R Z6733 u80 80),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3787,(R (R Z6957 u52 52) u116 116),(R u65 Z24 65)⟩,⟨Z1032,Z4832,Z1032,Z1032⟩,⟨Z1950,Z5465,Z1950,Z1950⟩,⟨(R u120 Z2858 120),(R Z6150 u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z271 u14 14),(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z7204 u75 75),(R Z271 u14 14)⟩,⟨Z1222,(R (R Z5189 u84 84) u117 117),Z1222,Z1222⟩,⟨Z2180,Z5588,Z2180,Z2180⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6364 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4310 u26 26) u90 90),Z7494,(R u78 Z484 78)⟩,⟨Z1588,Z5287,Z1588,Z1588⟩,⟨Z2334,(R Z5703 u117 117),Z2334,Z2334⟩,⟨Z3339,(R Z6560 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z725 7),Z4551,(R (R (R Z7764 u28 28) u52 52) u116 116),(R u7 Z725 7)⟩,⟨Z1762,(R (R Z5371 u26 26) u90 90),Z1762,Z1762⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z5962 u75 75),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3575,(R Z6780 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,Z7016,(R u1 Z41 1)⟩,⟨(R Z1101 u30 30),Z4887,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1995 7),(R Z5505 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),(R Z6208 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4203,(R Z7274 u75 75),(R u71 Z318 71)⟩,⟨(R Z1363 u28 28),Z5209,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 (R Z2239 u75 75) 107),(R Z5613 u117 117),(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨(R u62 Z3181 62),Z6408,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z559,(R Z4370 u93 93),(R (R Z7550 u52 52) u116 116),Z559⟩,⟨Z1634,(R (R (R Z5313 u26 26) u90 90) u93 93),Z1634,Z1634⟩,⟨(R u126 Z2380 126),Z5736,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3386,(R Z6612 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z823 1),Z4652,Z7827,(R u1 Z823 1)⟩,⟨Z1818,(R (R Z5398 u26 26) u90 90),Z1818,Z1818⟩,⟨(R Z2582 u52 52),Z5996,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3620,(R (R Z6827 u52 52) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R Z7050 u75 75),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u56 56),(R (R Z5528 u93 93) u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2958 121),Z6260,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4255 u26 26) u90 90),Z7337,(R u7 Z335 7)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5237,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u107 Z2271 107),(R Z5648 u117 117),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3232 u64 64),(R Z6456 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z615,(R (R Z4408 u93 93) u117 117),(R (R (R Z7625 u52 52) u104 104) u116 116),Z615⟩,⟨(R u65 Z1695 65),(R (R (R Z5332 u26 26) u90 90) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2429,Z5773,Z2429,Z2429⟩,⟨Z3443,(R Z6674 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4772,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1866 u104 104),(R Z5421 u93 93),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2657,(R Z6042 u80 80),Z2657,Z2657⟩,⟨Z3692,Z6860,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,Z6920,(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R Z4799 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1922 u117 117),Z5447,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2781 62),(R Z6102 u75 75),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4010,(R (R Z7156 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R Z5140 u84 84),Z1182,Z1182⟩,⟨Z2151,(R Z5566 u93 93),Z2151,Z2151⟩,⟨(R u57 Z3033 57),(R (R Z6330 u80 80) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4292 u26 26) u90 90),(R (R Z7456 u80 80) u104 104),(R u65 Z430 65)⟩,⟨Z1555,(R Z5264 u117 117),Z1555,Z1555⟩,⟨Z2297,Z5686,Z2297,Z2297⟩,⟨Z3317,(R Z6536 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z703 78),(R Z4499 u117 117),(R (R Z7728 u52 52) u116 116),(R u78 Z703 78)⟩,⟨Z1750,(R (R Z5356 u26 26) u90 90),Z1750,Z1750⟩,⟨Z2463,Z5856,Z2463,Z2463⟩,⟨Z3519,Z6745,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3805,(R Z6972 u28 28),(R u65 Z28 65)⟩,⟨Z1047,Z4842,Z1047,Z1047⟩,⟨(R (R Z1973 u104 104) u118 118),Z5471,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u120 Z2913 120),(R (R Z6162 u52 52) u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4142 u84 84),(R (R (R Z7236 u52 52) u75 75) u116 116),(R u78 Z291 78)⟩,⟨(R Z1229 u84 84),(R (R Z5195 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2187,Z5596,Z2187,Z2187⟩,⟨Z3107,Z6376,Z3107,Z3107⟩⟩,⟨⟨(R Z515 u43 43),(R Z4315 u93 93),Z7514,(R Z515 u43 43)⟩,⟨(R Z1600 u93 93),Z5292,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2344,Z5711,Z2344,Z2344⟩,⟨Z3353,Z6576,Z3353,Z3353⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z4576 u117 117),(R (R Z7780 u52 52) u116 116),(R (R Z754 u75 75) u80 80)⟩,⟨Z1768,(R (R Z5376 u26 26) u90 90),Z1768,Z1768⟩,⟨(R u57 Z2509 57),(R Z5970 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,(R (R Z6788 u80 80) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,Z7024,(R u65 Z62 65)⟩,⟨Z1105,(R Z4899 u117 117),Z1105,Z1105⟩,⟨(R u71 Z2018 71),(R Z5513 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),(R Z6224 u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4224,(R (R (R (R Z7285 u52 52) u75 75) u104 104) u116 116),(R u71 Z322 71)⟩,⟨Z1372,(R Z5218 u117 117),Z1372,Z1372⟩,⟨Z2253,Z5626,Z2253,Z2253⟩,⟨(R u126 Z3198 126),Z6420,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4379 u93 93),(R (R Z7564 u52 52) u116 116),(R Z571 u28 28)⟩,⟨Z1643,(R (R Z5317 u26 26) u90 90),Z1643,Z1643⟩,⟨(R u126 Z2388 126),Z5742,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3415,Z6632,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z847 65),Z4671,(R (R (R Z7835 u52 52) u104 104) u116 116),(R u65 Z847 65)⟩,⟨Z1823,(R (R Z5403 u26 26) u90 90),Z1823,Z1823⟩,⟨(R (R Z2607 u116 116) u118 118),Z6008,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3647,(R Z6840 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3885,(R (R Z7077 u80 80) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),(R Z5534 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2962 121),Z6278,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4266 u26 26) u90 90),(R Z7356 u28 28),(R u7 Z340 7)⟩,⟨(R Z1445 u84 84),Z5242,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u107 Z2275 107),Z5655,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3255,Z6472,Z3255,Z3255⟩⟩,⟨⟨(R Z623 u14 14),Z4422,(R (R Z7641 u52 52) u116 116),(R Z623 u14 14)⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5336 u26 26) u90 90) u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2434 107),(R Z5785 u117 117),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3449,(R Z6688 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R Z915 u90 90),Z4779,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5426 u93 93),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2662 u116 116),Z6052,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3710,(R (R Z6867 u52 52) u116 116),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R Z6927 u104 104),(R u1 Z16 1)⟩,⟨Z971,(R Z4814 u93 93),Z971,Z971⟩,⟨Z1927,Z5453,Z1927,Z1927⟩,⟨Z2825,Z6114,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4034 u117 117),(R Z7176 u75 75),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1196,(R (R Z5153 u84 84) u117 117),Z1196,Z1196⟩,⟨Z2161,(R Z5571 u93 93),Z2161,Z2161⟩,⟨(R u121 Z3048 121),(R (R (R Z6342 u52 52) u80 80) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4297 u26 26) u90 90) u117 117),(R Z7470 u80 80),(R Z462 u14 14)⟩,⟨Z1564,Z5270,Z1564,Z1564⟩,⟨Z2308,Z5691,Z2308,Z2308⟩,⟨Z3321,(R Z6544 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z710 7),Z4516,(R Z7742 u28 28),(R u7 Z710 7)⟩,⟨Z1754,(R (R Z5361 u26 26) u90 90),Z1754,Z1754⟩,⟨(R Z2477 u64 64),(R Z5871 u117 117),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3531,(R Z6757 u75 75),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,(R (R Z6980 u52 52) u116 116),(R u65 Z32 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4848,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1977,Z5487,Z1977,Z1977⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z6178 u75 75),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4184 u84 84),(R (R Z7253 u28 28) u75 75),(R u7 Z302 7)⟩,⟨(R u57 Z1254 57),(R (R Z5200 u26 26) u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 Z2220 107),Z5601,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3120,(R Z6384 u104 104),Z3120,Z3120⟩⟩,⟨⟨Z546,Z4322,(R Z7524 u28 28),Z546⟩,⟨Z1604,(R Z5299 u117 117),Z1604,Z1604⟩,⟨Z2348,Z5716,Z2348,Z2348⟩,⟨Z3372,Z6586,Z3372,Z3372⟩⟩,⟨⟨Z777,Z4624,(R (R Z7792 u52 52) u116 116),Z777⟩,⟨(R Z1790 u43 43),(R (R Z5381 u26 26) u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2541 121),Z5978,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,(R Z6796 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R (R Z7032 u52 52) u116 116),(R u65 Z66 65)⟩,⟨Z1116,(R Z5062 u84 84),Z1116,Z1116⟩,⟨(R u71 Z2023 71),(R (R Z5517 u93 93) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2950 121),(R Z6236 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4230,(R (R Z7302 u80 80) u104 104),(R u71 Z327 71)⟩,⟨(R Z1390 u75 75),(R Z5224 u93 93),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2257,Z5633,Z2257,Z2257⟩,⟨(R u126 Z3203 126),Z6434,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z588,(R Z4390 u93 93),(R Z7588 u28 28),Z588⟩,⟨(R Z1656 u80 80),(R (R Z5322 u26 26) u90 90),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z5749 u117 117),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3425,(R (R Z6648 u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z854 65),(R Z4716 u117 117),(R (R (R Z7848 u52 52) u104 104) u116 116),(R u65 Z854 65)⟩,⟨Z1831,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1831,Z1831⟩,⟨Z2613,Z6016,Z2613,Z2613⟩,⟨Z3666,(R Z6844 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z162,Z3947,Z7083,Z162⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R (R Z5538 u93 93) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6292,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4272 u26 26) u90 90),(R Z7378 u104 104),(R u7 Z344 7)⟩,⟨Z1461,Z5248,Z1461,Z1461⟩,⟨Z2279,(R Z5659 u117 117),Z2279,Z2279⟩,⟨Z3260,Z6484,Z3260,Z3260⟩⟩,⟨⟨(R u78 Z632 78),(R Z4453 u117 117),(R (R Z7676 u52 52) u116 116),(R u78 Z632 78)⟩,⟨Z1720,(R (R Z5341 u26 26) u90 90),Z1720,Z1720⟩,⟨(R u107 Z2439 107),(R Z5819 u117 117),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3472,Z6700,Z3472,Z3472⟩⟩,⟨⟨Z922,(R (R (R Z4785 u26 26) u90 90) u93 93),Z922,Z922⟩,⟨Z1885,Z5431,Z1885,Z1885⟩,⟨Z2723,Z6070,Z2723,Z2723⟩,⟨Z3733,(R (R (R Z6876 u52 52) u104 104) u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,(R Z6940 u80 80),(R u65 Z20 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4825 u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1931,Z5458,Z1931,Z1931⟩,⟨Z2842,(R Z6130 u28 28),Z2842,Z2842⟩⟩,⟨⟨Z247,Z4047,(R (R (R Z7197 u75 75) u80 80) u104 104),Z247⟩,⟨(R Z1207 u56 56),(R Z5170 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2171,(R Z5580 u93 93),Z2171,Z2171⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6354,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4306 u26 26) u90 90),(R (R (R Z7484 u52 52) u80 80) u116 116),(R u78 Z473 78)⟩,⟨Z1574,Z5275,Z1574,Z1574⟩,⟨Z2319,Z5696,Z2319,Z2319⟩,⟨Z3326,(R (R Z6552 u28 28) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z719 7),(R Z4539 u117 117),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u7 Z719 7)⟩,⟨Z1758,(R (R Z5366 u26 26) u90 90),Z1758,Z1758⟩,⟨Z2486,Z5954,Z2486,Z2486⟩,⟨Z3547,(R (R (R Z6762 u52 52) u75 75) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3837,(R Z6995 u28 28),(R u1 Z37 1)⟩,⟨Z1079,(R Z4864 u117 117),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z5493,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2936 57),(R Z6192 u75 75),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4196,(R (R (R Z7263 u52 52) u75 75) u116 116),(R u7 Z310 7)⟩,⟨Z1341,(R (R (R Z5204 u26 26) u90 90) u117 117),Z1341,Z1341⟩,⟨(R u107 Z2232 107),Z5607,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6394 u52 52) u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z551,(R Z4356 u117 117),(R (R (R Z7529 u28 28) u52 52) u116 116),Z551⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5306,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2360 62),Z5730,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3380,(R (R Z6596 u52 52) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z783,Z4644,(R Z7808 u104 104),Z783⟩,⟨(R u107 Z1799 107),(R (R (R Z5393 u26 26) u90 90) u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2556 u117 117),Z5988,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3615,Z6811,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R Z7044 u75 75),(R u65 Z70 65)⟩,⟨(R Z1126 u118 118),(R Z5067 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2048,(R Z5522 u93 93),Z2048,Z2048⟩,⟨(R u121 Z2954 121),Z6248,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4248,(R Z7333 u28 28),(R u71 Z331 71)⟩,⟨Z1426,(R (R Z5231 u93 93) u117 117),Z1426,Z1426⟩,⟨Z2261,Z5642,Z2261,Z2261⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R Z6444 u52 52) u116 116),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R (R Z595 u75 75) u80 80),(R Z4397 u93 93),(R Z7607 u104 104),(R (R Z595 u75 75) u80 80)⟩,⟨(R u1 Z1672 1),(R (R (R Z5327 u26 26) u90 90) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2423 u43 43),Z5763,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3434,Z6664,Z3434,Z3434⟩⟩,⟨⟨Z877,(R Z4755 u84 84),Z877,Z877⟩,⟨Z1848,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1848,Z1848⟩,⟨Z2651,(R (R Z6024 u52 52) u116 116),Z2651,Z2651⟩,⟨Z3675,(R (R Z6854 u52 52) u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z178,(R (R Z3986 u26 26) u90 90),(R (R Z7126 u52 52) u116 116),Z178⟩,⟨(R u71 Z1163 71),(R Z5094 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),(R Z5549 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6304 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4281 u26 26) u90 90),(R (R Z7401 u28 28) u80 80),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1471 u30 30),(R Z5254 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2283,Z5665,Z2283,Z2283⟩,⟨(R u126 Z3293 126),Z6500,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u78 Z686 78),Z4467,(R Z7693 u28 28),(R u78 Z686 78)⟩,⟨Z1729,(R (R Z5346 u26 26) u90 90),Z1729,Z1729⟩,⟨(R u107 Z2444 107),Z5837,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3498,(R (R Z6712 u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z938,(R (R Z4789 u26 26) u90 90),Z938,Z938⟩,⟨Z1897,Z5436,Z1897,Z1897⟩,⟨Z2738,(R Z6082 u104 104),Z2738,Z2738⟩,⟨Z3739,(R (R Z6899 u52 52) u116 116),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R Z6910 u75 75),(R u1 Z6 1)⟩,⟨Z958,(R (R (R Z4795 u26 26) u90 90) u117 117),Z958,Z958⟩,⟨Z1919,Z5443,Z1919,Z1919⟩,⟨Z2745,(R (R Z6094 u52 52) u116 116),Z2745,Z2745⟩⟩,⟨⟨(R Z191 u84 84),Z3998,Z7141,(R Z191 u84 84)⟩,⟨(R u71 Z1172 71),(R Z5120 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2145,(R (R Z5562 u93 93) u117 117),Z2145,Z2145⟩,⟨(R u57 Z3022 57),(R Z6318 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4288 u26 26) u90 90),(R (R Z7444 u28 28) u80 80),(R u65 Z418 65)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5261,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2288,Z5671,Z2288,Z2288⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6524,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4486,(R (R Z7721 u52 52) u116 116),(R (R u78 Z700 78) u80 80)⟩,⟨Z1744,(R (R Z5352 u26 26) u90 90),Z1744,Z1744⟩,⟨Z2458,(R Z5848 u117 117),Z2458,Z2458⟩,⟨Z3510,(R Z6738 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3789,Z6964,(R u65 Z25 65)⟩,⟨Z1038,(R Z4834 u117 117),Z1038,Z1038⟩,⟨Z1957,Z5466,Z1957,Z1957⟩,⟨(R u120 Z2859 120),(R Z6152 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4133 u84 84) u93 93),(R Z7207 u75 75),(R u78 Z287 78)⟩,⟨(R u120 Z1223 120),(R Z5192 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2183,Z5590,Z2183,Z2183⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6368,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4311 u26 26) u90 90),(R (R Z7499 u52 52) u116 116),(R Z490 u90 90)⟩,⟨Z1589,(R Z5288 u117 117),Z1589,Z1589⟩,⟨Z2336,Z5707,Z2336,Z2336⟩,⟨Z3341,(R (R (R Z6562 u28 28) u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z745 71),Z4559,(R (R (R Z7766 u28 28) u52 52) u116 116),(R u71 Z745 71)⟩,⟨Z1763,(R (R Z5372 u26 26) u90 90),Z1763,Z1763⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z5964 u75 75),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3579,(R (R Z6783 u28 28) u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R Z7017 u104 104),(R u1 Z42 1)⟩,⟨(R Z1102 u30 30),Z4888,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1996 7),Z5508,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2942 57),(R Z6212 u75 75),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4206,(R (R (R Z7276 u52 52) u75 75) u116 116),(R u71 Z319 71)⟩,⟨(R Z1364 u28 28),Z5210,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 (R Z2240 u75 75) 107),Z5615,(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨(R u62 Z3191 62),(R Z6410 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z561,(R Z4371 u93 93),(R Z7557 u104 104),Z561⟩,⟨Z1637,(R (R Z5314 u26 26) u90 90),Z1637,Z1637⟩,⟨(R u126 Z2382 126),Z5737,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3388,Z6614,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z840 65),(R Z4659 u117 117),(R (R Z7828 u52 52) u116 116),(R u65 Z840 65)⟩,⟨Z1819,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1819,Z1819⟩,⟨Z2585,Z6000,Z2585,Z2585⟩,⟨Z3642,(R Z6829 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,(R (R (R Z7051 u52 52) u75 75) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2056 u56 56),(R Z5530 u93 93),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2959 121),Z6268,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4258 u26 26) u90 90) u93 93),(R Z7338 u104 104),(R u7 Z336 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5239,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2272 107),(R Z5649 u117 117),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3233 u64 64),Z6460,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z618,(R Z4416 u93 93),(R (R Z7628 u52 52) u116 116),Z618⟩,⟨(R u65 Z1698 65),(R (R (R Z5333 u26 26) u90 90) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2430,Z5777,Z2430,Z2430⟩,⟨Z3445,(R Z6680 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4774,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5423 u93 93),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2658,(R Z6044 u80 80),Z2658,Z2658⟩,⟨Z3696,(R (R Z6861 u52 52) u116 116),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3762,Z6923,(R u1 Z13 1)⟩,⟨(R Z967 u84 84),Z4800,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1923 u117 117),Z5448,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2789 62),(R Z6104 u75 75),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4018,(R Z7163 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1184,(R Z5142 u84 84),Z1184,Z1184⟩,⟨Z2157,(R Z5567 u93 93),Z2157,Z2157⟩,⟨(R u121 Z3045 121),(R (R Z6332 u80 80) u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4294 u26 26) u90 90),(R (R (R Z7459 u52 52) u80 80) u116 116),(R u65 Z431 65)⟩,⟨Z1556,Z5266,Z1556,Z1556⟩,⟨Z2299,Z5687,Z2299,Z2299⟩,⟨Z3318,(R Z6538 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4506,(R Z7737 u28 28),(R (R u78 Z704 78) u80 80)⟩,⟨Z1751,(R (R Z5357 u26 26) u90 90),Z1751,Z1751⟩,⟨Z2467,(R Z5858 u117 117),Z2467,Z2467⟩,⟨Z3521,(R (R Z6746 u52 52) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,Z6973,(R u65 Z29 65)⟩,⟨Z1049,Z4843,Z1049,Z1049⟩,⟨(R (R Z1974 u104 104) u118 118),Z5472,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R (R Z6164 u52 52) u116 116),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z292,(R Z4162 u84 84),(R (R (R Z7246 u52 52) u75 75) u116 116),Z292⟩,⟨Z1235,(R (R Z5196 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2188,Z5597,Z2188,Z2188⟩,⟨Z3116,Z6378,Z3116,Z3116⟩⟩,⟨⟨(R Z517 u43 43),(R Z4316 u93 93),Z7515,(R Z517 u43 43)⟩,⟨(R Z1601 u93 93),(R Z5294 u117 117),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2345,Z5712,Z2345,Z2345⟩,⟨Z3355,Z6577,Z3355,Z3355⟩⟩,⟨⟨Z764,Z4582,(R (R Z7785 u52 52) u116 116),Z764⟩,⟨Z1771,(R (R Z5377 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u57 Z2512 57),(R Z5972 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,(R Z6789 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,Z7026,(R u65 Z63 65)⟩,⟨Z1108,Z4903,Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R Z5514 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),(R (R (R Z6226 u52 52) u75 75) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4226,(R (R (R Z7288 u52 52) u75 75) u116 116),(R u71 Z324 71)⟩,⟨Z1376,Z5221,Z1376,Z1376⟩,⟨Z2254,Z5630,Z2254,Z2254⟩,⟨(R u126 Z3199 126),Z6424,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4380 u93 93),(R (R Z7566 u52 52) u116 116),(R Z572 u28 28)⟩,⟨Z1650,(R (R Z5319 u26 26) u90 90),Z1650,Z1650⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5743 u117 117),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3417,(R Z6636 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z849 65),Z4691,(R (R Z7838 u52 52) u116 116),(R u65 Z849 65)⟩,⟨Z1825,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1825,Z1825⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6010 u104 104),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3651,(R Z6841 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3886,(R Z7078 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5535 u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2963 121),Z6284,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4267 u26 26) u90 90),(R Z7358 u28 28),(R u7 Z341 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5243 u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 Z2276 107),Z5656,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3257,(R Z6476 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z625,Z4439,(R (R (R Z7650 u28 28) u52 52) u116 116),Z625⟩,⟨(R u65 Z1704 65),(R (R (R Z5338 u26 26) u90 90) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2435,Z5788,Z2435,Z2435⟩,⟨Z3469,Z6690,Z3469,Z3469⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4782,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,(R (R Z5427 u93 93) u117 117),Z1871,Z1871⟩,⟨(R Z2663 u116 116),Z6056,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3712,(R (R Z6872 u52 52) u116 116),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,Z6929,(R u1 Z17 1)⟩,⟨Z973,(R Z4816 u93 93),Z973,Z973⟩,⟨Z1928,Z5454,Z1928,Z1928⟩,⟨Z2836,Z6116,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4035 u117 117),(R Z7181 u75 75),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1203,(R Z5155 u84 84),Z1203,Z1203⟩,⟨Z2162,(R (R Z5573 u93 93) u117 117),Z2162,Z2162⟩,⟨(R u121 Z3055 121),(R (R (R Z6344 u52 52) u80 80) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z463 u14 14) u26 26),(R (R (R Z4298 u26 26) u90 90) u117 117),(R (R (R Z7472 u52 52) u80 80) u116 116),(R (R Z463 u14 14) u26 26)⟩,⟨Z1566,Z5271,Z1566,Z1566⟩,⟨Z2310,Z5692,Z2310,Z2310⟩,⟨Z3322,(R Z6546 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z713 7),Z4523,(R (R Z7743 u28 28) u104 104),(R u7 Z713 7)⟩,⟨Z1755,(R (R Z5362 u26 26) u90 90),Z1755,Z1755⟩,⟨(R Z2478 u64 64),Z5874,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3534,(R (R Z6759 u75 75) u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,Z6985,(R u65 Z33 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4855 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1981 7),Z5488,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R Z6180 u75 75),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4190 u26 26) u90 90),(R (R (R (R Z7255 u28 28) u52 52) u75 75) u116 116),(R u7 Z305 7)⟩,⟨(R u121 Z1276 121),(R (R Z5201 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2221 107),Z5602,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3124,Z6386,Z3124,Z3124⟩⟩,⟨⟨Z547,Z4328,(R (R Z7526 u28 28) u104 104),Z547⟩,⟨(R Z1605 u93 93),Z5301,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u62 Z2351 62),Z5725,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3373,Z6588,Z3373,Z3373⟩⟩,⟨⟨Z778,Z4628,(R Z7798 u104 104),Z778⟩,⟨(R Z1791 u43 43),(R (R Z5390 u26 26) u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2542 121),Z5980,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,Z6798,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R Z7037 u75 75),(R u65 Z67 65)⟩,⟨Z1119,(R Z5063 u84 84),Z1119,Z1119⟩,⟨Z2032,(R Z5519 u93 93),Z2032,Z2032⟩,⟨(R u121 Z2951 121),Z6238,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4236,(R (R (R Z7305 u52 52) u80 80) u116 116),(R u71 Z328 71)⟩,⟨(R Z1391 u75 75),(R Z5227 u93 93),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2258,Z5636,Z2258,Z2258⟩,⟨(R u126 Z3205 126),Z6436,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z592,(R Z4391 u93 93),(R Z7590 u28 28),Z592⟩,⟨(R Z1658 u80 80),(R (R (R Z5323 u26 26) u90 90) u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2401,Z5752,Z2401,Z2401⟩,⟨Z3427,Z6652,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z856 65),(R Z4719 u117 117),(R (R Z7849 u52 52) u116 116),(R u65 Z856 65)⟩,⟨Z1836,(R (R Z5410 u26 26) u90 90),Z1836,Z1836⟩,⟨Z2632,Z6018,Z2632,Z2632⟩,⟨Z3670,(R Z6845 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z163,(R Z3978 u84 84),Z7084,Z163⟩,⟨(R u7 Z1149 7),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5540 u93 93),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6294 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4274 u26 26) u90 90),(R (R Z7381 u52 52) u116 116),(R u71 Z361 71)⟩,⟨Z1464,Z5251,Z1464,Z1464⟩,⟨Z2280,Z5661,Z2280,Z2280⟩,⟨Z3261,(R (R Z6486 u52 52) u116 116),Z3261,Z3261⟩⟩,⟨⟨(R Z651 u93 93),(R Z4455 u117 117),(R Z7678 u104 104),(R Z651 u93 93)⟩,⟨Z1723,(R (R Z5342 u26 26) u90 90),Z1723,Z1723⟩,⟨(R u107 Z2440 107),Z5821,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3475,(R (R Z6704 u52 52) u116 116),Z3475,Z3475⟩⟩,⟨⟨Z924,(R (R Z4786 u26 26) u90 90),Z924,Z924⟩,⟨Z1888,Z5432,Z1888,Z1888⟩,⟨Z2726,Z6076,Z2726,Z2726⟩,⟨Z3735,(R (R Z6879 u52 52) u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R (R (R Z6944 u52 52) u80 80) u116 116),(R u65 Z21 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z4826,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1937,(R Z5460 u117 117),Z1937,Z1937⟩,⟨(R Z2848 u56 56),Z6136,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4124 u84 84),(R (R Z7198 u75 75) u80 80),(R Z268 u14 14)⟩,⟨Z1210,(R Z5171 u84 84),Z1210,Z1210⟩,⟨Z2173,(R (R Z5582 u93 93) u117 117),Z2173,Z2173⟩,⟨(R u121 Z3059 121),Z6356,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z4307 u26 26) u90 90),(R (R (R Z7486 u52 52) u80 80) u116 116),(R u78 Z477 78)⟩,⟨Z1584,Z5276,Z1584,Z1584⟩,⟨Z2320,(R Z5698 u117 117),Z2320,Z2320⟩,⟨Z3327,(R Z6554 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z720 7),(R Z4540 u117 117),(R (R Z7754 u28 28) u104 104),(R u7 Z720 7)⟩,⟨Z1759,(R (R Z5367 u26 26) u90 90),Z1759,Z1759⟩,⟨(R Z2501 u104 104),Z5956,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3548,Z6767,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3839,(R (R Z6996 u28 28) u104 104),(R u1 Z38 1)⟩,⟨Z1082,Z4866,Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z5494,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2938 57),(R (R Z6194 u28 28) u75 75),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4197 u93 93),(R Z7265 u75 75),(R u7 Z314 7)⟩,⟨Z1352,(R (R Z5206 u26 26) u90 90),Z1352,Z1352⟩,⟨(R u107 Z2236 107),Z5609,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6396 u52 52) u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z553,Z4364,Z7532,Z553⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5308 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2362 62),Z5731,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3382,Z6600,Z3382,Z3382⟩⟩,⟨⟨Z811,Z4646,(R (R (R Z7810 u52 52) u104 104) u116 116),Z811⟩,⟨(R u107 Z1805 107),(R (R Z5395 u26 26) u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2560,(R Z5990 u28 28),Z2560,Z2560⟩,⟨Z3616,(R Z6813 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R Z7046 u75 75),(R u65 Z71 65)⟩,⟨(R Z1127 u118 118),(R Z5071 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2052,(R Z5524 u93 93),Z2052,Z2052⟩,⟨(R u121 Z2955 121),Z6252,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4251,Z7334,(R u71 Z332 71)⟩,⟨Z1427,(R Z5234 u93 93),Z1427,Z1427⟩,⟨Z2262,(R Z5643 u117 117),Z2262,Z2262⟩,⟨Z3211,Z6448,Z3211,Z3211⟩⟩,⟨⟨(R Z596 u75 75),(R Z4399 u93 93),(R Z7613 u104 104),(R Z596 u75 75)⟩,⟨(R u65 Z1689 65),(R (R (R Z5328 u26 26) u90 90) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2425,Z5766,Z2425,Z2425⟩,⟨Z3437,(R (R Z6666 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z887,(R (R Z4768 u26 26) u90 90),Z887,Z887⟩,⟨Z1853,(R (R Z5417 u26 26) u90 90),Z1853,Z1853⟩,⟨Z2652,Z6026,Z2652,Z2652⟩,⟨Z3677,Z6856,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z185,(R (R Z3988 u26 26) u90 90),(R Z7128 u28 28),Z185⟩,⟨(R u71 Z1165 71),(R Z5100 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),(R Z5550 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6308 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z387,(R (R Z4282 u26 26) u90 90),(R Z7403 u80 80),Z387⟩,⟨(R Z1472 u30 30),Z5256,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2284,Z5666,Z2284,Z2284⟩,⟨(R u126 Z3294 126),Z6508,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u78 Z687 78),Z4469,(R (R (R Z7695 u28 28) u52 52) u116 116),(R u78 Z687 78)⟩,⟨Z1739,(R (R Z5347 u26 26) u90 90),Z1739,Z1739⟩,⟨(R u107 Z2446 107),Z5838,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3501,Z6715,Z3501,Z3501⟩⟩,⟨⟨Z940,(R (R Z4791 u26 26) u90 90),Z940,Z940⟩,⟨Z1898,Z5437,Z1898,Z1898⟩,⟨Z2740,(R Z6084 u104 104),Z2740,Z2740⟩,⟨Z3741,(R Z6901 u75 75),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3758,(R (R (R Z6915 u52 52) u75 75) u116 116),(R u1 Z7 1)⟩,⟨Z961,(R (R Z4797 u26 26) u90 90),Z961,Z961⟩,⟨(R Z1920 u117 117),Z5444,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2777 62),(R (R Z6096 u52 52) u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z192 u84 84),Z4002,(R (R Z7143 u52 52) u116 116),(R Z192 u84 84)⟩,⟨(R u71 Z1174 71),(R Z5125 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2147,(R Z5564 u93 93),Z2147,Z2147⟩,⟨(R u57 Z3029 57),(R Z6324 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4290 u26 26) u90 90),(R (R Z7449 u28 28) u80 80),(R u65 Z421 65)⟩,⟨Z1553,Z5262,Z1553,Z1553⟩,⟨Z2294,Z5681,Z2294,Z2294⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6532,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4494,(R Z7723 u104 104),(R (R u78 Z701 78) u80 80)⟩,⟨Z1746,(R (R Z5353 u26 26) u90 90),Z1746,Z1746⟩,⟨Z2459,(R Z5849 u117 117),Z2459,Z2459⟩,⟨Z3512,(R Z6743 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3801,Z6965,(R u65 Z26 65)⟩,⟨Z1044,Z4837,Z1044,Z1044⟩,⟨Z1968,Z5467,Z1968,Z1968⟩,⟨(R u120 Z2860 120),Z6154,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4135 u84 84) u93 93),(R Z7227 u75 75),(R u78 Z288 78)⟩,⟨(R u120 Z1224 120),(R (R Z5193 u26 26) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2185,Z5591,Z2185,Z2185⟩,⟨(R (R Z3094 u28 28) u64 64),Z6370,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z496,(R (R Z4312 u26 26) u90 90),Z7506,Z496⟩,⟨Z1597,Z5290,Z1597,Z1597⟩,⟨Z2339,Z5709,Z2339,Z2339⟩,⟨Z3351,(R (R (R Z6564 u28 28) u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z746 71),Z4562,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u71 Z746 71)⟩,⟨Z1764,(R (R Z5374 u26 26) u90 90),Z1764,Z1764⟩,⟨(R (R Z2506 u80 80) u104 104),Z5966,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3589,(R Z6784 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R (R Z7020 u52 52) u116 116),(R u1 Z44 1)⟩,⟨Z1103,Z4889,Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R Z5509 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2943 57),(R (R Z6216 u75 75) u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4212,(R (R (R Z7281 u52 52) u75 75) u116 116),(R u71 Z320 71)⟩,⟨Z1368,Z5211,Z1368,Z1368⟩,⟨(R u107 (R Z2241 u75 75) 107),Z5616,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6412 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z564,(R Z4374 u93 93),(R (R (R Z7559 u52 52) u104 104) u116 116),Z564⟩,⟨Z1639,(R (R Z5315 u26 26) u90 90),Z1639,Z1639⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z5739 u117 117),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3390,(R (R Z6622 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z843 65),(R Z4660 u117 117),(R (R Z7830 u52 52) u116 116),(R u65 Z843 65)⟩,⟨Z1820,(R (R Z5401 u26 26) u90 90),Z1820,Z1820⟩,⟨(R Z2586 u52 52),Z6002,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3644,(R (R Z6837 u52 52) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,(R (R Z7072 u28 28) u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R Z5531 u93 93),Z2083,Z2083⟩,⟨(R u121 Z2960 121),Z6272,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4259 u26 26) u90 90) u93 93),Z7340,(R u7 Z338 7)⟩,⟨(R Z1443 u90 90),Z5240,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2273 107),Z5652,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3234 u64 64),Z6464,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4418 u93 93),(R (R Z7630 u52 52) u116 116),(R Z620 u14 14)⟩,⟨(R u65 Z1700 65),(R (R (R Z5334 u26 26) u90 90) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2432 107),Z5781,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3446,(R (R (R Z6682 u52 52) u104 104) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R Z913 u84 84),Z4777,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1868 u116 116),(R Z5424 u93 93),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2660 u116 116),Z6046,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3707,(R Z6864 u104 104),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,Z6925,(R u1 Z14 1)⟩,⟨(R Z968 u84 84),Z4812,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1924,Z5449,Z1924,Z1924⟩,⟨(R u62 Z2790 62),(R Z6110 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4022,(R (R (R Z7165 u52 52) u104 104) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1187,(R Z5146 u84 84),Z1187,Z1187⟩,⟨Z2159,(R (R Z5568 u93 93) u117 117),Z2159,Z2159⟩,⟨(R u121 Z3046 121),(R Z6334 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4295 u26 26) u90 90),(R Z7461 u80 80),(R Z436 u75 75)⟩,⟨Z1557,Z5267,Z1557,Z1557⟩,⟨Z2304,Z5688,Z2304,Z2304⟩,⟨Z3319,(R Z6540 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z705,Z4510,(R (R (R Z7739 u28 28) u52 52) u116 116),Z705⟩,⟨Z1752,(R (R Z5358 u26 26) u90 90),Z1752,Z1752⟩,⟨Z2472,(R Z5859 u117 117),Z2472,Z2472⟩,⟨Z3525,(R (R Z6749 u75 75) u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3808,Z6976,(R u65 Z30 65)⟩,⟨(R Z1072 u117 117),(R Z4845 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1975 u118 118),(R Z5484 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6172 u75 75),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4163 u84 84),(R (R Z7248 u28 28) u75 75),(R u78 Z293 78)⟩,⟨(R u57 Z1248 57),(R (R Z5197 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2216 107),Z5598,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R Z3118 u116 116),Z6380,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z518 u43 43),Z4318,(R (R Z7520 u52 52) u116 116),(R Z518 u43 43)⟩,⟨(R Z1602 u93 93),Z5296,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2346,(R Z5713 u117 117),Z2346,Z2346⟩,⟨Z3357,Z6580,Z3357,Z3357⟩⟩,⟨⟨Z768,Z4587,(R Z7787 u104 104),Z768⟩,⟨(R Z1787 u43 43),(R (R (R Z5378 u26 26) u90 90) u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2518 57),Z5974,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,(R Z6790 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R Z7027 u104 104),(R u65 Z64 65)⟩,⟨Z1113,(R (R (R Z5057 u26 26) u84 84) u90 90),Z1113,Z1113⟩,⟨(R u71 Z2021 71),(R Z5515 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2948 57),(R (R (R Z6228 u52 52) u75 75) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4227,(R (R (R Z7290 u52 52) u75 75) u116 116),(R u71 Z325 71)⟩,⟨(R Z1388 u75 75),(R Z5222 u93 93),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2255,Z5631,Z2255,Z2255⟩,⟨(R u126 Z3200 126),Z6428,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z586,(R Z4383 u93 93),Z7581,Z586⟩,⟨Z1654,(R (R Z5320 u26 26) u90 90),Z1654,Z1654⟩,⟨(R u126 Z2391 126),Z5746,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3422,Z6644,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z851 65),Z4708,(R (R (R Z7844 u52 52) u104 104) u116 116),(R u65 Z851 65)⟩,⟨Z1827,(R (R Z5406 u26 26) u90 90),Z1827,Z1827⟩,⟨(R Z2611 u118 118),(R Z6012 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3656,(R Z6842 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z141,Z3895,(R Z7079 u80 80),Z141⟩,⟨(R u7 Z1145 7),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R Z5536 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2964 121),(R (R Z6286 u52 52) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4270 u26 26) u90 90),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u7 Z342 7)⟩,⟨Z1458,Z5246,Z1458,Z1458⟩,⟨(R u107 Z2277 107),Z5657,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3258,Z6478,Z3258,Z3258⟩⟩,⟨⟨(R u78 Z626 78),Z4443,(R Z7668 u104 104),(R u78 Z626 78)⟩,⟨Z1706,(R (R (R Z5339 u26 26) u90 90) u93 93),Z1706,Z1706⟩,⟨Z2437,Z5817,Z2437,Z2437⟩,⟨Z3470,(R (R Z6694 u52 52) u116 116),Z3470,Z3470⟩⟩,⟨⟨Z917,Z4783,Z917,Z917⟩,⟨Z1874,(R Z5429 u93 93),Z1874,Z1874⟩,⟨(R Z2664 u116 116),(R Z6062 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3713,(R Z6874 u104 104),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,Z6931,(R u1 Z18 1)⟩,⟨Z976,(R Z4819 u93 93),Z976,Z976⟩,⟨Z1929,Z5456,Z1929,Z1929⟩,⟨Z2837,Z6118,Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4042,(R (R (R Z7192 u28 28) u75 75) u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1205 u56 56),(R Z5156 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2164,(R Z5576 u93 93),Z2164,Z2164⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6348 u80 80),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u78 Z467 78),(R (R (R Z4299 u26 26) u90 90) u117 117),(R (R Z7479 u80 80) u104 104),(R u78 Z467 78)⟩,⟨Z1568,Z5272,Z1568,Z1568⟩,⟨Z2316,Z5693,Z2316,Z2316⟩,⟨Z3323,(R Z6548 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z714 7),Z4524,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u7 Z714 7)⟩,⟨Z1756,(R (R Z5363 u26 26) u90 90),Z1756,Z1756⟩,⟨(R Z2480 u64 64),Z5898,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3545,(R Z6760 u75 75),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,(R (R Z6990 u52 52) u116 116),(R u65 Z34 65)⟩,⟨Z1076,Z4857,Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z5489,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2933 57),(R Z6184 u75 75),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4191 u26 26) u90 90),(R (R Z7260 u75 75) u104 104),(R u7 Z308 7)⟩,⟨(R u121 Z1277 121),(R (R Z5202 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2223 107),(R Z5604 u117 117),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6390,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z548,Z4340,(R Z7527 u28 28),Z548⟩,⟨Z1606,Z5302,Z1606,Z1606⟩,⟨(R u62 Z2354 62),Z5726,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3375,Z6592,Z3375,Z3375⟩⟩,⟨⟨(R Z779 u14 14),(R Z4635 u117 117),(R (R Z7801 u52 52) u116 116),(R Z779 u14 14)⟩,⟨(R u107 Z1793 107),(R (R Z5391 u26 26) u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2547 121),Z5982,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,(R (R Z6804 u52 52) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R (R Z7038 u75 75) u80 80),(R u65 Z68 65)⟩,⟨(R Z1124 u118 118),(R Z5065 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2035,(R Z5520 u93 93),Z2035,Z2035⟩,⟨(R u121 Z2952 121),Z6240,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4239 u117 117),Z7320,(R u71 Z329 71)⟩,⟨(R Z1392 u75 75),(R Z5228 u93 93),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2259,Z5637,Z2259,Z2259⟩,⟨(R u126 Z3206 126),Z6440,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R Z4392 u93 93),(R Z7593 u28 28),(R (R Z593 u75 75) u80 80)⟩,⟨Z1659,(R (R Z5325 u26 26) u90 90),Z1659,Z1659⟩,⟨Z2404,Z5761,Z2404,Z2404⟩,⟨Z3428,(R Z6656 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z859,(R (R (R Z4752 u26 26) u84 84) u90 90),(R (R Z7851 u52 52) u116 116),Z859⟩,⟨(R Z1844 u52 52),(R (R Z5411 u26 26) u90 90),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2634 u52 52),Z6020,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3672,(R (R (R Z6846 u28 28) u52 52) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z164,(R Z3979 u84 84),Z7107,Z164⟩,⟨(R u71 Z1158 71),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5543 u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6296 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4275 u26 26) u90 90),(R Z7388 u104 104),(R u71 Z363 71)⟩,⟨(R Z1469 u30 30),Z5252,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2281,Z5662,Z2281,Z2281⟩,⟨(R u126 Z3291 126),(R (R Z6488 u52 52) u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u78 Z683 78),Z4462,(R (R (R Z7680 u52 52) u104 104) u116 116),(R u78 Z683 78)⟩,⟨Z1724,(R (R Z5344 u26 26) u90 90),Z1724,Z1724⟩,⟨Z2441,Z5822,Z2441,Z2441⟩,⟨Z3491,Z6708,Z3491,Z3491⟩⟩,⟨⟨Z926,(R (R Z4787 u26 26) u90 90),Z926,Z926⟩,⟨Z1893,Z5433,Z1893,Z1893⟩,⟨Z2729,Z6078,Z2729,Z2729⟩,⟨Z3737,(R (R Z6881 u52 52) u116 116),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,Z6952,(R u65 Z22 65)⟩,⟨Z1023,Z4828,Z1023,Z1023⟩,⟨Z1945,Z5462,Z1945,Z1945⟩,⟨(R u120 Z2856 120),Z6144,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z269 u14 14),(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R (R (R Z7200 u52 52) u75 75) u80 80) u116 116),(R Z269 u14 14)⟩,⟨(R u120 Z1212 120),(R Z5176 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2175,(R (R Z5583 u93 93) u117 117),Z2175,Z2175⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6360,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4308 u26 26) u90 90),(R (R (R Z7488 u52 52) u80 80) u116 116),(R u78 Z479 78)⟩,⟨Z1585,Z5285,Z1585,Z1585⟩,⟨Z2323,Z5700,Z2323,Z2323⟩,⟨Z3333,(R Z6556 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z722 7),Z4546,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u7 Z722 7)⟩,⟨Z1760,(R (R Z5368 u26 26) u90 90),Z1760,Z1760⟩,⟨(R (R Z2502 u80 80) u104 104),Z5958,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3572,(R Z6769 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R (R (R Z6999 u28 28) u52 52) u116 116),(R u1 Z39 1)⟩,⟨Z1088,Z4867,Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z5498,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),(R (R Z6196 u28 28) u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4199 u93 93),(R (R Z7267 u75 75) u104 104),(R u7 Z316 7)⟩,⟨Z1358,(R (R Z5207 u26 26) u90 90),Z1358,Z1358⟩,⟨(R u107 (R Z2237 u75 75) 107),Z5610,(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6400,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z555,Z4366,(R (R Z7544 u52 52) u116 116),Z555⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5309 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2365 62),Z5732,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3384,Z6604,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z814 1),Z4647,(R (R Z7821 u52 52) u116 116),(R u1 Z814 1)⟩,⟨(R u107 Z1808 107),(R (R Z5396 u26 26) u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2566,(R Z5992 u28 28),Z2566,Z2566⟩,⟨Z3618,(R (R Z6816 u52 52) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z3879,(R (R Z7048 u75 75) u104 104),Z88⟩,⟨(R Z1128 u118 118),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2053 u56 56),(R Z5525 u93 93),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2956 121),(R Z6254 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4252,Z7335,(R u71 Z333 71)⟩,⟨Z1430,Z5235,Z1430,Z1430⟩,⟨(R u107 Z2269 107),Z5645,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3230,Z6452,Z3230,Z3230⟩⟩,⟨⟨(R (R Z597 u75 75) u80 80),(R (R Z4406 u93 93) u117 117),(R (R Z7616 u52 52) u116 116),(R (R Z597 u75 75) u80 80)⟩,⟨(R u65 Z1692 65),(R (R (R Z5329 u26 26) u90 90) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2427 u43 43),Z5767,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3439,(R (R Z6668 u52 52) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z897,(R Z4770 u93 93),Z897,Z897⟩,⟨Z1859,(R Z5419 u93 93),Z1859,Z1859⟩,⟨Z2655,(R Z6036 u75 75),Z2655,Z2655⟩,⟨Z3689,(R Z6858 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3990,(R Z7133 u28 28),(R Z188 u84 84)⟩,⟨(R u71 Z1167 71),(R (R Z5105 u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,(R Z5559 u93 93),Z2136,Z2136⟩,⟨Z3018,(R (R Z6310 u28 28) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4283 u26 26) u90 90),(R (R (R Z7409 u52 52) u80 80) u116 116),(R u1 Z389 1)⟩,⟨Z1473,Z5257,Z1473,Z1473⟩,⟨Z2285,Z5667,Z2285,Z2285⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6512,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u78 Z695 78),Z4471,(R (R Z7703 u52 52) u116 116),(R u78 Z695 78)⟩,⟨Z1740,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1740,Z1740⟩,⟨Z2451,(R Z5839 u117 117),Z2451,Z2451⟩,⟨Z3503,(R Z6721 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z941,(R (R Z4792 u26 26) u90 90),Z941,Z941⟩,⟨Z1899,Z5438,Z1899,Z1899⟩,⟨Z2741,Z6086,Z2741,Z2741⟩,⟨Z3752,(R Z6903 u75 75),Z3752,Z3752⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39325 ok39325)
