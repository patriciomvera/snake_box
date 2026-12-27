import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s31795 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408249) (lf 90117) (lf 90117)) (node (lf 127005875298467) (lf 1008922871206674472) (lf 127005875298467) (lf 127005875298467)) (node (lf 927853687049044106) (lf 1130525562327777302) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584194637) (lf 7231889373497756303386) (lf 7584194637) (lf 7584194637))) (node (node (lf 1138699) (lf 1116987274916986924) (lf 1138699) (lf 1138699)) (node (lf 16040583343) (lf 109963377180726) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1130522266879852612) (lf 1744981) (lf 1744981)) (node (lf 958549) (lf 972885277557784644) (lf 958549) (lf 958549))) (node (node (lf 1543675923) (lf 1080987064931844192) (lf 1543675923) (lf 1543675923)) (node (lf 34638710399003) (lf 9150611991234194735176) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825608357357961290) (lf 7453250292487068925960) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3244303)) (node (node (lf 10478164998020038606860) (lf 954848888546983964) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 117111478853827) (lf 136354743648356) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789635) (lf 747674508655378444) (lf 15369789635) (lf 15369789635)) (lf 3162439))) (node (node (node (lf 1204357) (lf 2684551179) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 15435874344) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 1130500274633703462) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143666798638) (lf 7453250308979743342630) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 81000834017453136398098442) (lf 9329000506) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 106114751766673) (lf 105560230330426) (lf 106114751766673) (lf 106114751766673)) (node (lf 990910679573217476) (lf 5534653800828964536328) (lf 990910679573217476) (lf 990910679573217476)) (lf 1153058410315055288)) (node (node (lf 83418980732527781374738436) (lf 15436177510) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738356244535) (lf 8265123241897275113548) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241869901) (lf 7453340364479616499720) (lf 6241869901) (lf 6241869901)) (lf 3424537)) (node (node (lf 6375858207) (lf 7822338307344378200092) (lf 6375858207) (lf 6375858207)) (node (lf 8412634141899923931268) (lf 1130485978969063432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029808365607) (lf 7453340366678639755276) (lf 61029808365607) (lf 61029808365607)) (lf 3244369))) (node (node (node (lf 4630585349) (lf 981870490002604060) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865973856059404) (lf 105564659515436) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6375989323) (lf 138000118448170) (lf 6375989323) (lf 6375989323)) (node (lf 7584194641) (lf 1071947978161831974) (lf 7584194641) (lf 7584194641))) (node (node (lf 647199) (lf 1026930672914726923) (lf 647199) (lf 647199)) (node (lf 12282388627) (lf 15435874362) (lf 12282388627) (lf 12282388627)) (node (lf 135254830153878) (lf 8191020976244990836744) (lf 135254830153878) (lf 135254830153878)) (lf 140754267504860)) (node (node (lf 10256632912558071889926) (lf 123151745089560) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 35738356260913) (lf 8486511196778003169364) (lf 35738356260913) (lf 35738356260913)) (node (lf 14832803997) (lf 999873890375827464) (lf 14832803997) (lf 14832803997)) (lf 3326247)) (node (node (lf 15101075613) (lf 10469851164) (lf 15101075613) (lf 15101075613)) (node (lf 44535120453641) (lf 1130488178260787212) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121098343) (lf 7453232284685629177876) (lf 8121098343) (lf 8121098343)) (lf 3318163))) (node (node (node (lf 319495) (lf 126452897726504) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 1026915280154820652) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 16845832262) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 96762392526896) (lf 811091) (lf 811091))) (node (node (lf 1695919) (lf 116557561544788) (lf 1695919) (lf 1695919)) (node (lf 135802102669479) (lf 9150666030031676768320) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368585) (lf 693629114774667272) (lf 14564368585) (lf 14564368585)) (lf 3514795)) (node (node (lf 50031738740763) (lf 116555346771992) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033746499) (lf 14630600794) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926708908190) (lf 6272568601973985820684) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359035)) (node (node (lf 12013854883) (lf 119852807700520) (lf 12013854883) (lf 12013854883)) (node (lf 13490487432) (lf 1130500273425743892) (lf 13490487432) (lf 13490487432)) (node (lf 13282160192310947151912) (lf 828753600967917590) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3391851)))) (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 1035927981061849222) (lf 1008926169741606952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 1130496975293464602) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 828759098794573850) (lf 7315497005) (lf 7315497005))) (node (node (lf 614411) (lf 918834388870463542) (lf 614411) (lf 614411)) (node (lf 62125695672361) (lf 9150539923744552026166) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726248130400632852) (lf 16844980294) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986798647)) (node (node (lf 10403094675) (lf 1035953267949748324) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 126457259802696) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733373595) (lf 7010555456314998652936) (lf 121510733373595) (lf 121510733373595)) (lf 3178773)) (node (node (lf 86322065875085) (lf 774704901707366428) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182403) (lf 131956831289446) (lf 125908377182403) (lf 125908377182403)) (node (lf 1035953273856082082) (lf 828755799320117260) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3293511))) (node (node (node (lf 1204359) (lf 100064886702104) (lf 1204359) (lf 1204359)) (node (lf 783720904639398026) (lf 16643981352) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1062970472097464516) (lf 137999849930790) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131957436235982) (lf 792724798580326438) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 6346382602072256233604) (lf 475147) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 864788446912544912) (lf 1035937872303685690) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990910679573102740) (lf 7010393326728413020168) (lf 990910679573102740) (lf 990910679573102740)) (lf 1007723)) (node (node (lf 117108525670547) (lf 868363) (lf 117108525670547) (lf 117108525670547)) (node (lf 11732417495893935505438) (lf 123158993305676) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510321693) (lf 882780298453483528) (lf 6510321693) (lf 6510321693)) (lf 3244315)) (node (node (lf 1826975) (lf 8043735265026314502172) (lf 1826975) (lf 1826975)) (node (lf 12027628456416746422278) (lf 1130500272620437512) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143526567) (lf 909804095912099852) (lf 131407143526567) (lf 131407143526567)) (lf 3424597))) (node (node (node (lf 9463472261) (lf 1116978478823964700) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577771) (lf 900814490588217388) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 855780694075883568) (lf 7449862223) (lf 7449862223)) (node (lf 132507192107185) (lf 7010555475006696325162) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1187975) (lf 1117002668079775816) (lf 1187975) (lf 1187975)) (node (lf 12349489300) (lf 16643981370) (lf 12349489300) (lf 12349489300)) (node (lf 66526963769429) (lf 7231799291609604079624) (lf 66526963769429) (lf 66526963769429)) (lf 17248952545)) (node (node (lf 819742003734659206) (lf 954857684640038936) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691389105) (lf 9150611997831264501844) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690034767) (lf 6272559594774731063308) (lf 53332690034767) (lf 53332690034767)) (lf 3309867)) (node (node (lf 123158188507292) (lf 94561892663336) (lf 123158188507292) (lf 123158188507292)) (node (lf 48933703852101) (lf 1130500272888872972) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121016361) (lf 7010528441314304147476) (lf 8121016361) (lf 8121016361)) (lf 3440993))) (node (node (node (lf 1368199) (lf 131950724382760) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 11543593004) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461164236816) (lf 16845832272) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023651) (lf 972881985465417790) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 14227767307) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322647) (lf 8486421118188385828936) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885001) (lf 7010510420318724866056) (lf 16711885001) (lf 16711885001)) (lf 3227913)) (node (node (lf 87421711769747) (lf 15033171992) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235326147) (lf 9150621011627589025888) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457348696) (lf 6272586616372495335436) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3277119)) (node (node (lf 1876131) (lf 12885426216) (lf 1876131) (lf 1876131)) (node (lf 1663051) (lf 1130514567077117972) (lf 1663051) (lf 1663051)) (node (lf 61030076801067) (lf 8191210135125922136086) (lf 61030076801067) (lf 61030076801067)) (lf 3211631)))) (node (node (node (node (lf 286731) (lf 3416479) (lf 286731) (lf 286731)) (node (lf 3288670247) (lf 1117015860944044072) (lf 3288670247) (lf 3288670247)) (node (lf 42336231399437) (lf 1130511268944838682) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 7453340374375221149722) (lf 15906676941) (lf 15906676941))) (node (node (lf 1663115) (lf 1026920779927552054) (lf 1663115) (lf 1663115)) (node (lf 91880723694654925561987088) (lf 123157516910646) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307530437) (lf 138002265931850) (lf 119311307530437) (lf 119311307530437)) (lf 2023655)) (node (node (lf 12013723795) (lf 15301959780) (lf 12013723795) (lf 12013723795)) (node (lf 94905178115550791936065562) (lf 136352864600136) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956933029675210) (lf 855785093397463048) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326229)) (node (node (lf 14832345229) (lf 7527091322972686172188) (lf 14832345229) (lf 14832345229)) (node (lf 125908377215173) (lf 136355548954736) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789637) (lf 7453250294686092181516) (lf 15369789637) (lf 15369789637)) (lf 3244363))) (node (node (node (lf 1335435) (lf 116557561364504) (lf 1335435) (lf 1335435)) (node (lf 95668988559498) (lf 100067101294636) (lf 95668988559498) (lf 95668988559498)) (node (lf 8707854107422429315212) (lf 1130534359494672422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080995317645164718) (lf 909828290939273254) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7527046286980775231620) (lf 981890281211904064) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1080969475564880016) (lf 1008922871206674490) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14967054487) (lf 630578719991365640) (lf 14967054487) (lf 14967054487)) (lf 893021)) (node (node (lf 14295474325) (lf 16107044875) (lf 14295474325) (lf 14295474325)) (node (lf 106115691372703) (lf 126457528238156) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305051) (lf 909801896486158344) (lf 15101305051) (lf 15101305051)) (lf 3440925)) (node (node (lf 12819095703) (lf 9150539909450900865052) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106338197510) (lf 137997836664840) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130857387704486) (lf 5682272796012252938260) (lf 130857387704486) (lf 130857387704486)) (lf 3227993))) (node (node (node (lf 10000375941) (lf 100064886702120) (lf 10000375941) (lf 10000375941)) (node (lf 11879686285) (lf 918828889097732140) (lf 11879686285) (lf 11879686285)) (node (lf 130856783569098) (lf 138000521019440) (lf 130856783569098) (lf 130856783569098)) (node (lf 132507124990128) (lf 101166478917674) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1302667) (lf 981896878281670732) (lf 1302667) (lf 1302667)) (node (lf 65425170161703) (lf 109964048269376) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426865689) (lf 7969669054559328321544) (lf 66526426865689) (lf 66526426865689)) (lf 3162371)) (node (node (lf 48929945329673) (lf 12214255640) (lf 48929945329673) (lf 48929945329673)) (node (lf 17248559295) (lf 131955623329876) (lf 17248559295) (lf 17248559295)) (node (lf 1576312652513787934) (lf 7231790286609372577804) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3522861)) (node (node (lf 1335331) (lf 918834384642424872) (lf 1335331) (lf 1335331)) (node (lf 4899512329) (lf 1130514566540247052) (lf 4899512329) (lf 4899512329)) (node (lf 7584129065) (lf 7453367392674450538516) (lf 7584129065) (lf 7584129065)) (lf 3539297))) (node (node (node (lf 79790579942186610048679940) (lf 1138728) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879702695) (lf 900819985864540214) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 1130511271360757822) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 111063023091786) (lf 2056403) (lf 2056403))) (node (node (lf 5436219409) (lf 1080983766665396314) (lf 5436219409) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 954873079279550536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930377) (lf 7969741112153366380552) (lf 136904298930377) (lf 136904298930377)) (lf 3178765)) (node (node (lf 981871590655615114) (lf 868376) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 46734412161093) (lf 131956428636256) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305049) (lf 693631313126834188) (lf 15101305049) (lf 15101305049)) (lf 3440961)) (node (node (lf 1876101) (lf 1117002666804314152) (lf 1876101) (lf 1876101)) (node (lf 99739700883462732043010058) (lf 1130494776001740822) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288176133265261412394) (lf 6272640667264605274138) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3342703)))) (node (node (node (node (lf 548899) (lf 3539325) (lf 548899) (lf 548899)) (node (lf 58827026571307) (lf 1117018059967332392) (lf 58827026571307) (lf 58827026571307)) (node (lf 100344827939109294114947084) (lf 1130522264061280282) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856929895) (lf 6494019617145101828134) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 42334217805837) (lf 12214255627) (lf 42334217805837) (lf 42334217805837)) (node (lf 91882494649641645356941328) (lf 12214681654) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 121510599237829) (lf 138003608223824) (lf 121510599237829) (lf 121510599237829)) (lf 1693419988264583256)) (node (node (lf 7748434236364146507923) (lf 1117019160485757030) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 8486457149184428113996) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956382669815962) (lf 101164197216264) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277079)) (node (node (lf 4228112411) (lf 9150449837458353291292) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 138002266234954) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 792710504929165324) (lf 7449927751) (lf 7449927751)) (lf 3440973))) (node (node (node (lf 1597603) (lf 1105944) (lf 1597603) (lf 1597603)) (node (lf 59926672416811) (lf 7379562415175108132908) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436465223) (lf 1130507971483648042) (lf 5436465223) (lf 5436465223)) (node (lf 62129856946225) (lf 1071957877524906022) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 385035) (lf 12885426187) (lf 385035) (lf 385035)) (node (lf 1499315) (lf 15033172026) (lf 1499315) (lf 1499315)) (node (lf 135254830153938) (lf 666607516339306504) (lf 135254830153938) (lf 135254830153938)) (lf 2056413)) (node (node (lf 30238247673875) (lf 16644137080) (lf 30238247673875) (lf 30238247673875)) (node (lf 105565935485086) (lf 131955086458956) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101305045) (lf 1071931485487415304) (lf 15101305045) (lf 15101305045)) (lf 3211559)) (node (node (lf 15100797085) (lf 123155772080156) (lf 15100797085) (lf 15100797085)) (node (lf 4899528773) (lf 1130525561388253192) (lf 4899528773) (lf 4899528773)) (node (lf 7584145509) (lf 7453178241490100633620) (lf 7584145509) (lf 7584145509)) (lf 3391835))) (node (node (node (lf 13221666949) (lf 112159514787880) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 954857686116761644) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 1130525564072607792) (lf 62127843418185) (lf 62127843418185)) (node (lf 974931) (lf 101166881570864) (lf 974931) (lf 974931))) (node (node (lf 1433735) (lf 1117004867103031372) (lf 1433735) (lf 1433735)) (node (lf 101717107957911) (lf 123158187999296) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426767385) (lf 7010456377123196321800) (lf 66526426767385) (lf 66526426767385)) (lf 3252619)) (node (node (lf 32437673631771) (lf 1008916274136809496) (lf 32437673631771) (lf 32437673631771)) (node (lf 1153027620231119024) (lf 1035947768177016922) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101321423) (lf 7969660049559096819724) (lf 15101321423) (lf 15101321423)) (lf 3309873)) (node (node (lf 1400995) (lf 100062672109608) (lf 1400995) (lf 1400995)) (node (lf 5973286921) (lf 1130485979774369812) (lf 5973286921) (lf 5973286921)) (node (lf 8121098313) (lf 6272586621870053474326) (lf 8121098313) (lf 8121098313)) (lf 3506533))) (node (node (node (lf 110510650499205) (lf 954857688331354156) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819226795) (lf 1116992771199549494) (lf 12819226795) (lf 12819226795)) (node (lf 1728707) (lf 1130525565012131902) (lf 1728707) (lf 1728707)) (node (lf 1728691) (lf 104458973921342) (lf 1728691) (lf 1728691))) (node (node (lf 1187977) (lf 14630469643) (lf 1187977) (lf 1187977)) (node (lf 16711622839) (lf 9150593976835685220424) (lf 16711622839) (lf 16711622839)) (node (lf 51133398212635) (lf 828755799051681800) (lf 51133398212635) (lf 51133398212635)) (lf 3293453)) (node (node (lf 15944730714125) (lf 819740897712603164) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 126459138850916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913040483) (lf 6494001588452941152268) (lf 6913040483) (lf 6913040483)) (lf 3547567)) (node (node (lf 88858040197222780681601030) (lf 1080976068271767592) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 113813212455107) (lf 1130507970141470742) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315742821) (lf 747682205907861530) (lf 7315742821) (lf 7315742821)) (lf 3424627))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 1080980466318344232) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982156300426) (lf 1130534358420930582) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7584194605) (lf 765696604417376282) (lf 7584194605) (lf 7584194605))) (node (node (lf 106507) (lf 11543085067) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 7822338321638029361206) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 1130525565414785092) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 1071967769371164742) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 1117015862219309152) (lf 1812111379) (lf 1812111379)) (node (lf 33539064422427) (lf 125357748158536) (lf 33539064422427) (lf 33539064422427)) (node (lf 104576584825608357357895706) (lf 765686708812726280) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260687)) (node (node (lf 10537361557) (lf 1008892084880736284) (lf 10537361557) (lf 10537361557)) (node (lf 125907571876035) (lf 1080990361923174502) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 7453232280287582666764) (lf 15369789603) (lf 15369789603)) (lf 3211591))) (node (node (node (lf 1335429) (lf 94560952975371) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 868392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793849485) (lf 138001058676774) (lf 121509793849485) (lf 121509793849485)) (node (lf 13503521126143398363182) (lf 8781415882289246978086) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 112710479126669) (lf 131950724382778) (lf 112710479126669) (lf 112710479126669)) (node (lf 132504104607917) (lf 1116998268757737530) (lf 132504104607917) (lf 132504104607917)) (node (lf 990910679573217428) (lf 5682227753418909384712) (lf 990910679573217428) (lf 990910679573217428)) (lf 136905708208312)) (node (node (lf 10182981044251920580612) (lf 131950724382826) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738356244527) (lf 119860458373196) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241869853) (lf 855758701360300040) (lf 6241869853) (lf 6241869853)) (lf 3522841)) (node (node (lf 1302683) (lf 8265060165114212745244) (lf 1302683) (lf 1302683)) (node (lf 8412670170696942895236) (lf 1130488177992351752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 65428391780423) (lf 7453367388276404027404) (lf 65428391780423) (lf 65428391780423)) (lf 3342673))) (node (node (node (lf 1409392645) (lf 1035913685262712860) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865974057410572) (lf 7527172396562072010796) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7449731147) (lf 1130525563669954602) (lf 7449731147) (lf 7449731147)) (node (lf 7584194609) (lf 8781559997477323096102) (lf 7584194609) (lf 7584194609))) (node (node (lf 647215) (lf 1026930675532202056) (lf 647215) (lf 647215)) (node (lf 1515699) (lf 131948912394298) (lf 1515699) (lf 1515699)) (node (lf 135254830104726) (lf 5682272789415183171592) (lf 135254830104726) (lf 135254830104726)) (lf 17249018097)) (node (node (lf 10256632915856606773254) (lf 7113867288) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1441187619047702576) (lf 123159530176596) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832738461) (lf 5534689831825006821388) (lf 14832738461) (lf 14832738461)) (lf 3162411)) (node (node (lf 15101075601) (lf 131951865233436) (lf 15101075601) (lf 15101075601)) (node (lf 5973286983) (lf 747674511809495052) (lf 5973286983) (lf 5973286983)) (node (lf 7584145481) (lf 7969741118750436147220) (lf 7584145481) (lf 7584145481)) (lf 3342687))) (node (node (node (lf 581639) (lf 126450682626059) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 125355869110316) (lf 3154468903) (lf 3154468903)) (node (lf 101553901283135817486237712) (lf 138002266783818) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 972874282441506864) (lf 679987) (lf 679987))) (node (node (lf 7600842271574581133446) (lf 1080980468130512980) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642841239) (lf 131954281152576) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 8191047997842755108872) (lf 16711885013) (lf 16711885013)) (lf 3383707)) (node (node (lf 85231410240267290920763402) (lf 14227767320) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570617411) (lf 131956025983066) (lf 5570617411) (lf 5570617411)) (node (lf 1843297) (lf 7231799293808627335180) (lf 1843297) (lf 1843297)) (lf 3391803)) (node (node (lf 15235080355) (lf 136347495383080) (lf 15235080355) (lf 15235080355)) (node (lf 118760746287240) (lf 138001058529300) (lf 118760746287240) (lf 118760746287240)) (node (lf 61030211084331) (lf 7453250300183650320406) (lf 61030211084331) (lf 61030211084331)) (lf 3441003)))) (node (node (node (node (lf 286727) (lf 3219847) (lf 286727) (lf 286727)) (node (lf 1035927981531652230) (lf 119853881704488) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921925) (lf 1130500273828397082) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177957) (lf 909828290133966874) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155211) (lf 954863185889493046) (lf 1155211) (lf 1155211)) (node (lf 62126769446957) (lf 116560447045686) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726246480931749908) (lf 138003205521478) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16712130791)) (node (node (lf 12013707411) (lf 1080989264223535204) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 13422641224) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245066955) (lf 792708305905909768) (lf 122610245066955) (lf 122610245066955)) (lf 3195157)) (node (node (lf 121506572230797) (lf 7084324429206577840156) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747322053) (lf 136354877866086) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 7010528436916257636364) (lf 1876069) (lf 1876069)) (lf 3342663))) (node (node (node (lf 1335431) (lf 105557411430411) (lf 1335431) (lf 1335431)) (node (lf 783720904639398026) (lf 7379517379178834346028) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990904631520952460) (lf 1130514568285077542) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131957436235950) (lf 855785095410728998) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7526974222789667537028) (lf 1138746) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1080969475564880044) (lf 13422362682) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14967054547) (lf 7231754255613330292744) (lf 14967054547) (lf 14967054547)) (lf 1007707)) (node (node (lf 14295408787) (lf 1138794) (lf 14295408787) (lf 14295408787)) (node (lf 11732417495893667069982) (lf 8486529206778466173004) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6241820749) (lf 7453367386077380771848) (lf 6241820749) (lf 6241820749)) (lf 3277083)) (node (node (lf 10671579287) (lf 8265096193911231774748) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 138001058430984) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941351) (lf 7969903243938975268876) (lf 135805726941351) (lf 135805726941351)) (lf 3490133))) (node (node (node (lf 10000343173) (lf 10469212171) (lf 10000343173) (lf 10000343173)) (node (lf 11611234445) (lf 109962706092076) (lf 11611234445) (lf 11611234445)) (node (lf 14966972619) (lf 855780694478536752) (lf 14966972619) (lf 14966972619)) (node (lf 141303419363505) (lf 792726997603581994) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1302673) (lf 13422878792) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 7527172407557188288576) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 675614715594063880) (lf 53332287332377) (lf 53332287332377)) (lf 17248952513)) (node (node (lf 13745439023113) (lf 1026915279751708696) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575609) (lf 125358553464916) (lf 12953575609) (lf 12953575609)) (node (lf 53332690034719) (lf 6493920523659648335884) (lf 53332690034719) (lf 53332690034719)) (lf 3391789)) (node (node (lf 1008911880251736208) (lf 1116987273641295912) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 5436416069) (lf 138001058463756) (lf 5436416069) (lf 5436416069)) (node (lf 6912811049) (lf 101165002522644) (lf 6912811049) (lf 6912811049)) (lf 3473761))) (node (node (node (lf 1122313) (lf 136348770959400) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 9150666019036560490540) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 138003206307928) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 107764488208452) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 14228217940) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 918844282260521032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493385) (lf 747672309632122888) (lf 123709622493385) (lf 123709622493385)) (lf 3260681)) (node (node (lf 120407060603027) (lf 1080989262411497496) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 126458870415456) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401323098192) (lf 6493947545257412608012) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3350935)) (node (node (lf 1417349) (lf 1026930672914726952) (lf 1417349) (lf 1417349)) (node (lf 50032947060803) (lf 137998642053140) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076604459) (lf 7969876227838769135638) (lf 61030076604459) (lf 61030076604459)) (lf 3244399)))) (node (node (node (node (lf 548875) (lf 3441021) (lf 548875) (lf 548875)) (node (lf 2751782921) (lf 15033172008) (lf 2751782921) (lf 2751782921)) (node (lf 44535388872717) (lf 137999044624410) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 8191210137324945391642) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 100064887128118) (lf 1155085) (lf 1155085)) (node (lf 91882494582086001678942224) (lf 1026920777712959542) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510330785989) (lf 1130525565817438282) (lf 121510330785989) (lf 121510330785989)) (lf 16577781943)) (node (node (lf 14161207443) (lf 126453166194790) (lf 14161207443) (lf 14161207443)) (node (lf 4362575931) (lf 8043735291414593568844) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956933029675162) (lf 882806691161735176) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162391)) (node (node (lf 990878240020267148) (lf 100066027552796) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111478853765) (lf 137999045009434) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 765688907835981836) (lf 15906676933) (lf 15906676933)) (lf 3293515))) (node (node (node (lf 1597579) (lf 119856096296984) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 864785690750566444) (lf 1417261) (lf 1417261)) (node (lf 1062970472097415308) (lf 1130500274902138922) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 131407076245678) (lf 101166210482214) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 139275) (lf 1026926277485690944) (lf 139275) (lf 139275)) (node (lf 1080969475564863632) (lf 14227767354) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16577667223) (lf 7969624018563054534664) (lf 16577667223) (lf 16577667223)) (lf 14020074998952721350716)) (node (node (lf 14295408773) (lf 16107266160) (lf 14295408773) (lf 14295408773)) (node (lf 864796144030826654) (lf 1080976068272013388) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832853205) (lf 74772159971336) (lf 14832853205) (lf 14832853205)) (lf 3490077)) (node (node (lf 14966579351) (lf 116558702215196) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 1130514566271811592) (lf 1646665) (lf 1646665)) (node (lf 135255434215590) (lf 6272568606372032331796) (lf 135255434215590) (lf 135255434215590)) (lf 3277145))) (node (node (node (lf 1155205) (lf 9328607272) (lf 1155205) (lf 1155205)) (node (lf 15906250925) (lf 8855355984270085161004) (lf 15906250925) (lf 15906250925)) (node (lf 53331750412361) (lf 1130514568956166192) (lf 53331750412361) (lf 53331750412361)) (node (lf 1153054011731837104) (lf 972878685991010346) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1433739) (lf 1008918476045942860) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578662) (lf 9150503900445091135552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 8191029983444245594120) (lf 66526963769417) (lf 66526963769417)) (lf 3187075)) (node (node (lf 1261056275853262856) (lf 475160) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12953526449) (lf 136353669906516) (lf 12953526449) (lf 12953526449)) (node (lf 1576312102422429726) (lf 666609715362562060) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3178801)) (node (node (lf 2886000675) (lf 954863182198259752) (lf 2886000675) (lf 2886000675)) (node (lf 5973352521) (lf 137998105182220) (lf 5973352521) (lf 5973352521)) (node (lf 8121000009) (lf 882786896194338836) (lf 8121000009) (lf 8121000009)) (lf 3375461))) (node (node (node (lf 79791760533807327459983364) (lf 864785695783780396) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819243183) (lf 1026920777309962294) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 138001460543550) (lf 14295916739) (lf 14295916739)) (node (lf 2056371) (lf 118759604551760) (lf 2056371) (lf 2056371))) (node (node (lf 9731940489) (lf 1117012563684425818) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 9150539933640156676168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454554312) (lf 8191102041038283653128) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3195149)) (node (node (lf 981870491076804746) (lf 16107044888) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55530505183301) (lf 136354475212896) (lf 55530505183301) (lf 55530505183301)) (node (lf 17248821465) (lf 7453178237092054122508) (lf 17248821465) (lf 17248821465)) (lf 3473729)) (node (node (lf 125355869618308) (lf 13422362664) (lf 125355869618308) (lf 125355869618308)) (node (lf 99740291179273090748661770) (lf 1130496975025029142) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288167125515646877738) (lf 828753601236353050) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3457393)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 15301640232) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939107644646129676) (lf 1130525562596212762) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856929871) (lf 828755801064947750) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 80999653353768227677749252) (lf 12214951990) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106114751783085) (lf 131953610063926) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510599237781) (lf 138004682096720) (lf 121510599237781) (lf 121510599237781)) (lf 141303956054201)) (node (node (lf 1220629) (lf 1117019160754192486) (lf 1220629) (lf 1220629)) (node (lf 4362575901) (lf 954875278302806092) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 972878683709308936) (lf 1810525) (lf 1810525)) (lf 3293463)) (node (node (lf 6375596059) (lf 7527172387765978988572) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 138003608412254) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927719) (lf 7453277316283856453644) (lf 7449927719) (lf 7449927719)) (lf 3457357))) (node (node (node (lf 7158066364012550996100) (lf 85771235426332) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964941) (lf 8412580083304722071596) (lf 59926403964941) (lf 59926403964941)) (node (lf 6376005711) (lf 1130511270018580522) (lf 6376005711) (lf 6376005711)) (node (lf 7584211025) (lf 7969876236634862157862) (lf 7584211025) (lf 7584211025))) (node (node (lf 647179) (lf 918844280247222283) (lf 647179) (lf 647179)) (node (lf 1466531) (lf 15301640250) (lf 1466531) (lf 1466531)) (node (lf 122060287918230) (lf 7453151213295266594824) (lf 122060287918230) (lf 122060287918230)) (lf 2105581)) (node (node (lf 30238650343447) (lf 3892641816) (lf 30238650343447) (lf 30238650343447)) (node (lf 864796144030826654) (lf 136353133035596) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305037) (lf 909801896888844296) (lf 15101305037) (lf 15101305037)) (lf 3227943)) (node (node (lf 15101075615) (lf 125354795368476) (lf 15101075615) (lf 15101075615)) (node (lf 40136939708425) (lf 1130534357481406472) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121016421) (lf 6272640663966070390804) (lf 8121016421) (lf 8121016421)) (lf 3162463))) (node (node (node (lf 1613957) (lf 116557561364520) (lf 1613957) (lf 1613957)) (node (lf 3288719403) (lf 116559775957036) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192781) (lf 1130534360165761072) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 855780691592855600) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 981901276328181844) (lf 1695879) (lf 1695879)) (node (lf 105015777091751) (lf 125357211287616) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691792317210304249880) (lf 7231817306008113594376) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3318163)) (node (node (lf 32437539397651) (lf 109958276907032) (lf 32437539397651) (lf 32437539397651)) (node (lf 1597507) (lf 8855473103149164445786) (lf 1597507) (lf 1597507)) (node (lf 15101321375) (lf 8191020978444014092300) (lf 15101321375) (lf 15101321375)) (lf 3326257)) (node (node (lf 1466531) (lf 1116992771199516712) (lf 1466531) (lf 1466531)) (node (lf 119310502109321) (lf 1130488178797658132) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121098281) (lf 828747003898052630) (lf 8121098281) (lf 8121098281)) (lf 3539301))) (node (node (node (lf 79174032212100) (lf 981879286095626284) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452267) (lf 7379562420672666271798) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 1130534361105285182) (lf 1728659) (lf 1728659)) (node (lf 1126035161941164210) (lf 107757508804676) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 11879456905) (lf 14630871130) (lf 11879456905) (lf 11879456905)) (node (lf 136902151184567) (lf 123158724870216) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909905947) (lf 7010528434717234380808) (lf 52232909905947) (lf 52232909905947)) (lf 3326221)) (node (node (lf 51129237069845) (lf 85765799608348) (lf 51129237069845) (lf 51129237069845)) (node (lf 97926681079912863791333380) (lf 15301689444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181475939) (lf 828753600296828940) (lf 7181475939) (lf 7181475939)) (lf 3178821)) (node (node (lf 88859811084653856798556166) (lf 1117004865827602472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 137998776188950) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742797) (lf 6494019610548032061466) (lf 7315742797) (lf 7315742797)) (lf 3473779))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 819750800901554310) (lf 1117009263874179112) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981896882577490058) (lf 1130494776270176282) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315693645) (lf 7969759136447480545306) (lf 7315693645) (lf 7315693645))) (node (node (lf 221195) (lf 11543863340) (lf 221195) (lf 221195)) (node (lf 26941189365801) (lf 9150503894947532996662) (lf 26941189365801) (lf 26941189365801)) (node (lf 48933972254741) (lf 1130534361507938372) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 118753162035270) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 15033491552) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115739) (lf 8855473093253559795784) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584816600607743361050) (lf 8191120055436793167880) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293455)) (node (node (lf 10537361549) (lf 1080949679992406044) (lf 10537361549) (lf 10537361549)) (node (lf 117111747289283) (lf 15435907174) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 7969741114352389636108) (lf 15504007363) (lf 15504007363)) (lf 3227975))) (node (node (node (lf 1597573) (lf 94567328481304) (lf 1597573) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 1117024657037197352) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886871693) (lf 1130507971215212582) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192058063) (lf 828759099599880230) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 112710479093893) (lf 136348770959418) (lf 112710479093893) (lf 112710479093893)) (node (lf 132503030833297) (lf 12885426234) (lf 132503030833297) (lf 132503030833297)) (node (lf 972894631594852500) (lf 6272523563778688778248) (lf 972894631594852500) (lf 972894631594852500)) (lf 140754200232120)) (node (node (lf 10182981046451145187332) (lf 136348770959466) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 35738356244511) (lf 8412724216084984234060) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321749) (lf 7969849198544423469064) (lf 6510321749) (lf 6510321749)) (lf 3162395)) (node (node (lf 1302679) (lf 8412634117704157593628) (lf 1302679) (lf 1302679)) (node (lf 8412670172895966150788) (lf 1130494775062216712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 65428391780391) (lf 7969876222341210996748) (lf 65428391780391) (lf 65428391780391)) (lf 3375445))) (node (node (node (lf 4630618117) (lf 85771235967004) (lf 4630618117) (lf 4630618117)) (node (lf 11879686315) (lf 7822320301741961707564) (lf 11879686315) (lf 11879686315)) (node (lf 6375989319) (lf 1130534359763107882) (lf 6375989319) (lf 6375989319)) (node (lf 7583965233) (lf 972868784883367974) (lf 7583965233) (lf 7583965233))) (node (node (lf 81605370723245044590002182) (lf 1035937874786959432) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466517) (lf 868410) (lf 1466517) (lf 1466517)) (node (lf 1777753) (lf 6272568599774962565128) (lf 1777753) (lf 1777753)) (lf 17249018081)) (node (node (lf 12282159251) (lf 327704) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028284) (lf 8486529211176512684116) (lf 175926223028284) (lf 175926223028284)) (node (lf 8265136760400524181660) (lf 5682263784414951669772) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3195179)) (node (node (lf 105563720745104) (lf 136349911810076) (lf 105563720745104) (lf 105563720745104)) (node (lf 48933166964745) (lf 1130494775330652172) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584145449) (lf 6494019607249497178132) (lf 7584145449) (lf 7584145449)) (lf 3375457))) (node (node (node (lf 1122439) (lf 126453166161960) (lf 1122439) (lf 1122439)) (node (lf 4228243499) (lf 126455380754476) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298487312) (lf 12348989520) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 111830139851395718072385586) (lf 104465953243198) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 1117009265149542484) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 136352327729216) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272265) (lf 6272640657369000624136) (lf 15101272265) (lf 15101272265)) (lf 3178761)) (node (node (lf 85232590831888008332066826) (lf 14630469656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 136354072559706) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 7453160222693544607756) (lf 53332690018385) (lf 53332690018385)) (lf 3473723)) (node (node (lf 1417379) (lf 475176) (lf 1417379) (lf 1417379)) (node (lf 14497161352) (lf 1130507970007253012) (lf 14497161352) (lf 14497161352)) (node (lf 59930564976683) (lf 101165136740374) (lf 59930564976683) (lf 59930564976683)) (lf 3457387)))) (node (node (node (node (lf 548871) (lf 3375485) (lf 548871) (lf 548871)) (node (lf 8486322024707295297670) (lf 14630469672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162635) (lf 138001058578458) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175177933) (lf 101165405175834) (lf 16175177933) (lf 16175177933))) (node (node (lf 1269899) (lf 981884783653765174) (lf 1269899) (lf 1269899)) (node (lf 35737416572945) (lf 119858981978166) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400518164) (lf 138003608223814) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2040055)) (node (node (lf 14161191059) (lf 1117018061242564708) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 9150666034429723279432) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245001371) (lf 792708306576998408) (lf 122610245001371) (lf 122610245001371)) (lf 3227925)) (node (node (lf 10537312397) (lf 9150359765465805717532) (lf 10537312397) (lf 10537312397)) (node (lf 125907840344261) (lf 16107044970) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 7231889365801174908940) (lf 7315693637) (lf 7315693637)) (lf 3162443))) (node (node (node (lf 1597575) (lf 105562444922904) (lf 1597575) (lf 1597575)) (node (lf 95669055742090) (lf 8412535047308448284716) (lf 95669055742090) (lf 95669055742090)) (node (lf 1062962225558880396) (lf 137999850012710) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1080995317645164718) (lf 882806693175001126) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7527046280383705464964) (lf 900825483422728203) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080961229026328720) (lf 981896874993221690) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564352151) (lf 630578719320277000) (lf 14564352151) (lf 14564352151)) (lf 1007675)) (node (node (lf 10537312389) (lf 1117024658312331376) (lf 10537312389) (lf 10537312389)) (node (lf 11732412989545260630046) (lf 1026932872340865100) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241820701) (lf 882780299124572168) (lf 6241820701) (lf 6241820701)) (lf 3293467)) (node (node (lf 12819095707) (lf 8412670146501176623132) (lf 12819095707) (lf 12819095707)) (node (lf 12027736542807803314182) (lf 1130507969201946632) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135255904018658) (lf 8781559983183671934988) (lf 135255904018658) (lf 135255904018658)) (lf 3539285))) (node (node (node (lf 1122437) (lf 10470121500) (lf 1122437) (lf 1122437)) (node (lf 15906218155) (lf 7822338316140471222316) (lf 15906218155) (lf 15906218155)) (node (lf 16040714443) (lf 1130507971886301232) (lf 16040714443) (lf 16040714443)) (node (lf 140753663541484) (lf 7453277332776530870314) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1433745) (lf 13422911560) (lf 1433745) (lf 1433745)) (node (lf 34638307680295) (lf 8265042170506912530496) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865737) (lf 7453160220494521352200) (lf 66526426865737) (lf 66526426865737)) (lf 17248821441)) (node (node (lf 48929945346069) (lf 1080958476085461016) (lf 48929945346069) (lf 48929945346069)) (node (lf 141300197744825) (lf 8855473099850629562452) (lf 141300197744825) (lf 141300197744825)) (node (lf 1576312652513886286) (lf 828743704692031500) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3440941)) (node (node (lf 123158188507280) (lf 11543085096) (lf 123158188507280) (lf 123158188507280)) (node (lf 44535120437257) (lf 1130507969470382092) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121098341) (lf 972878684514615316) (lf 8121098341) (lf 8121098341)) (lf 3490145))) (node (node (node (lf 22541666230281) (lf 1105960) (lf 22541666230281) (lf 22541666230281)) (node (lf 7449600047) (lf 131952938975276) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 138003608961118) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 12348686406) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 1008926172627337306) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 9150503904843137646664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930389) (lf 7453232278088559411208) (lf 136904298930389) (lf 136904298930389)) (lf 3293449)) (node (node (lf 711654513434574986) (lf 15301640216) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235375299) (lf 15033253984) (lf 15235375299) (lf 15235375299)) (node (lf 15101321437) (lf 828747003226963980) (lf 15101321437) (lf 15101321437)) (lf 3375425)) (node (node (lf 1876141) (lf 1035937872303685672) (lf 1876141) (lf 1876141)) (node (lf 58829979623499) (lf 1130534358286712852) (lf 58829979623499) (lf 58829979623499)) (node (lf 58830516477995) (lf 82468741365782) (lf 58830516477995) (lf 58830516477995)) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3473789) (lf 286739) (lf 286739)) (node (lf 3288670217) (lf 1035953265466703912) (lf 3288670217) (lf 3288670217)) (node (lf 100344827939109294114947140) (lf 1130514567479771162) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906480301) (lf 7453367395972985421850) (lf 15906480301) (lf 15906480301))) (node (node (lf 42333143965709) (lf 1116992772475125814) (lf 42333143965709) (lf 42333143965709)) (node (lf 91882494649641645491191824) (lf 125356540198966) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 121510330785941) (lf 1130534361910591562) (lf 121510330785941) (lf 121510330785941)) (lf 2023607)) (node (node (lf 12013756563) (lf 1080990363466727526) (lf 12013756563) (lf 12013756563)) (node (lf 4094124077) (lf 8265096220299510841420) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029609626) (lf 101164197134344) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211543)) (node (node (lf 1302559) (lf 864776894657544220) (lf 1302559) (lf 1302559)) (node (lf 125907571875973) (lf 138000118751274) (lf 125907571875973) (lf 125907571875973)) (node (lf 129757741859012) (lf 7969759128750899150860) (lf 129757741859012) (lf 129757741859012)) (lf 3342667))) (node (node (node (lf 1335443) (lf 123154631229464) (lf 1335443) (lf 1335443)) (node (lf 33538393350187) (lf 1116987273641410604) (lf 33538393350187) (lf 33538393350187)) (node (lf 1695823) (lf 101166479220778) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 972878685722574886) (lf 1974385) (lf 1974385))) (node (node (lf 253969) (lf 1035933476740448320) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 1080983764853276730) (lf 1466419) (lf 1466419)) (node (lf 14967005335) (lf 8190984947447971807240) (lf 14967005335) (lf 14967005335)) (lf 2105595)) (node (node (lf 954848892909928580) (lf 16644104312) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105565935550638) (lf 13691076684) (lf 105565935550638) (lf 105565935550638)) (node (lf 14832853197) (lf 972852292208869384) (lf 14832853197) (lf 14832853197)) (lf 3522845)) (node (node (lf 14966841503) (lf 8265123215508996046876) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 137997836746760) (lf 44535120453701) (lf 44535120453701)) (node (lf 135255904018598) (lf 7010438369321756573716) (lf 135255904018598) (lf 135255904018598)) (lf 3342681))) (node (node (node (lf 13221601413) (lf 105562444922920) (lf 13221601413) (lf 13221601413)) (node (lf 15906218125) (lf 112161729380396) (lf 15906218125) (lf 15906218125)) (node (lf 62127843434569) (lf 138000521101360) (lf 62127843434569) (lf 62127843434569)) (node (lf 140753663541424) (lf 7453340383171314171946) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1695883) (lf 1035940073810214988) (lf 1695883) (lf 1695883)) (node (lf 11437512780695877238806) (lf 116561118134336) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287234073) (lf 6125012661583527231496) (lf 53332287234073) (lf 53332287234073)) (lf 3195139)) (node (node (lf 1261056275853246472) (lf 1026926274868150296) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 17248559289) (lf 123159932829786) (lf 17248559289) (lf 17248559289)) (node (lf 15101321435) (lf 7453151215494289850380) (lf 15101321435) (lf 15101321435)) (lf 3211569)) (node (node (lf 6644097059) (lf 981884780365135912) (lf 6644097059) (lf 6644097059)) (node (lf 48933703852041) (lf 1130525561656688652) (lf 48933703852041) (lf 48933703852041)) (node (lf 8120999977) (lf 81369229738004) (lf 8120999977) (lf 8120999977)) (lf 3424613))) (node (node (node (lf 79791760605864921497911300) (lf 900814492534374444) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040468655) (lf 1035927976698921014) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 1130514569895690302) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 130854232637520) (lf 1859795) (lf 1859795))) (node (node (lf 1187981) (lf 14630469639) (lf 1187981) (lf 1187981)) (node (lf 9076653868811560468630) (lf 116561655005256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 8781397851398063046664) (lf 1794139) (lf 1794139)) (lf 3244301)) (node (node (lf 981871590588432522) (lf 16643981336) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042054213) (lf 8855473108646722584676) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564942040) (lf 7969687071156861091852) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3506497)) (node (node (lf 1368103) (lf 954875276826345512) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 1130500273559961622) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1941613) (lf 747682205236772890) (lf 1941613) (lf 1941613)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 136348770959367) (lf 1106053) (lf 1106053)) (node (lf 58827831894059) (lf 1080990361923141672) (lf 58827831894059) (lf 58827831894059)) (node (lf 100344827939109294114897932) (lf 1130534358689366042) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 61030076833871) (lf 7010528451209908797478) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81000833945388945089052676) (lf 109960491499578) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132503030849709) (lf 136351656640566) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307415701) (lf 1130534363252768862) (lf 119311307415701) (lf 119311307415701)) (lf 140754200477912)) (node (node (lf 46731190542357) (lf 15436144742) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009373) (lf 9150539935839179931724) (lf 4094009373) (lf 4094009373)) (node (lf 6510321755) (lf 7231979435594699227144) (lf 6510321755) (lf 6510321755)) (lf 3326231)) (node (node (lf 4228112407) (lf 8265042150715703230492) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167502018) (lf 1130480481410842632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 909828289194442764) (lf 6912794663) (lf 6912794663)) (lf 3178833))) (node (node (node (lf 872488965) (lf 819740903416971292) (lf 872488965) (lf 872488965)) (node (lf 11068532865974057410602) (lf 8855301941074556616748) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 7449747535) (lf 138000118366250) (lf 7449747535) (lf 7449747535)) (node (lf 7584210993) (lf 909818389160575014) (lf 7584210993) (lf 7584210993))) (node (node (lf 253959) (lf 918844284475113544) (lf 253959) (lf 253959)) (node (lf 1466515) (lf 126450951569466) (lf 1466515) (lf 1466515)) (node (lf 1108007568621060246) (lf 666607517010395144) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 2105565)) (node (node (lf 84022336846697872777953286) (lf 116553870016536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015575691422) (lf 8265123246295321624660) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101304989) (lf 8191264170624869285896) (lf 15101304989) (lf 15101304989)) (lf 3260711)) (node (node (lf 12953297041) (lf 1035913683316555804) (lf 12953297041) (lf 12953297041)) (node (lf 48933703852103) (lf 1130484879725854732) (lf 48933703852103) (lf 48933703852103)) (node (lf 6913040457) (lf 828753600833699860) (lf 6913040457) (lf 6913040457)) (lf 3211615))) (node (node (node (lf 73735) (lf 119856096297000) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 119858310889516) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192777) (lf 104465953628222) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007715) (lf 7969849220534656024624) (lf 1007715) (lf 1007715))) (node (node (lf 1433759) (lf 1008922874092453972) (lf 1433759) (lf 1433759)) (node (lf 105015777091735) (lf 126456722931776) (lf 105015777091735) (lf 105015777091735)) (node (lf 103972048137830297449857048) (lf 693629114103578632) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3350935)) (node (node (lf 50029725442067) (lf 13422362648) (lf 50029725442067) (lf 50029725442067)) (node (lf 4765294659) (lf 126458467762266) (lf 4765294659) (lf 4765294659)) (node (lf 14967070927) (lf 8781316788803793485836) (lf 14967070927) (lf 14967070927)) (lf 3359031)) (node (node (lf 1859747) (lf 12214255656) (lf 1859747) (lf 1859747)) (node (lf 14497161412) (lf 1130494775867523092) (lf 14497161412) (lf 14497161412)) (node (lf 7583899689) (lf 7010456384819777716246) (lf 7583899689) (lf 7583899689)) (lf 3228009))) (node (node (node (lf 900799099506311300) (lf 94567328989228) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226791) (lf 7527172402059630149686) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 138001863196740) (lf 14698569923) (lf 14698569923)) (node (lf 991349) (lf 972885277557702724) (lf 991349) (lf 991349))) (node (node (lf 1450129) (lf 1035951068926492768) (lf 1450129) (lf 1450129)) (node (lf 16711688377) (lf 8486529204579442917448) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 7231889363602151653384) (lf 52232909840411) (lf 52232909840411)) (lf 3162383)) (node (node (lf 33537051025421) (lf 900805692213231644) (lf 33537051025421) (lf 33537051025421)) (node (lf 97926681115943860034904068) (lf 9150666049822886068324) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7181492323) (lf 7010510422517748121612) (lf 7181492323) (lf 7181492323)) (lf 3195205)) (node (node (lf 88859811120685952419553286) (lf 13690830888) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 981897982156300482) (lf 1130514567211335702) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7315742765) (lf 828755800259641370) (lf 7315742765) (lf 7315742765)) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 14227767336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982089117834) (lf 765696606900404250) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315693613) (lf 8191120065332397817882) (lf 7315693613) (lf 7315693613))) (node (node (lf 352267) (lf 100064886734902) (lf 352267) (lf 352267)) (node (lf 35737416605737) (lf 112162400469046) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632900) (lf 138002265882694) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147447) (lf 122052099571782) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 15033171979) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 9150620998433449492552) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350219) (lf 828759097586614280) (lf 122610379350219) (lf 122610379350219)) (lf 3326223)) (node (node (lf 14832345243) (lf 10469310492) (lf 14832345243) (lf 14832345243)) (node (lf 125907840311491) (lf 9150666050922397696102) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 6494019602851450667020) (lf 15504007331) (lf 15504007331)) (lf 3260743))) (node (node (node (lf 1138823) (lf 100059182202891) (lf 1138823) (lf 1138823)) (node (lf 90068884532267569981440010) (lf 16107044904) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 1130511269750145062) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192058031) (lf 7010555472807673069606) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552966797) (lf 1105978) (lf 112711552966797) (lf 112711552966797)) (node (lf 132504104607889) (lf 954873077803057210) (lf 132504104607889) (lf 132504104607889)) (node (lf 990909030104334484) (lf 6493884492663606050824) (lf 990909030104334484) (lf 990909030104334484)) (lf 2056315)) (node (node (lf 10537312403) (lf 1106026) (lf 10537312403) (lf 10537312403)) (node (lf 96111964126363120197550110) (lf 9150593979034708475980) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321741) (lf 8191210127429340741640) (lf 6510321741) (lf 6510321741)) (lf 3195163)) (node (node (lf 1564831) (lf 112160655638556) (lf 1564831) (lf 1564831)) (node (lf 8412670172896167501956) (lf 1130496974085505032) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029808136231) (lf 972854491232124940) (lf 61029808136231) (lf 61029808136231)) (lf 3391829))) (node (node (node (lf 4630683653) (lf 1080949681804935196) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 8486403088396713525292) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 138001058758704) (lf 7449731143) (lf 7449731143)) (node (lf 13577312605488510795824) (lf 828759099868315690) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1187979) (lf 1080973871060746312) (lf 1187979) (lf 1187979)) (node (lf 1515669) (lf 16107044922) (lf 1515669) (lf 1515669)) (node (lf 53332287332425) (lf 7010438362724686807048) (lf 53332287332425) (lf 53332287332425)) (lf 17249018049)) (node (node (lf 12282224791) (lf 900814488306286616) (lf 12282224791) (lf 12282224791)) (node (lf 175926223011888) (lf 1026937270387376212) (lf 175926223011888) (lf 175926223011888)) (node (lf 1826911) (lf 6124985642184786214924) (lf 1826911) (lf 1826911)) (lf 3244331)) (node (node (lf 123155906789520) (lf 819749693805658152) (lf 123155906789520) (lf 123155906789520)) (node (lf 4899528713) (lf 1130496974353940492) (lf 4899528713) (lf 4899528713)) (node (lf 8121016393) (lf 828755799856988180) (lf 8121016393) (lf 8121016393)) (lf 3408225))) (node (node (node (lf 1237127) (lf 9329000488) (lf 1237127) (lf 1237127)) (node (lf 7449468971) (lf 1080958476085968940) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461298454544) (lf 12349038672) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056439) (lf 104465953325118) (lf 2056439) (lf 2056439))) (node (node (lf 1140957193) (lf 14228185172) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 8265060189303468556360) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 828753600028393480) (lf 16711950553) (lf 16711950553)) (lf 3211529)) (node (node (lf 85232590957989897410068490) (lf 1035951066443415576) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 125359358771296) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738600517712) (lf 6125012663782550487052) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522875)) (node (node (lf 15369347235) (lf 1116998268757737512) (lf 15369347235) (lf 15369347235)) (node (lf 118760746287240) (lf 137998641971220) (lf 118760746287240) (lf 118760746287240)) (node (lf 61030076801099) (lf 972878684648833046) (lf 61030076801099) (lf 61030076801099)) (lf 3162479)))) (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 1080987063388209192) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921869) (lf 1130507970409906202) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177901) (lf 972878684917268506) (lf 16175177901) (lf 16175177901))) (node (node (lf 1400971) (lf 1008906381418037302) (lf 1400971) (lf 1400971)) (node (lf 62126769446953) (lf 9150593966940080570422) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510599237843) (lf 138004682096710) (lf 121510599237843) (lf 121510599237843)) (lf 16712130743)) (node (node (lf 10403111059) (lf 15301640203) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550600218) (lf 131954818023496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 120410684874907) (lf 7969786148149640167432) (lf 120410684874907) (lf 120410684874907)) (lf 3277077)) (node (node (lf 14832345237) (lf 7379517370382741323804) (lf 14832345237) (lf 14832345237)) (node (lf 112713432342661) (lf 16643981418) (lf 112713432342661) (lf 112713432342661)) (node (lf 13134604257418382426180) (lf 765688907164893196) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3195211))) (node (node (node (lf 1204363) (lf 112159514787864) (lf 1204363) (lf 1204363)) (node (lf 94569476931722) (lf 9150404810258172526636) (lf 94569476931722) (lf 94569476931722)) (node (lf 1062970472097464460) (lf 1130525563401519142) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131957436039342) (lf 101166210400294) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 7527046286980976582794) (lf 954868683447631936) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8855301943827497320592) (lf 13690830906) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16577716441) (lf 7453115184498247565320) (lf 16577716441) (lf 16577716441)) (lf 2056411)) (node (node (lf 117108525670533) (lf 16107044871) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691372719) (lf 125358016593996) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241755165) (lf 7969876220142187741192) (lf 6241755165) (lf 6241755165)) (lf 3375389)) (node (node (lf 14966579355) (lf 8855392004271011168284) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106405347334) (lf 1130511267736879112) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1108016365720846502) (lf 8781623033578455236620) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3178841))) (node (node (node (lf 13221568645) (lf 94567328481320) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125901) (lf 8412634126500250615852) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 1130511270421233712) (lf 16040845519) (lf 16040845519)) (node (lf 1153054011731837104) (lf 909828291207708714) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1695889) (lf 954875280517398604) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 900825485704495168) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972287513) (lf 675614716265152520) (lf 48933972287513) (lf 48933972287513)) (lf 1157561459784024256)) (node (node (lf 48929945346057) (lf 918834384642424856) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575601) (lf 14227947604) (lf 12953575601) (lf 12953575601)) (node (lf 12913153249393756454942) (lf 7010429357724455305228) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457325)) (node (node (lf 123158188490896) (lf 100059450884136) (lf 123158188490896) (lf 123158188490896)) (node (lf 48933166948361) (lf 137998105100300) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584129097) (lf 7969849205141493235732) (lf 7584129097) (lf 7584129097)) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 327691) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702699) (lf 136350985551916) (lf 11879702699) (lf 11879702699)) (node (lf 1745107) (lf 138004682702958) (lf 1745107) (lf 1745107)) (node (lf 2056419) (lf 130854232637510) (lf 2056419) (lf 2056419))) (node (node (lf 5435957257) (lf 119856096428122) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 112163608428616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762026697) (lf 747672310303211528) (lf 136903762026697) (lf 136903762026697)) (lf 3326217)) (node (node (lf 8043492070650799079562) (lf 15435874328) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1613893) (lf 9150666047623862812768) (lf 1613893) (lf 1613893)) (node (lf 15101321433) (lf 7231817308207136849932) (lf 15101321433) (lf 15101321433)) (lf 3408193)) (node (node (lf 15369347205) (lf 1080973869248479272) (lf 15369347205) (lf 15369347205)) (node (lf 58829979607107) (lf 1130488178931875862) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288176133265261609034) (lf 972859988790345750) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3309935)))) (node (node (node (node (lf 548883) (lf 3506557) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 1080989262411497512) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 137999044706330) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 7969903251635556663322) (lf 1957999) (lf 1957999))) (node (node (lf 42333143932933) (lf 12214919222) (lf 42333143932933) (lf 42333143932933)) (node (lf 91882494649641645491159056) (lf 126456051843126) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 117112149942421) (lf 138003205521488) (lf 117112149942421) (lf 117112149942421)) (lf 2039929)) (node (node (lf 14161240211) (lf 1080990363735162982) (lf 14161240211) (lf 14161240211)) (node (lf 4094124061) (lf 8412670172889455689804) (lf 4094124061) (lf 4094124061)) (node (lf 9224362949183415074970) (lf 909828288926007304) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227927)) (node (node (lf 2080595991) (lf 1116978477548388380) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 138001460928574) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 7231916387398939181068) (lf 1892455) (lf 1892455)) (lf 3391821))) (node (node (node (lf 1597587) (lf 9329000472) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 11543199788) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 138001058709546) (lf 5436465227) (lf 5436465227)) (node (lf 62129856946257) (lf 999900283486847014) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 253963) (lf 1116998270033264704) (lf 253963) (lf 253963)) (node (lf 3959873587) (lf 14630469690) (lf 3959873587) (lf 3959873587)) (node (lf 16577716375) (lf 7010429355525432049672) (lf 16577716375) (lf 16577716375)) (lf 2056429)) (node (node (lf 1237015) (lf 16643981323) (lf 1237015) (lf 1237015)) (node (lf 105565935550622) (lf 9150666036628746534988) (lf 105565935550622) (lf 105565935550622)) (node (lf 14832853149) (lf 999873890375745544) (lf 14832853149) (lf 14832853149)) (lf 3162407)) (node (node (lf 12953313437) (lf 8412724189696705167388) (lf 12953313437) (lf 12953313437)) (node (lf 48933166964805) (lf 1130522262853320712) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108016365720846502) (lf 6272586620770541846548) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359067))) (node (node (node (lf 1220741) (lf 109960491499560) (lf 1220741) (lf 1220741)) (node (lf 1062946280693907596) (lf 8412670155297269645356) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750395977) (lf 972874284790382640) (lf 53331750395977) (lf 53331750395977)) (node (lf 140753663525040) (lf 1071950177185087530) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1302663) (lf 112159515033676) (lf 1302663) (lf 1302663)) (node (lf 101717107957927) (lf 119859653066816) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769369) (lf 6272586614173472079880) (lf 66526963769369) (lf 66526963769369)) (lf 3219847)) (node (node (lf 1269787) (lf 12885426200) (lf 1269787) (lf 1269787)) (node (lf 17248559281) (lf 125358956118106) (lf 17248559281) (lf 17248559281)) (node (lf 123710025195727) (lf 666609716033650700) (lf 123710025195727) (lf 123710025195727)) (lf 3244337)) (node (node (lf 1368227) (lf 1008906378532012072) (lf 1368227) (lf 1368227)) (node (lf 5436416009) (lf 1130534357749841932) (lf 5436416009) (lf 5436416009)) (node (lf 6778593321) (lf 909808493958610964) (lf 6778593321) (lf 6778593321)) (lf 3457381))) (node (node (node (lf 79791760605869320014209030) (lf 900814488306286603) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11745452199) (lf 100062672142390) (lf 11745452199) (lf 11745452199)) (node (lf 1794259) (lf 138001460625470) (lf 1794259) (lf 1794259)) (node (lf 1859763) (lf 1071975470918910040) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 14630838362) (lf 11879456909) (lf 11879456909)) (node (lf 12953526455) (lf 119860189937736) (lf 12953526455) (lf 12953526455)) (node (lf 52233044189211) (lf 6494019600652427411464) (lf 52233044189211) (lf 52233044189211)) (lf 3260685)) (node (node (lf 1286173) (lf 774704900767809564) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 9150621013826612281444) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 6272640659568023879692) (lf 1859683) (lf 1859683)) (lf 3522881)) (node (node (lf 56628540153895) (lf 1008918473160097832) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 138001058545686) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194667) (lf 7453232287984164061210) (lf 7584194667) (lf 7584194667)) (lf 3359091)))) (node (node (node (node (lf 1138821) (lf 85771235328024) (lf 1138821) (lf 1138821)) (node (lf 58827831861283) (lf 1117019159478976552) (lf 58827831861283) (lf 58827831861283)) (node (lf 130305886871749) (lf 1130496976098770982) (lf 130305886871749) (lf 130305886871749)) (node (lf 110620845065368920025317422) (lf 765703200816054310) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81000834017446539126980612) (lf 112159514787898) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132504104607919) (lf 900825483422728250) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510330671253) (lf 5460866824533992112136) (lf 121510330671253) (lf 121510330671253)) (lf 140754200477880)) (node (node (lf 10182728842672787832836) (lf 15435874315) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1564735) (lf 116561923440716) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 855758700689211400) (lf 6241869909) (lf 6241869909)) (lf 3408153)) (node (node (lf 6375596055) (lf 109961632350236) (lf 6375596055) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 1130484879457419272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808365639) (lf 101164465651724) (lf 61029808365639) (lf 61029808365639)) (lf 3211601))) (node (node (node (lf 1409359877) (lf 918820095219302428) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 9150449846254446313516) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302214727) (lf 1130514568553513002) (lf 5302214727) (lf 5302214727)) (node (lf 62129856716849) (lf 91264834388006) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385055) (lf 954873077803057163) (lf 385055) (lf 385055)) (node (lf 12282388643) (lf 1080990361923141690) (lf 12282388643) (lf 12282388643)) (node (lf 135254427451542) (lf 7969660047360073564168) (lf 135254427451542) (lf 135254427451542)) (lf 1941725)) (node (node (lf 10256524826167014998022) (lf 119852807553048) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1581121) (lf 119860995244116) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 972852292208951304) (lf 14832804045) (lf 14832804045)) (lf 3309863)) (node (node (lf 15100780689) (lf 126454307012636) (lf 15100780689) (lf 15100780689)) (node (lf 5436416071) (lf 1130485979237498892) (lf 5436416071) (lf 5436416071)) (node (lf 6913040425) (lf 747678906701889556) (lf 6913040425) (lf 6913040425)) (lf 3277151))) (node (node (node (lf 188423) (lf 125353654517800) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 123156845821996) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298487368) (lf 138001461477438) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1007699) (lf 7969876242132420296752) (lf 1007699) (lf 1007699))) (node (node (lf 1695903) (lf 1035944471588290644) (lf 1695903) (lf 1695903)) (node (lf 101717107859607) (lf 12885770304) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 7453178234893030866952) (lf 15101272277) (lf 15101272277)) (lf 3482023)) (node (node (lf 50031738724379) (lf 1035944469373550616) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 1080983764853407834) (lf 5033730115) (lf 5033730115)) (node (lf 14967070879) (lf 5682272791614206427148) (lf 14967070879) (lf 14967070879)) (lf 3408183)) (node (node (lf 11476983971) (lf 109955995090984) (lf 11476983971) (lf 11476983971)) (node (lf 118760746287240) (lf 1130496974890811412) (lf 118760746287240) (lf 118760746287240)) (node (lf 8120770601) (lf 8191048005539336503318) (lf 8120770601) (lf 8120770601)) (lf 3359083))) (node (node (node (lf 900799099506311300) (lf 1080958477897957420) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452263) (lf 900819988146356278) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 138001863278660) (lf 14698569875) (lf 14698569875)) (node (lf 958565) (lf 7969903274725300846660) (lf 958565) (lf 958565))) (node (node (lf 1204243) (lf 123154631311456) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 8855464086054305038408) (lf 136352328261814) (lf 136352328261814)) (node (lf 50033349713947) (lf 765686708141637640) (lf 50033349713947) (lf 50033349713947)) (lf 3211535)) (node (node (lf 10478164998020038606868) (lf 918820090991149084) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 112713432342723) (lf 131956697071716) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504023779) (lf 7231871351402665394188) (lf 15504023779) (lf 15504023779)) (lf 3342661)) (node (node (lf 88859811120685952352403462) (lf 981901273039798312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 137998776270870) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194661) (lf 7010528444612839030810) (lf 7584194661) (lf 7584194661)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p31795 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x321a7ecc80b0de53ce679c82929faf0b2c79f4fd5980a169c6094fd381e230b274ec6650d663a743fb4f518cca3d443e94fd180a602a27e7c80b0e893e2e7c5873a9f9b30ac5d98fb301da3b827e5c6fd10121bc27e4c05501593f1e045804901513f16033807d1f871ae4024804b03253f062218447190d3e463c586dd818a1b7438346db8e6e1cfc36986db0dca1e247c84fbf8db22d6e38080c4957f3e3413086af1f1e302461e8c41174e111c31f8b5b157e05847dec0c50dfa1c0436986d90dca1e147c8cf9100e93eee06283ab0e023ee63fe87849f6f01840318c289707021c13086af1f6e10f431f8b8316b62afc10d82930ea61b4c37e8737018a3ecc0b08c049f6f30b46448fb3088e1cfc36d8789075d3ed67a38c6c9f67074c0fd4fb1831a07127d7c36107613eb678d82791f5700d41184fa984f208c279ec44718a12f2e0468f3c852b0a547ba8f491f0a2f2c61b4fa58e2e04f2623c0ff020a3d6c6044bcb988e24ec14a8f851eea3e945e54fa780e2000c09e4f999f3203127cdcf9b087a2ed27d2c2371f471adc35a865318d218fc5364c479f0a311a7d0c04b00f53e1613e806905b63c9214ac27d00d2075c7c281a705293dfe7bf80c49f3f1ff438b4f9d80d201ea7cbc7171f171ff43804f7f8e063b4c09e429584fa03d4029808b1efe01a449d8339067a038c19f82e71f063e2c1198f8f1f2e311c130843500d201ec5fb805f1f3a03b406286fd0da61d4c14a863f18d13e7602f84351f3709847c68bb5018a18fc7ccc705052a1d6636d87589f2f2fdc0cb8c0c9f2b3e4c60d819f17dd3e4e0cb819b18013e4600383aa9f1f02140438c089f1b03c40768bb49f1719cc79a82c89f1330240cb8bf29e6b022c0c68f349f0f20243894f379e6e1b927c2c2db04091cae3f6872a9f03086c4f24f7f83be08c27bcc34905b60cd27b8c2cb067e3df27a9c25d00c2031479d8701067e1b6419a873b059607e249dc1a7127531be0cb813c92773e041658f791276094462d8f7f177603b402e824b188a096c7b88f530672071413e818d18622fb41078f3f007e1cdc36986e500e231bc0a582dd18053e0e0c28f609f033d4c19a4f7f9ef2014c0328f7100f53df61488edf03f13dee40487369ef324ec7b18f749eef202c3934f758d6e095c7b9c08f04f23dba7b8c93b0d6e031c06580cd06720a8407a82571edf07641184f6d90121e027b5c43900c6066c7b4c0c50e021b643c283a89ecf1c9c7b2c80b0dfd3d8e0d38273069e0ce249dc93b18dd3d863578f5f811a05c27aec0cb05513d6e0d68f1a9eb3041c0a44f578e321fb439e4f55827a01c4797c71310121b9249dcbd701b224ea5ebcf4505ee250e0d3833892773d1416d8c3105ba300c7978f49188a03341398c5b046e2f5c163805317da01ec5dd814b041e24ec10d89429e63202c3854f2f834e3d5463782f71e620cf44e680cd1e5d3d560d38339139a033406c8f2f84fa09cc6188f2f18b53d4e1a58c6e9ea3206c3fb4f49811e3d22764c0911d913d3e36d873e8fc320443f04f4d85ba05227a5c73f018a1b6c3824f3d8d5e3cf27a4c27904593d1e16e8f4586960cd27a1c021006a07ca7a0c08d1e7902f605f80bd1e7f074c0fc4f3d821e05d279dc2911e7303143a98f3790121bf279ac05101513cce2228c8e9e63035c06c833c9e5f083c5dd8f2d809a01ea795c0cb1e53033419e4f2780d209f4792c1d704093c8e17c869e9e4301a413e87f383ae081a36fc6df0fe53c7635c86711e393c7e07c807a9e3b0e442504f1b8d5e0cde0468174866b0cdc06e83349e330a0431980df0671201e1c586e18a7e12820f1c4e30d4107860f081e30cf51a6624487ab0d321b844034f178a5215a23b6c76d06893c5605184329e27057c0bf4ef59dea1d82788c2b905913c3e34782f90d413c3634786c705f61a82785c6c30d393c26765803a8dc71b8c3b64f0788de138c7814f0588de1504781c13109453c0633e86989dff14d436047f98ff2199277ec7310f5320143d447b78f6e206c3974efb822a19ea77cc05703e53bde40d87b69deb206c3ff4ef381fa0aa2778c2a7053e038a114c27904513bbe13b822a9ddb13b4362869c9dd7200c40287c89dd3165435f84a09dcf008401b839e9dcb019407d807a962f27d458e85d5162d3b8e7718d3f077e34d2771c3d3078634ca770c2931dbf1cdc40487529dbb032c06785609db7033c76cc0df038d3b5e03280f900f93b563c38ed38fda1c62768c1a90ac13b3e06a80db00753b3635987d5100a204a765c1db03ba19ea764c44b080d3b1e07c81a503893b1622780e29d8714ec2174465886e1192760c0f9034a071a75fc0f91d7b019403d4ebb81f201941ed807c8f7720243dd4eb9820e04d20e7c53b086507260e780cb03913ade30a86c09d6b019407d807e9d671184758c7811d5f20243ce44c1898219ac25d4ead976613f45dc4eab835207140e386cd0ada1b02754c47908f63a92753c6b30686203c408876e9d4b07c40f4803a9d471a1c26b86989d4319c474fc5430d81140628086b30f6e3a7640d880c9d371aac29086091d3308f474bc6b30e9e1fd440a4e958c2a3a4e29d86c09d2319e409682c89d1f19d433585b30b5a09fc1024e8d8cfa1a1c34c4e8b88e611d401d4e898d5a0adc190831306152c9e22c845d164d) (ReplayFast.packedGroup 6 0x41125f1c14b17c5411604d807320873f9c37a5041820a04f281fc307044140e607e90389e4b01a4792503d835a40ee1398338a073068c78d8029006a2f2c04686730cce3d8c17a8271040e038c81a82b0a06f021c11050358c4a2b7e35a86b70c9925c618c87a7850e0d1a0b8c6dd011a288c16a86af0ce619bc35b8ac5034605c478d8183006a008416487ff05f22b7c4b88b8f062601bc585903514d207cc14383470ede20443d385950cfa1abc5b0836f07222d3c236851f09a2121a81ac1ed0baa2dea819c26f04611d8e4088762a06301940258f1ea05f0bdc177502d8f4640a63b586fa8df31d243e086f897b703dc12882a88dbb1b748148bda9fa3022c07b82511fa140ae7b18c0a8dbb303436e901b97462fbe0268ebe8dbb406c16a8a230dba25c23b8c8030ee11b7602e811b0d72052c037806d02a22fbc60c82dd034a0b7c6078c0504d2083c60580fd039a07142b781931836305c045825100a6068421d82b3055202b431a826f0812118c7c786dd0f45406e08d87ff05a9249e0ef827704611ffe33982f705911d761388204897b1acc4008811101d0b5654c902b097a249c371901b0d6e0b545ed8bcb03463c6c7c18bd9006a2ef41678be317ba0d4c102827717c21d745ef42d5897a24ac49386e32036288c35782d51796068c78d8f8302e200d401081bd00f625c43ff83531756052c5fb47ff8ffe2e8410a8bf49727095c0f947ff8d6e052c1678b9d17522e941028277174e1d7612b823714d10b5681586b90ce20b545a7902d09450b5625e8ac50dc6406c8158c0d12e20d4c6058b93056e249c51186b9023a270417e819303822e3c0298b6d0d0e3a8c7f787ff1746206c107814b0eba0b52816c9712056288c35c8671094e1384585806f00b63afc5d14f37818a3cdc039502b8d5e40a480ec08d203940a61638c0ca04f032c06b8fa08d3319f423684d10a3e1a62792c2711e493bae7758568a0030d2419a44bd897a2b127d6c67320011ee67d68c208ec320443dc44bd897a2b7c495876112e240a41a5902317ca409c0a5804d175940a6814834b181d40a6357901d8212060c0b947618ce6407462f44bd8d4e0c4c54c82b7061a1d8440d87c50f4a0cfc19a8c5f204604dc6078b970d5e199c33882ff2052151c5b084bd09c613a426284e7169e2c2c5b6846d0a3e121c1e5856aa05302343578c79035e05d4010810917ca25c4813c14b1d7e2eb23b6c76110361db2401c8051005409638280c4a047303c5e58bf897ef2fdc810cbcb1819407e40887a6a03b0b247ad8c0c8dc70cfc3718ac4958718fc561501b8dc62a8280cc34918191b8e54c832115bd0d0e1a186e30ec1404e0469012a02f07641175015835a0cf2809c22f045a00d406e8f1aa023068c7c14bcb83562f2a806c08d0d5e4032807c08d0d5e00f401f8bcd17ca4036084818902e5402e07a8f348e171c2c40586e6a0033d6c1644fa3981217ac60a46d3a00224ec36982831f45400636982830502402c4e68c23041e40045d54ead9d5a2e8a805c281034e0cf417382830cce19c4804c4c3200f1ad435b844f1f11401612d825d183d3d4e2278560988f017c6218c47033e050a369c2830da63d4c7d6500383620b7419e4fc781e63f1a7adc1091eb540060268ffd80ca1ad435b807b019e3e2632b862e9e9b019c0d88f4c8da71b4c7a9c28117ad3b8631586330c6a10d47cc46d78502097403081d31ea610d4319862f0b2e18d47708fb28da71b5c0ca86d300ca3e2478d8ff380423c7a7c4c1951d7e3f0c1a58f4781f20712369ca690dae02dc05a893b1e923d1c5eb80d301c23fcc7c48ba7041e1b4a7f9c5eb1fe6083c4e64ff3832a1abc5d08bb3032e101c5d180371e351b5e14186d68e8720243a14f8183a63d4c7c08a228daf3eb436b893a8db3023c13c822d046208cc0e88f528daf3fcc0d38bd7069603340e286d7087a111c64446d786960cd41658bd704f20384069806104c21abc36b84071f1a00dc7ad8f8f018a1c0436c873b1ffa083c5d38bb11fff074c2d381fe9ffb018479f81fd0b4e30f236bc34b066a0b2c5eb827900c2098436b8bb3187e03b41078087018a3fd67c58f3e9fcb1ff439d46d786960cd41658bd704f2069c7a3826101121b5c7c18f8d1fea083c5d08ba3020a1d5236bc08900c209847fb80c50dfe1c0436b86d90e8a1c5c39d8ffd17e6311c7f281831ff53ff6044806104c2074c79f85eb041e088c11b8b9c9ff72fcc5ef8ba71ff3052c09e4ff781da03a45ce4ff59f1e018406287010db21cec79f8bf3188e3f9461f4ff380ca069c1a580f9038a01ec7e180211e353f9e3fe86e89fc301841078fe09f5b3d1c14a8fad1fa624ec35b86b50d5e2fc47f38195032e30145eb808d1e363e0c0708279006e3dd45e28653185a307c20382370c7e30ac2f58a669f5b02040428087180a307c0d68fac9fcf0a545f88fe712763fb4130834b066a0b2c3aa4ff18bd630aa7f7c0f300f53fb621e8c2c8eab017c3aa4fe781fe04147f34feb81e203127f4c81b0ec13f9e7ad8c049fcb02247c48755818a1c0436c871702851b4e7a481ad1e3604245ef8f6102ee0184130834b1f060cd45e382cb0086026c37886f30da61b5c39b875503fa0a4c30c8a689fc7012c76b4fe1807e01c27efc6730cce069c5eb82f106793f766158fdb8b4e)) (q (ReplayFast.packedGroup 6 0x89c79f8239046a17b484250db9f4e326407790a100ba436c317863520be310c87880bf03323e4c63c833d06723d8c16582e7067e31646178edf841e0a5c76f8f3ea1e318cc2cb8fa7192643f463c90f121d6323287fc2131e9543ae21b805d06c243aa87ec6330b2e10dc077808500ba099406286ff0e02202c3fe87270e8a1e148528c8d21db0174875c3c10755436e7d38c93193203540678c8d21d631e47b78c4321b643b47c950fb9e7e1cdc36d90ad9012165c3a990ad0c55436e850833907823e9c6498361086e03bc015808500ba43c41d585970c5618d486d825b18b243e61a48c6ca1b710dc06286fd0dfe2024405879d0e8a436a878cc93086e03bc042805d0f0a1ff438080c504b63d8c62c50eb9f4e32341e08361019e035421b80ef0056021402e81991ede310c13280c50dfa1bfc380880910161ff43ce87450f0a0eac2cb862b0c6a436e231840907da102c207822519062f547e4c2331f91313e02e84451f7e313a83ec0ed01ce2f22627c05d0f0a1cec1d583bb184e313c0e9820f03f53e9e7d3828104b2038406984fd0d5e41f46398c7518ee4316203835b21b941f67d3827f04ea096407080d309ee13ec27e819b0056021402e86af20fa4314201840708120d6c1b290db0b2e18a431a90e9185a31546448c7f041e03b422280410776435686a80c4a1d3066c042805d01de10ec86e80c518fa1bf41e6880921cb1e7423150db8336021486d8c2d18aa322463f820f01da1114870c3bb1f79436e0cd808500ba03bc21d90dd185231440e9820f1e95431602e86a7173232446298c2b01de10ec0e9820f018a3d2c37e86ff0e02165c404880b0ffa18a43a987450e7618d4149822703f217f411a857d210941f67d3827b01b2436a7d3d0a10d721abc35a86b720fa18bc7d38091080643142035099877631fa7d3d07d0c5e3e9c27e8c751ec6426283ecfa709fa1134872907c9f4f428435c86af0d6a1adc7d38091089a100c203862f218b00b41b290fb01c53e9e870826521e213f40cd802b010a01748628c91020a03bc21d80c50dfe1c0440587fd0e4e1d143c2816321f2324421d80d501b6033c64383c11f4e43ac11050e189fa1abc87090e9012211340168406a1e3019c01590a10d721abc35a86b721d209948788091089a100c20380e30c5e0d9487dd0e7086543c627e819b010a017464880ef0876031438087fd0f0a43c487cc6330b2e321c87bc43b21eb0174879c3c1075d43c604284fd192203bc0cd805d0876031438087fd0f0a1bfc40587450e4e019c06a80cf190e0f047d3822121d6058c877c01707513e9e02e81d10032074c1d58fa7185543ae0bb86b90d6e08cc87580a9015e015421450eb8d721adc2178bd101322aba874c4fd21c2438c86dd0db1879438682f8c3e805700ac870828121d631e2870d0eb18f22f5c63650ad8c6a0a5a7b5c02d01c500ae01580850d5e42b4048844d080e0d6c8708259050231dc7b58c72a1c31adc85680910d5e113420186b9080e0d94219802d21d142b601584fd18ea0a045eb8c62805713f4357830721c200ac013802d01b2036c11890aca1db400c63650eb860e435c62150e9a1421ad431780e321cf03dc32b50e598ea0a048018c62a1c30c1c87090d71879438e047827b046200e4357844d080d438618390daa1bf09ec62050db89fa428435c86af0d6e4364048844d0806101c01c835b06ca10cc86d90dd188209ec11850dd810a3dae07783c11ed5436e12c825f01c608c407b8c32a1b330fc86bc08f04f63dba86ac7011fce01d2869d04b1881434621e8c88a19f3de461b50cd8d5e432e1838ab6a1931c1c06250c7860e429a862cc0109fa2ff2861c437193543068358c3904ce31ea85fc2cb065942f624e84f2a177102420150b9829604fa193c20b05520b2c19f8326a16f05c485acfa3183942ce2f583f6a0d7099483550b185960812857c4470872326a856c407187d42ae7bc8c6ca1533f9c3d050a78bd62b12852c265060e005c00c816707de089a851c215078e3ef602e8fbca143199c33881a50352130a84fc4fd0aa53e963fe8fa4a13b0a2414589e8a1373f04647843f1929426635a86b70cad425e37e80c4a12b41bc12f8c38a1273e3c60481d31e9542461e08466a11f423c135826d1849423e618826918f542367b78c44a117416c62050898d5e30fc27e8b5ca0d3169c83450878b4e30b2842c2d1059a3a727a5cf4b03f5420e319866f0cce16ca840c131094d41fe0e983070466088283ec54720f1419e357906706422ada83dc6af15ad41e6333867109851d5e7f38756a0ef0c844a950758b2e18ca839d05b188941c65ed8c0aa0df099412d8c4ca01b00f401f8bc5201a2f72836c05d00820f44039506b84da3112834c3bb07553e9e2cb82069eab01747d387c10e7e07e400a80051ea93e9e02e86ed0e363e9a799c4491e653e2e7c581fca0cf1abc5465065989a0b3c5fa506384e64052394c105032e021c18382cf02c641047cf87289ecb006c0628f650da91d263e08748a0c330cc82fc08f1edd417613a8632a0b3416460e505b83b2411a82cc3071889415e3b5878aa0ab022c123822c9f973f2c06250538dfe03127b3c307018a3d9c0b1505184ea1932827c70b023d413661983071899412e0478926a09303dc1545047811e40ca822c05d01ce) (ReplayFast.packedGroup 6 0xc0c2cf863798ee168e7bc8c688b3f270402e80c50dfa20243ce87010ffa1e1404886af0782313c2d1859f0c6e2e5e231840907520d6c20246378cce1a9c35a86190c6e2c2c74e867d0d022e5c5c78b4f1ef213bc3504c4f80ba311e06287010ffa1e1487a4953833602141838c4713ca01b44a94c4784ca3ccc02e80c50e021c0c3fe87ed0f0a1da462390690652436c35a86b70ca6313c62a50db958a3ccc02e86b50d6e194c56386190c7e43cc62850699e66099402e80c50e061fb43b486b50d6e316c3298329189f2b1c14789e4988f3ccc02e80c50e061fb43b4832d05963c92453c32b0bd200ac4538c47189e03b40778c7704e63152627c02b0bd20cac4538c47172a024435780e1080e0d941ad82591e66066c042805d018a1c043fe878520d209cc86d8c4f0b4e1ee2834c02b172a01746398c2520d231c2623c0910d5e0384203836506b6100c20482590cce19bc2db8f330336021402e8307188e03140778c89193631ee8438ac0988f0964333866f0b6e066c38187ed0ed2311c1968ac1158a186487489e503ee30b2623c7030fda1da4333866f0b6e31ec61848a7914e311c801c0ed01de31dc7b18c54988f0cac01588a7172a099c799819b010a017406287010ffa1cec80190db188e3ccc042819b172a099c02e80c50e021ff43c290fd0b4e43da87ecc250f731ee461150db98e630a47c08c50a00700ac799808503360cac4538b9504ce017406287010ffa1cec80190daa1e3169c7b18c24a00702140cd826700ba031480190c4a1c331cc19c90dd8692318286dcc471911400e80189c0a18b4284641cc2519060ce2801c7010ffa1e142d390f49f4f0b2c19e4c4784ce428402e8c2d18ee074c2d3833d059607fa4e0cf6318e5229e01586670bd219bc2db832b0336021418382651f4e2b0445380ef188d229e56286670cde16dc5608619158e1ad435b86531e66017406286fd0e0620243f6879d0ed20cb4194833f0d5e229c04890a10d721adc4e08403080e038c7dfc36501ee10ca4e0c6670cde16dc5608f33019e27042d38fbf185927064e08c289f7f2b1430c90a10782119c2b181cc9f4f3e9c0778c9a9f4f30c413286670cde16dc799805d018a1c0c3f6876918f53dae7b5840698f72b0419689c183ee2792195c02b0656270482590a318712706015832b172a17a40488f330336021435789c118f6038412c827904de101c6398c25189a0d942d380ed041e43846384c7b938231ec2f44c838692308a63dc0911edd311e61685a719112e5649d8c7a93830cac0158f330336021402e8c45183e30e41358b95211a3efc4e04b958056311460f826b187a17a404886af01c2101c1ad8b9493831c5c850833d0596311c5f99003186d0cae2f480910d5e0cac0708259080e0d6c4e0904b190527062f480910d5e0cac0708407007209647d3826f045e270407680ef18a9270601586670d5e17a433785b70122101c1b284031e66066c042805d018a1bf440486e5190a1ae435a86b70866194c05389c102be2b145608619158d321602e8c31191e316c642820f00820eec03a4fa78bd20244357832b01c2101c1ad8259190730f45cad0dd18810cae2f4802b211a3e9c8258c3d209641ac04884fb09fa1abc620832b019e4312195d04b18823ccc042819b00ba41ac06287030fda1da462286b50d6e0cac3fd8653190630ca3fdd04b20d60ca419f86b50d6e1934158432ba09631041e08f33010a066c02e906b018a1c0c3f687690e021ff43c286fd10121e746228b950d4e1ad435b830521ea165c2cf85a30cca1fec3fa87e50656194c619863f171a118c2fd85f2865701a404886af0416081c16580390656101419f8409056218d4231508d81da039c0778c4118aa41545e94fa7805617a40488fa71ede42324e1c03d013d27064e189c10c3226fa846c02b1e6602140cd831f211e017406287010ffa1e1461e8c1f0b4e43d46204fa7812242320eac0c50e0a1f043f787010ffa1cec7a581fd0c46075416886391d3917b61a98c628bd300ac27e84f709f63ccc0cd8085192203bc2f485ed187e3e9c63a827d04e630ac6298f81841e3e027d3c4fd1922325435a86b7060e436c1388fa6a1b713f464a83070cde199c2db90859fba2b022f6cf33010a066c64880ef00ba096406287050f821fbc0698c9517321a9c35a86b704f2249c1378c751856194c629863f041e188456386231e720c1418085a50b4217f474e45e989fa3244077802b192a13dc27d8f3303360214850805d0bda417c61f8267018a1bfc380870310161ff43f687450e761da42f48069210a31d4851cf63052942166488c950d6a1adc18388ab01c603f47d3c65318a6320e31f8ac68bd3099c8508c2b0bd231d419e8339059608e22f4cc2b03a6099c5cc819b010a1a9c1838221044e0ca419685fd063217a484245ed8056114211cc05d1e7e083c631834918a500ae3578fa7005602442268403080e3234204835b06ca320c02083bb1932021402e80ef087208e412c827504fe0a0462c8c2f18f2083c0cc90d4847310e4077862f0c6618d42cb84631d6243b211ac0ed087e428a015cfa7192613e427f8b9b0056021402e86a7193203bc21b90db01c2096413a827f050209ec62c8c2f18f2310c10781d303323d2c06285970dfe1c04314880b0ffa18d43a2873b1e72))) (q (q (ReplayFast.packedGroup 6 0xeec64046a784ca0214850805d185a315463f81d3041e01041dd80750dca2024368873700363cfc08282cb02922ffa232c6af00564284166844b0ac2158c048840706ca0d6c2018409063e09940cc808500ba031437e870110121ff43ce878508ca31f4644859f879a118227fc0910d5e101c1b2802d08061adc13880e301ee073a232c05d065a42641d442cd859a13fc64382cd09fe167a166c31f059a11948638c8688cb0b3418f8265010a066402e80c50dfa20243ce802b06c6323c3538465190d1a9e35790a10ac2158c13f900704e23224317863507ae119a232c6af005642841b185610ac60c7c13280850332017406286ff10161d1437e88090f3a0c1c61481d3044e0fb464785a10c5218d42328c888b4301742d041d5833202140ea45e3859e221a2d0c59721fd0d8e2278c8e859b0c7c13280850332017406287010ffa1e1437f880b060e00ac2a386a7059a431c5cc850106c60ea2280c3c119210d8e3a28727010a005c00c836302c6089c1108523063a178c28042cd80561ad435b82cd172e168464a844f138309fc7c445a1863e0994042819900ba031438087fd0f0a1bfc40587450e4e42944e0827f0b420ea25cbc2cd063e0c1c5cb8c2b18a6083c4f24b97863e0994042819900ba031438087fd0f0a1bfc40587450e4e00ac85086af214a0cb4453856107520f142b78c96859b0c7c13280850332017406286fd10121e7401590a10d5e0b3413889c1192a113c31785610c6a32442b1909093830c7c13280850332017406287010ffa1e1437f880b0e8a1c9c01590a5065a2702166c02b0cde199c5cb8c95089e0b325cbc31f04ca02140cc805d018a1c043fe87850dfe202c3a287270056429419689c104ea326a4e0c05d114e0ec42cb86331935229e2278c9a865b01743fd431f833200ac042832d063e188487190af0c7343446474621987a10e4620431f8d5e112c048840706ca0d6c0168039063e0174310892721c608c4847826f018a1bf438088090ffa1b943c28c85114e18e461448a780ba0ea41d883bb0b4e309a310c6af2142112c2b085630122101c1b2835b0806102461e8c3b114e0eec3c088090f3a1184620432d865a3f04196826d0332021402e80c50e021ff43c28621209630fc61e895386c2412c453c05d18821fee1e083a88c430cb427c905b0c4206640428c2904da0174062905f01b218e604787010ffa1cec37e88090ea609b4850805d18a2083c31c8233045e00d40e881f905960b3c0a48bfa8c7309b4149863f1911188613680850332017406287010ffa1cec3c285e918563f74629820f03f600641d845e9810a017406287010ffa1e141b085e907520f0461645e986c2017406287010ffa1e142d383b08bcf03f407144f984da02140cc805d018a1c043fe8785187e307c61e85a721d63102196c02b065a32548618c45011e249c18f908f0332021402e80c50e021ff43c28c8f06c213e42d0c3c1193513e602e83a8865b4284357844f0ac2158c27c904b04fe18bc61e85a10c6a0cb43c083c710121e742338c4089f30c0c27d85a109f116961678f548b4313fc643859f886e322227fc43f0872324227dc25f04d2308227cc303089e0664042805d018a1c043fe87850e760cb461e834104f641d21a0c05d185230f4628808f04f608c410781d103f50cb6227805d21b20d841d883a90b2e0f0486f86328607113c180c66f0cce0b3613a85b30c650756082815d859e1d52015c02b06060574646832d09f2075463c82cd1f6a3e4a166cc9d0602099c223808500ba074c16685a706823d2a0eac4f9010a066418381d489f303bc64c41d5993a075462c8c9907d71ad435b863f0ca62b1a0eac1d5193a3234223826700ba031438087fd0f0a0fac03487030fda1da41388c9909f243b42cb90bf041513e613880910d5e0d6c20380cf0ff50fae64e8c8d088e017461785a7075d0cb60158303193a05746468447012202146218927185e09ac2d383eb1ee631e40cc832c87d70c0c62180ed211a09bc62c432d8122249c61781d5191a0cb47de8341841e31620eac1d519190cb6048826f1edd07561e08c9882bb00ac1818c9d1926057407680e718b22f547b18c7905a20752194c5b7060b169c55e42d184de41520aec02b06063274649815d18f23dcc62185eb05a20c0661790ab05290b4618182cd18b2083c51142cda14209cc87c833882bb00ac1818c9d02ba412c0ead0c7188505760158303193a110c042819900ba09b406286ff10161d14617815d188617ac18381d3044d05761818c2f0056327422180850332017413680c50e061fb43b484f909fe2e6c353815d18b2083c1f5863903aa0cb41948ac505a20b341a085e71d39075631c8085033209b4182830103aa16942d08e9c87d7023c1368f39065708cc80b415d811e1bfc40586d50dfa20243788303010a01741379055045a08c45ea823303a200f44e1809b07d6057400d430380560cac4538953060603bc8518c7686070cac01585e9114e254c5ca82671e66066c042805d018a1bf4380870510121ff43e0879d0f0a1fbc1818295189a31cc63b84f78c7e0c24310430380563ccc042819b065617a44538953172a099c02e80c50e021ff43c286fd10121e741818637158a2704184c09100ba1abc1e090f50c322e5a181c0850336099c27b84fb0612) (ReplayFast.packedGroup 6 0x114621c802b010a01742268c7506c211442ce90ea88a31e0c3c2880b0ffa1e3c38083f1018a103c1318bcd05a230e218fc439010a01740cc831f211e114406287010ffa1e1437f880b0e4e1bf4404879d0332033c06a83c1087200ac04290a100ba1abc1d4835b002e10140b2840902ee11842f4c563038d0c7e226819901c203541e08439010a017418f80c504ca09a486c8c1f06c20b4411683a9178a08cc3c5840f2052270a18fc05d0dfe1c0440587fd0e4e1e141d482cd833200ac042801706c2059c18390d880570b34801831f0056322218fc02b063e0b342f48b83171a0a544e04b8d9ec627025c1d0a10d6a1adc13f862f18e60ce486e86568bd300ac16685e9172a27047b186b50d6e194c6148c51041e18fc51349c180560b346394887818a1d6e7cb813e8bd30b3418f8301005631cc280c6b50d6e0eb61408f8880570c7c16685e900560eb41f5829518ed0ff600383a887d71ad435b89c0875b00ac2f4831f059a021402e83ad172a111c5c1832d0f0a1ff438080c502c2199c33785b718f50eb601585e90d5e0c7c5c68887087e0eb41dd85010122101c1b28c7e875b0c7c2f4802b059a0fac5c690a100ba18bc31986350b2e31dc6168c5507fa0ce410783ad067e1d6a5c6cc2d04ba3152443c02b0bd2428418f82cd00ba31dc14083390c5e18cc19f86350b2e0ff46168c550762083c3adc78b052e1dac3ad43fd86b60d845cc8c9087d70a0463b402b8bd21abc01590a1063e15842b182cd010a017421c83c107fa412c31c8b95052a30e462682670c7e119c3d1876b0e0e03140b083ea8c7309fc5c643fd878210e42f486af0056428418f85610ac60b34042805d0efa2e54196863902c2031444383fc8c73199c33785b70c711df61e0843900ba2e3412c828104f630e46128c4d03a6083c31b83a906b60d845cc8c748c6f1e043c488090f821e7439f846703f618d42cb86288bd30b342f4877d0c6d2e6e173833c8efb17a485086af00560c7c2b084ff059a1df4166805d063e00ac35790a10ac2158c2f4827107822e345ca8439010a0d841d487810f0a20243fe879d0e02118420783ed173603140b088a117ab03f42324b9ba096099c5e3892b01ee11925c6c4390c5e18cc31a8597171917a616685e91ec631da5c1c44700ba2e0c1ad836117323f7428083ae97331abc5cbc091080d2e0e223805d210e0ec22f4c2cd063e0c045ca90f100ba0c7c01586af214215842b182cd06022e541e08b8307fa111c333866f0b6e02142f48ac0971b0ebc758846687fb111c35786fd0e0220243fe879d0f0a11841d483af08120d6c1fe8fdc97070f04166831f06022e5422386af005642842b08563010a01741b083a90f021e1440487fd0f3a1c0423083ed158a17a60b080c504b209ac862431f859a00ac35a86b7089e2e5418f8c73191217a46288653052a18fc614820f144d17a685080e1059a438418fc2cd0056113c5ca866f0cce0c7c63b85e918aa0a5461685b70b4e2afe1078a208bd3428407082cd063e31dc19c834918d10c7e166802b089e2e5422586b50d6e0c7c2f48653157e0a5463a8c4d0bd618fc5c64abf8056113c35a86b70bd2194c1668b95063e099c1e0844b086a02140ab805d0cde199c2db8aaf0bd6221c062816115892abe02e8c5318563f741078b82910f1c043fe87850dd30f0402e86a68bd30b34015844b0bd21ba463a8f7918c51ba637482cd0056113c5ca90a7063d1ba6015844b059a1ba43becf6318e91ba621a8085059a00ac2278b95063e099c02e8161018a1c043fe878507821a9e1b083a88bd30b34015831f0896038485085e90d4e31d419c834918c51a9e015844f0cce19bc2db82cd172a038485085eb157a169c64145e9859a00ac2278b95063e099c225843501c20214850805d02c2031438087fd0f0a1cec86281d30b4e43ac0ff8fa718e90c7e015844f059a0c7c2f4904b052a30e22f4c02b089e1ad435b831f0ca60f041668b95089610d407080d502ae19bc33385b7065208b411985e902c218e656085a707d630822f4c32d010a01742f48c531856083c31f8f38865b09841358c20865301740358c33183e083c2d38abe863f0b3418f904b219e30e218fc2cd0056113c5ca844b0cde199c2db831f210a0ca419682d11ec630e2194c6b90d6e024c207842f155d0c7e166843501c20214850815f06520c7c19682d118720ce41a48c36865b416c5e343298056112c82d8c3e863f00f41b0840f013a1bd43fe878506590b3616680ef191200ac16680e701de2f4c04580ed18aa0dec18380e5214201ac357866f0cce0ca42b0846506020c7c64d85b7080630b4210856f0b4e1b441ef8aa888cb01a413880e2865300ac2258328863f0c046488c9b0bd60c7a1bdcbd305a23102194c2cd01de039c076802b114e324462a8bd305a2431c620431f8cde199c1948c2c859b00ac85086af063e0994166844b0ac21194353837b09fe3224234c6b50d6e10f44e08c8e86f70244357802b0896101c1b28c7d214215842b1835b08061024614863906023144644820f03a6010402e83cd00ea1b9437386e91012202c3fe87370efa1e840fd837b0b7211a2353c4650d5e00ac85082cd0896158418f86b50d6e111c21c8c9b0d4e09fc27f8f888d4f0244357844b080e0d941ad8037005a0c0435346d1878a)) (q (ReplayFast.packedGroup 6 0x1ad435b86571569085e042805d05a241bc06287010ffa1e1437f880b0e4e085c015904d18fd0b361688329059a13ec12e8c24859b0ca411c83c1010a017406286a721c609ec83a82cc8d4f021402e80c50e021ff439d86ff10161c9c37e88090ea61b940158c1f1872083c63d80750b2e000c002862902ce07e431a8321052d0ca61688c4d1866438c13d8c7084730b4401586af0d6a1adc11c904b06520a543298b9b0d4e06644e08b951872112c31f8c750bd62d7a353c02b05a208e48258329052a1ad435b8653173643041e0808500ba1abc06286fd0dfe202440586e50e4e1d145578ab5060e1a9c5ca4ab58056021402e86af02ce2ad4001801500ea0a241104b9b8d5e413455b4aaf8d6a1adc32986af18661da662286a78c7e2d8a194c23901c24284227832913822e6c7c94329889e08e407090a10cce19c4194833d05ce130a194c44d01c20b44042805d0d6a1adc194906f186d0ca6226823920960384168808500ba1ad435b8c391866097c61b423987820b4401581570d5e19bc33386b50d6e08e432985b7065206640cd8b95065a18fc6108c591906169c2258b590bd62aba196c6af16c50ca61688239065a038404290a100ba031419487010ffa1cec353833d12760b2c7ff87b88d4f08e419483c1042e0b44196802b0d4e1da48668c248ed3021402e80c50dfe202c39386fd10121b940158157041e31ec03a85a700062e5482c81668d4f4334626432da11e0cb449d432985a2038406a8157078208e47b786670cde16dc35a86b70ca60ca4622423981c20f0416890a100ba113c11c80bf033627046178c5906720cf4107833f05960c9c87d8c42864f038406a8231045a07441198f7c84730b446408217047240141318c208473320485080e1064e0cf41658339067e11341e082d1010a017406287010ffa1e1439d86a70ed208e46154769810a017406287010ffa1e1437f880b0f1e00ac1b090eb07ee165c770821b0ed11a9e02e86a718a5320607090a1064e0ce419f80d507820b440428f6f1901320e0709060990301746198c1f04ba083c0628c7b215a1bf227fc30713c10c9e07080d5078213fc7b7832698e30b44042805d0d6a1adc27d8c37818a0b342cb86570c5513fe22680cf01c203541e082d1010a017483780c50dfa0b3440485970f3a18ac31a84630fe610246128c75189a103c205820f1e722f347e48c70864f033c07082d1010a01746198c39183e097c10780c518f61bf42cb88090c561b943a9863500ea0a4c01e803f04662f1c79a8bde85a3428416883270b4632242d18435087e11143578c99192213fc2b045a3886a1abc21c843718fa158427f8c86864f0c9c16885a3186d318e2278c98986f0c9c63b802b0d5e432c19390d305a118e61e090a100ba1abc2b085630c712fe620788d0864f0b44138832700d200ac85086af01fa23ec07143279ec60c9a4a9c36121651da63578ab689f306646394327864e31cc168904b064e00ac3578c36864f13e4168802b010a01741e083270332065c4e08b9517f2112c63a836118c61e443fe878519010c9e168904b09f24304015808500ba031464186ff10161e3c1938c79172a112c63a836118c50c9e168904b09f24304042805d018a1c0c3f687690e021ff43c286ff10161d143938c83019e09c4034802b12a60c1c0b38017002a43b4110859704660c9a4a9d04b1886112c38087fd0f0a412c4a98c3e9903320462f4c83810a017406287030fda1efc0158552990309c403482df0416165c1d74c4f98e630de8658c3c938306640cd8c7889f313e4168904b186e317c3f9c02b219913e606782d104e201a41a982b10c4a1fca166c7010ffa1e1437f880b0e4e43ac87682cd18e90b467b182d0863f3e2c06242d185a231dc168802b0d5e2adc183908a85a313e41688c25063e00ac6278301172a31cc357866f0cce2702627c02b010a113c2258c73172a31d42d3836121d6318c613c783179f202c3c742d185a213e621a8439087a0c0464742d1863e13e4180908f05a12e36047826f01c50b4635790a1060202140cc805d018a1c043fe878508a21bfc405878f0e8a1c9c37e88090f3a15842b18c29191e07545fd84b119160f54230840905a2321c374c09108050b460158085171a103c8598bcf05a230f2228c05d0782114227cc199063e021402e844f0896423c06287010ffa1e1427c8c290dd230aa27cc0850332017406286ff10161e3c3a286fd10121bc422580e101aa00ac27c83c106c6321c61383f507e217ac0038c4e89f302140cc805d018a1bfc405878f0e8a1c9c227844b005613e46438c27171a0fc227cc0850332017406287010ffa1e1437f880b0e4e00ac27c830718ff43bc0b344f9a0e6416c27c4c7d8876323263dc05d018a1bf440486e500ea00147a54c69854a038a5c1c0fd038d0c7e18f8b8318e5318e85983f11872103c1688bcc97070c7c01586af156e0c1c5c14c4f987a0b441168bcf0466027a613c269019e035404284090816103c63e8bcf05a2015461e907f01592e360cc8085214a2e0e82d8c3c863f00ac357866f0cce0c7c18085b7170630943c58b9497070c7c180908f078210e4042805d0332031438087fd0f0a11461d483af06b60d845cc8fdd19290c7e01586af0cde199c18f8c79184a066c2288b95138316dc3c5c5a716b9) (ReplayFast.packedGroup 6 0x113463a8c7306c21da20aec27500564284357815d0c720574168802b11e2168c18048f18d721abc35b808d011602445e0842f17f230522d1d0a117a9057601586670ce2113c2d1815d0efb0fbc60b45a38056113c166843501b6035427f82752142017435786211826021c1328bcb02ea03145fd80ff02121c045f387fd02961c5c09e85a3059e30a20aec02b089e1134333867102ba30541f7cbcb098505760ae904b0056113c166843501b6035427f82752142017435783ef179605d401a80ff0212081c2cb90eb042e1e1c13287ed17e62f7c38c90b887df0574825802b089e0b3421a80cf01aa13fc13a82831812099411c82170812102c207859718222f043158055015a0a8c838415d8056113c166844d086a035427f827521421abc1f78c2b06823054134808702b90fbe015844f059a10d406a827521421abc1f78175006a08c43be82650fe709a460f477d86c202241e084ff00ba3da21f7c02b089e0b3421a84ff180a09a42ce821685a313fc13a802b21421abc1688c0f18ee02340ba80290bce00ac8118c0f0d5e0234850817502122f940a5900f02e2017421a844d18ea1df463942d189fe09d401590a10d5e0fbc1688639982e0dee04681750052179a168c4ff07de00ac85082d106f6304c0468bd486f713fc1f7830085a309d427f83ef0c5e18d4319859706f60994043802b00ba1abc21c83c1060218e416680c505a21bf438088090ffa1e743c290f708c6306c6498409011a100a27fc02b2142039c0778bd31f06305a1f7c02b089e0b34226843501b603541bd8265010e09d4850805d0d5e031438087fd0e2e0fbc2d184ff182e2f2c0ba8bff01fe0424353d0b917d5168e01590a100ba1abc6098bcb02ea2fec01a80ff02122f9c0a5813d05961d7227fc02b2142017435782d1182a2f2c0ba8bfd01fe042485c8be887df0dec04382650056113c166843500ba031437f880b0daa113406a827507de13fc61686a719210fbe043802b02e2428402e86af182630a4643817503a60fbc07f8109003600fc5f344ff8056113c166844d086a035485086af05a23054615815d979605d45fe80ff02b90dee13a802b21420dec27f904b188230242d1808d17aa1ee60158c0917962fcc357808d214205d40848bdf029600fc0b8805d089a0d04310877d87de1da61e080730e6f0ea436bcf6d0dc90cb601590a10d5e303c61c808d065913fe180837b04ea00ac06a844d089e13fc3108341059a09a4353437b81ce03bc1bd46a7811210d402e80c50e021ff43c2859d1f5d188601590a10d5e304c1968c3c89ff00ac85086af180a0cb460f4341805642843578c15187e0cb67d5817485a300ac0b883ed04710b360ce81a118022f2c60d423981120f0402e8217018a165c37e862b101218d4872421780ba02247c890ea80db30945ca86af0cde199c2db8c730b4e2d62015c02b042e1abc4b2806d1419085e01582d104720d0410b893b052a0b341968fec89f3017476f421785a2085c11c834109f210d4060802b010a1abc62a83eb185a083c36b89e10436282a27cc3fd18a91146833907a859b3cf462d423985a200ac166834108a20a5411c86af14190c9e02e820f064d0ff6620827907f911461a082cd042e4284140833d08a2096c27c82cb010a30b41738bff020a065c3aa44f9859a114412d90a106820a0419e82cb06720cfc10b808500ba083c79f873f0e6e1f0440487050ea6031414b819b0c6a318c317445186820a04166821707fb428419e82cb06720cfc02e8c41011e249c7a48231185a08cc0e8820f04ba3df21a0c21718ee1fcc10b90d306810eb67f88c308683085c61682cd00560cb6357820f14190b3610b82d118a9085e1688217086a10e421e8c8f08d21404628843d087210dc647802b0d5e30a46398c87041e438c27f86208473083c3dc4217865a0b4435a86b70472194c10b802b059a323a196c2d1042e314211cc217214208e4140833d065a0b6c630432d85a2314428090a105020cf4165808500ba113c6148c8d041e09740cd86d9018a3fd461e4239842e00ac35782392096313a11cc21709f2085c63982d10d6a1adc32b808500ba085c11c825f018a1bfc4058727065a00ac3148341060e059c00a85a118510d0610b8239065a18bc13d83d70d4d0cb6168802b010a017406a80e1089e27046148c7304d2083c06286fd0e0220243fe87530e760cb42cb862b0c6a3ce414b823320ce08b41658f3f18790cb6614805d1f660d0211cc2d118a1085e168802b0d5e19bc33386b50d6e085c3298239052a24ec2db82cd0f16308211cc2d10d6a1adc10b865300560cb48258b9b047206641668b948473085c196904b218200ac16886b50d6e194c5cd82390782021402e86af018a1bf437f880910161e743c783ad172a30e431f895311e2118c85d8c74875b085c196904b2182021402e80c50dfe202c3a287270dfa2024372802b05a21ad435b865317360f041d6830715690eb63578768865b0b4435a86b7042e194c11c802b010a01748478329018a06645ca82cd18990ca638087fd0f0a1142166c63f0659085e11c82d10d6a1adc1d682d104720fac85086af042e06644e085610ac61df210bc3c105a2021402e82cd20de031437e86ff0e02202440587fd0dca1c9c3a28785042e0ca41838c25041e0ff403a432985a2)))) (q (q (q (ReplayFast.packedGroup 6 0x21c0a5813f0e261c6440487ed0dca1c0c19480c4846b085c0ae86b50d6e08d432b8628846b085c35790a102ba006c557808d17960c240ba81090ff609ec07f84fb00ba165c55a820f046a3ecc04381d30e7e16843e086ed0e360ca45fe82cf02850ca60ae843706512ad60ae906517ea2f840a582131ea91b565fd86d517cd1fee35a86b71f1108d65ef86d517e5006e10b815d07d6085c11a8bcb0c6e057418486af011a42840ba810909f6420c13d801b18a61cf66158bfd17d2083c36ac2cf02963d5231bc02b21421abc3338671059a0dee1f78560861342847c1907c80370d8421f808909f61abc04690a102ea042407f8bcb00ba031437e86ff0e02202440587fd0dca1b5438b873b0472006c5f890b917b9006e357808d214205d408480ff179601740e9801b007e2f845ec820f059e3cfa11cc6af011a42840ba8109179630cc5ef8bf30612307a11ac21702ba00ac60a83eb06c210fc0ae802b1816097c07690a10d5e3014107908304f630240e982350ac208e42b78c1884731abc85085610ac600ac02e83c5075218dc60b423580563014107908304f630240e9843f0112097c076817100ba1abc16680c51e961bf42cb88090c521d4c3ce86350526305c10d83c108c60fb455b421782ba00ac850805d0d5e035406d80e1086a113c27f82cd042e2f2c0ba803501fe04241188363046a31446438bfb17ce02240a580c50dfa1c0440487fd0dca1c5c7f0813d216230a211ac15d01c2035435790a1042e05d401a823106c604245e5802b089e0b3406d8239040e165c11a4363a0de42546194235956a31046488c55010e08d211cc0e101aa1abc850815d042e05d401a8231021203fc5e5802b089e0b3427f843500ba13ec5ac8087018a1bf440486e5065208e46298c2b17fa0c245f4432989fe30b45ff8beb18aa0c260a58fe084730d8421a815d09f600ac22782cd09fe017407080d50d5e428410b8175006a08c45e580ff02122d6404380c50e021ff43c287fa842f00ac22782cd09fe10d406780e101aa428402e8c0b182a305c609825f011208e410b83c1018a1024205840f0b2e1bf46088bc10c56202402a80ad0c6a1e7411984671dc2158c19f81cc82bb00ac0b890a100ba1abc0ae8309181e408c5ca808d02ea403c01b810917ca052c194808704ce17ac63a840718e610d422584ff18ee31e41e0819f1e6d0ca6184832d04de30e2184c15d21421ae435786b706120ca4825827106f6229c0488403080e3efc2324329861200ac85086af06520d8c0488407182600dc0ba436382ba423c184802b02e2428402e86af06c602345e5817506f603fc084826f17a62f542f58c2b17fa2fa40e982cf0296050438c87ed0e7a3f6c0ff4bd5979630fc5f9819d0c412f4e02e8c03188a30c40ce82cf16be1c643f6873d04263cfa310c6af011a42840ba810901fe2f2c015817100ba022422185eb183e2f7c5f9814b059e04f438c87ed0e0603140738f83178d0ca60ae908f061200ac850805d0d5e0ca40488407007200dc1ad8f1b183a30147ea844707621e243e0873f206600ac02e8c0904263eca194c3090d5e4284194856102ba199c338836317960fbe2b784be86c7416c45343298cce057433785b7211e0c2401590a100ba1abc16683290122101c01b835b06ca3c6c6088c1d1faa0eec22383ab123e1e143fe870109fe0312194c6670ce20ca41f786208653057484d802b059a423c18490a100ba19cc33380ef17a62f2c1bd82f504de0d8c043832901892f4e077909b005630746028c150b4e085a1bdc6af06f5229e01590b68efb021c3aa46218056305a184c3090c4218e607080d5005605c485086af114e112c60b8c9102ea17ac01a8231188118863338309005619c43be43638cce19bc2db87690c710c2621a80db01aa057401590a100ba1abc077830906c60b34310904b20d62abc5e58175006a03fc0848c3d17f62f9c043814b018a1d7438082cb1f491886015830906c60b340ae908f17a50d8e07080d5005605c41b1844b0c4217ac6434bd381de10d407080d5214201743578aaf179605d401a80ff021208c461e8c2917f62f9c04382cf02963dfa5cdc435005605c402e8b59010e031438087fd0e2e2d7c2f58c2b17fa254c5f44b5f80ba300c5f6895318612d6621a80e101aa01740358341183e2fcc04482cf018a3e5c7fd4aaf8056304a184c0e101b603540ae802b02e242843578309179605d401a8109046241ac1d682070b2e2abc2258a0b156b0f04077843501c2035402e821706822ff45f48087007e052c79b4aaf82ba23c418443ad81c2035435790a102ea00d4118810901fe2f2c01581710ce6199c17a88f108960eb4505c19d18062ff4493c5eb17e50eb683580ef086a00ac0b8805d124e1da404380c50e021ff438b83ad00ba169c6018bed12a70b3c7fc49278cce19bc2db80ef086a085c61585a38b462ff2478cbcb20f11da662285a7183d18e660f8bf30b470b3c54b430981de10d4015817100ba307413685a320963e3c7d1844b059a031437e870110121ff43ce87850611168e0158c1d02e2416c7d1844b05a300ac60e8c050b4e199c33785b704da03bc21a805d059a247c623415d80564284357827509fe05746078c77011a05d401485e70056408c60786af011a42840ba810917ca052c807805d086a) (ReplayFast.packedGroup 6 0x3d840bb801b1eb62f2c0ae80b9016a2f7c11c8bf3007e052c82741d18fda1c3a061c01b17960a047ef40bd82ba02e405a80bf003600ac850805d180a302c10780bd011e3d2413c823104660ce419e81d11ee102f6107802b182a02e405a80bf003642844538c0905020ce419e833f059613e405e86350e7e18ac3e085970f12305c8758c128173006c05c84ff01860cb410bc4690529030e05c809121421abc0618175006e101c0708328818702e40ae801b005601743378667180a304c605820f04ba085c49d85b7088e169c84988630db102e627f801b05a2428413e833d05ce0ce482580690d5e0c240618341011a3d847ad8177065a0a547c181bd1eea038c1ad80b904b61b4c5ef83fd0f720a140a5893e817302e4015817117c230cc5e48c5118aa00fc0a58219078241121adcbf504b62fca1a0c01b0056302412d902a8613006c16890a104fa0ce4034805d0d5e0c240468f6102ea3d6c07f81bd01c610d41ad80c5010e02241a0435b8036428413e833d05b60b2c02e87010ffa1c5c1ad8be302790d6e00d90a104fa0cf416d802b17ed0cb67b1801a8613006c16890a104fa0cf416d802b18190b4600d86730cce0b441968bcb061240f4831834905e10cb6076801b005640aa168c01b05a209641968bcb1fbd0cb600d90a104b20ce40158c0504ba406460542d18036428435782d1011a05d401a8fa9065a057400d802b02e20174035835b127608d422384431fda187430d8c3d041e279410d8fcc86b70cb421a801b02ba1402196c2d100360ca413c832d010e022461f432d805605c40ae801b05a20ca413c8281046a24ec02e80c50dfa202437282390bd63e04615432997963f7c00d42d182ba00ac6058c15180a0b4421b8c1685a3083c0158c150112006c850805d018a1b6438088a718121ff4140873b1fae0cf20aec01b00564284339866704e60ce419e834920420bc200dc02b21420174357815d0036303c6269023011a2f2c0ba8309006a00dc07f810905a231d4203840518e6038421a844d08961024196823121822e5463c8087033e1a9c06242d18056006c8118c0f0d5e0234850817502122f940a580ff005200d40ae830902e202241688c25209630e41b185eb172a09fc1ad8329033e31e41d6c44f07d50ca602e832901890d6e21f8c728653017438087fd0e2e42c409e42d1811200ac00d9023181e1abc04690a102ea04245f2814b1ec205dc0ae8309201e31347f086e710161bcc63b8f83179a103c04e401b82ba00ac02e86af00360244168904b06c611a419480b501820b342258b99080618dc1ad836508122f2c2588c0b1826307436883a9182e1e04757863886531abc048802b2142199c3388329075a304a194c6af0122428433386710b420ca427b46a780ba1bf438088090ffa1e7438b86390d4e2ffa31cc3c10c4318fc23144f78056017427b45a1805601745e584f798163e3c60e80ed088e031437e87010e0a20243fe87c10f3a1e143f7802b183a111c60580ed09ee305a234c44d07d50b4600d815d0056017416880b501820b342258b990c6e0d6c1b28bcb096230446058c13180a1b44020820f0e6e01d2168c15d09f61abc00d8091005642841688c51182630a40768bcb02ea083c08486d485a3057400d86af01224284333867105a20eb65e5832982ea00dc203844b09850b4627d82170056017460e8c0b180a3f5422380ed041e0b445cc836518220eec63d86db002207ea168c02b08960b4460b42178056428402e844d21c62e6401b83651e3630446058c13180a3e3c02083bb01da083c03a86e510121bf40628439182d006e015817100360ca482588a71796282c00d83292096229c357808d214205d408480ff02ba0c245e5906b042e01741d68bfd17d230fc0a580870b42031421a84691921168602e875a875b006c194904b114e1abc04690a102ea042407f815d06122f2c0158171046a41ac02e8089075a188406243ad805605c4825837b00ba1c043fe87170b4217ac1d645a18dfa2024372805d17da00fc0a5821500e10ca610b8aaf17960ca40ce8bfa8653057400d8217211e2abc357808d214205d4084830917960ca439e8c508653006c847815d042e2abc5e586730cce0bd419485a10c43110c86145a1a02608cc04486af011a42840ba810901fe3d840bb83091796017406286fd0e0220243fe86f10e2e2d7c2d08621201a026c1258bc48c43022402e80c50e021ff439d86fd10121d4c3788233005605c410782931e7618648338f4b03fa0fb400282cf013e092c5df45a180ba2fd45f0895318410ca6357808d214205d408480ff179618845e94217803605740158171042e412c4538bcb0612282c83588a70d5e02348508175021203fc5e5909b005605c402e83290112031438087fd0e2e0dec2d085eb21722fb22d0c05d075b42e45ef437b924e300a194c05d187e2ff45f480870296221a11acc53186617ac62d4217803605740158217179608d41668637075a18e211ac15d0036423c10b86af011a42840ba810901fe00d43338bcb061219c411a837b003605744788216846b03841188b9a842f199c33785b70056307460285a700562afc605401b82ba085c1f5801b042e2abc5e5863702ba085c00d8aaf011a2f2c85083090d5e05d408487fb04f603fc27d805d046a307c5f88bdd1856)) (q (ReplayFast.packedGroup 6 0x2024392407b9ec600ae03d802b011a006c35781a302ea00a40108f1f17662eb404481a31ec2060c0bb8f831796006c5d48ba11fee2e745cf825f00be0674021828501361bcc40586ff04322ed2142c01b046608dc8098ba680f701ec034802b1796023435786730cce068c0ba80350eba0bbc1a99038817f00dc1d2407b8d5e00ac04681a302ea008401480fd179619cc33382f5003602fc03d8bac817f1abc04681a302ea00840148f6103063e0c0ab82d5179619cc05f82c8846b006c5d540bf81fa0d4c03d845100361ae435b8ba517662e8416783ed085e2a1a015c0bf0056006c14a8ba2817f02fc5f782350056412c00d8303050a2eaa181c01b17522ecc35a86b71776194c181428583ae09fc03486670ce2081416f9008846b00ac11a8285052a006c5d990c717750a16015801b20960a545d342358056006c11a8295176508d60158235052a0a12168c1a501c50a56034804d1e3d0a16183828504e22f6c00d835317550a1600d8bb501fa1ae435786b7173a10bc207889f155a3ab40d4844f08c908d6015904b00362e9c026801b20962e9c07e8f9c82e3075c0f940c5803602e45d640c3877e3eea015c02b0036406a015c02b017f006c5f78bac80fb0194026807e80570b440158171018606a411a8295050a110c35a86b70ca613ec0cc8085003602fc5d28fd3185a019407c863f038a07347e1856300fa0ecc23387a30ed61c1c4978218817f02140cc802b09f605c406186b50d6e194c11a81a9052a0a1405f80610886006c7c68bb5018a18fc38087fd0f0a0c1407a801b176a018422181a9176207341b085a7075615bc1de8bb6860b006c5da86b90d6e2e74217840f167102fe07c8065017d08d60cc8085067e0a5411a828517de023c00d8ba500c20cac7cd42358d6a0a5435b8653046a2fbc181c01b174e2ed418385eb15850b4600d82d08187006c06182d197de2eca061c02b02e2006c357829501862e94617806509fa23d405e82d081870a5403082d1042e030a168c443050a13ec0cc808517de006c7568bb91fee031438187ed0f7e154a14ac01b17de2eea142c01b17de2ea211ac235209a2b120b8d0d702e108e600d8bef174d05c6015801b02e22ecc61f8307042e30fc62986b704ae2f4411b8a3684431c0c062417180562fbc0b84219886e3faa10bc04900ca3fba0b8c4fb0332021400d8ba5176a2e9c5d4806101e210dc18381d3018a1bfc40587270e8a08841198237173a022c029900b01ea2e7c054810302ee058a015c02b003602e45d1415d8196035c79640b9809a3b92036c0610e5100ae01580df060202e463a8b9500da17ac82d8c3880db037c180806d09fa06a463c40b98cce00ac06f83010cde16dc33980b9185632547ee81a505ea168a05cc02b035200ac06f83010172416c0ae8c428187199c33785b700361abc5d28bbb17623ab43c5402ba0b619bc333802b018608640cc8c75184a30e45ca85eb0b6e31cc03685a702c22af2061c0c3181e0c0c16640c38606270205fc239038900ae06180bf0432199c00d866f0b6e00ac5d68c75184a31cc5ca806501f6169c2f5828500d900ae33380bf0cde16dc06182190ce600ac17a830702e230ac5fe8c951fba0b3c53a4171818602fc10c86730cce00ac17a830702e2199c33785b7042e30c42f586e318460d4c5504217859e2fec601837b060905c6333866f0b6e29dc53a85eb1862167464740c3817e19cc333802b05ea30e460f8bf3059e19bc3338c3d0b6e1da454b40bf8056199c3388303098500ae01580bf0432030c033821702e23b1a10bc0670ce6199c10b4285957a057c4de82399f8601ea05cc307214e02e464e4219a16a1b72061c01b0cde199c5d28bad17662eec18385eb0b6e0c145d840bf860203f4033801b0ce6199c338844f017e2e8c25c80c3042f0d4c1768ff3029102fe22780fd0036199c3388217017e2ee425c80c306a631b210bc0fd0036199c3388bb3097217b4061c1cd1d8e13947e240bf886a00ac0338f8f09fa030c40587bd017e153c2b18ec102e33f0c78f40c389fa10d4033878f017e02e463b8c7306c20fc420780bd179902fe27e801b0d5e432c5d640b989fa4332015c06700563e3c00d8ba7187e307c03080b9188a110c05f8c3f188a110c60f80610e021ff43c280c2817f031405f8c4082bb19bc3338c3d0b6e1da484440c3987a0d843b483b08173019c1808c3f188210dc60f806100362e9c0158f8f089e02e406280bf81d62f1c05ec0491fdd02e661f8c3d06c2302462184fd086e006c5d38f8f0dfe202c3c783f10816103c61d8bc7009e3fba015c02b04ca098c612402b8fe630e200dc01b1ec602e40158217003502e600d802b214209f419e82db1f5a006c01590a104fa0cf4173904b01723e544538f63075900ae00d90a10d5e02f4048802b179605d401b840701c23f7a015c0bd0122057405c80b5017e006c01590a10d5e301460580c3181209e419c833d04620cfc1658039064e101a061c15d0056302c602820f017a304c05c80c1016a02fc00d805d018624ec7ea8fb30db60f0460b40c3817202d405f801b21420a042268339067a18bc19f82cb0c6a13e205ec01b21421abc05e808d02ea00d47d480bd2142057400d802b02e2030c49d82351f063dd436982190bd608dc5e842198d5e0234850817501fe) (ReplayFast.packedGroup 6 0x89a606c2730675302e821809a98071d6c38747d7808e1f5a13cc08f04f2038a385c3cf090a1c2c0394c01820204146a2470b8e160482443c05f110d2ffe02d803a97fb1614159c6930cf50aae15980cd05552fee0c786c097f314e45d24bf78a7212825fac6c30d3d2fce23b851297e304240b64bed89422fae33a859497d311c42504be78d861b021d3c60b0cad0e761ce8025074d2f9602a842117c70d941cf4be18e9e1c3a5efc6c50d812e9e2fc8ba68e770e5c25345f18bfa1c1439d85f097bb1a542614bd98d2a0bba5eac46f09492f4e3668574979b1c0c3a285f2979719d42ca805b06ce0e7a5e4c46f09452f1636486c097831ccc3874bbf87223ba25ddc7a909112ee636586c08f931f1c3e4901f176f200c24486591e012ed61cb9080825f04bc2534bb38b06160401d4bab8a522eaa5d8c4710a210a7614e8c688ee31dc41a241b9837e06e40714baf90063a325d6c28b047d2e9e0448087174d2eae0428083063606025d4c8031e012e9e2bd85f2974b1b343604ba384f240525d0c0610f123ee47a78b5b002207ea5cfc08908861dda5cec08b01ea038a5cdc5350a2d2e5602a80aa96bf1ba45cb8365039d2d665af819716b12d7e5af8ddd033e384a5afc19d033206846ef4b59833606646f44b399fb21e0a561c3ab0dae01d255fc05f08823b540a14abd808203b410a83d100e92ade02083bb07561b5c0394ab5809202aa557c55d08ee1442556c1ab021e05b2550c615086129de08a816c94eb06ac0a44a0b833a0b3c09e49c38212068c0c1816c938307cc15d82c8937b03ac0228413013d254e0d2834f039924fe0d381cc9277162433d492f8116064a493c5410d8123d682b83a891e3021c1328f66914f094480548638f660e7a40dc3570d81206601e83cd082601cc40bd043013920560d981489027008475e4811803e3af20d8c1b104e60d2416e8332901f09d415442d180ce0b423a3c7471f3e0ca2406c0dd0389202e1338b5a901314fc3604807860e06640b147f7836a1fda402c4e108de201a3fec35d07511fee02d839e8ff31ecc1d142e98a561aca171c2e905c619ea3fbc2811d891f7e3ef811e8feb104c04e47f38c223b0a3f8c0cd01960ce23f7c2550d811fb67f487048fcf00e41d047e59d9607ca3efcf870e111f763bb90e48faf121409047d59fce01d23dec7bd02911f3e0268ebc8f9b0d741d547c385020ce23e0cfe50f411efe766858e8f7b044416447b98dea1c3408f47b58d661d9c1a247b386d20d9c33d47b180a6095421380ac8d4b1b0c35247ab80963af2228c2c708a10bce34a82ec85d70bac33682f28f4701847a5431f80c20c7a36dc0630db51e6e043903e8b3f03bc2cf41d584d20752220c4411f5d1e5e04190448f2b10e4876478f8106270a03ac05d00e901c602e807080e70174039407780ba01da2f8c6a90be117ce35485f28bdf1aa42f745038d56140a2c7c67f0b1d058e042816283f301840fc409f8106027a111c08704450596042816482cf02140b343ab80c60eaa04dc08301350fce04483f28753018c1d443b180c60ec21d7c063075d07fe03081fe83f701840fd41fd80c207f20a1c05f028504fe02f813e8283017c0a0413d80be04f21f8c08907e10fd604483f4813b020c04e40a181060282246c6810919122e340848a89131a042444227810e089a1fbc08907ed0c2e356830a8a0b1aac28243118d5a0c42187c6ad061d0c36356830c890f1a042434225810e08923c6c0671f411e2e40287f88e4320143904785900a1f52383c8110e0d1e0640887968e9720443a5477f8ffa1f723bcc7fd0f611c363fe870c8eef202484b476b90121f9a3b4c8090f191d9e3bc87768ebb1de43b347518ef21d4239ac7790e691c8e3bc87228eb71f3c3e6474f8f9e1eaa399c7cf0e651d163fa87e48e7f1fd43cd473d8fea1f5a332c81b0cc91cee40d87de8e6f1dac3f847298ed61f0a393c76b0f691c963b587a28e371dac3bf47198f821fba38bc7ed0f7d1c4e3f687b28d672064359470f902e1aca383c80f0d651c1640686b28e072054359470190261aca332c7f70cc91bfe082805f18dd1bf6034875c8de7150478341e38d1a078a371c08f1ddd08a6047822887ff02441ff40b1811602c2056c08b01590816034820488030244200440581221012106c069041908260348208840f01a4103420b80d2082a118c08f046108ae047822a845b023c116422f811e08ba289c6af0a25145635785148a2f1abc28b45118d5e14420a4c067029102ae04580aa8153022c05440af811602ba03fc06500fd05be046816e82db02340b64173811a05ca28cc6af0a311b761f4807a8db310e463e42cd83320b3236ac68b1e151b460268eb48d4f013c75d463980362eea31bc01b1771187600d8bb68c37006c5da45ed80362eca2d1c01b1761168600d8bae8aa7006c5d4454f80362e9a280c01b174913fe00d8ba089f7006c5cf44f980362e7227bc01b174511a600d8bac88cb184436040bd80ce02f2228ccbb02f232ba203c1a50807019c7ac43fd8fea1d3a1d6c0ed1fc10dee364865686c70d54360861103e50d6e3668e928683019c0d28148865b13a4195c68d0d390ca60cc8061059e4102193c2c71b810c262b986c0860b06a42b781c68607158423b8516852b1af41ac42858ed61e5210cc6f102eb))) (q (q (ReplayFast.packedGroup 6 0x2ede2bf8594975f165402d8be2883b182404c87030e7e10725d4c695097124ae30a80a704ad23fe1c18395007502fe01080be91f7339c71683bb1c5d23b670d8e310bd638e2475c91b0b8a21aa46ec23b107e237449948e18bb6170443248dd91ba21c42e2892091bb08ec41f88dd0d1624cc49c85db10e1237611d883f027a210446e892d10d217540f6890a91bb08ec46e85cd0bb607b442f48dd827a210411d886b11af17440f6890c91a71a2c420489b8cfa134c2948850847722ac447823b1271223e09e888d8d8e222e346869e911315e433f8e9c910b13a4350484d8d161a7a423c03104092116048808b0c2210ba420c6c70d3d20a633c82c88fdb300c2b4475d89ce1a8211dc23b113512f629d88d68477311c5db813d110a12f4414884118da21343f6823b17f223b211dc67d01a6022c0478031011a148c0af82b7062a1ab46fe8d6d1bb608ec359875d061a0b3c1028df28fdb221425e8c47176e04f4414884d056e0c5433e86ad0116007c04685f5108a148c0af86b30fda35b46ed875d046e0c3470482cf092637ca422c84118da23ea420c885097a04f4414884d125623ac10d85fd056e0c54045802f003e023c29687ed1b1205e409a8dc6905320ec0e08091011e20a42a1853711a623b447f821b07da393a41ac74f090d20a60e088dd106a223c343808b011a064c08d8c550d3223b240fc60b0d8112f6442813d175220a425e8c6d062a19f4356883b1082207c28e8ea310021c1c2fe8844897b04f4414884d097a146c292851d18aa236a25ec563062a1ab425e84c9108d12f625e85fd11c1211e18a867d0d5a02440458e8d10021c1c2fa860918f220f62a1842e9053158c18a867d0d5a316441e883b189a222c292870f0e9e1d6c41485250122022c2b585690a8e2ebc2a18537111222342368847090d2ebe2928091011602340c98515023631dc4464ba982ee158c06880c7038d211e209840b1b3904f617e8939027a211c442487b81220234235846d0a2e21ea46bc60d18b5211e1a9883f0116023c12b86130ec7211c3b1489389d612823b1c7631215211e2ed85cd10bd20fe045808f0546318a09ec13d115520ee045808d0a8204c40c948378d2212fa418c53909be2f221b1c6230e32409209ec2fd1272311c418813d106e20fc41d801f06a60d2c75f836302be211c42e483f811e034c018820501a2031c04582c710220d4c1a581c706c614c429d8893107e235c04c8c81194a083c6bb48d78122023c41e8c6f108120460638810908f03440638846906f04f462382fd127220c441b48938a360c54356867d11262ebc34385330a6214d462788d70c1221465d48700906f086c06880c7106e2ebc423c531038d20de06880c7011602341638845106e071c29c853b11c2235c08e80991a8904f662382fd127208cc5db801f06a60d2c75f813d18d20d8e0698031040a023c0468dd91be237ec6ff8cd7059e0d8a09ec83102790d8e1078850827b31f41aa86c1003e3afc1a5835301a600c410282330116023c16381f306c6164c3058c7f0332211c0ad8c8118e235246528d771ac2363407682cf029604f2638c08f011a05e404c8c711b760b3c4444c818116023c6c381791b89211e41d85db108d31fe045808f1b92392470e8d8b19f605e4107883a98fb08cc634c21b06aa1b0400f803103e6182c43385db124520fe41f815f11a1316e048808b085d2ede06980d101220cf40154baf98b62112418c1c1106231f42a18c689063034c0188205062a1ab433e860918fe20c42a08537097a0d2c5d784c90e02200c780868711352ebe048808f111e23b463788fe906331fc30483150d5a19f4045808d0326046c09884bd106220d444784d1175e1c02418c67d09921c3c380874f176d12f633e88311116237425e8ea298ff022c046851b0a56149c0c9813111b931f618a86ad0cfa022c046882f1112234c751880318f21c0428d8525032604c44674c798bfa235a63bc4cb18eb11b42444c6d812202342998c6c98e331c41a58db498e731cc0a782cf1b8531ce65b814f1b9d31c66d983071b6131be10d83ed1caa378c1678e2098db11c428b4c69811602341638192980f174443547ed8d5a023c0468311180e1fb2631c60f04ad318612b80d3018e0ac2185c6ad062a0c2a62dc15f11dd21f662d89230c0621f262dc5f70bfa21fa3b1c5d50b9a21a23afc7630ebd31662fe889298ab02440468c5388ee145a628c03d00e6410c3c74c4f91c2132447f4c4d9116132444746a18d1a1a82623c02f01a20522622c0d3018e0ab25ddcbbb0e01310e5f08486988309dc0ef8206827b41b4797813c892703f461f81d70dfa1a4c13881f305520ab4305857f0b2a0d3c15c881b0cf60b241778493031e3ae261fc271187530f602a80ac861717f410d87051fd20c2a61dc1d7040d0fde21f83610762309c1fb4c398b4e0eba443c105110d30de07e8c33834e038a618c53b083e1b02617c0fd185b06a40714c0d834e3032615c5d30b9a2c12614c5c10b8e16ec57f4c2588de3c0a610c57b0b1d307e02d87f89837103c2058d5098330c641458ea6982f03d46ab4c11807a103c04e46f9846e1be2607c3d5079a37aa37cc09b0df240da5cfc197020a058a0b0c2730551003622185eb04ce03ac207809d0de21d0c3b483f307ea003400c8b9f02c2) (ReplayFast.packedGroup 6 0x32561e38db087b30f1c1ec4c778a3e31da641c19b190530e62238c38985716ec61547f581d61fd261bc273186d30863068656903303ac40c479b84ca1e6a220c06308811e5e01e8796912714e44494c1d886e342a60ac1af1979304e0d78c949813150c6e14c058bf2308253ac10f14e91e3e073878e835b02140448c151826021c604904b180a438c60e866f0cce3c0a06dc6af02e600dc7af80df172e06b4015402d81b2019c01686af01b62e5c0348fdf00551d76362875c849f10941278f13015a008c012822b01c2100278fc5a70db53c4e06680cf045600e42004f07889e09ec0714f038b4e16dc48f4eef83ae0812460c4f109da23041bb88be9dd32ea42034ee389c21282770c36f07c13b7e138820a824712140914ed583ae0822766c6770b653b1607686da993719e41784ac386a6326a36dcac30db53aee2278eb5836a1582638c1d318e13abe1bb8c209d5b14e42514e558b9e3952751c5cf0b8617645bb4e9d961218645854e878d2615fc2d64e799cf217042ed89ec9cf327c42e28b069b9f3b8c1e38dce9cc3395458085db13d539562ee85d9143138865848373166138762dc85cf0b9a2c1a614cb0118522bf2605c03d18152ad60798ab49bdb012c75c4de392ea01bc5144dd988e2144a5f8c1af17e137162918f129b8319ec3d98db38b0e00ea6b6c6cb0ca5342e1af840b07e11b8e0ef86e29817039c605807099df069407a8fb0997b112c6e24cb98552183c1584c9b81fa07140e682a90562322e29e8bd78d92376a48cc2b918f118ae08382d9029118a631480e10c552456138820691bf01540544843810a04140cb8f648e53071c5d281c4882f149c20b41d58b4e322a00ec06700ca00740ea8d6d199d07561e381d4803b07541e3801c890f14fc253401d83aa007424345b5830a02aa243c0651b61114e28f846d090d00766d983b308a61ca40ea8cb9023620e40a58bd7003a138c4218499076601a40328cef0b3a24642ec89151b8220c42da484382960ecc00e8101023601942cb88df108632f469d843f06c220c4034806519de326c1a583b11a461e1c0ce82cf1da6050a46fc5731a15210e0a583b3003a12645eb86c0803b2f5c016801d07460e7c6ec88df108615fc6ea48df8d3615cc279484380d201946f188df023a210a6f1c59d19dd36ce1df81d49a170d5464d4cbd81b600b420f84009807300c2b54c958a1a05ba480c34906751dae3b586228eb70d1c2b5875b0ee916963088e9e8a0f19e417a44539bc60752184c19f027d07560ea830907ae39b2184c3091b9e0752184ccb903aa0c24034845302960404283834b193615bc1eb8e3f1cc23a1c1d6819f0dca3e1c09f450788a601a41eb8c951c7e398473c825d01da1692229c06708a511561458319068d0c26184835307661154232c3d107ae39ea22ac0d9019200b400e8dc1055e185430983a08613373c1a98c9b0ae20d4c03285a30612326a229c3d71bd907560328cb91a2a01947108d3500ce332c08084651a66326c032806719960d2c68f819d00d233ac1a98d0b04ba0b3c72a80f108a61d540ea808319ba0614656445380ca168c06d80d70876114c21b84551a6e34c448085610a0e36cc65e446580ca388469a85731caa14f41d984df1c3a01942d184649cab01a40328ceb00ce332c06b80c900520c140e28d3706a60d2c6858d1f1a6603c421d81d502da3372727c69505e9388603283d31a65086602382189c3b0194709cdb11a520f2c6994dd580d2372634885b29b630efc6e44cbd978a16d265cc729058e32e46d883c700ca32f26d8c3bf197301946d88dd507ae32e26d8c2c70e5301947098729078e3462394ce13078236c22a8c71d0e521542709ce6d00ca38261eb8d149bd719e433684c29bd314e409a4bd781b603640168b9917ae00aa6f1c065078e3b8a1ecc3d107b239f26efc1d30f4516960ce85a49bbb10441f84ddb8c1e1b0236ec6dd0bd931d628f8c749bb300b400e83a30c220e7a232c02d003a0e8c232839e9b9f0f5c1ec8e849b930ee46964dc78cea19a425f45b59772326a2d8c5b50cd216c239dc46f0a7e1cea6e2c50d0ac1370e30a80a708653706016801d0c1a182c1d04db381b600b46d94db586c20fc2443c197110d36ce30684009b6301941df8d149b1714942b44ac3803200145614d6d80ce01941df8cca8277182c2ca4139827604e47b24d618dca3db41d44b399672027217dc68f05f6210265dc6130d8132de34682fd108132761478346956f0d7455b4c9b81ae326606481cc992f07fc7ab814290873a7c4214c9580d20f1c1098e3e992707b41564c9180d2323e2bf85b28df31bac3c383c10752001c03946db8db607ea10cc0eb033605e427e87f504321be2646c35d076e0ea2645c26b03f51f5623087d50f41318e0248c629913037c06781cc990f033c0668632990b1084396c36507fd1be6081817902c9058e0f0820480070c1c11b872d02c6000c00a86f88e5b1cb439587490dee1e6c002809a990713f40b346f984b61be263fc197020a050a63ec0f5030a02a263cc47906da19ea638c26303fd195602c83a1074a12741f246518ca21aec32a4c69833a050a631c0f300fd31662728574989f11341b684008f6f1edc0c04c4d88de2f8e34a867a8cc311cc1d04279834e09e2241c6610906163a20ec31d0839)) (q (ReplayFast.packedGroup 6 0xaa421080dd0dba2f140e64e09877e3822851c4ab095e3b2a43ac6951e69106e0f680550116182c32886570d7a106c5f283650842113461e8c85019204c4752816b1629106e30581ed0cae1b2435e86b50ca201540458875190e02b41c38ea52136049c20d82c91e660bfa850c1270075106e20d844f035e05ac2b0509b85760af401d48518cfa1f144285099857e4262259c4b3095a19ea26cc4d9210d4266160803aa12f18cc328509584fe081a849cf190055106e227830301ba18ca20bc5270836105a848c1a91fe1423e2e48a2296ab2ca41f68b54a11b14942938b1e8837106c22b85fb16151dc619083130ee1422e34a847b058219ea844c5411d1600ec09484a2978b14f45e24ff5a10e3fe47fa4e4f9d7615840d98e4ea10f2c445a984c716e542160c886c0907b029c41e5083828e2f7273cc31306212f7e29e8bde8217042c086867a9293252471282131a0d2a862a18aa0960b39e44f78b050b922c32563c5370a212a6e54d8321158d420608884be96d328440fb8b6892c311fc289455b8ab6051c26149498422085467349478a7a2e921fcc42f16be0fe476444d989b21334268894689b3291426c894892b7258426684d112b5258657884d912c1205625f8815097141fe1f28f8f1d7921d600e8874a0fb11347b54b878b7a2e1a83dc5d30baa17344f747858bf214ac3c2507989ca0f72838c37720e10cae36284e7065530166028452a0eb2f3c3cf50738d161b14278869ca0e30dd4576506f8a82128a7bcd0211ef141b6348867b1b6716146d9506b8c1a0e2c214494189a225024b4c4d112d141a62ea8a12a0cf0e14253506580b60e84831c03903e537063488dc093ff14944ff506189c22f2282ec05b0fc941662ea89cca0ab18342194f9586ee3e546854f5988f22ff23c2c67f0d521e1252cc6070bf22962602cf59180941465aa851f16853dae0488f6aa09b149428e8b3ea08b138c5e450438a861f6a820c6c30d1e3c8a785c68d09d23c2a81fc4e90d451f6e3068be6848309043a887da98f3113463c4a618f660e82527ca4f14c140f632b80b907c139fe08d84c5091136961b88e811cfe103c6d2503984fe058a819c4d1091140ae23c8ea4a0531a047d05023851e28e27d0c3191f421aca810c44b0dd1406e22b856aa03311e433d50179d1a2a4280acf310f05403e17c8f10a01b2b4418c8a4aa0132c5402a819289ab115c26a464788b6191a803c8ff0b2940160eb85b2a0071aa45c74fff889610027fdc6a90e0d2cf62bf8f90964309fc1024b1b8d2616ca589cb211625293652686090bf62962526cb1b0bfa293258ac19301ea02b2589cb150a4e14745894b15962a148459e42b38afe0aca7dfc6a91f7d3fe626484cd09a225627facb4309a62bd24b1cb4309ae258a3e2c6870d0a2a5a2b3c67d10a1140e28e85670f8a140a7f9c54108de4202497c08d125d3de63748f7909853fc60c980f503993fbe1cb8fed86ca1002529ca530bf63fae2fe8a5494a729a43048b348c0318042fd85fd0bee294a26ac4d518053f863058be69e7f184479f4fdf82ae14127dfc6ab16c12cce3558fbe94cf1c1c3b783468c031804599860914cd29461b284048c0318043018a509eb711bc2718f5a9fbb1a4c2c3867a9fb719d43358fda96473f7428e852716453f76594852116a93f6e10085b69dd73bac7804fd78baa261a7eac60b176d3f4e348867a964b113432849b7936e149c29489a4930714bc4c149b7964a14bc4db4fcd8d2637027e4cfc9165214bc4dc4fc98a4e14a44d34fc580b6015c2534f9d8c163e72781c60f1e0526a64d4851d0a4626aa4d4cb3d0a5226a241ac6070e0d1f6641a87d8936b14b44da4f158a863c527e1cb2d0dd13f063028377188526d628f852513693efe2368c429643147c295852516413cee30283771e753ed607a80a89f671a3433d4fb19f4a3e327d7c44d0c993eb629d85749f2b3e543ec4fab8a561c0a7d4c2a90ca13e9682886569f47417432b4fa18ece25c2406c0fd101a0aa2621c681188502c602980b08f0b1e143804f9d8d8619327cdc5b10ca23a1c7924a4f8bf2293a596c0e1019e3e6a3c2c7851a15298653086070c0a2942530ca610c122cb2527c5fd0bf6293a7cdc2a91f25268e74b82409343268c7cd89a10a4e26aa7cdc5290a5e2c524d1c52b0a4a14b44d14f9780a602aa7cac74f09193e4e226865297c32f842464f918d2216b27c7c3dd009e0f927c6c44d0c653e2e14086529dd33ba42604f898bbe171c50a4f8381be0cea097c53f073204ba7c0c3210ee13df600e88ca9ef3037c0a44f73806a00dc11880e1172d3d2e06e80df1e953dc623c803a9edf17545114f6986da2e5a7b3c69109713d862738f5b8d1a12e27acc74f0fb13d561b683650b293d2e1188039172d3cfe1c68bb69e7b06ac087816e98f331e45cb4f378afe3cda79dcbe109153ce610285b09e6f1a2c2d64f3588f619ea799c47b028a2f72797c0f10fb91f1677b87c49adb11346b647e381ba07323c5c78b0fc617ca796c4f10ae91dc63b88e8c9e070a8c6b64bcd8d522f32757c27b0ca1370e33f8dc29b8b068c0e54dc38d5217e42bd8bcc8fab03bc3ea400384be000a20ec52f083923c60cc88f08247011c09146f981de1be26d8c0f900f92afe0cf8abe9a1717e47574cbd862e37124a9c0fd12a5) (q (ReplayFast.packedGroup 6 0x3b0e13a8c2e96473e8c32644318116024421843d987b22c8c6974dcd828a371a648c14505e1309684c887497e718947c84b3384fe193a563c66b0cda0462079c0f301592abe2c083890b29234628f852b11a1000e07480028f0314dc3c0495b8a3e2cca2d5c5ab0cf51f8e0da83388f032b1c28b8aaf035e038a016c1ed00591b4e06687e287f3068c19b4163a1122b92051c695203101b60f88780805b37340b184c50da63f5402d802d03d204c4251892f0cd63244745402d8da6058c2628dcd00da028c5f98fd50c16016c2bf83f9178a0e7c5d7802d206a00ac01981b9066a0a0474346d382c613146e68c2502c613146e680a30c161b4c5f983f98d922f1435783f90ae91b4e0b1806d0146182c4ad90870d922f1435781f11f863b5c01584f902c21b4c2a9495b82c601b4051860b17e61b245e286af003607c47e1895b1dae424c01585ed09f2346c31c81610bd61b4c67b4bf39fea058a11ec21b04792cb62aa8bf282c7182c0b186c900da028c7b581cf1d860e1c5968b991d3d3dae30581630d9201b40518bc50d5e3f0c01587f102c201f479ac5530da613e264cc6ad0d522b120b1c16300da373405181310326068c64c8dcd026224bc79a83971c1e028c0c9806d03460e6c0f487811d4a3a2c248810f05fe322434a856109853cd670784a71d4311d47524e0f871211cc253416380da058c5728b5316e628a4340852514de400c5c785fd1f412ed63488f3482c73734051860b176a07c40f48f7d1d4210bc3058bcb176a3dac33986770ca2383c31381629ed73dac7ea8e0e9ed707c476b84f30c3a182c5e585910cf61a447074ea18c163dac5928ea09ed72ebc2c08f6a9f27031c06881cc965342345a1852b16513dae20284011ca63b3a578c09115e13d762928a069e071abc84c8be29d6303f40e64ea19d4216041c385949d4302445cb8ea51ca7049c0b581929c1f42cc6f3c5df0b8e28824b0c16b12c12f8e23b8be283df03840f74dcd8d7a0e9c29e8bb580da03f43fa81cc949b013c76b47f581ba3d7220dc313146d05863f88160859b321c40741ef819e0aa2036c1c10d960cfc051860b0c6a01b42a086c10d5e106c11982a31eea095c0f781e70056412c11890e31ee63b5c7a58f931f6e096431c83370aa611a42d18561088e06b47fb82cd1f31106e365860b0a821b043578671037a06dc03e84f90fea154c369802b176a106a369cf490da608dc2a747f58d5e1b2c305829f1ec600ac83e864c89b301143fa406d8d96028c305806d0d8207b40db84f3149a2fbc30e855309f2136411b854f1a3707641174a4d8d5e199c33882a7053e3d8c0158f6b089612e2036c0a30c1601b415181e704ae08c413d8f0280db01b4269c60b0d96195a036c4f317de061c0c781b70a8614dc28d817720b60d4c1a78fbf09a60b2478882bd00d9134e26c90871ff22934269406d9e4a052468d8e0f1c6a394c6e68e691bce052c0364a4d862a19f4141895b149a2ac610d8e9889a7134c5584ba98ac22ea2578c3650075134e26484d28fff040409f40a381461b2c57881c10ffd2bc6305854102621b0433884a703e20e5c0f690e701591ffe05186cb0c16014c0f681bd031a064427980ad0d823a8433386730d5e1ffc16484bf06960d4c1a0802b006e3e4c5cb4417973200aa1b5c36b07fd028e20b8ff301452a9e6ea845f90ea40aa051c41718c6182c31a81ed01462f140f881e9045e153c22f86d9858e08d222fc61b0b4213ec22f861d079212145538af10436291222fc61b0b42158c0df856f015a1b6420485a306ba0ed41d48eb108bd31e613e8206814731e47f784171faa022c02981e91f523a9484d8127092211fc0b480a303993da6140863282d305a47b44fa9803a42ca63cc1ed2092028c2a180531fde105c045860b1efa426c63c85949ed3069408c4c798cd219bc2148f6918f203847d450a5a14a29ba844cac906422a72824c05303da105c7ea90af01593fbe20b860b0b0216526eac2b917c537062fe8a2298df13cc2604b23877234d2248c5370921295623d8118892311fc0b584910d073ffc28b44918a6e2b1c289840102d63b3a20dcf930dd1105e30584170d9207b4824441780aa022c20b82330922295420d41638cda0ae40b185b28837022c02a841b17ca1a0c2bf860b1baa1a44752909b08f619ec35a807b0cad1a0e20b8233070e03d461e4491882e08cc20d857f0c16015404584c509e615041cb8389093a124461e80c9019a033c07b87f10ca2195c35a822d1fde2c546e0803b213605ac087867b05661a0c2d58b23153a2b245c78b3b18de2d92591c67d1e0220047df823314a62c8c3838aa5862a0c645524a55872e0e2461e80c903d242223c0cea5213642d220bc41703da318c6e78a4a882f106c2bf860b00aa0dbc0458093098a13cc2a083970712127424881ed187a032407b86570d6a2c546e0803b213605ac33d868314de3c04400878114be29a452a8a5d07da105a6e0c03503b63702858c693213219ea20dc60b083608cc85886c92093195c7d29048a16b049c16450b1883608cc85884f318c6373c859cb0913e6172458850b1872e30f4857c0f7215b321c32850ab807e01ca853cb090b9227ca828c9dd13ca0c844f444d389a62a9a826d04d20a142965c7821b1591106e02a8c630c1607b420d80f7015a) (ReplayFast.packedGroup 6 0x23434982dd05ce16c458d862f0cea14645fa88f287e30d8421f859701a6034404683b10f123d3c19e82cb05ce31c466a84fd19e504e62cb8515012202346618cd3199a13f4222836102720fc43c88fb9076104e60488ccd011632842078cce8187165c28a809101160204047808d1272248c6238c0707ee2d6409c8ca1198a334c6668265088a0d84667806301d6030a1fbc923188e301c06a8033082e0344048808b003e023c046844118da114438b8ca51a02227418186bd0a6a0cb41d283f71a05227604780911a02022c6528033003e41cc1d1889d19f91c5e2208c6d0122022c019801f011a0c1c6518cdf0e2e41cc1d18cdb113b10ac64a88bc8e2f0234048844101aa034406383030a6e071a228c44118da0354019841701a2024400f808d0e2e0c0c35e8535065a0e94228471798da00cc00f90730746114664a889c88830354068832b0ac104e64918b93188e301c2cb808b011e023409c8cb519c6341418384410f063ddc5cf8179058e3302220c0911a7a0d8421f83ab077e350209cc597012200cc00f808f011a111409c8cdf1a020c1c22083b1075e0d741d98d2b1eb60e8a220c08d0122337c04587831eee11445cf41398b2e022c04684410f063ddc38b813919460c1c0828c828e2f11043c38717088a0674047808d213e335a09cc59708823ee4222819d00c60204046826502722d6c0758ce0980f165c048808b0102023c0468ca91a42336467d8c07198e04e46934c07812234840458ca90d1600cc00f8c0720e63bb41d18c951a3a10ac45ec4111179301e0488d21011632a406a8033082e034400f808d0606158435e853518da0cb41d28d2307ef325420788bc8273065c0828361087e13f455f844107ee1e0c3c38f77179e3b4c641816507e204fc10e821f012a025c09c4b938d16035406980310d3e1b0c3178f3892471a2c06980c70116007c047803105f60be434f86bb0d860ac45c9490b803e20fc0b848ef8d76095a451c8ef121921fe43f89230436228a477cc0712592316472890d012200cc00f88d9074a0ddc1f68d2a90bf00cc00f8c6d0a6a0e941f0451590be145449c4891860e347a2f1c0d301a20b6c19e4515811a33740478cff012234c42d180d501a60344345851505f204f40698031040a33ac0468cdd011e33fc068802f02920ccc6658d1f060e178a42fc8c521ca242c42f85bf0b7a3c2c42b485f91de034c018885f040e33ac0fb82f91121242e48585bf0b7221a2485c90b0b8a217a872c90d0b7e21aa69bc033003e12f41f290e507c123be0468cdd011e33fc0488d310b46035406980d121fa145634f86bd0d8a1b0c31783030a2a34e469b85eb11dd43f606a80d300621a3c319820d21f734e42cd8cea918b246c43289090bae17444628f0b122d43e6308859497cf183c5f345118d5217ec297870682db00dc23e8b9b02da144287bc31d0a521c1a87ac5550ae9050608081408daf1b5c7fc477b9eda1dea759ceb31ff12ce60758ff9081e2ce2879c19d0ffd3e660778f98a1e32d0426b895e92cf13242688966a1df38a432650ed8c4e193a7f7c0471fdd43a634982f4a1cf086c188508186423b0e35683131d4d397e8408814847b0c5411e47e780461f9a720c0f9038d38fe1e68e5e984b309401d4e29889e3b0a006ce3f1c8238a40068d80a1cb0e9427583a0a17f03b410a8645217d05be298853d02dd03ce02480f2a1c7105c1b2802aa1c320c429c84df00b2128286fc541094d3b8e2378ee29e3f111c78f50dd81ce01d286dc27b04610b4e34481f705a50d0e744832106853a0e29f84a89c871a0429687069c7b3a0c71e85991c853a0e2ce859b1d0543662eb8b7c908f211c07150d780660e8286ac03d0135434e082813ea1a304140b250cf889614343964d379a6e13f469850cd88961cb2865c3690741431e01e8072a183008486050c5856e0c320b6c1af02d9430e04380851ad1430601b83a0a17f096c14b50bb8e361bea85cc1df04ee0812813c107204e05227f8c1a51fe142de0b890b585720bdc02b82c88f47004c00c87a2a07f1a3481f50b385f22fd2857c5850b65424e0988f10a11b19d4289851706da3ffa844c6af0a6e2f9a1ffc44b07fd421e17b8f10a0fb148c18b8706a0d70adc294831703020c843978fe906193bfe3578efea0b73b2425c4ec580b62bc23c9c06b12911d2612e8ec4850b068c0b640a186c210fc0318089032e432482982851f9e3f641f8903702be0282221c60d0c2a0aaa1fac0f10c4100362f582610886103c0068237000e00141f982230e921e4a006c40f046e17ac13080f10886003404f86f10e861da4112815f07e9412602e90d4a057067c3ff4c8d888a323280cc43919193fe621f836107513fde0878c128e1700fc385435186a21b020a1c19f02853fbe1ae83b7090a0de26ecc5331bb13f0e07680749f6f0e4409d4eeb8a4a132477542d3856e0c841694fa98c163e8e1c88bb69eff06d419e4f2d8a763cb237cc4390df1394e29b8e529543029c55049b58a7e41aa4d4c9b513512cb62988b2c92c314dc4b04be98a662fa209cc05f027131ce02f8f7e8be3052c639442d8d5217c2215c42d0d7e10aa7ccc3cd008201ca443c085110d20d633f883485430a8414d80e29dcf016477381348097012c03f4f6b80b20e7a77ec52308da04742448efd1979)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19f406982ad064e2174433886910a6213c10d88e10bb20c5442b8f3f10b20fb474d85210c7a10b2193c00d011e176c43f8cf9042a391a192c00d107e07b43b1432381a2031c048802f003e02346368323038e071409a85310a2e19e4843813d05910c8e29b8c54843f1834326421d85fa234a0acc6af0a621b02061c6151d3d025e33686770b5902063018c18804f0f1c232400d801a020404b802701861a3c06980c70116023c85982f9056223bc34f40c390e2009c347809701aa034c063801f00620aa485982f90f2607cc103862f1d0d009e04b8027018604de06880c70389030e16380d1018e073429e892e804f009c06880d5018e034c42380971116034c06386c305621e4c438409785f6223a040c8a5010221ac04b883f11ae24b204bc03101a604dc103800d10d6084c49280810186025c0e08903042a007c04788810bfa086c18a82f7210e05c461a81311d0e23942928158826f00344358213124a0204061808f026e20fc440821b05ee386a09bc86b026e24b434985d1191e2432061c05d01aa034c0688027018e0244045808f011a211c623813d1c6235ec6f98e2f1c363784073803d087e0d8410f821d1085020645b809710d6249400682150426017406980c70122022c040808f00620c0c45280c30552220410d8e191c9a392c6c38e49040e0f1c21f836101ce0c9419185971f75030e00d80d3018e030c1588cb9178a3e4a181c0d301a20ce2061c08b011e095c309860f1145025e452884910d6249400682150426006c069801f011e00c404b8207040a030c7438303064e220410d82f70926391a193c0d501a620fc317430383da034c063808f011a0aa4440821b1c8e37ec1638c8082b3185c356892502b224b42ee88c90e063cfc36f864711b10566356883f15622202061c86b124a003410a806b121a19fc2eb85d10bf223244968d371206027c48588b6813f14a418b86ad14cd025e424800d012e030c0ac809f0116023c0468df11aee05e41638dba82b30244045808d1b0637dc0bc83268187022c0468d811bea05e41638dbe813f17940068097011602341e3809f1af2359c5e1830702be35f4479834918da22dc472852d1d85027e1b0843f043e086c10e805d0102039c01e80c302b2027c173c6f502b73ee47fc4159811a103c6fc40c382b2056c7b2409780ba02440458081011e02347188d7b1be638bc70d80e7007a05640ad843f06c2087410f8f64801b0354069808f0062030c04b82e7040e00348208925123622940f68881043618cc1e1400d85ce0c0c04b80c3026e1a3c00686c51e450036408868f05f60354069862d001a211435e8f22801b00c40698207001a219448b88b511fa2354147845b1a190036006833d19e9003604783c3012238f4045808d0b3616640068df487870f0c2cd85991c3d0f0e72b859d1c450cf62ce8d3886070b9c04b8303208224e2181c0d3018e0ac417d813685cf025c06180d3018e3a1c1818c930186025c74383030506204406980c7011e182c7ea864b06de0b9c15482fb05ee0ae44928881114a0b242fe821b047a046c2a7874d0d820acc3d4851b092a11ac24588e4860720441f181ed011e4104492886b114a220410d8cf7050e22dc17b8cf8814318bc2d84097812e0284173c1ed018504de475892c8143034c06388dd0551025e04b80d301a20cf204bc0c30122022c040808f011a0b9c4088137103a225449288b7188e22941e1832119b233ec6548d211a12331c10e821b043e03a421f8361032e041405082211eca0fb4395809702c904de06188110606248406980d50c6600c4106813721f50c0e06983028787023c0468cff1122337209bc59d026d0c0e2bf868b1dde16ca173c08b011e08ec3098256827319b476640c3902204e406182e71212246c82089170ba22192173c139122216fc2dc886b0d1e42cc49941398186145409c813781a6035431980d3006208340488ced011e04dc67a8599122504e62ce8920826f33942f58cf48187034c06880c3026e1a4c19e413785ce0f0c09c8137060616b41f8c67509850c0e1f180c301a6034419e90b312710b9e06180d501a60344048808d05ce146433586750b5a16cc317890b06710b9e06183f105ce31b4357851501aa034c0688091011a0c0c35e85350d220fdc42f862f192a16c446485e30d3d0fde06980d1011e0cf419c82fb107e243447288d9124a22944408377043633f21f8c091011a14c428b866b0cea16b42d985e307c634dc364869f121a21ac2eb88c887c70354069862e85cf31b40488033003e02341d28477173504e62cb851502720b9c1e18c6d09ea02446668361087e022c6508033003e023423b83b117361e0c1d28bcf1bba33221e1c2e70a2a03540688033003e1584220869107e20f0c27283a3192a23221e1c90d07c60f0a1f8c46f09be12fa173c0d501a200cc34884b509620b9c2b08441121a23cc1f883e30786128432a8bc887c712f449685cf07ca23221e1c8e5121a1454019801f074a23641f1837711920f0c69743f18a7614e4462892485cf02440458033003e02346368c53165a2e6c35e83a50d3a0f8c472890311b223242638da48273030c048808f011a04e466b8d01198a341427e82e6827304e406180d1005e0fc40a4809105ba345a1f8c0c30a2a0fc4173c0d1005e052406a80d30122) (ReplayFast.packedGroup 6 0x4460d881111a9609c46a3806103fa043c6a2808504c6044c417886520a5044e0878d45036204446a582731a9e09bc6a4830704e2351c0e981fd01c2098c07f80371f9e3ddc11381670bd62272088cd5303aa351c380862d193e08546a6810f1a8a04440898263006a0b7c32382088c5b06c4066881283ab0844380862d1ab611240fe8061021e3514042826316b63ee48128f4f1aa6169c0ea8019076118b641787010dbe07f4030810f1a8a02141318b5b1aa61d341e284b11ab107f60d880e1019a043c6a28029005e066c0cc8d5b1a9e1fdc5f78c3704fa357464f8d4b1a8e354c3918d568363354c0fe8d5d0c6600bc014815d0362038c4128d4704c603945f78c170efe3c7c64f41fd8c6600bc014815d0362038c072862d1a9e20946a38113021e098c01b8f690c5e165c31a8d530e563554447840108123dfc6ab82cb08720efc23187c103f91cae319802f005205740d880e301ca20946a38263087e2fbc60b877f0db6327a319c02f0362209444a8d46836318b46a788251a8e01840878d45010a098c21a88651aa606c46ae844f089a18cc6ab41b18e9e35340d88d4a8c67356c6aa819b0efe056c5ad462d821e351407f80350c5a222c3958633089e11344488d5a8c67222c3958865021e35144128d47005e00d431985971aa6225443e819904c603fc01b83070ea622860b3843f113b13d45cb8d54912b057410882131a96207464f46338c6618b2448cd5519060c1c43e488f972e100429a8512911721940878d45033220946a38061010a098c110887f9aae10e46a9462d8c5a21964328d5690fb08c46a4462d9aba043c6a28199104a351c030808504c620bc5ad8fb91aa618b461c8d5107662934408c811193d20963b388248c8f2ef42d58d5d088e165c04283c70c8e3ef243dc035040d209601a820484c7098c12c80350462352413288251a9d16ae2d485aa84c7351c1318d4904b200d4118487983ae351a439c5eb1a9121c615f8fdb1fb921ae21e826d16b521a61078fc290cf05744804857987e351a0aec15d10ae0f5c6ab48579aae215c21d81a91ab5217e392846090af355c432885f10ae351c0ca8bef0346069c64f8d451a9e0214134821318f5219607786de90bf165c42b8d4701be03742cd86331ab921761da87fc90b71b4464f434386260d0a42cc6bf0cad215e42b88588ec71d8c6a748599a86032c06e81d7040a0b2c3e78c9f034606a46008d5b02861c7482b81d7040e165c6a98445078e0eba42bc0dd1a9a0b7c777415d82ba327a009c0131a920ec42cb8c4090ab0b2c102485381de4122427cebd193d0d7e21b835f07e5211e2cb8d5704ee352404382711a9609fc6ae805f04b203c421e863f06c521160ce805f059e210c5ad87551fca00540ff4843801e004464b483f8c7e3cba419c27d177a00d408a88330cf621d4348820c906700d413e85a90ec60832417c43d1aad20b66a388259f0a353240ec06501f6038a408c3c11aad1fce043826516b51fae3d98bfe8f5b113c317479381de01d23c8c0f10c8a119a3bfc3c1077a0ed464f8d590d4e35423b5c27b1f191d9e16f8d4c8ec70b6c6a64753810e377a3a7c5e11aad1d362d384471f723f941d5801903a91c8e078826b041e0f0478f47178872355a380c0f11aad191e3238d4c8bc3178410a86df97de327a2f0c599077e098431f84390bc20eac3c487190c45178631f82610b3210e42f087eb0c4517861ae8d510032001c31f826101e21b7c14982330b320efc7f38fe50efe01d40fd85e1193e351c2c5804f02e11b7e2cc82610c7e10e43b587528c8f0d040878d4503323d146a7462d8b4e0d7422383b087df0fbc26146178c2e34bc1e08e808c2f0ed41dd8d3e8bcb3c442f1c057026916364b689bb16962aec77e8b568a2b2b745608321152d134654a8adb06422aea25eca4114620c8451b449592a241dc4ab448d939a1724532448b9836374a208c48b1bae10446ab448b8826102c6aa448981ce3142235c0ef07aa119c854807288cb40b4231445184ca1f72220c56118aa038a216ca8b15660c8456a43f788de3f4a1f1c3fd047d0c96308832487873a3477a8e888693007c018c03103e50cf6048808b011e023404c8d911ad20fb40af88a0864f0e445f58892864b14fc1cb843086470e44771401b89d63ab2006c0d501a603440638033064a07340e2833d001a182c19c841717890036192800d003622cc2ea8854803703440638325038a073429e892f0262003448885d510b60c8c19280d1018e07340e2853d125e046c09888ab06260cf425e83270d5a003433e801b106620bc2368f3a803719f4268801b0912123432c858d0acd006e3d6874f0e461c3c0aa85f500362f1219ec349064603440638325038a073429e892f02620f0c19381ed10fa046c45586ad001a19f419e882d116222bc43984d108da0c545dd43c38122022c3f9433d864a034406381cd038a14f4497811b026222ac18981ed10fa1ab4006867d0d661d9c19e88e308aa21e219ec6ad062621f433e87010f520cf435683130cfa1acc3b3845512650cf6412887b20650c9e46888db0a42233a192c031064a007c0f988dd210e0cf419282f70646031c048808b003e0c9c75e86cb0c161b04015834f1e690d263b1800c867b0344063802f003e063c6f481c6864f031c00f8ebd001a)) (q (ReplayFast.packedGroup 6 0x5463440138032050c0668eee802300646a780051a86050c06680c90026021c04480111a9235540ec8ec51aa201d401486e51ef606c47778d4683630b3c0fc4075828603345f78c9f041e08146a3402982862fbc64f81b1182d00666a780191a8e00a403a8d510026021c6a481df011235540a180c91d8901d60a1807502cf03f46a54075805202246aa80871a92050c60b814301ca2fbc64f83cd00ea1bb437787590e4a08543228463052610241198f1280eb2fbc55e8c9e805300146a1819d028603945f78c9f00ba1ddc372802900ea07ec6a54075828603240638013177a353416b82e10083075c3f54019800a07d434a82b905e900160a180fd1aa600143728f6d0082352c0fe8d4704ba2fbc64f820f1ef6004c6ab8439075200640fc82cb068101065f78810800b004c0ae814917de327c6a581fd1a8e083c0a180e50192031c0098bbd05961a540028d5b096a12c46ac83c500ea01040b38ecb0fd63542002c25d17de327c1078143088a305c3bf80d9000a001c47a874083fb004c0ae8767029107562cb83ae8287050c6a941b180820f343c94167802605740a482d91a99050e6ab814302ce351c12e8bef193e083c38083c10872167436d416782ce09fc6ae81b10285059e6ab806902ba00340718c3b1aa6165c21a8bef193e0f5c0a18645042a1c040ae85e11aba11346aa90eb0f123ee43ac87a10f22158c0e6833f217e0a646a482330dc5050e0148d4a81b30f043c940298052165c42b80290b3a354a014cbef193e00a40348d4704262184014806900ce04e40a1869305e203640ae8bbd1585050e6a6802902860364433414397de327c0348d470426354c4328d4f04d21c5c0b3402997de327c0ae8bbd0052084c6a38d4d04e22b0a014c14303aa16c40ea81431aa6025c6ab8bef193e0f1c0068013177a3c940eb86930fd63544014804120ae1bbc3c941d583aa215a0f0c1e1040d07560a18d5d17de327c13588651aa6111c0b3c3c70db5050e0ae8275177a2b0c6a64111809e3af2030c44d04ea2072014c439076a1f32009cd530e2e355c6a981111a8e1dfc017802900c235740098d5b1c52352c0a18bef193e16743a4414380c235740888d470026356c014802f17de38a464f820f1a9501860a180131ab600a40d88d4b1aae01846a181111a8e21941318d530b4e21146a7802f185e0d3c07e877f089607bc1588c391aaa18d43c48719048a21cc30f41438222351c6a980611a86098c43281431aba169c4228d4f04e607fa0a1c1111a8e01846a1826301fe0a0413d8d4f1a920674167877c822304440a180611a8609f46a7819d108d050e08882771a92021c13182711a961c040308d4304fa353c0ce8166822304446a28117022a01846a1826301fe00d45de8865028635742d581fd041a0b2c3aa819d1066353a0a1cd571aa601846a180ff006a050c64f83c110f6165c1d787871da608141658c690ec5050e6a980b90bc2352a089c56308c1004e01a81131a8e004c13e88550226351c0308d43033e098c07f88650eaa021c8258d488027353c6a980ff00c2350c0ea81430e3a415c7cf81131a8e067c02f826310ca1d543f9801283ab044c6a382cb00c2350c0cf80350412211c102411380c2350c0ea82cf0226353a0eacd53044e35742d380611a86067c13180ff10ca210c3aa41138226352c6a982271aba169c0ea815d059624046a641d580c2350c07f826f04e635246a782cf03aa050a113c1131a9601846a1819f04c603fc0ae827510ca07f43aa82cb059e353c110c34f066507f601a808710f9044e08986de83631d3c6a941138e0201846a1819f1aa6098c107859d17421e8c1d841119aa61c5c0fe8d4f0226352c0d8815d1f4e02140888d4700c2350c0cb81131a961c04110859704c6084418f41fd8226352c0888d4700c2350c16781fc8227044c6ae8029005e057413a88650bce044c6ae80611a86065c0428d5300be098c21a844d219235546ab9057075508860898d5d00c2350c0cb80851aa6017c1318d4b0e02089c8649057044211346aa8d5707570d843bf83a8844305740898d5d1a9606c401780290441089e6a581b102263574014802f02ba10d4110cc8701c507f6380887f03f906c638081131aba04446a380611a86354c1408d4f059e1c5c0fe41139aa607fc08981111a8e01846a182731a9e0b3c43281b0822721946a9811303ff1d3c6a5411380c2350c0888d47036235341678d4f0226219a0d8cd53088e01846a1819704c6021402f90c920ae40947a781111a8e169c07f8c73063e07fc3a780191a960eac1d9806f10b5044e6a9844700c2350c0cb808504c603fc16588650ea9044601a81b102221c0448a8d4a8223055c0d88111006a044c0fe41119aa6018401a84471aba09fc088820c83fb01846a18085032e03fc13187548363354c38b806102ae07f413f88651a86065c042805f04c6088476981b118fd07f656380970b5a19d408c41fb957a3542002c20f10d200140fc41d59eae31c20d8c03510a9059e07f80350eaa044e165820882230b0452a40619aa606c40888d5d04fe351c030827b1a92074c1318021019a09d46a581130b3a07ea089c20f109d01860d881111aba09fc6a38061021e35141408d4f04f6352418382751a961c040fe80e1010a098c07f80370e723f947bb88a116b5) (ReplayFast.packedGroup 6 0x1d7c5f78d188ebf372c0808f1102ee00fc08f870903a23e1c0ba86eb0e6a399c19488071c6642e47284735869e39641d68f271c651c861e38e6c8cb30b2478882bd068115ae4eb89db0992274a2a5c0870106363a2a4c7f3184e3fe2228c6c90a76195c21780f7085e237c214440d889a1cb2186c4cb1df90b4e408875f05a5055626b86ad0cfa057c65e84150e621cbc39a88030e423bdc7f487d11e02054c0aa8f170ad6196432d864107ae03bc2a585490a0a0c341888089081a1142422c01f21ad210e7eb89ba84d71134135483d867209cc7c5483383ce401a001c179000520be2378bf6905b0c843da4825823236ca409cb9114520a3c5724811864243122e1c9b30a522d0a134cb510a4a2dc2132c26904ca386a0b9c11502e5121e2e1848680171504005416d87f605b211ec5fd04790fd621e83f4892300d424840038332000a3f9c43f1b690d7e205835e8fd310e442e42d78d220b5a030c09100c11f8629f90668f9b3dd479a47cb81ce431a3e0c03d21b91eb634890ae8f470534815479b8d8a3cb23ccc53317610b860c682e08f13020c861478188de43820d5c1ab1e811dfe333866f0b6618a222fc2b908bd1df634a89188ecf11dc3c045f1889e393a035c06b0be1124601084908ec714ac7ca47558d5e2f8a2adc6950ab51d4e2e98f888e9f18346b6474d8d963e923a4c0f5172916d607a85b48e8f015c7844741832e434a00cc25100311cfe11b90d48e7301541b284210741185e2868ec884f709ec11643b78cd6326a1b1c1a106c509f63128f9a83f707ec30b83c5077a0edc69641fb83f609f41e783c91a6509f673d83d51a5107ee0fd8e7c84171b247d641e384fa082a0d9c4e30366078a39bc68d09c61a72395c60f124d1c163828fe921891c8e36582a7074d1c763458f37191e1c6613f8eee8e0315fc64787010b591c5e2658d8a8e0309fc3d646df8d022eea0fdc1fb1d0907f636581fc8c332e2c5c88619171d1b6e179814884870c7404c852f1d2e090a34fc38d027519268778656897711c426f8555165a2ab425d46478afe3f4a315c4bf020e20520f0c2ef05e209f40f044a188e63a820d9c46f1792128402c83a1006e0da41b284b9097e06cc7a681490c5600ac626437985722a9a022c04506f242ec04e415380be01740a94633858e0bc2316c64b0c921b02311c67705820afc47f813a8c3f187c4c583131311187e18c8315132917ce18e8317146917be225826a8bcf1a045f04023804600d409a45e1825a049c6d945cf886614d45cb842a8a070c845684125890a049206cc0d90872358226ac05700a6064a247c1d30e8e1e6a20cc10d1ee1105618b8bc119790b8607a809580a202aa005c5330a7e002c04a82e1082a0fb42718b64882b14fc00582e10a6614e420a8b7309c22c4422b8edb0dd236c46f18d3a882b126c29c81c90d7a0bf4164866d0d3d0b862718b3a812b002c2718b8e8017173c2998fbf0a7e14e428d867d00162db459a8b61012a1f1c562907d0c0a294c0f68b7a812b131480d84e11615002e2e785331f7e126429f86bf00160b842708aef0ba6025459742e18a660fb44b283ed0bf614e4299853f16aa19f424d851b098a28341708a8d210e2b5c18d84d50a050b8629983ed0a3617ec3438567082a0b82005c5330b9e002c7df853f08321384262848f0bf61ae42f086870d0a2a045848dd50afe15da2f0c51b0ace0c7452585c783da15de58185d513e5140e2708af688331384577400b801614fc24c84190ba62cba20cc53f0d7e02562e385950afe2cc2005c67d0a663efc24c849b0a3613142fd809508ae002c2e98b5718061056299831d02fb07b452e40958a7202542e98b66812b14e404a845916e23f542e38b6a812b17ec29c851b012a105420c837301322d9c0f68a5e812b19f43cc873f10061c0c18d8ad9210e405a005c5331f7e126428d86bf098a177c00585d30aee165450d400b88ae171c2ec85fb0cfa002c2f08418801717ec04c80951806020c18b817d0ad6140c3e3854b0a921f842f785f304ce188c3f487371f9e432400590368bc31cfc3e5856a8b9f173c270899e8b9f138c4e285df130d16e61458287144d12d684d84170cf5124e24985b90b8627aa249c9ed0b9e2852243c5bd0b96285a009c0131d46121c2e985c716e9121e7518b7d0b163a8c5c3422f807208ba1d8c6ad062e159a1d5c60d0d923a4a1ccc6cb0c1e0a8c32b43338732121a18fc2b917b207ac0a2803a85c317545ab42d989ca0f9216bc5850b590a0616b82011f0a438c43a87ea84ef0ae42bf8aa684e30ae417b908706b20bb402b849284d70d945cb426392ce43c2113c091089630b2106cde51b96052c68c41ff834639020fec2a306b107ee30b83cd1a690106034804083f30c7430480990a5e268a0efc391094a19d409d41218e1a04820d8c3191069059e05c865682bb41a45b3414380763a2c1c290de81cb185441e4075887606843bb4029850230ca00cc0f700a602b47e8854317b62ee4156401584e23c9484382a8802730a46158e1d1619004612282aa800b050c07e8d4b000a097c6a7825d1059001643f800500220d2c6a64011800a050c066815d067100160a1816700322fbc64f8005041e21e403a4005828603945f78c9f00ba00146a18d4f033a00445ad8fe51f3e004c6a382cf0362))) (q (q (ReplayFast.packedGroup 6 0x236c83f48e793d2175456d40fb801a13941f283dd1f1e235c02780bf1d7a00e43d6847905ae033407d83751ffa0b9444245e18bc20b223adc1330eb5239618d861e8ba7322420045778aee177c2e98a1a91c73a442f248e193fa175459748df8d92087a417c781105d051e2d48837028e0b943aa8f5291b71b2407e88590ae9235e364800d0c1a1924105482f874220ba46ac6751635234e3a384a691a3016c1f048cf8c4a16c2462c8c50b9a175451348b78bca008c0a283748eb704ac01d46438572003409685e1116e05ce1008b1a82d705ac0b946418c82190c3ad48cb8d522dea462cb7f0bb6286a45ec31b1c8522de20c8fd2916b11e444248b38aee2c42458c1a71e52071a457c4df105d22ae3678e9e9023150c4084503914629ec4518503153d228e555832115011e2e10d878a9143016c41f489d8b922bf23dbc7b70a09225e2378884912b2254297852915cd22564ce85271335152627e85488cc30fe40c944a9826212a4756805b0cc1224610d83428e870b0c3a1428594ea3fc207bc0f7015d007600e828482db00740b64375803a0dd2125c01d049508a600e8228814700740514747803a1d1a419c01d1065128600e84a08c9300743244623803a188a13bc01d04ed089e00e822685030074140431f803a0c7a20cc01d0831222e00e8db2910b007483645e1803a178225ac01d09691fae00e87ea90ff00747624029803a00a20a1c01d028521f600e90b090f700745d94441803a1102150c01d054121e600e8e288ecf00743b34875803a2bc222fc01d08bd21ce00e8f0280db00740364379803a0de2436c01d213521a600e909890cf00747e64865803a23fa13cc01d04f1218600e8b8c90bb0074617485b803a30da14ec01d0539215e00e8b9c837300740dc47f7803a1fda42ac01d1de1213e00e8ea4908f007475440e3803a038a01dc01d007520fe00e8e8a907300747474829851e0c6c1a34569961a2bb42b48af908b63a02412c6870acd20460538aa103260fa47ef48079e1e39fc80747dfa0be095a3e4c5d50b7627b2370c6a9161515a657990711601141e299908c876f068c0c181c486b70e1437040c9803a04b485040658d92193200ec0c900ca0bf400e88cb01920194363888482ab18441ad406590da3df403284e1076d035e365881e80d33b4c37c4067862e0552032c83911ce1f7c49a8065120a149426b80c9112e019c2b487c90236421a033c0c900d2019c2a380d70d2a2f741a5850680cb1f7c482893509ae1a1c7468eeb1002407c40380651dc2114a403c54700ce23dc23b84c30d22172448e434d869a1b02335c60d17710b3e66882cf1a4913b677684ed0cd63ab2401c613124d1fce3098bde816b02d403943b780ca0f9206bc06900ce0edc5ee40c981ae03240e68f7d0fbf019416c47d1826220a486f475f862a0c5c4c645bd8b7a1d7c5bb85d7160d1d7e2e585bf160116f64f88a190b7a287a04bc6770cda19cc33c85b32072025a3a1c05b13811cd61cc850a8e1b0e3487c44ef872213bc34e86bb0d7a2fb2254c54109511bfe334866b09de2efa32cc40f0f1d17ae3a8823c8a17142c83d8e6115fe177c50b450b8a162c3486c8a248a17395473085d113e10cde2868336891f020c0448d7286d7142c225836a88fb29b4223c28715c50eb622383ae86bf17ac1af43758d2a12fc6e386710cf2028a194c287051e29aa157c67f0d022d22149c087010602246c842918c1e0dea142ce8b094d096e00584a68147028c612424b8d5e19ec23f847d007508a633a8824839f18540e74225a0620b22111ca2513960a2c4f3420d81fa0d3c15741db8a621b1487a41d38a4e260a0e8c6e31e920bb20bdc44d080105ce23f811882db023c783411f95d22c641ba8b2a809f013c1d24115887a20fa074cb5309962dca00ac2c9057a3c441a081731b9637940808015011603d40748e591e220b2402981d11f2e076c15e8233049605b47288e0d04b6065c10b8d19041a03b408a848f060e38cc0348ed5040a165c13f8e75023e1c5409f411f9f9e08942f58e711d8a39b47358447156d0456076803f04b631946338e671e4e38cc0e983ad041e1b9437386ed0e863cc43ac90370446047c1498291062e17dc0bd87b481d300540b98fd0802b372c6cf80431bca04040b9801504660b2415e82851c1a05e408a8e5901d20ca208ac173002a0b2415e82851c1a3c441198de5048a3c9432c8e511c663d8c2478e66802b372c6cf80431bca04040b982291cb203f400a8e330cb23d8c7338a0b0e2a3cc408a811e8cb302e410642299b96367c0218de502e60a0c32c81d90dc608b41148e33019a037473382cf0e6a38340bc86ff0e1a071c36683588dff04043ef86fe8e6b05cc53b82c88cb3367c6e581731ca2196408ac1791c1a0a1408a82c88e1b3d1c1064659846e03a46e580431bca0404194c09b0dea1c3408f8bef041907460b980531f6905ce5f781d082db29dc0b980d70a6a05b484d41d18cb2372c68c803f1e2205dc6f2820d02021d7c39a811f1c1a1c240e88f8702ea1bac3e88e3306520eb47338c0d1cb11f4679390b91cce201c728475f9b9600fc0bb8101023e074437581851b3e1c843e5473585920af478881771b9606dc0a48de502021d7c70681851b3e010c08f870903a23e1c3758bef1a321cd48798e668ebf) (ReplayFast.packedGroup 6 0x10722d4c2ff00d907e60fc85a90b9f188c58745a983f216362ec85df144d07e60fc8577008213360f48fd5001a15fc34880970b1a0cd4871867b08f61faa228cdc113990e1e2968525137107e6228824b03f22bd2125c1ed0aed07e60fc80410aee182c36581e9073e3f5402d8697001a00b42bf86910f5a233c04b824b0ff60e1c7fa41f9808215dc30586cb03d20e7c7ea86d100b615fc006869103f21eb446780970496213c5cb847b0cf6140436e82110aa5114622885df140d11462ef84cd03f10e7e79290ed040907e61cc85770afe1a442c686cb1faa016c1b78697001a00b4305804103f216a40f4809704960e1c431839f21c63c9c3d643878c160e1c5cb84508b5300342bb8c990d223f5402d836f0d2e00b42bf804103d2025c12589a914461a1c2d485cf0ace17f44e645cf862e0c544bb45a9939225ec4f085fd063a256a0fccc990cfa27644e389cf12f217f418a821b12b607e44ea8eff13a10f0e56d8b7b14c62aec10d83c288eb0e1c87c43e7821604d21cbc60b0d3e0e342c085ce86630e5c87c42018d522e12051d03107cd019e23a884e8083010403383310402019e0338041014601042d485d90c47176c4f945a9944e177c587459593ea14bc4c0455b8a5625fa288c6131065135e06e80cb055908060208200872b0804198c5db0b922e22177c0fd05590a7650785251405080651085c1144d028e349800d191e080405188650e023cca020c06703da0102140c9870b9226fa020c0670c1601041bd86c91f4a3bcc0338281053a421c30590b503d20bbc08387230d2609f41f583310b510a0603381ed00821b24033860b1f4a195c0068281155e222c779433980420e6c557800d0b2a19d4337866911a50b9635487070a223faa140c28103da019a05fc0bf00550a0603380410d2e00b41ca82d7028a1a540068fd50afe163419c805b0f5a04d414082e505910e5634b8067005a010416b86950d92182c0068fd50afe1634313865706721eb423c82810ab6130c15c8bd910aa1f8a19cc60b0d92195c7e88fd500b61a542bf858d001a1fec4398b5f08a1081e09490de828f08ac1378eae8083019c30581470d2a0034020862303e207a4177814503da0a7410380df07290bbe006886510f6165214ec1e9216a1c8c00686230d2a0bbc75e886507c1081e14e80e1040e0ce417a429d801a135c328829d11d5135e84a87c305e9098e13185c911de239426b893c91df13244a048eb82c2245417a42a5854a1942472cb410b9228021cac0dd0fea425a0a3c06700820034311860b176e1a4c2bf827d072a0e0c42781e90496051c7438f331d76438a471c6b50dba0e9a313c6930c4e080c2d745cf8856173c0f78b24913b02a47e890ac85df0bdc843810705dd1fee3fd813a9117421c095884e8083010416b487d820e213a438c84f0b020de22c1c5830eb51b4636884d285df0bc479082ee85af379c85340418d2e019c020802d0391051e2bf800d06f101063658fd500b615fc349860b001a16340208147155e11bc43e90e30662215432b41478d260e7c5e584f30f5a0b5c0a384b880833f541cb84f31fea01046d8861c808300347ea805b070e21a42bf86930566422c02088d490cf1b2446f860d1f62114230fc61f11ca0c5c18e8a32903b00e401281f28eab299418a8ac080cf019c2ddc5bb0ea91f2623784c28eab286c2e48b788b7716ec2ea8a208ea7057426b831e89571d4c3e48753113a27aa033c067118a0e64255464385720bdc85b82ec8b530ae4817458d8c4a16b2255c00d216a3d0c85b888b16350fae365800d10aa43b4071431f928a17544b6406780ce15dc46283eb05720034099812b111612ac18f856189c20f72255c4e107ee2fcc87183dc87d70ae403385770d260fac23784e102710fae03385770cea0fac27084a487d7019c2bb86750cde0ae4006839310ce13846e6431f8d260ae400681330256222c07d838b092e294433d86b70d6a1fc432b8ebd0db904e633d86b9094503ee35784710cf502fe36e87cc81472fbc1f04079940e17545a540678aee1a4c462807900ce03840678625206a112c32888710b5a32e42c2864d0d7a03840678cb903de07ac7678ebd07c2238c05f4067857215dc09c820100f203ec349800d00ce16b43aa8ebb0ac2032c18f87f503d6028c75e90e307c10c7e34985ad040200341f588eb014612ac7c74067918a15dc09c831f098a16a4328807911de19bc100820301f6003440e855f035e1fd40f582290236190c4d4858d0baa28344c389e51426019c4a2481d8b521944006881d053a0f8402d81f2827301e446285770b622c6c09c862711de1f8c87448ef801a05142588f8f1115238e5ed842e91a32fbc1f2431f8b520f947c78ee50ca101e64628693001a01e407080df17e6189446783390ca2161c2c283f1063e07ba03cc8c50aee3ccc349800d11a2080c10088ef00f216a447a86710146238c2bb88d1118a01e42d48693001a2fbc14083e091fb2a9447bd05914c523d647787551e66420c2618dd50672038c16f86b721c600ac2f28f150dd101e634988ef0402080c799800d15be0b5c7c8803b0cea420c071807900820f82477c67905ca130a475c3eb0b55234646288d10aed0c7e16f831e91a33ccc00685b11636189c33a888b2106038c03c88d081f715dc07d88c491b7)) (q (ReplayFast.packedGroup 6 0x80615d875b066621b200dc39307021d6c41f801a80cb01941ca8041013e0802112c36f1021080603288c480f3139403c41f98bb22c8459e41b188e6213a0b3c54102cd057609884a121bd027e2ec8719167901e623b85551ecd01960328079013d03162708bd480f301e403281f900821a5c0068399036201040fc806500f205741cc860f1f4608043258225066a031429c81c8818b03146ed420180ca0e6414881c882bb010418f407982ba07e403c806518120e3c1bf839900821a5c00681e504010576032815d013d081e64582ff18bd057603c8065073207ac0f280410d2e00340ae86fd0f5a080617f80c882bb01941cc81f903da183c32b86b502ba17ec47387710ad5057626280410d2215da04fc1ed0b7501e603281ed0b7601940fc80410d2e1a4404b839905fe0b2401188390c5613940e4406580f2027c0ae860b00ca07e404f815d040e08045298b29193201e4020826310a21d542e489cd062a2792103c60b001a15047db8391067219d4103887a80cb01941bd81c1059909f633b82bb057a090e432813a8403057404f81f900821a5c00685430d3e19bc2c080d70b51059e0989060813f07e404f815d0c160c9c03c886702ce1b240328b23089e0a0446d84c50401077e2c8810a813f027c0fc815d03be13140fc809f00f220147e4827c83bf00343058fb7155e160c0ef420184020c74246420194a601043e288510486423c100409f80f2098c04f807903f2057416b839700a6227204fc09f00f2098a04fc079013e0b5e4d0827d80821f147808801193219f41408a5307621c1c18e8a3682bb01e42dd409f80f21b2c0fc860d18421934591844d0b760e347e8842a80f301040fc809f00f215040ae41b185fe04c43e882c907260e04436415d8d221384237862b20c101e604f81f900f2182c79f827d1faa0e0c200815d06f602e44718bc482bb01e40fc8fd50706027c79f81b1001a2c4c248884e80f305740d8809f061601e429588e083732b642928ad482bb06c40ae852500f106c604f81b10d92003416b860b04fa3e940dc42d7813e06c416b81bf098a41fc0fc42d783f206c416b80410d2e0bfc19a822509ca39a2185c6c9001a183446f8fa50c4a06e216bc09f038206c20e9c479102906f633c8e5e8193032443682c8836306f402081b1099a074a10fcaa5083629020d8c1bd0362027c0fc80410d2e003410f8fd5070616a210fcc99149e089410f86870616159a0dec09f037a0b5c305827d036e0faa16bc30b05ad0c7e3288f250b610c2e47b83150ad50b5e04f81bd193206c452781f90bf61b7441241d3883a05720d8c1d303f23cfc47e81d303f23cfc112821f11ce06c40ae421f8cfa0b5c2e786d106160c5432d831e836301e426481b083a7183404f80410d961d3410f8c210c4a3a7c0e99001082e00e4102830083a702e411a416782ce26cc29589a682cf14b42978b1e813f027c28d81f902ce3ea40e9860d071610cc7e383e082cf059c04f851b03f201041b1860b1e7e09f47ea89a10d920dec7d287f50676438c40f4363813e210c296807882cf07e404f81671f52189c0e9c39b136e17540e989f70a5225fa0b3c6cb013e146c020869706c6156c2ea839f0c1609f47ea881f09a6059c871900104690e7e1cf8b170a5e26b21cfc52d0a5626921b1c6cb001a183410f8c211dfe189442a81bb1351027e04f8041099a027c30581e900821b2c1cf85d883631a1c64c85671d1a20041e181b10bf229a20e1c44906c5027e0e180410d2e0bfc04f4225808213442ea88e70ad60c844ee409f908607e4112839b0386187c04f439b89d620c4172d03107c9027e17280410cfa239c0ae88f70ad60e6c3da809f06420a1c4ee439b8c0e17f45bd42258386187c0fc804107360b6404b822488a31144164439b8082239c0ae8079099215ac7c0839a8ad727942ea8aba863f0b94020869705ae173c2fe8a950ace17542b541c39086165418f81f90d3213ac0e1907e8d3307e418f8627149e0b942fd86870ea6159a18fc31f0b2b0c7447b44519e86178a18fc5fb0d0e1b2c38085f5149e165477f8451063e175408e869916ad1c0617285fb0d0e01047a18567098a1a4440a8675200a20e236ec4c520fd1b4602089cf0baa29ca313c6cb0c1a308410f88090a7e0e2c4da82a70c4a2e642198025015117ee020839a8b2b296452b85fd168d156e2ca852d0ab517663488c8e8b9f010451685d5138d15de7c7809707ba1ecc1d2441d899201e21cdc9dd0baa2a52172c6a91ede232a16bc041152617544ec41f983f20b5a125c2b70f15090e33e8f0105ca20020fcc24b03f1019e2a081311c1e019c25141f9883a173c0208577099a07e42bb8fd5073600340f4883f0c162abc3ad886d083a0cc42fd8697005a15fc020867d0bb2090c3438627098a1a4409c42438d2e00b433e82428bf71b4452185fb14911b462fe860915d5090e3708a7f1456263c53e85fd04860a0c26946279e0220043708afb133e43dc525458d8c2a202220ec41d0b190cc62bf8330883b092c20e4027804e384a311ce090e42346220ec1f9083a15dc2ecc60b155e00340f4875b1061107620e86870aee07e42bf83310d2e00b42ef8c9914a6261c50989e5139a0c5444d441d8aee07e47ea836f0afe0cc434b802d008219f45438a91132628c454c84570d52) (q (ReplayFast.packedGroup 6 0xf642798ee7004607ec104894901410f663488385025e13cc7fa82cf0afe16ea1c2c12f00060574164838503da22cc04b8ed512920f6400a438580060b2415e823b070a0e3c245c84f155e1afc70743858006025c164415d858a05741a9c1ed0e6905760958133025e08ec44b838f109e0e2430d412f825e000c446412f8d96000c09782a302ba421c85a82b90d2a0d4c1bac4f308e2371c1f3435589e622da1a9c695057211bc0958ecb052e07cc06a860b07e22c8a0aec12f054e3b640ae434b880e31ba14fc4f308e213020aec12f054608ec0ae829f054e038c0d284f310ba13020aecedb025e000c23782a7054608ec14f80e302ba0b2433681a510ba130a0aec12f05460a7c153823b01c60694365885d0982134c24d881f0b4104be365800306b2069c0e380c702ba13cc237812f210e42d415c8695189a3b2c095849b094221ec2c48ddb10390576365800306b2069c0e380c71db604bc84390b50572270c0ae8eb908de31342838ba882bb1a5417881d706e904be365800311620d62076c4070f79000e00181c102ba03b400182fd058613cc098812f0e76142a097c1310ce2437c1c2812f0cde199c09e834b06a600ac3a784b485873c147fa861c82bb03b435786670ce20bdc27b834b005503b600181c101da000c313815c84ab3fcc27981fa82bb000c0768543027a0bf412a82c309e642f4237812f0ad23d0c0a190a302ba109c20f859482bb000c0ae80ec8587095407680031e0a15a42c2425585fa000c035cff309e601aa0aec3551d3d03b6001825501da05742c9894682bb03b412a8003027a0bf416181f103d2164c2c8845d005a115c2798355124d03b600181c100060954245815d027a0bf427982c303e207a407681fb1609122e17e802c84ab000c09e848b0c3e128c1ce90c10fce04c427c83550d820b0c3f5887f04aa12bc2cac7990cc113e6832848a80070d4c00144f79ef200dc20244d3893a3b9a035c1fb1165000e17e82c700d6134c33780db09ee154c27d834b005611a42ca81ed0e7643e468d8be50a9e000c27c45958d6a1adc32b850a89a701ac16382c3027a0bf42ca81f103d21cec0aa80ed09e6134c22b459585fa1654285458580b616122cac355184201aa24cc4211ee6095a035c2c700d620c41a584990b2a1adc3378baf0055165624c81e903e201ac36682c3027a0bf407683a708ae15c45d285930c351266163806b10620e74245c2fd0b4102864f889ed0b8227ba035c2c7058604f417e82f7014213cc7fa861d00d607c40f484d301da115e6e78b0480d73b6c2b58ff509e60b3c31a839900d50e560f8825b83d203b62bf845c81430bf41a583551db6028407684d3160a009c2c990e30d8212646e740ed81420bf41c740a185ee15ac7778edb069611bc16382c30d221eb420b83f1072a028418e825a814311bc76d834b0ad63bbc3d6841707e20d548328457014101c6365860f0cad01ae1ce8eef06960cfc7a1881d01620d042008071116603b4035820f0b2910460058bd4872b129409c805b21950b3e1ce839480e333c42e78cbf059e26444a7811d150501ae32580ed091601c4035814b08222742245c5cf059e274222ecbb5116a00ea208c4110916374222cc0370745115e42c84a687b30f6422b845d13f10f66507845913ed0e561ec83948c9737bc6078cd08c4f0d542d245698a860d5475b44a38c3e0e7442287e7026222842514395872a15a2312cb0d15da116c57c461f8a82150c1ce45bd8b7a339a30dc027160917ee1c484908bdf188c459449190da124224fc49f070a316c3ad445f88be22ca2eac94908be27ca2e7cd2f1966104c69f45c99c6a053c6f0459b90a641240738d9e8b3316642cd859d1cdd166671785991c7116f671783c11c6516ee02b83e68b53373c45945a1804e22ca12ec05907cd051e0ec814680e314bc2ca825d00e1165671f8e6281db03b4678429780ae3b2c33d87470b0207ca076ce3b079a3912038c0ed041e0a5c3ab80708b0b418c1d1443388661ba22c1cf251e4e0d622bbc037004a04d22b5c0cd01ba071a2b3c1c701ba0ab22adc87f06ca07a41d1452f807e00f40024517995632c41da8cac899b1f341ac413d85ee04f2255c61b0b420ed42d1445f88be0f5c1e58d12840312741c28200894319dc2c2858709231d6c164448f8c2a1ca2246c457166d11d60458091085511c616480571d710e6e30c839a88bf34641e88e6a883711c420d83650a2d114e4958c0901ca076443f89611ee51126047808b18c1089663a845302360892191c5330645107601686ce86c70d8c427420184020b2220dc4710d06376220ac6af0a622f5a131c26305910fc62bf83f687d713cc40a43c38cda06f627981bc87631f4441d838900d90e7e604887501c90e6e3148e76872f19b40de43278ce20c9a100c67904010e5634b850a872719a41f842d386260b4a1c7c4ab0b79076e27381da8717039c39f415d90760572033c83b00cd0836139820c86f700dc24843638b0211d219cc085091d0abe33e82ae86671ab420a41b38d1a06ca08ac26102290c9e33a845e81b30f0406c4125808e049218fc1510e150c760f58a6086171a4423784e11029006e00d889285af11bc41887810256221215dcb6d0a4a2d3a148cb4b0a4a2d9a140c02b0bde130a131c6790fc208020e9c03703a5) (ReplayFast.packedGroup 6 0x1a047d54475866a00aa131c47520ea3072085c10b109e0b141314475886e102c2cf44738fde0d52013cdb1004d11c629c84598006072207bcb0301ee2bba219c43303250ac675880dd81ba0ac2010c02108b1117e22f85dd090e175c5ba445f890e124c50e42b181fa0ac222ec83f0949111602e80631a2907ee71784451c6d07860fd892480af3c4402b81e903c20de222bc5430cd5078633a866f0b021a5443481e1007510ce0d18eb085831a54160438d8c161b2c1c6903c85e304ac178443194221494502441b8d1e138c35144198832280428f8a08883314744ff42558cfe0952160c2c119210fde5b9852516a50fbe236829684ab095432e865f0fb2163a1f5cb3b06ee2d4a0aac15516de123458643d99eba284a1e1ca5f0a4a296a045c08f0116095a194c32912c50e9e299841a872f0ae41cb43178d5e0c5a1adc47306b50e1e37f84ee870b0b143a143758a461eda0e1c26d03850dce03384a886a713945e940f786ee0dcc57a40af81ee42b405741e1828a07820abc15706a50db67328e6707823442194c4c912d10b7634a867b097e0b7401541598d920562111c32904450d8e3d9836286671af484640b9842e02e412b432986522b84194833286c73b2c49d435589aa2c521a9c2b7062a439a1a5c4e100cd0cce1448a3e845319dc114431d83d60794248424383d2090a125c5fd0495090e43d824285a7057c16943178a6a19aa178c133112d0a7e14f8999062e2a8a167c52306650b0e063807e857b19fc3df429f86360c4c4cb405180a204d20dac1b5107900c61c385c28047008c01842978a563f020e7c0a706fe073a12dc29704b5008e01185ff12950a5e18a8319154509c60708f8284c711e47d9425b946a0c4c51f42558e06179c621873d0905080655c8ad906422a420fdc881043622920aacb270c4904be28985190d7e3ebc44740e988da2222038c3150dbd01ae074897480632534011c6030c0e25aa001cdb10046070403580230006424c01882fb00e100c60358023025e00c4820802c8063008c0359087025e07ec85a803102a907ee365818f1bb5055609786cb004601ac84381270d2a0ae485a800302aa1a840b8829702bb12b4178415580d61a5485a82b90046421c0938171052e23541c7412f80d61a54011800321260ae485a812f03da1fe40ae82fb04aa05520aec06b0572008c001812f03da03b47ac82fb002504be011806b210e049c097800d10e104be03590b5006204ba0aac8c9118e1734461412f80d642d415c86950046000c8438127052e05c433a82f109663c34285406b80460704035407189e60b0a035c06b03da000c4468071116503b60f281eb019101c6001862280d7008c001806b00e2223401640718006223411d8023000601ac03688470046000c1d884f308ae00dc34883ea80d7008c001806b059204c444684f30b5101ae33682c50e86008c001884100d5008e00180230eba0d4c076800300e219cc164805700461b343ae815d2016133428581e9188a055433386711d720fba076c00300e219cc16486670ce2008c20383ee80e3008c366800300e203b434a82b91d2a07b409785e508e211ec1f7412f863a22ba076c0230d9a000c076835900e21a5415c90b5210e04bc17881d703f631e42bf83f707cd07ee038869500060ae4011812f216e0bc2097c695057242d4238846f115e3134765859103e503b603886950572008c3668003069e06ec0768271115e3a540f6831c81db1a5415c90b5210e17941f38471005e0bc461f857f072607ec2ac82a080e3008c366812f04b60e9c0388023000604bc1d581bb01da4194457820108a1096e011812f0d9a000c151823b03762154076855904b6207c2b884c084b70eac3ae906508bd04be01180030eba04bc0f6850a840319e433683ee82ab17ec457412f825e000c164866d0cf2008c0dd80ed07dd04be02b82c50476008c001812f02aa096c100859317f23b9a100c75d0c3504be3ae881d08a222cc26f812f105d008e00182350045057633982c90d6a402c2668f630ce6199c5ec82ed0c8600ac0a281d7187e21fc7ea40a18d721abc35b802b21c610ca011c003111a008c10081ed01421a5415c90b5210e000c0ae87f908ea0d520aec0230402079405086150d2a0ae4843846f0a7e04ac24f843102b9080601190b5210e0284001869505720dd4237812b1d960a5c19281f283f70ae422841bd8ebe17cc4cb402383f6028400180230d96183477f820106b2098c1a581bc84c718343658ebb0ca508060fd8003037a000c0fd80230142183416282a71d560a7a0dec3c30591008e0fd81bd004613cc22b41bd803e00cc11d81ed07461682011c1fb000606f41648057004608020dec69103790806348841909e618aa0fdc0a10006237413180a111ba04ac1b180a10a7e19ac285412f825e373a0aececb052e1fac33d87470c2a0db4214412f8402009a050c0a105f604bc05081fb210e057458241fb814242d4843800303f60ae462684a102ba23320fdc135005e0d52050c003111a02820aec02709a6373a050c12f000602843118b04814305740018691014206f416440a1814204bc0fd857f00ae0b140f481ed188a11720fdc15d025e13cc7fa82ce82bb000c0ae88dd05920af424585ee8143000c05082c9057a19b433c838507d502861c2812f0006))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0471b8105029103f60268e2d00ba00d46f086a719ce052c6de849d00b2308c07e85710382206c09a859304a63d0a07ec05d06ae00d46f080cb009a38b43538ce7029636f47b18e2b033a017c6bd80eb1846071c0bb818317f637cc08280fd1c6e052621d88f11c3609bc124822c81fb03ac04180cb1c5e10e44788e1b04de05b41138e391c6209b47e58c1081373d8c17540359af6069407e805d029200bc1cf80eb1c5e018c0d284031b7a010c53a8df302f2052407f8035042a38ac0cc88f11c3609bc04d4215834a0524017834f04e2216a07ec05d1ec635ec0268e2d042a08dc0bb8dbd00860b040d286db057e38bc1df8b3901f9091613a844d05a108de0d280cb210e071210ccc23043108560268e2d00ba308c006821504330d9c1b48dd4842b01647b182d48373308c3be8e31167238ba0c3c09118461d1a02ec0cb009a38b40888ce707ae061c0bb8d7b01960134716811119ce389402d805d1c6202441b282150dce3f641c581b91c35017610c8de1034a35ec065804d1c5a0444673840f086e252402e4219830e05dc6bd80cb009a38b40888ce7007a3894075814b1b7a01644a4800d07ae1e4c3738fd918220e2c7188e1b06ca06e60ec80c8830f389432280cb009a38b40888ce71c4a35ec0758949030e0f5c10a897d161e1bb437787590e4a06e41828e3708761e4423185630132072419f829883731a9403289f0830f0ecc7128d7b0106032c6738949007a1e4c1f286ef060a1c940fd87910ac6071c0ca81a70b36097c715408f81d6119404e405d807a1e4c3738fd901d602743ea81770bd10136065804d07660f3403e8ce6809b35ec209836f009a06e402e8f63011d01761cf8ce700ba104c07580831ec638ac11b8233137a1bec7ec87250b3e118c2b186350562061c5c1819520a60914132418785360d5c11989bd0de238ac1cf8c23036e0a84156826504da092471c86c117f621e422681871b7a38dc71882191be50ab671580eb0106032c3bb8075033a066471b8de11be6112c087876707f108de7b18e2b073e339c02e841301d6020c065823702ee136437886fb0ed21c942318635055a135c12c826f04ea1ddc03a8e1b1c7206740cc8e3706be37846f98e31021e0cda11bcf631c560e7c673805d082603ac04180cb101a08dc3cf879d0e4a2f3c15d8343055a096413782750eee01d470d8e39033a066471b835f1bc237cc7fb8e30868706ec1cf80eb0106308c42a83431c7209b43bb8075033a066471b8de11be6155c79e434390f218b42b8827e85773d8c7158ce700ba020c5c181952192346c13242378b3e118c2b186350acd023e715808d011e02446f98e1b08560c1c44f41b9809a339c7128d7b0576104c37a87a10f1e0fd41198237037238e2026c04d06850e7e21e843b1c7221e471b434381963af2022c41300890cce10b8d7a8457032c03e409b810608ac86d82331c72026c1368fca8653136471942f387b63f8a173cce71f321b94148cf6d04f71fa471740fd90fe38c207cc6a71c69032e71780cb019a033c71988571af60b9c71882f30196033406788571af603f471282910196033406788571af603e467380fd1c4a09ec3c782bb0de90b9e71980fd1c4a032c06680cf10ae35ec07c8ce704f60ca417386588653033414842f38812104c7f68e2c85773f9c10ac2150f810a760a88dbc852308cc11b822d1c3509ee71983d701f2339a134c3b31c6616f471783b5149a38b20e8c489046608dc0dcc27b1c3501062588de0806306e41cf83290576086c0e8804106860a1c1348031053909a6032843080632ca43068329073e010415d821b06860a1c0189089083107461cf8041065206e4145834304360aea0dcc333037101061798041209a0ccc0dc83d905760e7c194828700622ca411986af06660aac10d81d10d9e169413485d10521074634782b905f207447234041a08201021cfcab90a4a2aca020c04107ed0cce0328cb707ed0ca6594904d00620f0c0f580a71ca60794018839f07850bce545852515210b5643482f285a73d2c78d42a398923b0a13fc6c90aea0a8c468827f0daa3c3c0018ad10a7a267c29889f315022bdc58482d3155509fe46882a304fe2c42154c689153909fe13f82a3876636c46e7427f8d9215d435f865701fa234400185c7101d084628683fe823319d433b811883eb021c40540a1804a02840fa8211058600aa108c025006e00e443a84aa83eb0094050803903ea2c3c337866704221dfc31c85af1d39084637e82050aa609fc31e863883eb00940508235004a028401c83290a0208440fa82a88423009405080390652140433786670422400482384690a9e168c28183070b66167415182d50436291a108c0250142154c10889f286531ad435b86fd166608120fac1f50f590b0e0018334855329c44ef81f715510286631807f019e3cac050417b878204ea00fc01f058504be3058f55080a182c7aa812f02f6194209dc52f00e504be3058f550d5e04bc28484010d821b2c0f681ee825f04ec3058f550cea3ffc199812e8277182c7aa817b027501ae194806a8277182c7aa813b0122193420086bd0d960384067844b074e144c5d7847f0a220aa20acc60b0d9219342268c4f02760564396448380060bfa109c483042a084c71344839a120844674447b80c6022421f8b5a88f3) (ReplayFast.packedGroup 6 0xf480e8be90bc501fe7198e2f00b238d401e801101960ef403f87a11fce027471880951af61f2c04d40958842025203fce2f00fe036402c8e35077a10e401a856300be339c077846108120f947b540d9807a15da04ec0591c6a0ef40ad407f9c5e016471a83bd087200f401a8563019601fc1b2835b1c622e546bd80eb02d901fe24b84811c5e016471a83bd087200d42b1801109b61ebc3bc8f6d0f423fe47188ee90aaa112c1ff8c85081235ec075846080ef004402c8e3507aa1f2c377872501ce00d42b18461087a10dc71c8e31012207441cf8e2480b3032c01a87ab19ce158c71780591c6616f421c80ef00ee38b424e807f0812118400387a080ff01dc71680ef007a00d42b1801101962e547b58d7b06ca1f2c71886ef081e217a02cce2f1c6600d4275803d0aee0ecc06587ab19ce158c21c80ef00ee38b402c80070f4211842338791081218d431d8e25074a38e413a8c9280ef00f401a8563002201847cc90a90b3d00f601e818d1af5017670d838b1c4900f68188ce7007a01747168177006a00440c18df300ee37842038b2d1c6608642de804d0812103c2028e3080ef339c2b18e33032e00f4073801107ae01343e58409081e1b943778e3102ea1c9486884f50e5a103421a8e390c76119a02ec177019601746f080770022206471940778f1a339a02ec17700ba1bdc194405d80223b4c3a0805c809b1f2c0738816806b00d4172804c80d33db47c383a9002e04fa00ccfd11c49001e67380110196308c7dc8fe70f9601cc03b8d7b000e25243ca87b10b3209d400c40618196102420980951af500d6719804d076600d400880cb00c238b402c83db19ce38bc03f8305026a3ae471b80ff1bc201a4184407f801a38cc67380ef002205dc0c68d7b007a1f2c3738fd9013a30442048e3106ca01b432a406180c240c467340618022032c7cc86e51f0e01840e381a5034637843a08df280c300440bb818d103235ea026c04d1c5a0044719806105cd01760c18df2809b00d402682f300ba3dac1b48033073a308c279868d021501766738e33002238bc37c8ed301de0f0421c80e300b200d402e813520ae063437787cb1af501367178011019638d403f8ce7078a013420480fd1da638cc21c80ef00ba3ee482b87a10dde11843e585651af638dc0c681a90006072a02ec4091c5e016401a801101963fe41d48e31000e2f940398d7b0dce03647ec8df3013a1d040bb8eb91bc10136717803500223dac1b28e31009a017203fc059019601fa071c035021a041c0718e35097e1a347fa40fd80221be471940e3806a00842798c230d1a077a06cc18300063712058c0111f321bac38984da80c3032c02540359c5e02c40308e351c66004406583bd08de038c08380d90aca38dc7f181a9006a101c25b8ce71af6071c01e804d02ee06e40c38e3081c7038c71980b10196378407e804b19cd03f600886f91da61d0480e8df281c701847198439016200440658c6d01fa3784260855f0aba038c12c8fe319ce03bc4438df303062fc207ec06117d201646368e351c66032c06c85651c6e06a4203855d039a0864071832f05a903660308e351c660ef4058801112b102c603083e500c203f41ee406189c2018204dc7ab19cd0186719849d1c5a0184031c01112b901861da8e2e80bf032c3d5405d85c235ea026c3c50dae1f2a008ce330022013410b8ce6809b017402680110196017c0e385710a7638d404a829c80bf01740268011034e06940308de10392052c14a88a71b790176065804d00ba018402f81c480c3004410b81a51bc200446118ce70b92052c2b98dbd05c23a54805405f80ba158c0268e2f087200440658c230376017c67385bd01de01840588fb5081201542308e2d0f420d747dc83a880c3308c008805d0d9a1fba02fcab5091e3f1a02ec011042e38bc065804d038e06946f081a31be602140d38e2b032a3b6c0e4856b0872018c0088ce70b7a03bc0a58dbd05c2402c453840903fa389408a825f1c722d6c3188fb903a90136717843900c600440658177031a06140c88dbd1be6040c0268ce70b7a03bc0a58151007e378471a81a500ba0734030805f1c5a0d742588e37013638ac1d480850f063ee47bb8b5b10d6059412c8e3909fa215c2268e30813700fc4a9894901b101860cd84b11c6d017e67380851846017c1a8881b1c56389412f894910a5017e06587b080bb00440c68dbd009a339c0a88e350322032c61185730d8201743d88e2c80bb00440c28df3031a36f40268ce702a238d42b78e370ae6158c02e8e3109fa098a02ecc2300220644360818d030a1094239404d842e004201ac00319dd00466bd8061034637cc0d48e371c5e06742de80351bc2026c718804d1c5a339c2e4814b1b7a127402c8105034e38ac02e80d1073e037c02f80eb0106308c0a481c302ee063c0db88f10c5a004470d41c3826a15dc086888e833b013471680fd8196044204dc40f0a91018601a8de100ba35ec04d80fd1c6a17240a68ce71b7a3f8c1d980611c5609cc11040619c5e00341cf805f01d6020c0ce80611c6e21e471c859910d63ee41d640619c5e03ac041856502920184718816d881e3aca0a4ce390b3218ec0e140fd809a38b402e80351bc2017c6bd80eb0196308c3538ce7029636f47b18e2b01fa071475883b702ee063c2b785731be6)) (q (ReplayFast.packedGroup 6 0x3e9432b857103da3bcc0e0881b1fa2011482a40478c161b24023856d0c92195c326809100f618b2023c60b0d9209fc32640459ec600ac22690e2808707dc003404183de1fd4430403f88da089201eced5000d00ee17b8035806a17645f78235001a015a01ac00d006a15fc0eb81f917de08d41bc403597de3b5461d80d3046a015a014c6850551005e76e84c080233b54109400981a206bc08c803a800f09a40148177001235ec7198017000e03bc01e4007800e38c47178ff920ae1bbc0148177001235ec00b80351b7a0044855803d817a339a014c0170052069401a87bc8053032c00b81a5038a00d48434017800e38c47178de1002e00f47fc83b3045600a201ec0351b7a04040038e3106c210fc00880cb0f061e1c5e78ed307e60504184874121e60b2c71b8df31c5602343fb8ba311d900a66f08e2f000e38c401a8dbd0022339c01f85bd00523fe200bcde1002e38ca014c78720ae3b4c37780b50ffd00661e2807300d21b9200bc409000e38c4065840f081635ec71680550e9230f42da81771be6006407880168033065c01a8dbd020238bc0038e3100321c547cf8f7708f6059412c84fd1c6e06a442b844f1c7209841338e25048e386a00cc197006a36f400887fe802f094471240079c66001c716801100321b947cc801719cd006600382911c59005e19980071c5a00d46de80171c5e38cc00480eb08261fa421c83b502ee05e47dc8df30f42044c0ff40178126339c0738ce7000e38b400b80351b7a004471788fb02761b947b68f870ffa03040fd87ff0081001e00b8029000e35ea00bc0431af6005c0248e35006a36f40658e2f003202ac20484211c6638b43f4877b1fdd006601e8e371c6a38bc01a8dbd003237cc08180431af600440bb8051005238b200bc03d1c6e0fa400b8e32807b01140218d7b007a029c21284230196308c0d48728807b00d46de8e35008635ec02284211c5a12140238e330792102400c8df302060044065803d015205dc3eb87110e360df42c589c0807b00d46de8e350022012401e4045808635ec02980451c5a0dac22580351b7a00646f98103008635ec71a80110196308c05581770fae1c240ba81910dd20dec84684f502ca065c0cc8de11c560b8c1a04045808600a46bd4019803238dc28681af008a05dc7af40459c6638d40218d7b003238dc225850d190a38b401a8dbd002201146f081010fae1c247b690191c5d011600c8e370a1a06aa00cc0431af6061400c80431af60fa471980171c6a15942a380351b7a2ad421084231c5a3a0c24289ab0aea1b1410589b1135e176c4c04019808635ec1f48e33002e38d42b2843b006a36f40bb8ab50812108471683c9003211843d08f9f0f462ab46f040199c66010c6bd817701e2006200bcce701de005a021c0351b7a010c6f981790011010e1f48045008638dc2868e2f089638cc00481771fee3b4402c8de0808b38bc71a80351b7a0044719800902ee05e46f980451bc2016460a8e370aca013202cc0351b7a00442b1804d1c6e143460980371d91013621c819f00b101160d18ff71d8e3b04087816f17a5010e67380e7002f38d471880351b7a339c01f80111c660f542b2843b08d6010c00b8e2d090a02c2021ce31089a18ec71c40179c6a38cc2b28ce707aa10ec00880351b7a00fc03986ef0e4a1184204872d09ea339c71a8e3307aa00d46de8011007e01cc37287bb0aca10ec2a64009806a36f40088e33002e011402e81031be6023402d806119ce0024712894907ae1914605898513de08cc4e0838300d9002603085bd00c2017c1198ce7008a016c01a8dbd00ba040c6f9808d0202378400480ff002e38cc07580430022032c02687cb0812103c7f38e3106ca21d410881d91c6e386c21d8245041a38e471581a103e90186022805b1d7d017e67380110b7a1e5a02ece33006a36f4021801100ba38d41e98bef19ce413c3e5405d9c6603ac01a8dbd0086004402e8ce700be38c43dc8c1080bf001c022405d8d4e01167198e2d09b21bd47dc827a802f38cc07580351b7a010c008805f1c6a017471683c9090a136402286f5002e048202ec05f1c6a18d471980eb006a36f40218093002238bc1de8439011e10242078e3101220d940308211219a37cc27a8bef19ce01740bd40619c6638bc21c8e350c6a00440658e370aca11ac0888ce680bf18d471980351b7a010c02f8e2f00c21a9c71640618872104c1da808e80bf38cc01a8dbd0086004467388191c5a16f4026840f000e38c2014c0cb08422e54048836501da30f2003c36501220044065808300be0ecc1ed8e2f19ce111471980ef0f9610e400386e50f423db41d483af002e1664030844d1bc212c471b802905a1017e719805f00c500a6014825900ea38aa030c0110df23b4c21c8091006a36f4065874121e60c246f98e2b1c6e089c10887f704e6102471c86211c49017e71783bd01f216f202ec0351b7a05e408186e50dce05d47ec8165006a36f40bc80cb0336066471b8e2b089609e442d805c80b304042a8830880a3323480a87d6807b339c7cc86e71e62048a01ac035007a01fc71680591bc2041c7198061115e37b4673807700a235ea02cce3300be339c02c81091be601fc71680111f321b947c3874080b301646f9801101961d0476986eb013601fc71680111f3238ca02cc07f00b2) (ReplayFast.packedGroup 6 0x104287850d1ec10106149854b0d8a020c043902114a236346c98575076a13c446088ba8033003c1268bde801f022404180870d5e06b40078bc700962f42007d011035900060418087000206b48099011178d00063628177005e2f7c00080190082139c68d800f084a318c21380a518fa023a007c177010600146d882931862003a020c4e700022f7c2fa8177010a021c1b9807b012201040798185011e093c7028e01079e335a020cbdf000217d41b9807b012205dc0418005037e36c4007804100fa022c43740918b260e7200cc02f000214f4362907309e2006404890090146061429e90090112020c0438005037e04440538d91195e310402081511b06366c1078820814713c436280a2814f02240418dab0147433c2ba4091805e41cc00c8091123e13c41d98001201e2f7c29e856302ee020c04380a30326001453a80a701523654371876b1b0a36bc2d38da68153020c04380a91b1a358c371814d1afe20840fb88268153121447440a78112020c6d18dab1aca0534054400f8166003c0418087194a365418f8d8c814713c40bb80b3001e021404380f3030a023c1278db71c0a380418f8cd6811f02cc00780850112028a00cc4f120e600045ef853d02ee02cc007808501121e6c22181bf0032023c0c28425042e028e70b8cdf1b720c7c70a408f832610ac06086168033183431480890106107c21381111b5636a46d68005195e366c31f815112e500065ef8019011e00040c6841f03060ce2047c019026204b45ef80890106021c2c9839d0746107c213822f1b2100660c180188117022c037882b050e208a045c0830a2d01f60418d97194e0eec6cc407b8106021c37088ad10ee27cc45f88bb06320a1c1f18478803300646d880850106021c03d8d691ade328c0df86e30082359c6b88d6b0776083c4f9407b85c200646d88bdf09ce1834221818d030602140418d751ade328c6b583cf0139006627880a280031b142788f0f20620b840c180b3000202ec05b8085010635d465184071abe053c00c8d7080973dcc047404381b606b2017c9370d8e0bf410e82fb016a247c44c804310dd007e0178037063a3d0a009c00908de150402581311062004c348801f050a4244261401f8036000a009c01b0de60024241807b0a8204c400d846f20de437c35380090026184c11a81e7103608244a4862313e5004e098846f003601ec83790df0d4e1bcc11a801f002501ee098804b0a8220c4379800905fe0a148488deb0591012e098801b0006002400d807b001201942a0904505fe20c419a816318be01f402580a708661b4c82f892a80fb1504822883100361074401407b8a82411403282ff106211bc86f802507121b4c0d18ed7067602c4459404b88de437c2a0801b1f8a0e8201cc58d003632ec0d9401b8012059c00d88dd026d006e0f2856107021d6c23784e120c21afc00d8167007202e41f240398ad608c200bc3df0f9e409c00b400988de1a5415c8009100a138401c8381009619bc3578139080a00ac03e86951e4218cc02d869500f501f602d8695106e01ee0a28ebf01d5012e15c81ed001200e434a846f1d9613841b18837028a1fac063907e8073138434a846f115e2fa425c8edd0f9e0f7a00fc6cb0e5500260f6800901b20e3a004c1eb0012012c00f82c70581007e15c80390d2a11bc765801f009600240a282f50c2a14fc160834d00f620c40e4407b828a185429f82b9025205ac03d404b8072007c30a853f0572316c44b401f801211bc15c803917fa1a540f683a10096129c0958747003e01f416382530ba9012e23782b900722ff400486950d7e012c095807d8e8e0b1c068808b000640ec176404b80720ae42378bfd03da0e842084009801215042384009857200e42378009094e0034178400980721a542378ecb03da3f14001804b057216ac6268bfd0742185475b800918b60bc2004c46f1f8a080c06c82b910620b2436782df07260024152844080970ae406a80cf01be0b5c0e6403988de1ae46d88235007201f416384a6807311bc35c8db1046a00e416382db21c6129a01cc46f0d720ae40f6804b006e36c411a80390d5e19bc35b86950b6e0c0486d82c704ae20c425387390be2039c3e4404b88de1ae47e2866f009601f45cc80ef09be0b74071407d8d5e19bc34a80cf00fa08d42d982db05be0a02025c6b908de22bc25380ef019e012c36c40ef8d5e1a5420b8b991d6a3ccc3e48db101cd03ae35780e706ca416a073c2351e9a00aa071ced70469036617c841a80f711bc2538831014e3e4c0a181691d6201ec21740cd97de08d2065c69103a503061bf80370a860fec330821707bd02f606680cf054e425a05ac1e31dbe0d62058c16306d902ae05084168153121409284dd0e4e1c4204ec9f3161e0a24811409b8d5a0c4c416409588de18aa048c13109d9015e13b805680931b14024408f8d5e0b4a046c3b308bd01ce18c807280ff161c0b9407b8c2a126203bc6a9049501d618d817e80e7180c5d6406983e2090a031c05b0ab501861d882c700bf411435e873680bb05743f2405996d22a3a01fd01f0ec200fa02ac383176d014623e8a26809b3b5402140498d8e0802023c57b0579011630586c9008e15c47d28045009a1b044a18048809b0114364860b008e195c2b8834f103601260ac802a808b1b2430580470c9a))) (q (q (ReplayFast.packedGroup 6 0x149c265804080bb019454e405b80ca29ba002c2c70009015e0f68a1a80a301e400b404d86e2007a01fc2cb009a2e2a01cc317002d00060f68b811452000400985d11721004e01c83aa80032dcc0f68b810cfe2b945148615081225d4009806b007e00c400b86af1156400c5c786350bf22b241898c030fda175c000403f80262b9401f8313159100fe5b9851d12ea2b945a9806b007e1dbc3e383470e2e0a0c2a38452800310ec38387b50e3e1dbc0d08153068e097c1468000809714d400b404380160062020c37704a900f60b18335040d00e635786b5007100de4ba801f003236c40378163066a344200fc03d0032000c5688041003e00dc19f805100ae2c0c02186d52112012c26284e31616005c8218af501ee3012021c04300ae2c0c33f89f315022c3c14785ff21022aaa021c051008600c202bc051003e1b84019806103da2c3c0188af514961a04451808080a30cfc0e4404b88ea028481a8b9880871bcc00f40419612007c0208033161e17144f9404193e616fc581403793e600dc309801f0d6e1afc5f3804a806f00f402886bf0d6e007c3ed89f30086000c581867f201a17d437090410a06010438180570e7a016c01b805d050e290c6858a4880bb2b2c6858ace80b7007c00186f30391015e0218b030cfe000c80685f50dc23a9c3598a39159e17ac54f405193e6010c025cb030ba22c3a021c003201a1afc35b801f1fc21844155809d007a00640018b0f0bea1b8428183351892396c0208ea71596116c5664041803e22543798030807b0cac00f4037948a0a1c56a40338d860cb40019041006607b438e82cd1f3900ce30586c30cad000600087dc804f014484e8a41051e2732010c415002d006601082f91b62000c013801913e62c3c2e88b0303da0aac04e8553001a015a013d0410043006400fc0651621006600c8026803b1a5415c817100b900660108a4d00321a4c00e801f05be323a00fc57f0d260ae411a82b31e220ae43d9849704ba0034036401d80321a4c52682b900fe007411a800d0fd6007c60f401d80321a4c01082b905be2c6c337801d0012307a00ec01900420b7c58d866f0cea1a4c82e4019806602340198a4d004200dc00e82df00320ae42c884b31b9d00de17c8622806700cc0019041005a01140e44033a0820e3a010c695003a0be452682b90006008401985910b2607b401b82db007a19ec35a8f1900320584327403d8066000c01b8303064d00de01080330b220ae417a8c3b01a6038487183788067008400e82f9071d008602d801d058e0be452682b900060b2c2cb8037007a00841d1839d0b0a1fe403180330c2a1ad42d184ff09f600ac05f850b0bda1fc408082510ca61fdc55f8636807b00dc004805b00fe07ca01bc01d0572164458d85ad05b600dc07d8331081a00ac1f84037801a00742c88b1b05b616b40f482b9006e1fac031802a806f00742c88b1b05b600dc01e802b089a105a01ec59106f100765268622802f01945b2801705f62b5c0328b65002e1a3c17c8bf5067e00f452e81ed0081005e020817d151a005c0328b65003a2bdc785803c803b283400e85df16c900761d98003008601040f68a5d003a00f2020c04116ad010e50685cb16b90106020806516c9010650680410bae2bda020cf0b16c61744506403d95ae2d8c19581c906322834143832b068e1dbc301803d167e00c43408fbf0e0d00f650684e300ce17445ab401d95ae283436a832b09c63efc5b08031167e17f48144017941a0b2c0328b65043a005c0fb8b5c802f0bf410e803c801707b41a5800b18da0c94440884911e623640f0833c8017002c09581b1002d002e1c881f103d20074005845c802f04ac191813310f60e4444984e1072e3c7462680168073183c60480e504d61932017c68105d100961208d0a8033199c337877f00ca16bc30c8638801f17dc7fd400180ca00bc45c8001001e220a000c86f00020c6c0428083010e0a1c00c823f0d620604399877512e100661fe877312e10006000884a801f0064000802f010a022404188f9109622e418d800f11d211b41ba400f926e003c48386c50002010c29c8038801f00044258529003200bc45c8bab001e1cba00cc8a90002212c00c893703b6241a00cc019062624dc0428083010e14a45d5906b0e621cbc39987a91fd21dd41888663004a23a444c880710de1b0c64e8930804b002444c4019805e22e2000c937005e000400c82f9003200940428089010636740458e0a803322a400c802511720cd423a80850112020c04383131106226419090c51c2236843b2818b07fa1d1403989310d86207c4878ba71251009600c80250106021c10f88b9110601043b7874b00e6051c49840418f4e21ba012c025182a021404388b91152010419a8899064237fa020c085010e0be46fe4025803200940428087043e22e4454876d061d0096020802500f601f4025407b831201ea045c189201d01f6041808705f2362203dd00f009722e445483211131010600c8d1a804b006468d8085010e381c4838085010e1e2400c8e03035a159470280f50082421421280ad004a174a020c085010e1a6c6fe40198de607b40448087006222e4454890f12520c4c6e1400f91f23fa477b80850112021c28288a91172198c73c40018d8a14f4000800f0fde1b1400780c30a7a1fcc00c87890526) (ReplayFast.packedGroup 6 0x322002c01303da0004009803320a20aac25e80051a0d004e82884d101ee002e81f8000800f03fc73340058512111a001c0f31a6500060048001000602342e285d10182031c01d809e80070224002800b00020e6400a8349002a00040018399000e421c85a90b717de3be411a81dd003a372405e907e800f0054063800107320294018802d103a004c0598451056a025c1c2886d0182001c0298029081200e482a80e900c9004e00086cb17de08d42c18457000e025c2f08dc8800f00041cc80c3002a031c00b86cb0b06001c0168059007e024403e801300fd005e000839900da01ec18a808e802b00041cc80030d962fbc391838d006a08d411d881f04fa211c03482c9024e0424073860b1d5604bc00b400b800a00040448399000613940e08045072e1142002c08101120014340800105ee000c01680a500ba021404182b7008a139400580c701be03042bc80cf08da00a47a8400b89ca011483c88d70196013c16c4005818602242658005023604740054013862a0104050400b80020e6417b813d00f2016c02e808500c6029c68d8013047200a422b80c1012e0e5400580c6802700041cc808505ee016c10d8d1b0472000422b80870732021402e805b0d021b2c00580c70c16027c00d80c108da01da005c315005a021c05d8d0b004a30143e9809301c23fa40ab8192800b001400080c3099614941cc802d00f2016c00980a5010a11b403840058002001406184cb05ee02140318097061a036401c80150016021a002c0c10002029400282f70052030c265868100f2017404282b7002611b463b87a50cca15f4031401381b2038401c80d7010e018c005c763018d00160008399018605dc02d8085061a00e40438099015e0012000c00b011202040008079011600b405288bd0ede20a40464001805a00840008081010e0214045801300b6038c03180a5005e1d44145823c8027004c04640018042000401580c10b8a0232015c0191e7e031c2e8808c8043002c0444001810a000404540138ba2010a000c05d0002004c01882ff0056028c039851f004100ae018852b0a42019c010c03700a200fa009c3350152002c01682ff18ba02b47614001866a02a4005802d0026000405882ab0545004e0058031002618540f6844905fe03b40e7850a8027002c058805b1122018a005c085008e183c0058021003200f4082804b0d92322c0098c5901ca06d4015404b807a002c02381ed018e02940458081000201ac043831307dd00f6005804703da0abc016808100f2034c16740218016011c0f682af005a02a401080d10172017406a80788043011c0f682af007a022c018802d0152029418987b48017011c0f680c70102017c0238021006200b4031857b00160dbc04a808b010e0294340870f0e661c1c3b7860f0096302421483e9179a0d1403c830701a601d204ac0b90626302404e400b808e0084018802d0206002a02fc0630116011c0f680c706261e12023c08b00be02d405b8045055e016c0468287010202940168095008d02de02d80a5011600c401680812052023204ac51f006203641d540258436009202fc08d005a021c045805b010214ac143868100b6029405a8047814e3a62021c1ed018d00b601680c70bf2018a016c0630bfa042a00dc0e10d81005606d86468017018c05280468013002c02180090202031a004c04300160024241800b0086006c418873b005a02dc00a402d803620c400580430059006e005804300360114016c02d08b1006e09880430186002c23782c500be0e2424e82c7012a006c07d8c6b0c8e02fa04ac00d10f9017e00588af08b1006e6f28e73029e3f8c68c400b8016017c004801b1e860c2a02fc043018e03042df808c8087017c34684e3012a00260048043070e0062021c04300131a54004846f018a04cc3f282c70199031634a800908de006483080c50d72417203bc3ed0afa01da082c0e10a8202042368681011614f42a18087020a1aac28d808d020e031c08681ed1f42016a086c609021707b402d4107810201ac14b4105810a040e189808a81c70c6404540df81be038c1a940e58896039206ac15f01a9040607b808c803f0efc00f40ff87ae007a07ec3c7003d03ee1e9801e80df01bc00f40f98b96007a07bc5d7003d03d61e5801e81e70ee400f40f187a2007a077c4cf003d03ae263801e81cf13d42a240e589ea1ba200bc519002d038e2aa801681c314dc00b40df8a62005a06dc477002d0366357801680170e1c00540d58d5a1c12069c11d0185034606980d10976005c291807881a701e4296808081a3020c2948078819f15e42c788d706de22bc05d408f811e01cc033860500810196043853f010100fe032803e818f01945c0400180ca0002021c065008500de0328036807b019401e400b80ca002a061c06512e901660328058818301945c540bf80ca0e6a05dc06507d502e6032829e816f01940aa40b580ca096a059c065037902c60328222815b019440940a980ca058a053c0652149029603290028147019458e40a180ca2a1204ec06515a502460328a88811f0194508408d80ca28a2045c06515c902260328b90810f019459d408580ca2b22041c06516e502060328b5280ff019453c407d80ca28ba03dc06513c501e603289c480e701944fd406d80ca272a033c0651409018e0328b8e8083)) (q (ReplayFast.packedGroup 5 0x2d32008c03b0017003c00580170032006c00880030026171402b401b802600da00cc00300263b52008cbef0425002e00b8013001600dc0018bef0021005e030801b00bd002e54d8028800f01bc00b400580260b0a001c01f000e006c0068005008636c430f8002800b004c002400387c2000a002c01b00163bbc0028007004a008400280070036002c00c80650096007c0128db101561b042d8862f0c1a0e74001401f8036002c02580130afe000401e862f1dde16ba003c005058e004c01e8041007e002c00381e5040a0114031800d009e007c02586bb0c5e16bc0f58229030a1f7a003c009000d007e01f800d0d7a0142003c00f003e00e401e8041000e00fc006804f0092009c022800b05de004c0118029007a010401f80190512174401a84cb00b23972011c02d0ba200aa00fc03d0082001c01f800d009e0124022801f001e2d2c2e88b50803f00f40208007007e0034013804500160bbc00980190062017401e8041007e013c02480450066008c340801f005e299a011c0230996190453640338d0201142dc83470ede00bc38388350c0600ca024c0050d7a1ad435d803d0afe1c3402a884f058e01241aa40338c023cfc5bf402f98ae312c2658052804f011401e8041007e004c0188b430d02009c5488a5f16e2180c04d8ab8804f00f4020803f004d001e009803d008a01046d8802f007e006400f8007006603ec72d40079a1e03fc7314003800e000a028c40700b5006679580188093045c77d4033809203ac0284003800634b407e8e7a800300cc000400b80161b4a032c4e300010126024800080c7002c15840618016037202fc00b1d610176005821e80b7002c14240598016134202bc00b0a29014e005849480a3002c216404f80163e4a025c00b1911011e8218000808b1b54000404389d20002020c69d000100fe3628000807b1a2c000403b8d86000201cc00b15a900de0058334806b002c4aa402f80160aaa016c00b147500ae0058a3c8053002c571402780162b62012c69b000100861968000803f002c0134019801624fa007c00b000227a400d8019143600cc513801f139a0c6422a876f002a018450380310d02003c511401f80ae006600589e90036004c4ee867f001200c400c809b13c90076273800080370cac00040198bf2288a00bc0ef1a490056000832b0019004e00082f9000900360e4800b996e0002001c0f10005001e07f80f5003e34a2002c001001a002c16180051b62001c6884005800232dc0028001001b40fc00c400597de000424a80130066414411a800500de07b41c382ab001a252476a868b109a025c2bf81f10d76075c16483e700aa) (q (ReplayFast.packedGroup 2 0x11a4005860d002225bc00780051b62001c00e800c80030004004c0f9001d0006007801300ae00146d88009002e006c000806f0032007c7108d1c8013004c02b80051b62002c000801f00123474037896e80130134004811e8023004474f40218022008200fc0090739006e004895e803300245a240178012) (ReplayFast.packedGroup 1 0x8400086350015000600180051b62004c000800900ae11a40038015008e005a003c0051b62004c000800900ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31795 : (runProg 6 (evenMask 217) (s31795,get4 s31795 0) p31795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h52 h63 h64 h76 h80 h82 h84 h90 h93 h94 h99 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s31795 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z958,(R Z5150 u84 84),Z958,Z958⟩,⟨(R Z1920 u117 117),Z6224,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2786 62),Z7335,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z194,Z4248,Z194,Z194⟩,⟨(R u71 Z1175 71),(R (R Z5453 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z6616,Z2136,Z2136⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7808 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4662,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1450,Z5696,Z1450,Z1450⟩,⟨Z2316,Z6823,Z2316,Z2316⟩,Z3385⟩,⟨⟨(R Z676 u16 16),(R Z4911 u84 84),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1740,(R (R Z5862 u63 63) u127 127),Z1740,Z1740⟩,⟨(R u121 Z2541 121),(R Z6964 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z3979 u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1044,Z1044⟩,⟨Z1957,Z6408,Z1957,Z1957⟩,⟨(R Z2849 u63 63),Z7572,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z271,(R (R Z4408 u93 93) u117 117),Z271,Z271⟩,⟨Z1222,(R (R Z5517 u93 93) u117 117),Z1222,Z1222⟩,⟨(R Z2183 u122 122),Z6714,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R Z3120 u122 122)⟩,⟨⟨Z462,(R (R Z4708 u63 63) u127 127),Z462,Z462⟩,⟨Z1554,Z5725,Z1554,Z1554⟩,⟨(R u62 Z2356 62),Z6850,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3434⟩,⟨⟨(R u7 Z725 7),Z5002,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1761,Z5964,Z1761,Z1761⟩,⟨Z2626,Z7003,Z2626,Z2626⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4092,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1101 u18 18),(R (R Z5246 u63 63) u127 127),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u7 Z1992 7),(R Z6476 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u52 Z2890 52),(R Z7617 u99 99),(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨(R u7 Z315 7),Z4491,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 (R Z2240 u99 99) 107),Z6745,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨(R Z517 u43 43),(R (R Z4761 u76 76) u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1608,Z5769,Z1608,Z1608⟩,⟨(R u126 Z2393 126),(R Z6875 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3506⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1825,Z6040,Z1825,Z1825⟩,⟨(R u52 Z2671 52),Z7101,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4170 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5299 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,(R (R Z6544 u28 28) u99 99),Z2052,Z2052⟩,⟨(R u57 Z2945 57),(R (R Z7713 u99 99) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4576 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1376,Z5650,Z1376,Z1376⟩,⟨(R u107 Z2270 107),(R Z6774 u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3337⟩,⟨⟨Z615,(R (R Z4864 u76 76) u117 117),Z615,Z615⟩,⟨(R u1 Z1672 1),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2451 u127 127),Z6905,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3589⟩,⟨⟨(R u65 Z851 65),(R (R Z5107 u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6128,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u52 Z2689 52),(R Z7217 u28 28),(R u52 Z2689 52),(R u52 Z2689 52)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z967 u84 84),(R Z5165 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,Z6248,Z1924,Z1924⟩,⟨(R u62 Z2792 62),(R Z7343 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4328,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1195,Z5471,Z1195,Z1195⟩,⟨Z2159,(R (R Z6636 u99 99) u104 104),Z2159,Z2159⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z418 65),Z4676,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1464,(R (R Z5701 u63 63) u127 127),Z1464,Z1464⟩,⟨Z2330,Z6830,Z2330,Z2330⟩,Z3412⟩,⟨⟨Z683,(R Z4923 u93 93),Z683,Z683⟩,⟨Z1746,(R (R Z5867 u63 63) u127 127),Z1746,Z1746⟩,⟨(R Z2556 u117 117),(R Z6972 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3992 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1070 u93 93),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1971 u104 104),(R Z6424 u99 99),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7581 u99 99),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z294,(R (R (R Z4419 u63 63) u93 93) u127 127),Z294,Z294⟩,⟨(R Z1229 u84 84),(R Z5527 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2188 u122 122),Z6722,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z473,(R (R (R Z4719 u63 63) u117 117) u127 127),Z473,Z473⟩,⟨(R Z1577 u63 63),(R (R Z5737 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 Z2364 62),(R Z6856 u99 99),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3445⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5013,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1787 u43 43),Z5988,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2652,(R Z7022 u104 104),Z2652,Z2652⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4116,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1106,(R Z5254 u117 117),Z1106,Z1106⟩,⟨(R u7 Z1997 7),Z6497,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2908,Z7634,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z319 71),Z4508,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z5586 u63 63) u93 93) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2254,Z6756,Z2254,Z2254⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z540 u76 76),(R Z4774 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1637,Z5777,Z1637,Z1637⟩,⟨Z2403,Z6889,Z2403,Z2403⟩,Z3524⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z5059 u84 84) u93 93),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1829,Z6060,Z1829,Z1829⟩,⟨(R u52 Z2675 52),Z7109,(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4180 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2056,(R (R Z6552 u28 28) u104 104),Z2056,Z2056⟩,⟨(R u121 Z2955 121),(R Z7737 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4587 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1386,Z5658,Z1386,Z1386⟩,⟨(R u107 Z2276 107),Z6809,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3353⟩,⟨⟨Z626,(R (R (R Z4888 u63 63) u76 76) u127 127),Z626,Z626⟩,⟨(R u65 Z1695 65),Z5845,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6920,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3610⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1871,Z6148,Z1871,Z1871⟩,⟨Z2732,Z7262,Z2732,Z2732⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u52 Z977 52),(R Z5176 u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1931,Z6264,Z1931,Z1931⟩,⟨(R u126 Z2815 126),Z7364,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4348,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1203,(R (R Z5493 u63 63) u127 127),Z1203,Z1203⟩,⟨Z2164,(R Z6656 u104 104),Z2164,Z2164⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z4692 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1472,(R (R Z5707 u63 63) u127 127),Z1472,Z1472⟩,⟨Z2342,(R Z6839 u28 28),Z2342,Z2342⟩,Z3420⟩,⟨⟨(R u80 Z693 80),Z4955,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1752,(R (R Z5872 u63 63) u127 127),Z1752,Z1752⟩,⟨(R u82 Z2596 82),Z6976,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4012 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5221 u63 63) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1975,Z6448,Z1975,Z1975⟩,⟨(R Z2876 u127 127),(R Z7591 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z298,Z4440,Z298,Z298⟩,⟨(R Z1233 u84 84),(R Z5544 u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u107 Z2222 107),(R Z6726 u104 104),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u90 Z485 90),(R (R Z4727 u63 63) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1585,(R (R Z5746 u63 63) u127 127),Z1585,Z1585⟩,⟨(R u126 Z2377 126),(R Z6863 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3454⟩,⟨⟨(R u71 Z748 71),Z5019,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1791 u43 43),(R Z6004 u99 99),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2662 u99 99) u116 116),Z7037,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4132 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1114 82),(R Z5264 u117 117),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6508 u99 99),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R (R Z2927 u104 104) u116 116),(R (R Z7647 u28 28) u104 104),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4524,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1359,(R (R Z5597 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2258,Z6760,Z2258,Z2258⟩,Z3317⟩,⟨⟨Z561,(R (R (R Z4812 u63 63) u76 76) u127 127),Z561,Z561⟩,⟨(R u80 Z1642 80),(R (R Z5787 u63 63) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6893,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3534⟩,⟨⟨Z811,(R Z5091 u84 84),Z811,Z811⟩,⟨(R u52 Z1834 52),Z6080,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2679 52),Z7146,(R u52 Z2679 52),(R u52 Z2679 52)⟩,Z3764⟩⟩,⟨⟨⟨Z162,(R (R (R Z4188 u63 63) u84 84) u127 127),Z162,Z162⟩,⟨(R u71 Z1161 71),(R Z5419 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z6572,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2959 121),(R (R Z7754 u28 28) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4640,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1391,(R Z5668 u117 117),Z1391,Z1391⟩,⟨Z2285,Z6814,Z2285,Z2285⟩,Z3372⟩,⟨⟨(R Z649 u93 93),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1723,(R (R Z5851 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u80 Z2493 80),(R Z6925 u99 99),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3616⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z5136 u84 84),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1893,Z6184,Z1893,Z1893⟩,⟨Z2743,Z7320,Z2743,Z2743⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3879,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1027,(R Z5181 u84 84),Z1027,Z1027⟩,⟨Z1948,Z6280,Z1948,Z1948⟩,⟨Z2826,Z7567,Z2826,Z2826⟩⟩,⟨⟨Z267,(R (R Z4367 u63 63) u127 127),Z267,Z267⟩,⟨Z1208,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1208,Z1208⟩,⟨Z2173,(R Z6680 u104 104),Z2173,Z2173⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z436,Z4702,Z436,Z436⟩,⟨(R u62 Z1515 62),Z5712,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2347,(R (R Z6843 u28 28) u104 104),Z2347,Z2347⟩,Z3427⟩,⟨⟨(R u7 Z719 7),Z4989,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,Z5930,Z1756,Z1756⟩,⟨(R u52 Z2619 52),(R Z6985 u99 99),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4046 u63 63) u76 76) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1080,Z5235,Z1080,Z1080⟩,⟨(R u7 Z1984 7),Z6460,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2882,(R Z7596 u28 28),Z2882,Z2882⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4467 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z6741 u99 99),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,(R u126 Z3198 126)⟩,⟨⟨Z496,(R (R Z4732 u63 63) u127 127),Z496,Z496⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5751 u63 63) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2386 126),(R Z6868 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3500⟩,⟨⟨(R u80 Z788 80),(R (R Z5041 u63 63) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u52 Z1821 52),Z6020,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2667 52),Z7062,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4148 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,(R Z5273 u117 117),Z1129,Z1129⟩,⟨Z2042,Z6524,Z2042,Z2042⟩,⟨(R u57 Z2940 57),(R (R Z7692 u28 28) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4548,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1370,(R (R Z5637 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2262,Z6770,Z2262,Z2262⟩,Z3322⟩,⟨⟨Z602,(R Z4842 u76 76),Z602,Z602⟩,⟨(R Z1654 u94 94),(R Z5828 u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u107 Z2432 107),Z6897,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3550⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5098 u84 84) u117 117),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u52 Z1838 52),Z6104,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2683 52),Z7176,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3782⟩⟩,⟨⟨⟨Z180,Z4216,Z180,Z180⟩,⟨(R u71 Z1169 71),(R Z5429 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6592,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2963 121),(R (R Z7777 u99 99) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4647 u63 63) u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u90 Z1424 90),Z5691,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2304,(R Z6819 u28 28),Z2304,Z2304⟩,Z3378⟩,⟨⟨Z657,(R Z4906 u84 84),Z657,Z657⟩,⟨Z1734,(R (R Z5856 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u57 Z2509 57),Z6960,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3620⟩,⟨⟨Z938,(R Z5145 u84 84),Z938,Z938⟩,⟨Z1898,Z6200,Z1898,Z1898⟩,⟨(R u62 Z2777 62),(R Z7327 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z961,(R Z5154 u84 84),Z961,Z961⟩,⟨(R Z1921 u117 117),Z6232,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2787 62),(R Z7338 u104 104),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4251 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,Z5454,Z1182,Z1182⟩,⟨Z2145,Z6620,Z2145,Z2145⟩,⟨Z3018,(R Z7822 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z392 1),Z4668,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1455,(R (R Z5697 u63 63) u127 127),Z1455,Z1455⟩,⟨Z2319,(R Z6824 u104 104),Z2319,Z2319⟩,Z3386⟩,⟨⟨(R u80 Z679 80),(R Z4914 u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1741,(R Z5863 u117 117),Z1741,Z1741⟩,⟨(R u121 Z2542 121),Z6965,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z3983 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1046,Z1046⟩,⟨Z1959,(R Z6412 u28 28),Z1959,Z1959⟩,⟨(R Z2850 u63 63),Z7577,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z288,(R Z4412 u93 93),Z288,Z288⟩,⟨Z1223,(R Z5519 u93 93),Z1223,Z1223⟩,⟨(R Z2185 u122 122),Z6715,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R Z464 u26 26),(R Z4712 u117 117),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1555,(R (R Z5731 u63 63) u127 127),Z1555,Z1555⟩,⟨(R u62 Z2358 62),(R Z6851 u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3439⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5005,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1762,Z5968,Z1762,Z1762⟩,⟨Z2630,Z7010,Z2630,Z2630⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4102,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1102 u18 18),Z5247,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u7 Z1993 7),Z6484,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u52 Z2891 52),Z7622,(R u52 Z2891 52),(R u52 Z2891 52)⟩⟩,⟨⟨(R u7 Z316 7),Z4492,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5581 u93 93) u117 117),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6748,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4764 u76 76) u84 84) u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5773 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2394 126),Z6884,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3517⟩,⟨⟨(R u80 Z804 80),(R (R Z5055 u63 63) u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u52 Z1826 52),Z6049,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2672 52),Z7103,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4171 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5302 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2053,(R Z6548 u28 28),Z2053,Z2053⟩,⟨(R u57 Z2947 57),(R Z7723 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4580,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1379,(R (R Z5651 u63 63) u127 127),Z1379,Z1379⟩,⟨(R u107 Z2271 107),Z6776,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3341⟩,⟨⟨Z620,(R (R (R Z4867 u63 63) u76 76) u127 127),Z620,Z620⟩,⟨(R u1 Z1674 1),(R (R Z5836 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2454,Z6909,Z2454,Z2454⟩,Z3591⟩,⟨⟨(R u65 Z853 65),(R (R Z5113 u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z6132 u28 28),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2723,Z7232,Z2723,Z2723⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3868,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z968 u84 84),(R (R Z5168 u84 84) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1925,Z6252,Z1925,Z1925⟩,⟨(R u126 Z2809 126),(R Z7356 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4332,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1197,(R (R Z5472 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2161,(R Z6640 u99 99),Z2161,Z2161⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z421 65),Z4684,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1469,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1469,Z1469⟩,⟨Z2332,(R Z6832 u99 99),Z2332,Z2332⟩,Z3413⟩,⟨⟨Z687,Z4924,Z687,Z687⟩,⟨Z1749,(R (R Z5868 u63 63) u127 127),Z1749,Z1749⟩,⟨Z2560,Z6973,Z2560,Z2560⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3999 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1072 u117 117),Z5210,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1972 u104 104),Z6428,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7588 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z295,(R (R (R Z4420 u63 63) u93 93) u127 127),Z295,Z295⟩,⟨(R Z1230 u84 84),(R (R (R Z5531 u63 63) u93 93) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u107 Z2216 107),Z6723,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u90 Z476 90),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1578 u63 63),Z5738,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 Z2365 62),Z6857,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3446⟩,⟨⟨(R u71 Z742 71),Z5014,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,(R Z5992 u28 28),Z1788,Z1788⟩,⟨Z2657,Z7023,Z2657,Z2657⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4119 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1108 82),(R (R Z5257 u63 63) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u71 Z2018 71),Z6499,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2913,(R Z7636 u99 99),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4510 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,Z5587,Z1341,Z1341⟩,⟨Z2255,(R Z6757 u99 99),Z2255,Z2255⟩,(R u126 Z3305 126)⟩,⟨⟨Z548,(R Z4778 u76 76),Z548,Z548⟩,⟨(R u80 Z1638 80),(R (R Z5778 u63 63) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2405,Z6890,Z2405,Z2405⟩,Z3528⟩,⟨⟨(R u80 Z808 80),(R Z5071 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u52 Z1830 52),(R Z6064 u28 28),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2676 52),(R (R Z7132 u28 28) u104 104),(R u52 Z2676 52),(R u52 Z2676 52)⟩,Z3761⟩⟩,⟨⟨⟨Z141,(R Z4184 u84 84),Z141,Z141⟩,⟨(R u7 Z1148 7),Z5310,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z6556 u28 28),Z2083,Z2083⟩,⟨(R u121 Z2956 121),(R (R Z7743 u28 28) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4588 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1388,(R Z5659 u117 117),Z1388,Z1388⟩,⟨Z2279,(R Z6811 u99 99),Z2279,Z2279⟩,Z3355⟩,⟨⟨Z632,(R Z4891 u76 76),Z632,Z632⟩,⟨(R u65 Z1703 65),(R (R Z5846 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6921,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3613⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z5132 u84 84),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1876,(R Z6152 u104 104),Z1876,Z1876⟩,⟨Z2735,Z7268,Z2735,Z2735⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u52 Z980 52),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1937,(R Z6268 u99 99),Z1937,Z1937⟩,⟨(R u126 Z2816 126),Z7367,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z247,(R Z4356 u117 117),Z247,Z247⟩,⟨Z1205,(R Z5495 u117 117),Z1205,Z1205⟩,⟨Z2167,Z6664,Z2167,Z2167⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z428 65),(R Z4696 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1504 62),Z5709,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2344,(R Z6840 u28 28),Z2344,Z2344⟩,Z3422⟩,⟨⟨(R Z703 u94 94),(R (R Z4965 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1753,Z5890,Z1753,Z1753⟩,⟨(R u82 Z2605 82),(R Z6977 u104 104),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4020 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R Z5222 u93 93),Z1076,Z1076⟩,⟨(R Z1976 u104 104),Z6452,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7592 u28 28) u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),Z4448,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1234 u84 84),(R (R (R Z5550 u63 63) u93 93) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u107 Z2225 107),Z6727,(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u90 Z486 90),(R (R Z4728 u63 63) u127 127),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1600 u93 93),(R Z5747 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2380 126),(R (R Z6864 u99 99) u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3456⟩,⟨⟨(R u71 Z749 71),(R (R Z5020 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,Z6008,Z1818,Z1818⟩,⟨(R (R Z2663 u99 99) u116 116),Z7041,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3729⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4136 u84 84) u93 93),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1115 82),Z5265,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2035,Z6512,Z2035,Z2035⟩,⟨(R Z2928 u104 104),(R Z7648 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z325 71),Z4528,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1363 u28 28),Z5606,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,Z6761,Z2259,Z2259⟩,Z3318⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u80 Z1649 80),(R (R Z5788 u63 63) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6894 u99 99),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3545⟩,⟨⟨(R u1 Z823 1),(R Z5092 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1835 52),(R Z6084 u104 104),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2680 52),(R Z7147 u104 104),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3775⟩⟩,⟨⟨⟨Z163,Z4204,Z163,Z163⟩,⟨(R u71 Z1163 71),(R Z5425 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),(R Z6576 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2960 121),(R (R Z7759 u28 28) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4644,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1392,Z5670,Z1392,Z1392⟩,⟨(R Z2294 u76 76),Z6815,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3373⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4902 u63 63) u76 76) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1724,(R (R Z5852 u63 63) u127 127),Z1724,Z1724⟩,⟨(R u80 Z2499 80),Z6926,(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3617⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R (R Z5137 u63 63) u84 84) u127 127),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1894,Z6188,Z1894,Z1894⟩,⟨Z2744,(R Z7322 u28 28),Z2744,Z2744⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1032,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1032,Z1032⟩,⟨Z1949,Z6284,Z1949,Z1949⟩,⟨Z2828,(R Z7568 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z268,(R (R Z4368 u63 63) u127 127),Z268,Z268⟩,⟨Z1210,(R (R Z5507 u63 63) u127 127),Z1210,Z1210⟩,⟨Z2175,(R Z6688 u104 104),Z2175,Z2175⟩,Z3116⟩,⟨⟨Z440,Z4704,Z440,Z440⟩,⟨(R u62 Z1516 62),(R Z5713 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2348,(R Z6844 u28 28),Z2348,Z2348⟩,Z3428⟩,⟨⟨(R u7 Z720 7),Z4991,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,Z5942,Z1758,Z1758⟩,⟨(R u52 Z2620 52),Z6986,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4052 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1086,Z5241,Z1086,Z1086⟩,⟨(R u7 Z1986 7),Z6464,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u52 Z2884 52),Z7608,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z310 7),Z4471,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6742,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,(R u126 Z3201 126)⟩,⟨⟨Z499,(R (R (R Z4754 u76 76) u84 84) u93 93),Z499,Z499⟩,⟨(R Z1604 u127 127),(R (R Z5752 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2388 126),(R Z6869 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3501⟩,⟨⟨(R u80 Z794 80),(R (R Z5046 u63 63) u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1822,Z6028,Z1822,Z1822⟩,⟨(R u52 Z2668 52),Z7095,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3750⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4152 u84 84),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u7 Z1132 7),(R (R Z5276 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2044,Z6532,Z2044,Z2044⟩,⟨(R u57 Z2941 57),(R Z7700 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4560,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1372,(R (R Z5642 u63 63) u127 127),Z1372,Z1372⟩,⟨(R Z2264 u43 43),Z6771,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3326⟩,⟨⟨Z605,(R (R Z4845 u76 76) u117 117),Z605,Z605⟩,⟨Z1659,Z5829,Z1659,Z1659⟩,⟨(R u107 Z2434 107),Z6898,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3551⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z5100 u84 84),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1859,Z6108,Z1859,Z1859⟩,⟨(R u52 Z2684 52),(R Z7178 u28 28),(R u52 Z2684 52),(R u52 Z2684 52)⟩,Z3783⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4224,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1171 71),Z5431,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6600,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7798 u99 99) u104 104),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4648 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1427,(R (R Z5692 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2308,Z6820,Z2308,Z2308⟩,Z3380⟩,⟨⟨Z659,(R (R Z4907 u84 84) u93 93),Z659,Z659⟩,⟨Z1735,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1735,Z1735⟩,⟨(R u57 Z2512 57),(R Z6961 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3632⟩,⟨⟨Z940,(R Z5146 u84 84),Z940,Z940⟩,⟨Z1902,(R Z6208 u99 99),Z1902,Z1902⟩,⟨(R u62 Z2780 62),Z7332,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R Z5155 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1922 u117 117),Z6244,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2789 62),Z7339,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4252 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1183,Z5462,Z1183,Z1183⟩,⟨Z2151,Z6628,Z2151,Z2151⟩,⟨(R u57 Z3020 57),(R (R Z7823 u99 99) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4670 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1459,Z5699,Z1459,Z1459⟩,⟨Z2320,Z6826,Z2320,Z2320⟩,Z3388⟩,⟨⟨(R u80 Z680 80),(R Z4918 u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1743,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z6967,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3984 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1047,(R Z5190 u84 84),Z1047,Z1047⟩,⟨Z1960,Z6416,Z1960,Z1960⟩,⟨Z2857,(R Z7578 u28 28),Z2857,Z2857⟩⟩,⟨⟨Z291,(R Z4416 u93 93),Z291,Z291⟩,⟨Z1224,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1224,Z1224⟩,⟨(R Z2186 u122 122),Z6719,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R Z466 u26 26),(R Z4716 u117 117),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1556,Z5732,Z1556,Z1556⟩,⟨(R u62 Z2360 62),Z6852,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3441⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5006,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1763,Z5980,Z1763,Z1763⟩,⟨Z2631,Z7012,Z2631,Z2631⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4108 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1103 82),Z5248,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u7 Z1995 7),Z6492,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u52 Z2897 52),(R Z7623 u104 104),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4496,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2242,Z6752,Z2242,Z2242⟩,(R u126 Z3302 126)⟩,⟨⟨(R u107 Z535 107),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5774,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2396,Z6885,Z2396,Z2396⟩,Z3519⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5056 u63 63) u127 127),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1827,Z6052,Z1827,Z1827⟩,⟨(R u52 Z2673 52),Z7107,(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5306 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2054,(R (R Z6549 u28 28) u104 104),Z2054,Z2054⟩,⟨(R u57 Z2948 57),(R (R Z7734 u28 28) u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z334,Z4584,Z334,Z334⟩,⟨Z1381,(R (R Z5652 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u107 Z2273 107),Z6806,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3351⟩,⟨⟨Z621,(R (R (R Z4882 u63 63) u76 76) u127 127),Z621,Z621⟩,⟨(R u65 Z1692 65),(R (R Z5837 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z6911,Z2459,Z2459⟩,Z3594⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z6136,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨Z2729,(R (R Z7252 u28 28) u104 104),Z2729,Z2729⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3873,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z969,(R (R (R Z5171 u63 63) u84 84) u127 127),Z969,Z969⟩,⟨Z1927,(R Z6256 u28 28),Z1927,Z1927⟩,⟨(R u126 Z2812 126),(R (R Z7357 u28 28) u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4340,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1199,(R (R Z5487 u63 63) u127 127),Z1199,Z1199⟩,⟨Z2162,(R Z6644 u99 99),Z2162,Z2162⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u65 Z422 65),Z4688,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1470,Z5705,Z1470,Z1470⟩,⟨Z2336,(R Z6834 u104 104),Z2336,Z2336⟩,Z3415⟩,⟨⟨(R u80 Z689 80),Z4935,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1750,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1750,Z1750⟩,⟨(R u52 Z2572 52),Z6974,(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4000 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5216,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1973 u104 104),(R Z6432 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2874 u117 117),(R Z7589 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z296,Z4423,Z296,Z296⟩,⟨(R Z1231 u84 84),(R Z5534 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u107 Z2219 107),(R Z6724 u99 99),(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u90 Z483 90),Z4724,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1579 u63 63),(R Z5739 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2367 62),(R Z6858 u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3447⟩,⟨⟨(R u71 Z745 71),Z5015,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1789 u43 43),Z5996,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2660 u99 99) u116 116),Z7026,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3715⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4120 u63 63) u127 127),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1109 82),Z5258,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u71 Z2019 71),Z6500,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2925 u104 104) u116 116),Z7637,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4512 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1352,Z5591,Z1352,Z1352⟩,⟨Z2256,Z6758,Z2256,Z2256⟩,(R u126 Z3306 126)⟩,⟨⟨Z550,(R Z4781 u76 76),Z550,Z550⟩,⟨Z1639,Z5780,Z1639,Z1639⟩,⟨(R (R Z2422 u43 43) u63 63),(R Z6891 u28 28),(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,Z3530⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1831,Z6068,Z1831,Z1831⟩,⟨(R u52 Z2677 52),(R Z7133 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3762⟩⟩,⟨⟨⟨Z158,(R (R (R Z4186 u63 63) u84 84) u127 127),Z158,Z158⟩,⟨(R u7 Z1149 7),(R (R Z5311 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),(R Z6560 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4624,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1389,Z5661,Z1389,Z1389⟩,⟨Z2280,Z6812,Z2280,Z2280⟩,Z3357⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4893 u63 63) u76 76) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1704 65),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2484 80),(R Z6922 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3614⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z5133 u84 84),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1879,Z6168,Z1879,Z1879⟩,⟨Z2738,(R (R Z7273 u99 99) u104 104),Z2738,Z2738⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u52 Z989 52),(R Z5178 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1945,Z6272,Z1945,Z1945⟩,⟨(R u126 Z2818 126),Z7371,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z262,Z4364,Z262,Z262⟩,⟨Z1206,(R (R Z5498 u63 63) u127 127),Z1206,Z1206⟩,⟨Z2169,Z6672,Z2169,Z2169⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u65 Z430 65),Z4698,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1509 62),Z5710,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2345,(R (R Z6841 u28 28) u99 99),Z2345,Z2345⟩,Z3424⟩,⟨⟨Z705,(R Z4966 u93 93),Z705,Z705⟩,⟨Z1754,Z5906,Z1754,Z1754⟩,⟨(R (R Z2607 u116 116) u122 122),Z6978,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4024 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1078,(R Z5233 u93 93),Z1078,Z1078⟩,⟨Z1977,(R Z6453 u28 28),Z1977,Z1977⟩,⟨Z2878,(R Z7593 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z304 7),Z4452,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,(R Z5563 u93 93),Z1235,Z1235⟩,⟨(R u107 Z2228 107),Z6728,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 Z3195 126)⟩,⟨⟨(R Z488 u76 76),(R (R Z4730 u63 63) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2382 126),(R Z6865 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3458⟩,⟨⟨(R u71 Z751 71),Z5029,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,(R Z6012 u104 104),Z1819,Z1819⟩,⟨(R (R Z2664 u99 99) u116 116),Z7044,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4140 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z1121 82),(R (R Z5267 u63 63) u127 127),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2036,(R Z6516 u104 104),Z2036,Z2036⟩,⟨(R (R Z2929 u104 104) u116 116),Z7654,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4536,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1365 u28 28),(R (R Z5616 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2260,Z6766,Z2260,Z2260⟩,Z3319⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4832 u76 76),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u80 Z1651 80),(R (R Z5822 u63 63) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u107 Z2428 107),Z6895,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3546⟩,⟨⟨(R u1 Z827 1),(R Z5094 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1836,Z6092,Z1836,Z1836⟩,⟨(R u52 Z2681 52),(R (R Z7153 u99 99) u104 104),(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3778⟩⟩,⟨⟨⟨Z164,Z4206,Z164,Z164⟩,⟨(R u71 Z1165 71),(R Z5426 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z6580,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),(R (R Z7762 u28 28) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4645 u63 63) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1393,(R (R Z5671 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2295,Z6817,Z2295,Z2295⟩,Z3375⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4903 u63 63) u76 76) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1726,Z5854,Z1726,Z1726⟩,⟨(R Z2501 u104 104),Z6928,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3618⟩,⟨⟨Z917,(R Z5138 u84 84),Z917,Z917⟩,⟨Z1895,Z6192,Z1895,Z1895⟩,⟨Z2772,(R Z7325 u99 99),Z2772,Z2772⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3966,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1038,(R Z5184 u84 84),Z1038,Z1038⟩,⟨Z1950,Z6292,Z1950,Z1950⟩,⟨Z2837,Z7569,Z2837,Z2837⟩⟩,⟨⟨Z269,(R Z4376 u93 93),Z269,Z269⟩,⟨Z1212,(R (R Z5508 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2177,Z6708,Z2177,Z2177⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨Z453,(R (R Z4706 u63 63) u127 127),Z453,Z453⟩,⟨(R u62 Z1520 62),Z5715,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2351 62),Z6848,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3430⟩,⟨⟨(R u7 Z722 7),Z4995,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1759,Z5956,Z1759,Z1759⟩,⟨(R u52 Z2623 52),(R Z6995 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4064,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1098 u18 18),Z5244,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u7 Z1987 7),(R Z6468 u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u52 Z2885 52),(R Z7612 u99 99),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z311 7),Z4472,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5577 u93 93) u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u107 Z2238 107),(R Z6743 u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 Z3202 126)⟩,⟨⟨Z514,(R (R Z4758 u76 76) u84 84),Z514,Z514⟩,⟨(R (R Z1605 u93 93) u127 127),Z5761,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2390 126),Z6871,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3503⟩,⟨⟨(R u80 Z798 80),(R Z5047 u117 117),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1823,Z6032,Z1823,Z1823⟩,⟨(R u52 Z2669 52),(R Z7097 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4160 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5291 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2047,(R Z6533 u28 28),Z2047,Z2047⟩,⟨(R u57 Z2942 57),Z7701,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4564,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1373,(R (R Z5646 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2268,(R Z6772 u99 99),Z2268,Z2268⟩,Z3328⟩,⟨⟨Z606,(R (R (R Z4848 u63 63) u76 76) u127 127),Z606,Z606⟩,⟨(R u1 Z1663 1),(R (R Z5831 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2438 107),Z6900,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3572⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z6120,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R u52 Z2685 52),Z7179,(R u52 Z2685 52),(R u52 Z2685 52)⟩,Z3795⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4240 u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1172 71),Z5443,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R Z6604 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7799 u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4656,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u90 Z1433 90),Z5693,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2310,Z6821,Z2310,Z2310⟩,Z3382⟩,⟨⟨Z660,(R Z4909 u84 84),Z660,Z660⟩,⟨Z1738,Z5860,Z1738,Z1738⟩,⟨(R u57 Z2518 57),Z6962,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3633⟩,⟨⟨Z942,(R (R (R Z5147 u63 63) u84 84) u127 127),Z942,Z942⟩,⟨(R Z1918 u117 117),Z6212,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u62 Z2781 62),(R Z7333 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5156 u63 63) u84 84) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1923 u117 117),Z6245,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2790 62),Z7340,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4316 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1193,(R (R Z5463 u63 63) u127 127),Z1193,Z1193⟩,⟨Z2157,(R Z6632 u99 99),Z2157,Z2157⟩,⟨(R u57 Z3022 57),(R (R Z7824 u99 99) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4671 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,Z5700,Z1461,Z1461⟩,⟨Z2323,(R Z6829 u28 28),Z2323,Z2323⟩,Z3390⟩,⟨⟨(R u80 Z682 80),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1744,Z5866,Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z6971,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3991 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1049,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1049,Z1049⟩,⟨Z1969,Z6420,Z1969,Z1969⟩,⟨Z2858,Z7579,Z2858,Z2858⟩⟩,⟨⟨Z293,(R (R (R Z4418 u63 63) u93 93) u127 127),Z293,Z293⟩,⟨Z1228,(R Z5522 u93 93),Z1228,Z1228⟩,⟨(R Z2187 u122 122),Z6720,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3124⟩,⟨⟨(R u90 Z472 90),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1574,Z5736,Z1574,Z1574⟩,⟨(R u62 Z2362 62),Z6853,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3443⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5011 u63 63) u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1764,Z5984,Z1764,Z1764⟩,⟨Z2632,(R Z7018 u99 99),Z2632,Z2632⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4112,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,Z5253,Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R Z6496 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2902 u64 64),(R Z7633 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4504,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2253,Z6755,Z2253,Z2253⟩,(R u126 Z3303 126)⟩,⟨⟨(R u107 Z538 107),(R Z4772 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5775 u117 117),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2401,Z6888,Z2401,Z2401⟩,Z3521⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5058 u84 84),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u52 Z1828 52),Z6056,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2674 52),(R Z7108 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4176 u84 84) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5307 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2055,(R (R Z6551 u28 28) u104 104),Z2055,Z2055⟩,⟨(R u121 Z2954 121),(R (R Z7736 u28 28) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4586 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1384,Z5656,Z1384,Z1384⟩,⟨(R u107 Z2274 107),(R Z6808 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3352⟩,⟨⟨Z625,(R Z4884 u76 76),Z625,Z625⟩,⟨(R u65 Z1694 65),(R (R Z5842 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2475 u64 64),Z6919,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3596⟩,⟨⟨(R u82 Z897 82),(R Z5125 u84 84),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6144 u99 99),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2731,(R Z7253 u28 28),Z2731,Z2731⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z976,(R Z5175 u84 84),Z976,Z976⟩,⟨Z1928,Z6260,Z1928,Z1928⟩,⟨(R u126 Z2813 126),(R Z7358 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4344,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1200,Z5492,Z1200,Z1200⟩,⟨Z2163,(R Z6652 u99 99),Z2163,Z2163⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z4691 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1471,(R (R Z5706 u63 63) u127 127),Z1471,Z1471⟩,⟨Z2339,Z6835,Z2339,Z2339⟩,Z3417⟩,⟨⟨(R u80 Z691 80),Z4954,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1751,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1751,Z1751⟩,⟨(R Z2585 u18 18),(R Z6975 u99 99),(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4008 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5220,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1974 u104 104),Z6440,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7590 u28 28) u99 99),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z297,Z4432,Z297,Z297⟩,⟨Z1232,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1232,Z1232⟩,⟨(R u107 Z2221 107),Z6725,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z484,(R (R Z4725 u63 63) u127 127),Z484,Z484⟩,⟨Z1584,(R (R Z5742 u63 63) u127 127),Z1584,Z1584⟩,⟨(R u62 Z2368 62),Z6859,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3451⟩,⟨⟨(R u71 Z746 71),Z5018,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1790 u43 43),Z6000,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2661 u116 116),Z7033,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4124 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1112,Z5262,Z1112,Z1112⟩,⟨(R u71 Z2023 71),Z6504,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2926 u116 116),(R Z7646 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4516,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,(R Z5594 u117 117),Z1358,Z1358⟩,⟨Z2257,(R Z6759 u104 104),Z2257,Z2257⟩,(R Z3315 u127 127)⟩,⟨⟨Z555,(R Z4802 u76 76),Z555,Z555⟩,⟨(R u80 Z1640 80),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2423 u43 43),Z6892,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3531⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z5088 u84 84) u93 93),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1833,(R Z6076 u99 99),Z1833,Z1833⟩,⟨(R u52 Z2678 52),Z7141,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3763⟩⟩,⟨⟨⟨Z161,(R (R (R Z4187 u63 63) u84 84) u127 127),Z161,Z161⟩,⟨(R u71 Z1158 71),(R (R Z5312 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6568 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2958 121),(R (R Z7753 u28 28) u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4636 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1390,(R (R Z5662 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2282,(R Z6813 u104 104),Z2282,Z2282⟩,Z3359⟩,⟨⟨Z647,(R (R (R Z4897 u63 63) u76 76) u127 127),Z647,Z647⟩,⟨Z1712,Z5850,Z1712,Z1712⟩,⟨(R u80 Z2487 80),Z6924,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3615⟩,⟨⟨(R u82 Z909 82),(R Z5135 u84 84),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1888,Z6172,Z1888,Z1888⟩,⟨Z2740,(R Z7283 u104 104),Z2740,Z2740⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R Z5180 u84 84),Z1023,Z1023⟩,⟨Z1946,(R Z6276 u104 104),Z1946,Z1946⟩,⟨Z2825,Z7384,Z2825,Z2825⟩⟩,⟨⟨Z265,(R (R Z4366 u63 63) u127 127),Z265,Z265⟩,⟨Z1207,(R (R Z5502 u63 63) u127 127),Z1207,Z1207⟩,⟨Z2171,(R Z6676 u104 104),Z2171,Z2171⟩,Z3071⟩,⟨⟨(R u65 Z431 65),Z4700,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1510 62),Z5711,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2346,(R Z6842 u28 28),Z2346,Z2346⟩,Z3425⟩,⟨⟨(R u7 Z716 7),(R Z4977 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,Z5918,Z1755,Z1755⟩,⟨Z2613,Z6984,Z2613,Z2613⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4036 u76 76) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R Z6456 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2881,(R Z7594 u28 28),Z2881,Z2881⟩⟩,⟨⟨(R u7 Z308 7),Z4464,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2234 107),Z6739,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 Z3197 126)⟩,⟨⟨Z493,(R (R Z4731 u63 63) u127 127),Z493,Z493⟩,⟨(R (R Z1602 u93 93) u127 127),Z5750,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 Z2384 126),(R Z6866 u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3498⟩,⟨⟨(R u80 Z787 80),Z5036,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1820,Z6016,Z1820,Z1820⟩,⟨(R Z2665 u99 99),Z7056,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3733⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4144 u84 84),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1126 u94 94),Z5271,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2041,Z6519,Z2041,Z2041⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7672 u99 99),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4540 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1369,(R (R Z5631 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2261,Z6767,Z2261,Z2261⟩,Z3320⟩,⟨⟨Z599,(R (R (R Z4837 u63 63) u76 76) u127 127),Z599,Z599⟩,⟨(R u80 Z1652 80),(R (R Z5827 u63 63) u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2429,(R Z6896 u104 104),Z2429,Z2429⟩,Z3547⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5095 u84 84),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u52 Z1837 52),Z6100,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2682 52),(R Z7158 u104 104),(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z3780⟩⟩,⟨⟨⟨Z166,Z4207,Z166,Z166⟩,⟨(R u71 Z1167 71),(R (R Z5427 u93 93) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6584 u104 104),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2962 121),(R Z7765 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4646 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1421 90),(R (R Z5686 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2299,Z6818,Z2299,Z2299⟩,Z3376⟩,⟨⟨Z652,(R Z4904 u84 84),Z652,Z652⟩,⟨Z1729,Z5855,Z1729,Z1729⟩,⟨Z2507,Z6959,Z2507,Z2507⟩,Z3619⟩,⟨⟨Z926,(R Z5141 u84 84),Z926,Z926⟩,⟨Z1897,(R Z6196 u28 28),Z1897,Z1897⟩,⟨(R u62 Z2774 62),Z7326,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3976 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1041,(R Z5185 u84 84),Z1041,Z1041⟩,⟨Z1956,Z6404,Z1956,Z1956⟩,⟨Z2848,(R Z7571 u99 99),Z2848,Z2848⟩⟩,⟨⟨Z270,(R Z4380 u93 93),Z270,Z270⟩,⟨Z1217,(R Z5509 u93 93),Z1217,Z1217⟩,⟨Z2180,Z6713,Z2180,Z2180⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R Z461 u26 26),(R (R Z4707 u63 63) u127 127),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1553,(R (R Z5716 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u62 Z2354 62),(R Z6849 u99 99),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3433⟩,⟨⟨(R u7 Z723 7),(R (R Z5001 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1760,Z5960,Z1760,Z1760⟩,⟨Z2625,(R (R Z6996 u28 28) u104 104),Z2625,Z2625⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4080,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1100,Z5245,Z1100,Z1100⟩,⟨(R u7 Z1990 7),Z6472,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2888,(R (R Z7613 u99 99) u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z314 7),Z4475,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1276 121),(R Z5578 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6744,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z515 u43 43),(R (R Z4760 u76 76) u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1606,(R (R Z5767 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u126 Z2391 126),(R Z6874 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3505⟩,⟨⟨(R u80 Z799 80),(R (R Z5050 u63 63) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u52 Z1824 52),Z6036,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2670 52),(R Z7100 u99 99),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5297 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2051,(R Z6536 u28 28),Z2051,Z2051⟩,⟨(R u57 Z2943 57),Z7708,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4570,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1375,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1375,Z1375⟩,⟨(R u107 Z2269 107),Z6773,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3335⟩,⟨⟨Z609,(R Z4863 u76 76),Z609,Z609⟩,⟨(R u1 Z1666 1),(R Z5832 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2440 107),Z6901,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3574⟩,⟨⟨(R u65 Z849 65),(R (R Z5103 u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1866 u99 99) u104 104),Z6124,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u52 Z2686 52),Z7185,(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3801⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4244,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1174 71),(R Z5450 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R Z6612 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7804,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z387,(R Z4660 u117 117),Z387,Z387⟩,⟨(R (R Z1445 u76 76) u84 84),Z5695,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2313,(R Z6822 u99 99),Z2313,Z2313⟩,Z3384⟩,⟨⟨(R Z675 u16 16),(R Z4910 u84 84),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1739,(R (R Z5861 u63 63) u127 127),Z1739,Z1739⟩,⟨(R u121 Z2535 121),Z6963,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3641⟩,⟨⟨Z943,(R Z5149 u84 84),Z943,Z943⟩,⟨Z1919,(R Z6216 u104 104),Z1919,Z1919⟩,⟨(R u62 Z2783 62),Z7334,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31795 ok31795)
