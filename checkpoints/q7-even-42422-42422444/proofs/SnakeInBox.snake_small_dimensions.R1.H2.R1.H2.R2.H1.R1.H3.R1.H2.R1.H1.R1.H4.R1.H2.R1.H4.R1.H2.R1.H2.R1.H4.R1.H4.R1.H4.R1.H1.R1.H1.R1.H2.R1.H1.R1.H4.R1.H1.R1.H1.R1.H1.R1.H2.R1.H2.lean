import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s31844 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85764591550475) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 16107044904) (lf 1351717) (lf 1351717)) (node (lf 5436465223) (lf 9150593986731289870426) (lf 5436465223) (lf 5436465223)) (node (lf 132507192074449) (lf 792718202718519322) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 900799099506311300) (lf 1026920777309929479) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 8412679162496524402732) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400518164) (lf 8191237149027105013768) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1941725) (lf 855780697229885476) (lf 1941725) (lf 1941725))) (node (node (lf 1204243) (lf 1026937269984591883) (lf 1204243) (lf 1204243)) (node (lf 105015777091763) (lf 1117002666804314170) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510321693) (lf 891817189219811340) (lf 6510321693) (lf 6510321693)) (node (lf 3178785) (lf 7453376415266868084784) (lf 3178785) (lf 3178785))) (node (node (lf 120407194837147) (lf 8412580074508629049372) (lf 120407194837147) (lf 120407194837147)) (node (lf 55530236715075) (lf 8412670170690432434248) (lf 55530236715075) (lf 55530236715075)) (node (lf 129757943210180) (lf 127553415413782) (lf 129757943210180) (lf 129757943210180)) (node (lf 3375445) (lf 127556502880324) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597573) (lf 1008892087766876188) (lf 1597573) (lf 1597573)) (node (lf 10846892702916925472774) (lf 1117015860944044072) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14966972615) (lf 630578716770140168) (lf 14966972615) (lf 14966972615)) (node (lf 9445818464106941382832) (lf 8781532969282489057306) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 95118293049477) (lf 900825483422728199) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040583343) (lf 1116992771199549494) (lf 16040583343) (lf 16040583343)) (node (lf 122609976631495) (lf 666609716570521612) (lf 122609976631495) (lf 122609976631495)) (node (lf 3252619) (lf 104465954029606) (lf 3252619) (lf 3252619))) (node (node (lf 46731190509587) (lf 1026943869403299936) (lf 46731190509587) (lf 46731190509587)) (node (lf 136902151184567) (lf 1026940568519524410) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376087631) (lf 7674521155976508391444) (lf 6376087631) (lf 6376087631)) (node (lf 3162411) (lf 114361961480272) (lf 3162411) (lf 3162411))) (node (node (lf 51129505521677) (lf 136349911810076) (lf 51129505521677) (lf 51129505521677)) (node (lf 8412670170696942895236) (lf 9150611991234194735176) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130857454583974) (lf 891813891356016662) (lf 130857454583974) (lf 130857454583974)) (node (lf 3342687) (lf 127556905533514) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483134469) (lf 123151745089547) (lf 2483134469) (lf 2483134469)) (node (lf 32438613270563) (lf 1008900880973905964) (lf 32438613270563) (lf 32438613270563)) (node (lf 132505178546321) (lf 855774098280972296) (lf 132505178546321) (lf 132505178546321)) (node (lf 958549) (lf 891809487940616224) (lf 958549) (lf 958549))) (node (node (lf 1187975) (lf 981894679258415176) (lf 1187975) (lf 1187975)) (node (lf 132504104607917) (lf 123157516910646) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769431) (lf 7453178237092054122508) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 999890383050309670) (lf 3178765) (lf 3178765))) (node (node (lf 10537312389) (lf 1008892084880736284) (lf 10537312389) (lf 10537312389)) (node (lf 4094009373) (lf 117660629778496) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 828753600833699860) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 127557308973136) (lf 3391803) (lf 3391803))) (node (node (lf 6375612447) (lf 94561892663336) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453701) (lf 136354072559706) (lf 44535120453701) (lf 44535120453701)) (node (lf 15973843146) (lf 891795195497594902) (lf 15973843146) (lf 15973843146)) (lf 3391859))) (node (node (node (lf 73735) (lf 1008900880973791243) (lf 73735) (lf 73735)) (node (lf 90673421238059478307651596) (lf 8855337969871575646252) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295916739) (lf 1044931879700398088) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161204) (lf 107758045659168) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 2214731789) (lf 15033171979) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 9150611981338590085174) (lf 12282388627) (lf 12282388627)) (node (lf 122610379350219) (lf 828755799320117260) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162391) (lf 104465954111536) (lf 3162391) (lf 3162391))) (node (node (lf 118209782145171) (lf 8264961085922410414108) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115624272048) (lf 8412697187890150195264) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709958095056) (lf 882786896731209748) (lf 123709958095056) (lf 123709958095056)) (node (lf 3342661) (lf 999913479236993104) (lf 3342661) (lf 3342661))) (node (node (lf 10625612834976808796176) (lf 123151745237032) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 128107132035269) (lf 8412724220483030745172) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584211023) (lf 891797393312579610) (lf 7584211023) (lf 7584211023)) (lf 3473789)))) (node (node (node (node (lf 548869) (lf 85765799510027) (lf 548869) (lf 548869)) (node (lf 11611185315) (lf 1008922871206674472) (lf 11611185315) (lf 11611185315)) (node (lf 6375989323) (lf 9150666047623862812768) (lf 6375989323) (lf 6375989323)) (node (lf 132507191877809) (lf 891813891624452122) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 352267) (lf 1116992772206690358) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 8412697176895033917484) (lf 3154468903) (lf 3154468903)) (node (lf 120960574963860) (lf 8191246156226359771144) (lf 120960574963860) (lf 120960574963860)) (node (lf 25636552798) (lf 127555698196516) (lf 25636552798) (lf 25636552798))) (node (node (lf 1812127763) (lf 981902372551442443) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 15033172026) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853149) (lf 127556100653068) (lf 14832853149) (lf 14832853149)) (node (lf 3326241) (lf 1044943977012838448) (lf 3326241) (lf 3326241))) (node (node (lf 8043492070650799079562) (lf 7896107269240841109532) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11953868501719538221060) (lf 8265105225299742343240) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577847529) (lf 7674611229068567592982) (lf 16577847529) (lf 16577847529)) (node (lf 3359063) (lf 8781560015069509140550) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335435) (lf 1116978477548142599) (lf 1335435) (lf 1335435)) (node (lf 12282355879) (lf 7084369473998944649260) (lf 12282355879) (lf 12282355879)) (node (lf 53331750412361) (lf 7674512142180183867400) (lf 53331750412361) (lf 53331750412361)) (node (lf 974931) (lf 8781541976481743814682) (lf 974931) (lf 974931))) (node (node (lf 774704907479523466) (lf 12885426187) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 62126769446959) (lf 8855301946572114755638) (lf 62126769446959) (lf 62126769446959)) (node (lf 122609976533143) (lf 7231799293808627335180) (lf 122609976533143) (lf 122609976533143)) (node (lf 3350935) (lf 936849888703545382) (lf 3350935) (lf 3350935))) (node (node (lf 1243039678052057092) (lf 1117015860944044043) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 2039993) (lf 1117015860944044090) (lf 2039993) (lf 2039993)) (node (lf 123710025195735) (lf 828747003763834900) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309867) (lf 130854635896942) (lf 3309867) (lf 3309867))) (node (node (lf 85837127663780156267462668) (lf 8043744272225569259548) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98530627489893313900199942) (lf 123159530176596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016101) (lf 882809990636142614) (lf 16712016101) (lf 16712016101)) (node (lf 3514795) (lf 1071971067906162768) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 136348502523944) (lf 9463472261) (lf 9463472261)) (node (lf 11745452195) (lf 7379562415175108132908) (lf 11745452195) (lf 11745452195)) (node (lf 1080978823360086160) (lf 1044925282630533128) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8121147447) (lf 122058139484192) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302667) (lf 1080973870792310856) (lf 1302667) (lf 1302667)) (node (lf 1080969475564880044) (lf 8043735279319965663286) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526426865737) (lf 1044919785340747788) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 104465954062378) (lf 3293453) (lf 3293453))) (node (node (lf 1237015) (lf 774704901707366428) (lf 1237015) (lf 1237015)) (node (lf 105565935550638) (lf 131954281152576) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332690018385) (lf 7305703368091958116372) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522875) (lf 127558248497246) (lf 3522875) (lf 3522875))) (node (node (lf 10671579287) (lf 963864884028997672) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453641) (lf 131956697071716) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 936831191771381782) (lf 1941613) (lf 1941613)) (lf 3408249))) (node (node (node (lf 1122439) (lf 100059450884107) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 119858310889516) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 936849886690279432) (lf 14430134419) (lf 14430134419)) (node (lf 141303956185273) (lf 108857557303328) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3288473609) (lf 15301959780) (lf 3288473609) (lf 3288473609)) (node (lf 12416491669) (lf 954868679756480570) (lf 12416491669) (lf 12416491669)) (node (lf 122610245001371) (lf 765688908372852748) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 999900284157935664) (lf 3293463) (lf 3293463))) (node (node (lf 12416376969) (lf 10469457948) (lf 12416376969) (lf 12416376969)) (node (lf 1597507) (lf 9150611986836148224064) (lf 1597507) (lf 1597507)) (node (lf 140752589652176) (lf 936830092259754004) (lf 140752589652176) (lf 140752589652176)) (node (lf 3260743) (lf 130854635290712) (lf 3260743) (lf 3260743))) (node (node (lf 10625756967207516209168) (lf 981890277923356712) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1044949476249747652) (lf 9150666041026793046100) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16175194319) (lf 855774099488931866) (lf 16175194319) (lf 16175194319)) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 10470121500) (lf 286739) (lf 286739)) (node (lf 15369347237) (lf 1008923970718318632) (lf 15369347237) (lf 15369347237)) (node (lf 7449862223) (lf 936833392740794394) (lf 7449862223) (lf 7449862223)) (node (lf 141303419314385) (lf 127555698114586) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1400971) (lf 475143) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 9150593961442522431532) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 1044949471886704648) (lf 1761367) (lf 1761367)) (node (lf 17248952545) (lf 127556100849700) (lf 17248952545) (lf 17248952545))) (node (node (lf 12013707411) (lf 1026938369496236043) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 963886874261880890) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008927827197329564) (lf 891789697939456012) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3211559) (lf 1044949474571059248) (lf 3211559) (lf 3211559))) (node (node (lf 1286173) (lf 8855337961075482624028) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 8265123239698251857992) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577798311) (lf 7231916392896497319958) (lf 16577798311) (lf 16577798311)) (node (lf 3342681) (lf 8781587036667273412678) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1597603) (lf 3892641803) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 8412535047308448284716) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396716465226540187664) (lf 675614716802023432) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 679987) (lf 8781587012478017601562) (lf 679987) (lf 679987))) (node (node (lf 385041) (lf 981890277923356683) (lf 385041) (lf 385041)) (node (lf 35737416572945) (lf 7896107283534492270646) (lf 35737416572945) (lf 35737416572945)) (node (lf 1108007568553951382) (lf 1044917586317459468) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3547567) (lf 1071957877524906022) (lf 3547567) (lf 3547567))) (node (node (lf 117108525670547) (lf 1117024657037197323) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414163272302936090) (lf 7822320312737077985344) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 122610245099727) (lf 747678904554356756) (lf 122610245099727) (lf 122610245099727)) (node (lf 3506477) (lf 999906881764573252) (lf 3506477) (lf 3506477))) (node (node (lf 86321998758028) (lf 8412697168098940895260) (lf 86321998758028) (lf 86321998758028)) (node (lf 12027664488512300269574) (lf 119861129461846) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016073) (lf 999903580947988502) (lf 16712016073) (lf 16712016073)) (node (lf 3195245) (lf 127558247759960) (lf 3195245) (lf 3195245)))) (node (node (node (lf 10000375941) (lf 864785690750451723) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 8043645201829859950636) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 747672310840082440) (lf 1728595) (lf 1728595)) (node (lf 2040055) (lf 111063425695776) (lf 2040055) (lf 2040055))) (node (node (lf 1433735) (lf 14227767307) (lf 1433735) (lf 1433735)) (node (lf 1080969475564863632) (lf 8265105215404137693238) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1794139) (lf 101164465258508) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 1071957877793341482) (lf 3244303) (lf 3244303))) (node (node (lf 10256777031044682629126) (lf 7822194192156302082076) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015575691422) (lf 8855392024062220468288) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332287299617) (lf 101165002588180) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440961) (lf 107764890927172) (lf 3440961) (lf 3440961))) (node (node (lf 14966579351) (lf 1116987273641295912) (lf 14966579351) (lf 14966579351)) (node (lf 48933166948361) (lf 8265105231896812109908) (lf 48933166948361) (lf 48933166948361)) (node (lf 1639371844329701420) (lf 1071939182068957206) (lf 1639371844329701420) (lf 1639371844329701420)) (lf 3506553))) (node (node (node (lf 1122313) (lf 12214919222) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 136350985551916) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 891817188951375880) (lf 1744981) (lf 1744981)) (node (lf 136905708339384) (lf 114355115524128) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 5436219409) (lf 16644104312) (lf 5436219409) (lf 5436219409)) (node (lf 11946721428) (lf 1116998268757737530) (lf 11946721428) (lf 11946721428)) (node (lf 999920078253801626) (lf 104465953816588) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244315) (lf 891817191635730480) (lf 3244315) (lf 3244315))) (node (node (lf 12349259924) (lf 1026906483658801180) (lf 12349259924) (lf 12349259924)) (node (lf 13356277955) (lf 119860189937736) (lf 13356277955) (lf 13356277955)) (node (lf 59930162520133) (lf 7674539171474529533974) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195211) (lf 8191246189211708604484) (lf 3195211) (lf 3195211))) (node (node (lf 2886000675) (lf 13422362664) (lf 2886000675) (lf 2886000675)) (node (lf 1044949476249731208) (lf 8412724221582542372950) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1974385) (lf 855777398023864346) (lf 1974385) (lf 1974385)) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 963856087935844363) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1026940568519524392) (lf 1368103) (lf 1368103)) (node (lf 16040730831) (lf 104465416757296) (lf 16040730831) (lf 16040730831)) (node (lf 9445818464107210014928) (lf 127556100767770) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9887580933094851559428) (lf 119856096297018) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12819226795) (lf 900819985864540214) (lf 12819226795) (lf 12819226795)) (node (lf 65426915254343) (lf 6051198665889813790732) (lf 65426915254343) (lf 65426915254343)) (node (lf 3162371) (lf 828755801064947750) (lf 3162371) (lf 3162371))) (node (node (lf 14161207443) (lf 1008926169741606923) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 1008923970718318650) (lf 12953526455) (lf 12953526455)) (node (lf 6510338135) (lf 1044949472155140108) (lf 6510338135) (lf 6510338135)) (node (lf 3375401) (lf 1071953475720118320) (lf 3375401) (lf 3375401))) (node (node (lf 15944730714125) (lf 119857237147676) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182341) (lf 8412724213885960978504) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040648871) (lf 1044931880639922198) (lf 16040648871) (lf 16040648871)) (node (lf 3539291) (lf 1044957172628963398) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409359877) (lf 116553870016523) (lf 1409359877) (lf 1409359877)) (node (lf 1333088032240467976) (lf 900814488306401324) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 132505178595529) (lf 891787497707929608) (lf 132505178595529) (lf 132505178595529)) (node (lf 1728691) (lf 101166210138144) (lf 1728691) (lf 1728691))) (node (node (lf 647199) (lf 1116998268757737483) (lf 647199) (lf 647199)) (node (lf 106114751783085) (lf 8855337975369133785142) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348821) (lf 6125012663782550487052) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227913) (lf 7674737338654227218470) (lf 3227913) (lf 3227913))) (node (node (lf 14295474325) (lf 864776894657396764) (lf 14295474325) (lf 14295474325)) (node (lf 4094124077) (lf 8412616123096857378880) (lf 4094124077) (lf 4094124077)) (node (lf 1008928926708973726) (lf 936830091722489876) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3408183) (lf 127556637884486) (lf 3408183) (lf 3408183))) (node (node (lf 120956816359564) (lf 8855464061865049227292) (lf 120956816359564) (lf 120956816359564)) (node (lf 14430036163) (lf 136353804124246) (lf 14430036163) (lf 14430036163)) (node (lf 136905372803273) (lf 8191237156723686408214) (lf 136905372803273) (lf 136905372803273)) (lf 3342703))) (node (node (node (lf 13221666949) (lf 11543863340) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 109962706092076) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107619411) (lf 7231916385199915925512) (lf 6107619411) (lf 6107619411)) (node (lf 2023607) (lf 15570812960) (lf 2023607) (lf 2023607))) (node (node (lf 1695919) (lf 14630469643) (lf 1695919) (lf 1695919)) (node (lf 1499315) (lf 8855419040162426601526) (lf 1499315) (lf 1499315)) (node (lf 12765570287955625000986) (lf 76971719786508) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3178773) (lf 1044943976610185258) (lf 3178773) (lf 3178773))) (node (node (lf 14429642899) (lf 9150359765465805717532) (lf 14429642899) (lf 14429642899)) (node (lf 1441187618913386528) (lf 8412679173491640680512) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12986944727638820388896) (lf 936853186030469140) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3547567) (lf 108864402554950) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293663) (lf 1026920777309929512) (lf 53330676293663) (lf 53330676293663)) (node (lf 110514274869385) (lf 8265123246295321624660) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177957) (lf 765696601867157530) (lf 16175177957) (lf 16175177957)) (lf 3375485))) (node (node (node (lf 9740205152083120300038) (lf 963870381587218443) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062946280693907620) (lf 8855392013067104190508) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 51132995510293) (lf 1071961174046523400) (lf 51132995510293) (lf 51132995510293)) (node (lf 761917) (lf 747687704002871332) (lf 761917) (lf 761917))) (node (node (lf 11879456905) (lf 963886877818667092) (lf 11879456905) (lf 11879456905)) (node (lf 1396180759362289702) (lf 981894675969933370) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6510321755) (lf 936849886958714892) (lf 6510321755) (lf 6510321755)) (node (lf 3391773) (lf 1071961176730878000) (lf 3391773) (lf 3391773))) (node (node (lf 1269787) (lf 105563585773596) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 136352864600136) (lf 14161600707) (lf 14161600707)) (node (lf 13134604253569890156580) (lf 104463671230486) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244369) (lf 936856480538820676) (lf 3244369) (lf 3244369))) (node (node (lf 11476983971) (lf 14362001448) (lf 11476983971) (lf 11476983971)) (node (lf 14698537163) (lf 9150611998930776129622) (lf 14698537163) (lf 14698537163)) (node (lf 1657386792662171728) (lf 8191120065332397817882) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 123154362793995))))) (node (node (node (node (node (lf 90117) (lf 774704900767711243) (lf 90117) (lf 90117)) (node (lf 55528088969251) (lf 16643981352) (lf 55528088969251) (lf 55528088969251)) (node (lf 6376005711) (lf 8855464095949909688410) (lf 6376005711) (lf 6376005711)) (node (lf 132507192074417) (lf 8191147086930162090010) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1138699) (lf 1026920777309929483) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 8855401020266358947884) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 1044942874816839688) (lf 117112149942421) (lf 117112149942421)) (node (lf 17181802716) (lf 792723700276658212) (lf 17181802716) (lf 17181802716))) (node (node (lf 1543675923) (lf 1117009264881107028) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 14227767354) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820701) (lf 909831587729326092) (lf 6241820701) (lf 6241820701)) (node (lf 3211553) (lf 7674737344151785357360) (lf 3211553) (lf 3211553))) (node (node (lf 120407060603027) (lf 9150449837458353291292) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042021443) (lf 8855392028460266979400) (lf 55531042021443) (lf 55531042021443)) (node (lf 129757943210148) (lf 1071939182068498454) (lf 129757943210148) (lf 129757943210148)) (node (lf 3391829) (lf 1071964470836396100) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335431) (lf 1026906483658555403) (lf 1335431) (lf 1335431)) (node (lf 10846928731713944436742) (lf 1080989262411497512) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 16040714439) (lf 5682263782215928414216) (lf 16040714439) (lf 16040714439)) (node (lf 9445818463007429755056) (lf 7453376403172240179226) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 6346382602072256233604) (lf 900825483422728203) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 105565330604086) (lf 1450033) (lf 1450033)) (node (lf 122609976631447) (lf 675616912067182604) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260675) (lf 882806693175001126) (lf 3260675) (lf 3260675))) (node (node (lf 46731190509573) (lf 1026943867054456843) (lf 46731190509573) (lf 46731190509573)) (node (lf 16711622839) (lf 1080983764853276730) (lf 16711622839) (lf 16711622839)) (node (lf 6376087583) (lf 8781325800401094754324) (lf 6376087583) (lf 6376087583)) (node (lf 3195179) (lf 12752191576) (lf 3195179) (lf 3195179))) (node (node (lf 85835946946058649289785356) (lf 8043735265026314502172) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1026937276495052932) (lf 9150666034429723279432) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135255501095078) (lf 909828289865531414) (lf 135255501095078) (lf 135255501095078)) (node (lf 3408225) (lf 1071967769371279434) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630618117) (lf 125351036780555) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 1026915279751823404) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 132506252353681) (lf 7305649318299359805448) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023543) (lf 96762929217568) (lf 2023543) (lf 2023543))) (node (node (lf 1302673) (lf 1008916274136809479) (lf 1302673) (lf 1302673)) (node (lf 132503030833297) (lf 125356540198966) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882121) (lf 7674539165976971395084) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 828759099868315690) (lf 3195149) (lf 3195149))) (node (node (lf 117108525670533) (lf 1026906483658653724) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691372719) (lf 119859653066816) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690051161) (lf 7674593213570546450452) (lf 53332690051161) (lf 53332690051161)) (node (lf 3440955) (lf 122058139484248) (lf 3440955) (lf 3440955))) (node (node (lf 2080595991) (lf 864785690750451752) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 125359358771296) (lf 48933166964805) (lf 48933166964805)) (node (lf 15973843114) (lf 8191246163922941165590) (lf 15973843114) (lf 15973843114)) (lf 3424627))) (node (node (node (lf 188423) (lf 1026915279751708683) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 9150485875051465343020) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14295916691) (lf 104465953783816) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583256) (lf 999906875724562464) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3288473613) (lf 15033524320) (lf 3288473613) (lf 3288473613)) (node (lf 12416606373) (lf 9150666024534118629430) (lf 12416606373) (lf 12416606373)) (node (lf 121510733373595) (lf 855777397084340236) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211543) (lf 882806693846089776) (lf 3211543) (lf 3211543))) (node (node (lf 7896026205551422750854) (lf 8412535038512355262492) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 140750441922744) (lf 8855419045659984740416) (lf 140750441922744) (lf 140750441922744)) (node (lf 140752589668572) (lf 7674737328758622568468) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162439) (lf 127557309022288) (lf 3162439) (lf 3162439))) (node (node (lf 10625756950164884652048) (lf 125351036928040) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 114912455598217) (lf 8855446078252865290324) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584210991) (lf 936833390257373210) (lf 7584210991) (lf 7584210991)) (lf 3506557)))) (node (node (node (node (lf 155655) (lf 864776894657298443) (lf 155655) (lf 155655)) (node (lf 125905692565667) (lf 1026937269984591912) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731147) (lf 9150666049822886068324) (lf 7449731147) (lf 7449731147)) (node (lf 132507057856721) (lf 909828290133966874) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 614411) (lf 105557411708939) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 8855419034664868462636) (lf 7449468971) (lf 7449468971)) (node (lf 117112082825364) (lf 1044943974328483848) (lf 117112082825364) (lf 117112082825364)) (node (lf 17249018097) (lf 882809991575666724) (lf 17249018097) (lf 17249018097))) (node (node (lf 5570224147) (lf 1008923973335646294) (lf 5570224147) (lf 5570224147)) (node (lf 105015642742935) (lf 15301640250) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305045) (lf 7305793435686459179020) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 8781541988576371720240) (lf 3195173) (lf 3195173))) (node (node (lf 981871590655615114) (lf 8043681221830785957916) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 11953940559313576148996) (lf 8412679177889687191624) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927431) (lf 8781415873493153955862) (lf 16040927431) (lf 16040927431)) (node (lf 3178841) (lf 936857580050448454) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597579) (lf 1116978478555529244) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 7379517379178834346028) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62128917192777) (lf 666607517547266056) (lf 62128917192777) (lf 62128917192777)) (node (lf 974899) (lf 936833390794637338) (lf 974899) (lf 974899))) (node (node (lf 774704907278172292) (lf 12886040640) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416605737) (lf 9150449851752004452406) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804653068439) (lf 7305586270103599759372) (lf 135804653068439) (lf 135804653068439)) (node (lf 3449251) (lf 101166210547750) (lf 3449251) (lf 3449251))) (node (node (lf 1220755) (lf 1117018060974129252) (lf 1220755) (lf 1220755)) (node (lf 16711688377) (lf 1117018059967332410) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195679) (lf 855768601528057876) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326251) (lf 891820490707484740) (lf 3326251) (lf 3326251))) (node (node (lf 86322065875085) (lf 8265105201110486532124) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027628456416746422278) (lf 125358553464916) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15638241481) (lf 891817189890899990) (lf 15638241481) (lf 15638241481)) (node (lf 3391845) (lf 1044957173300052048) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10000343173) (lf 136347495235595) (lf 10000343173) (lf 10000343173)) (node (lf 783720904639398026) (lf 105564659515436) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1080987069898670224) (lf 828753600028393480) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974935) (lf 15570763808) (lf 974935) (lf 974935))) (node (node (lf 1433739) (lf 1117002667811340360) (lf 1433739) (lf 1433739)) (node (lf 1080961229026328720) (lf 8265096208204882935862) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526963769417) (lf 8781343810401557757964) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326221) (lf 891813892698193962) (lf 3326221) (lf 3326221))) (node (node (lf 47832446984211) (lf 7084324429206577840156) (lf 47832446984211) (lf 47832446984211)) (node (lf 105565935550622) (lf 136352327729216) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332690018337) (lf 792714904183635988) (lf 53332690018337) (lf 53332690018337)) (node (lf 3350935) (lf 1071978769453793374) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 981879282806915112) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964745) (lf 136354743648356) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584194661) (lf 8191291199919214952470) (lf 7584194661) (lf 7584194661)) (lf 3424633))) (node (node (node (lf 1237127) (lf 864791188308672523) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 123156845821996) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 101164197281800) (lf 14698569923) (lf 14698569923)) (node (lf 140754200477928) (lf 999907975236206624) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 5435957257) (lf 16107044871) (lf 5435957257) (lf 5435957257)) (node (lf 12349489316) (lf 981890277923356730) (lf 12349489316) (lf 12349489316)) (node (lf 120410684874907) (lf 855780695619272716) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 127555698294832) (lf 3326231) (lf 3326231))) (node (node (lf 12416360585) (lf 954848888547131420) (lf 12416360585) (lf 12416360585)) (node (lf 4765294659) (lf 9150666030031676768320) (lf 4765294659) (lf 4765294659)) (node (lf 6778806339) (lf 1044949472692011028) (lf 6778806339) (lf 6778806339)) (node (lf 3293511) (lf 127558248546398) (lf 3293511) (lf 3293511))) (node (node (lf 1335331) (lf 1008911876090232872) (lf 1335331) (lf 1335331)) (node (lf 936859236700815496) (lf 8412697199984778100822) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175194287) (lf 828753601236353050) (lf 16175194287) (lf 16175194287)) (lf 3408255)))) (node (node (node (node (lf 548883) (lf 954848888546885643) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 1026938369496236072) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448523) (lf 999883787524096026) (lf 14027448523) (lf 14027448523)) (node (lf 141303419314353) (lf 909831588668850202) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1663115) (lf 475147) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 8855464070661142249516) (lf 12819243183) (lf 12819243183)) (node (lf 48934106587207) (lf 999873890375893000) (lf 48934106587207) (lf 48934106587207)) (node (lf 17248952513) (lf 7674737337554715590692) (lf 17248952513) (lf 17248952513))) (node (node (lf 14161191059) (lf 1080981567373705302) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 1008922871206674490) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 1044943974596919308) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 8781587024572645507120) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236565) (lf 9150485866255372320796) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377215173) (lf 8412697192288196706376) (lf 125908377215173) (lf 125908377215173)) (node (lf 15637995687) (lf 7305703369191469744150) (lf 15637995687) (lf 15637995687)) (node (lf 3359067) (lf 999907975236354118) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7158066364012550996100) (lf 109960223064104) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 8855256905078282829868) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396716473473078771728) (lf 693629111553441800) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 13651122103079349665842) (lf 127553684307994) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 647185) (lf 981890281211904064) (lf 647185) (lf 647185)) (node (lf 62126769446953) (lf 8043681236124437119030) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108003719927611542) (lf 8781325796003048243212) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3383707) (lf 104464745431078) (lf 3383707) (lf 3383707))) (node (node (lf 14295408787) (lf 774704900767809564) (lf 14295408787) (lf 14295408787)) (node (lf 11584825526706189451290) (lf 7896107289032050409536) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122610245099679) (lf 101165002129428) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178801) (lf 127556503666756) (lf 3178801) (lf 3178801))) (node (node (lf 120956816408724) (lf 9150566931048665137180) (lf 120956816408724) (lf 120956816408724)) (node (lf 13490512067) (lf 123159664394326) (lf 13490512067) (lf 13490512067)) (node (lf 136905372803301) (lf 127556100734998) (lf 136905372803301) (lf 136905372803301)) (lf 3342701))) (node (node (node (lf 11074117765) (lf 900814492802809900) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416811) (lf 8265006130714777223212) (lf 59926672416811) (lf 59926672416811)) (node (lf 5839167571) (lf 1044926382142177288) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 114361960628256) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695879) (lf 14228217940) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 8412679167994082541622) (lf 1466419) (lf 1466419)) (node (lf 52232909905947) (lf 104463000141836) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260687) (lf 7305793452179133595690) (lf 3260687) (lf 3260687))) (node (node (lf 10256777044239291965446) (lf 8043555121041219354652) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1581121) (lf 9150539929242110165056) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 127555698065428) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473729) (lf 999906882167226436) (lf 3473729) (lf 3473729))) (node (node (lf 14966841503) (lf 864791188308672552) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852041) (lf 8412679184486756958292) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974509) (lf 8781650060673777647638) (lf 1974509) (lf 1974509)) (lf 3539321))) (node (node (node (lf 9740061023700435124228) (lf 12214255627) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304007577741) (lf 7896161321232462676012) (lf 130304007577741) (lf 130304007577741)) (node (lf 51133264076869) (lf 936853185225162760) (lf 51133264076869) (lf 51133264076869)) (node (lf 140754200363192) (lf 999913472794427424) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 9731940489) (lf 16643981323) (lf 9731940489) (lf 9731940489)) (node (lf 12349374612) (lf 13422362682) (lf 12349374612) (lf 12349374612)) (node (lf 990912328639266970) (lf 882806691430170636) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277083) (lf 936853187909517360) (lf 3277083) (lf 3277083))) (node (node (lf 101165137297544) (lf 1080949679992553500) (lf 101165137297544) (lf 101165137297544)) (node (lf 13624713411) (lf 123158724870216) (lf 13624713411) (lf 13624713411)) (node (lf 59930162274341) (lf 1044919786011836438) (lf 59930162274341) (lf 59930162274341)) (node (lf 3342667) (lf 1044943978355015748) (lf 3342667) (lf 3342667))) (node (node (lf 11208532131) (lf 1008916274136809512) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 8855446079352376918102) (lf 1663051) (lf 1663051)) (node (lf 62129856946257) (lf 7305676349792728727578) (lf 62129856946257) (lf 62129856946257)) (lf 3539327)))) (node (node (node (node (lf 1138821) (lf 981870486713761803) (lf 1138821) (lf 1138821)) (node (lf 30239321546787) (lf 1080983764853276712) (lf 30239321546787) (lf 30239321546787)) (node (lf 13893198023) (lf 111063426048074) (lf 13893198023) (lf 13893198023)) (node (lf 9445818464107210014896) (lf 7305793443383040573466) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 9887652990688889487364) (lf 125351036928011) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040452267) (lf 12214288438) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 6124985642184786214924) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 828759099599880230) (lf 3187075) (lf 3187075))) (node (node (lf 12013756563) (lf 1026940568519524363) (lf 12013756563) (lf 12013756563)) (node (lf 1515703) (lf 1026938369496236090) (lf 1515703) (lf 1515703)) (node (lf 6510338127) (lf 999876089399148556) (lf 6510338127) (lf 6510338127)) (node (lf 3408169) (lf 107764891713604) (lf 3408169) (lf 3408169))) (node (node (lf 33537051025429) (lf 123155772080156) (lf 33537051025429) (lf 33537051025429)) (node (lf 1026937276696404162) (lf 8855446071655795523656) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577519783) (lf 8781442895090918227990) (lf 16577519783) (lf 16577519783)) (node (lf 3211615) (lf 8191291228506517274698) (lf 3211615) (lf 3211615)))) (node (node (node (lf 2483101701) (lf 117656804573224) (lf 2483101701) (lf 2483101701)) (node (lf 1333091880732491784) (lf 11543199788) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 132506252353743) (lf 936823494652723208) (lf 132506252353743) (lf 132506252353743)) (node (lf 16510501042) (lf 104464745021472) (lf 16510501042) (lf 16510501042))) (node (node (lf 647215) (lf 13422362635) (lf 647215) (lf 647215)) (node (lf 132503030849709) (lf 9150485880549023481910) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106603593) (lf 6272586616372495335436) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260681) (lf 891803991590617126) (lf 3260681) (lf 3260681))) (node (node (lf 1220741) (lf 10469310492) (lf 1220741) (lf 1220741)) (node (lf 4094124061) (lf 8855337980866691924032) (lf 4094124061) (lf 4094124061)) (node (lf 1008928926708908190) (lf 81369766297620) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424567) (lf 1071965575314260038) (lf 3424567) (lf 3424567))) (node (node (lf 1302559) (lf 9150611967044938924060) (lf 1302559) (lf 1302559)) (node (lf 14430101703) (lf 123159932829786) (lf 14430101703) (lf 14430101703)) (node (lf 1117024664621449416) (lf 8781532967083465801750) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3457393))) (node (node (node (lf 13221798021) (lf 963864884028997643) (lf 13221798021) (lf 13221798021)) (node (lf 90671650296583557193433100) (lf 7822320301741961707564) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5839151123) (lf 7305703361494888349704) (lf 5839151123) (lf 5839151123)) (node (lf 16577650871) (lf 130854635290656) (lf 16577650871) (lf 16577650871))) (node (node (lf 7600842271574581133446) (lf 14630871130) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466531) (lf 8412724203990356328502) (lf 1466531) (lf 1466531)) (node (lf 12765570287955624935450) (lf 999876089398689804) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195157) (lf 8781541985277836836906) (lf 3195157) (lf 3195157))) (node (node (lf 12282224791) (lf 819740897981153308) (lf 12282224791) (lf 12282224791)) (node (lf 106115691389105) (lf 8855401031261475225664) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025212113) (lf 127556100718612) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178821) (lf 999907981678854214) (lf 3178821) (lf 3178821))) (node (node (lf 35736342732817) (lf 1116992771199516712) (lf 35736342732817) (lf 35736342732817)) (node (lf 128107132035271) (lf 8412697198885266473044) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175177901) (lf 792718200034033690) (lf 16175177901) (lf 16175177901)) (lf 3391869))) (node (node (node (lf 9731907717) (lf 981884780365135883) (lf 9731907717) (lf 9731907717)) (node (lf 1062946280693907596) (lf 9150539918246993887276) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726248130400632900) (lf 7305793433487435923464) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1711431637323710524) (lf 1044926384021225508) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14026940553) (lf 981901276059746388) (lf 14026940553) (lf 14026940553)) (node (lf 1396180759362289686) (lf 1008916274136809530) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 6241869909) (lf 101164465717260) (lf 6241869909) (lf 6241869909)) (node (lf 3473693) (lf 7305793455477668479024) (lf 3473693) (lf 3473693))) (node (node (lf 50031738724379) (lf 7822284264148849655836) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161633475) (lf 7896161336625625464904) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418382180388) (lf 882787994900365334) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3260753) (lf 1044949475913236548) (lf 3260753) (lf 3260753))) (node (node (lf 12013854883) (lf 14630469672) (lf 12013854883) (lf 12013854883)) (node (lf 14698504387) (lf 9150666042126304673878) (lf 14698504387) (lf 14698504387)) (node (lf 1657386792662171696) (lf 1044928582373425178) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 131950455947275))))) (node (node (node (node (node (lf 155653) (lf 774704907143184412) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 963886874261880872) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449747535) (lf 9150612001129799385178) (lf 7449747535) (lf 7449747535)) (node (lf 141303419363537) (lf 1044931880908357658) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 106507) (lf 1026920779927552054) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 9150548925446248644652) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 7674737322161552801800) (lf 121510330671253) (lf 121510330671253)) (node (lf 210014640652382) (lf 1044931881579446308) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1812111379) (lf 1117009263874179083) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 14362001466) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305051) (lf 104463000600588) (lf 15101305051) (lf 15101305051)) (node (lf 3244321) (lf 891809489148756016) (lf 3244321) (lf 3244321))) (node (node (lf 120407194820755) (lf 109961632350236) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042054213) (lf 9150539933640156676168) (lf 55531042054213) (lf 55531042054213)) (node (lf 127558718357668) (lf 828753600967917590) (lf 127558718357668) (lf 127558718357668)) (node (lf 3424597) (lf 7674755370644922777670) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597575) (lf 1080949681536499740) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 1117024657037197352) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040845519) (lf 666607513789169672) (lf 16040845519) (lf 16040845519)) (node (lf 958547) (lf 7674737332057157451802) (lf 958547) (lf 958547))) (node (node (lf 702640716170477700) (lf 900825487919087680) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416622121) (lf 7896071254737473241142) (lf 35737416622121) (lf 35737416622121)) (node (lf 118211661586583) (lf 6493929530858903093260) (lf 118211661586583) (lf 118211661586583)) (node (lf 3285391) (lf 891813892429758502) (lf 3285391) (lf 3285391))) (node (node (lf 1243008891726479364) (lf 1080987063388209163) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1581241) (lf 1117012562409111610) (lf 1581241) (lf 1581241)) (node (lf 6376054863) (lf 6051225691885624573972) (lf 6376054863) (lf 6376054863)) (node (lf 3244331) (lf 122058542874718) (lf 3244331) (lf 3244331))) (node (node (lf 85837127663781805736280084) (lf 8412670146501176623132) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1026937276696404100) (lf 117661971955796) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 135255903748262) (lf 101165136805910) (lf 135255903748262) (lf 135255903748262)) (node (lf 3440993) (lf 999913472794493008) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630683653) (lf 125353654517800) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 1080958476085575724) (lf 11745468587) (lf 11745468587)) (node (lf 1080987069898670280) (lf 7674584199774221926408) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 991351) (lf 1071953475719790624) (lf 991351) (lf 991351))) (node (node (lf 1433745) (lf 1008916276754251848) (lf 1433745) (lf 1433745)) (node (lf 132504104607889) (lf 131953610063926) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287332425) (lf 693631314334793740) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 7305703380186586021930) (lf 3244301) (lf 3244301))) (node (node (lf 14295474325) (lf 1116978477548240924) (lf 14295474325) (lf 14295474325)) (node (lf 106115691372703) (lf 123158187999296) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690051153) (lf 7305676346494193844244) (lf 53332690051153) (lf 53332690051153)) (node (lf 3473723) (lf 15570763864) (lf 3473723) (lf 3473723))) (node (node (lf 6375596059) (lf 11543085096) (lf 6375596059) (lf 6375596059)) (node (lf 40136939708425) (lf 131956428636256) (lf 40136939708425) (lf 40136939708425)) (node (lf 15839346858) (lf 8781541974282720559126) (lf 15839346858) (lf 15839346858)) (lf 3252619))) (node (node (node (lf 319495) (lf 1080958477897957420) (lf 319495) (lf 319495)) (node (lf 90673421238059478307602444) (lf 116559775957036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698602707) (lf 882806691161735176) (lf 14698602707) (lf 14698602707)) (node (lf 206716307144792) (lf 127556502716448) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 5435957261) (lf 15301640199) (lf 5435957261) (lf 5435957261)) (node (lf 12416606357) (lf 900825483422728250) (lf 12416606357) (lf 12416606357)) (node (lf 122610245066955) (lf 7305676342096147333132) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 891813893100847152) (lf 3227927) (lf 3227927))) (node (node (lf 10134659209) (lf 864776894657544220) (lf 10134659209) (lf 10134659209)) (node (lf 140750441922736) (lf 8412724209487914467392) (lf 140750441922736) (lf 140750441922736)) (node (lf 1153045214564942032) (lf 891794095985967124) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211591) (lf 122058542137432) (lf 3211591) (lf 3211591))) (node (node (lf 10625756967207516225564) (lf 136347495383080) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 128106595131529) (lf 9150593983432754987092) (lf 128106595131529) (lf 128106595131529)) (node (lf 1648379043718479918) (lf 84668301180954) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3539325)))) (node (node (node (node (lf 155659) (lf 864776899690758172) (lf 155659) (lf 155659)) (node (lf 15369281699) (lf 1117009263874179112) (lf 15369281699) (lf 15369281699)) (node (lf 6375989319) (lf 891787500862357512) (lf 6375989319) (lf 6375989319)) (node (lf 132507057856689) (lf 101165405241370) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1155211) (lf 109960223064122) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 8412724198492798189612) (lf 7449468967) (lf 7449468967)) (node (lf 990909030104334484) (lf 936823495189987336) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249018081) (lf 936853187104210980) (lf 17249018081) (lf 17249018081))) (node (node (lf 10134659219) (lf 1008923970718318603) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 16107044922) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101304989) (lf 1044942875085275148) (lf 15101304989) (lf 15101304989)) (node (lf 3309861) (lf 1044946176036126768) (lf 3309861) (lf 3309861))) (node (node (lf 981870491076804746) (lf 8265042150715703230492) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 117111478853827) (lf 8855401035659521736776) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040927399) (lf 828759098526138390) (lf 16040927399) (lf 16040927399)) (node (lf 3227993) (lf 8191291226307494019142) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1335443) (lf 1116978477548142603) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 100067101294636) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750363153) (lf 855766401699463176) (lf 53331750363153) (lf 53331750363153)) (node (lf 811091) (lf 8191291202118238208026) (lf 811091) (lf 811091))) (node (node (lf 139275) (lf 963875882433953856) (lf 139275) (lf 139275)) (node (lf 62125695672361) (lf 109963377180726) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108007568553951430) (lf 7674521151578461880332) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3482023) (lf 999900283486847014) (lf 3482023) (lf 3482023))) (node (node (lf 14295408787) (lf 1117018059967332363) (lf 14295408787) (lf 14295408787)) (node (lf 1414163272303001642) (lf 1117024657037197370) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 123710025162959) (lf 693635712381304852) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391789) (lf 936856486981271620) (lf 3391789) (lf 3391789))) (node (node (lf 121506572230797) (lf 8412679153700431380508) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027664485213765386246) (lf 131955623329876) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16712081641) (lf 936853186164686870) (lf 16712081641) (lf 16712081641)) (node (lf 3424613) (lf 8781650092559614853200) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074084997) (lf 819749693805658123) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 7822284272944942678060) (lf 1417261) (lf 1417261)) (node (lf 8855446076609906933904) (lf 7305658325498614562824) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 974903) (lf 107764890763296) (lf 974903) (lf 974903))) (node (node (lf 1695883) (lf 1117002668079775816) (lf 1695883) (lf 1695883)) (node (lf 8855301943827497320592) (lf 8412670160794827784246) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12691792317210438565960) (lf 738667307118886924) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162383) (lf 101166478983210) (lf 3162383) (lf 3162383))) (node (node (lf 47832447049751) (lf 7379472334386467536924) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565935485086) (lf 7896161332227578953792) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332689952801) (lf 104465953882132) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375425) (lf 891820491110137924) (lf 3375425) (lf 3375425))) (node (node (lf 14966579355) (lf 1008900880973791272) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852101) (lf 136355548954736) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584194605) (lf 8781587010278994346006) (lf 7584194605) (lf 7584194605)) (lf 3449251))) (node (node (node (lf 1368199) (lf 864791193341919286) (lf 1368199) (lf 1368199)) (node (lf 130303739125925) (lf 125355869110316) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698569875) (lf 127555697967112) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410315186360) (lf 1071965570347876384) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3288604689) (lf 16107233392) (lf 3288604689) (lf 3288604689)) (node (lf 12349489300) (lf 1008911876090232890) (lf 12349489300) (lf 12349489300)) (node (lf 999920078253867210) (lf 7305703363693911605260) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162395) (lf 1071957878195994672) (lf 3162395) (lf 3162395))) (node (node (lf 101165137297544) (lf 981870486714007580) (lf 101165137297544) (lf 101165137297544)) (node (lf 5033730115) (lf 116561655005256) (lf 5033730115) (lf 5033730115)) (node (lf 6778806307) (lf 828747003898052630) (lf 6778806307) (lf 6778806307)) (node (lf 3342663) (lf 7674737355146901635140) (lf 3342663) (lf 3342663))) (node (node (lf 2617548835) (lf 1026926274868150312) (lf 2617548835) (lf 2617548835)) (node (lf 1044945627757707400) (lf 8855419057754612645974) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1958095) (lf 855775199000576026) (lf 1958095) (lf 1958095)) (lf 3441023)))) (node (node (node (node (lf 548899) (lf 954848892238331932) (lf 548899) (lf 548899)) (node (lf 15369281669) (lf 1117010363385823272) (lf 15369281669) (lf 15369281669)) (node (lf 14027448519) (lf 101166210785318) (lf 14027448519) (lf 14027448519)) (node (lf 132506789224625) (lf 936853186433122330) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1155085) (lf 1138746) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 9150611975841031946284) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721031) (lf 127552476348424) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248821441) (lf 891802892078989348) (lf 17248821441) (lf 17248821441))) (node (node (lf 10403111059) (lf 1080981565829988363) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 1026937269984591930) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034775) (lf 8781541968785162420236) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309863) (lf 999895880608448560) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236557) (lf 116558702215196) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853765) (lf 8855419050058031251528) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577847495) (lf 792716003695263766) (lf 16577847495) (lf 16577847495)) (node (lf 3391835) (lf 127556637098054) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1089541) (lf 1105960) (lf 1089541) (lf 1089541)) (node (lf 10920688686960707141640) (lf 9150404810258172526636) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 101553901350691461298454544) (lf 855768600722751496) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023635) (lf 8781650062872800903194) (lf 2023635) (lf 2023635))) (node (node (lf 385031) (lf 1008911876090232843) (lf 385031) (lf 385031)) (node (lf 91880723694654925561987088) (lf 8265042165009354391606) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1108007568553853078) (lf 693631310576697356) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178761) (lf 127556100866086) (lf 3178761) (lf 3178761))) (node (node (lf 10537312389) (lf 819740897712603164) (lf 10537312389) (lf 10537312389)) (node (lf 1414162721943142426) (lf 8043681241621995257920) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1008928926708973774) (lf 104463537012756) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3309873) (lf 936857586492899398) (lf 3309873) (lf 3309873))) (node (node (lf 120956816408716) (lf 8412724189696705167388) (lf 120956816408716) (lf 120956816408716)) (node (lf 13893181639) (lf 125358687682646) (lf 13893181639) (lf 13893181639)) (node (lf 132506789388489) (lf 1071961174986047510) (lf 132506789388489) (lf 132506789388489)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 11543085063) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 8412580083304722071596) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 828759097586614280) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 12751405088) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433759) (lf 14362402902) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 9150548930943806783542) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 891789696731185164) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 7674737340853250474026) (lf 3293455) (lf 3293455))) (node (node (lf 84023517546408279781031942) (lf 8412490002516081475612) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 175926223011888) (lf 8043744292016778559552) (lf 175926223011888) (lf 175926223011888)) (node (lf 12986944728738600517664) (lf 882809990501924884) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3506497) (lf 127556503715908) (lf 3506497) (lf 3506497))) (node (node (lf 999903581552459926) (lf 12214255656) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 114912455614661) (lf 8855401042256591503444) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941733) (lf 738675003700281370) (lf 1941733) (lf 1941733)) (lf 3187075))) (node (node (node (lf 9740205138888510980100) (lf 12214951990) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 8265096202707324796972) (lf 130303739076749) (lf 130303739076749)) (node (lf 51133264076821) (lf 104462732165128) (lf 51133264076821) (lf 51133264076821)) (node (lf 893021) (lf 1071971067906097184) (lf 893021) (lf 893021))) (node (node (lf 11879456909) (lf 16644137080) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 954873077803057210) (lf 1499191) (lf 1499191)) (node (lf 999919527894007962) (lf 891813890684928012) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326235) (lf 104465416519728) (lf 3326235) (lf 3326235))) (node (node (lf 12349259912) (lf 1116978477548388380) (lf 12349259912) (lf 12349259912)) (node (lf 14161584323) (lf 125357748158536) (lf 14161584323) (lf 14161584323)) (node (lf 13134604257418382426180) (lf 8781343815899115896854) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178833) (lf 8781541999571487998020) (lf 3178833) (lf 3178833))) (node (node (lf 11476967587) (lf 1117002666804314152) (lf 11476967587) (lf 11476967587)) (node (lf 1486230763019452426) (lf 9150593984532266614870) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 62129856946225) (lf 7674611231267590848538) (lf 62129856946225) (lf 62129856946225)) (lf 85771235328007)))) (node (node (node (node (lf 1204357) (lf 981870490002604060) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 1117012562409111592) (lf 30239724216359) (lf 30239724216359)) (node (lf 14966972619) (lf 5460866824533992112136) (lf 14966972619) (lf 14966972619)) (node (lf 8892402629997261095088) (lf 7674728324857902694426) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9887652997286160605194) (lf 131948912001035) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12819226791) (lf 981884780365168694) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 828743704692031500) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 792724799788285990) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 1080983764853276683) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 1117010363385823290) (lf 16711622839) (lf 16711622839)) (node (lf 6510338079) (lf 127552744783884) (lf 6510338079) (lf 6510338079)) (node (lf 3457321) (lf 108864403341382) (lf 3457321) (lf 3457321))) (node (node (lf 18143888187405) (lf 125354795368476) (lf 18143888187405) (lf 18143888187405)) (node (lf 954873085387358340) (lf 9150593976835685220424) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135255904026822) (lf 104465953898518) (lf 135255904026822) (lf 135255904026822)) (node (lf 3277151) (lf 1044949476315889738) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630585349) (lf 119852807553035) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 954857684640153644) (lf 1400875) (lf 1400875)) (node (lf 132506252353737) (lf 74772696530952) (lf 132506252353737) (lf 132506252353737)) (node (lf 991349) (lf 936839987327189024) (lf 991349) (lf 991349))) (node (node (lf 81605370723245044590002182) (lf 13422911560) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607919) (lf 116560447045686) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426882133) (lf 828747003226963980) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293449) (lf 8191246172719034187814) (lf 3293449) (lf 3293449))) (node (node (lf 14295408773) (lf 954848888546983964) (lf 14295408773) (lf 14295408773)) (node (lf 4362575917) (lf 9150485886046581620800) (lf 4362575917) (lf 4362575917)) (node (lf 1008928926440472734) (lf 855774099086278676) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3522871) (lf 127556906319946) (lf 3522871) (lf 3522871))) (node (node (lf 2214846491) (lf 9150666010240467468316) (lf 2214846491) (lf 2214846491)) (node (lf 7896134315035445444742) (lf 125358956118106) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906463915) (lf 7453376400973216923670) (lf 15906463915) (lf 15906463915)) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 981879282806915083) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90673421238059478307651620) (lf 8265042159511796252716) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430150867) (lf 7674638242969750470664) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 891820483057057824) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 15033171975) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 9150593966940080570422) (lf 1466515) (lf 1466515)) (node (lf 12765561280206010400794) (lf 738667310608580620) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227925) (lf 936842186887659562) (lf 3227925) (lf 3227925))) (node (node (lf 14429708439) (lf 7379517370382741323804) (lf 14429708439) (lf 14429708439)) (node (lf 141300197744825) (lf 9150548936441364922432) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490641) (lf 7305793440084505690132) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195205) (lf 127556637933638) (lf 3195205) (lf 3195205))) (node (node (lf 53330676293661) (lf 475176) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912455614601) (lf 8855419056655101018196) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676909) (lf 101165404782618) (lf 15906676909) (lf 15906676909)) (lf 3416479))) (node (node (node (lf 13490004101) (lf 1008906378532012043) (lf 13490004101) (lf 13490004101)) (node (lf 1062944631225090188) (lf 8043744281021662281772) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632852) (lf 7674728314962298044424) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105581) (lf 765702102512386084) (lf 2105581) (lf 2105581))) (node (node (lf 14027202705) (lf 1008922873824018516) (lf 14027202705) (lf 14027202705)) (node (lf 11437512780695877238806) (lf 1026930672914726970) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241869853) (lf 999900281742016524) (lf 6241869853) (lf 6241869853)) (node (lf 3490077) (lf 7674728336952530599984) (lf 3490077) (lf 3490077))) (node (node (lf 85231410240267290920763402) (lf 8043645193033766928412) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 945866985711370435) (lf 8043735289215570313288) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 130307766132933) (lf 891795194289324054) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293521) (lf 8781587035567761784900) (lf 3293521) (lf 3293521))) (node (node (lf 12013887651) (lf 15033172008) (lf 12013887651) (lf 12013887651)) (node (lf 981897982089117834) (lf 8412724223781565628506) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657386792527724592) (lf 7305703371390492999706) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 136348502523915))))) (node (node (node (node (node (lf 286725) (lf 819740903416971292) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 981901273039798312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302214727) (lf 9150612004428334268512) (lf 5302214727) (lf 5302214727)) (node (lf 141303419363505) (lf 104465953931290) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 221195) (lf 1080963973643681803) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 8265123224305089069100) (lf 7449485359) (lf 7449485359)) (node (lf 120960574963908) (lf 891787498916200456) (lf 120960574963908) (lf 120960574963908)) (node (lf 25636552814) (lf 104465954013220) (lf 25636552814) (lf 25636552814))) (node (node (lf 5570207763) (lf 1117009265149542484) (lf 5570207763) (lf 5570207763)) (node (lf 105015642841255) (lf 14630469690) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853205) (lf 999903580276899852) (lf 14832853205) (lf 14832853205)) (node (lf 3277089) (lf 8191246178216592326704) (lf 3277089) (lf 3277089))) (node (node (lf 711654513434574986) (lf 7822320292945868685340) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042021381) (lf 8043744296414825070664) (lf 55531042021381) (lf 55531042021381)) (node (lf 129757741613220) (lf 855775198732140566) (lf 129757741613220) (lf 129757741613220)) (node (lf 3490133) (lf 8191264204709729747014) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204363) (lf 1080949679992307723) (lf 1204363) (lf 1204363)) (node (lf 12282290339) (lf 819749694074175532) (lf 12282290339) (lf 12282290339)) (node (lf 1712209) (lf 7305577260705321746440) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 1044943975536443418) (lf 974947) (lf 974947))) (node (node (lf 774698310208405636) (lf 12886007872) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695688745) (lf 8412580088802280210486) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804653068487) (lf 855766401967898636) (lf 135804653068487) (lf 135804653068487)) (node (lf 3318163) (lf 909828290939273254) (lf 3318163) (lf 3318163))) (node (node (lf 10182981046450943836164) (lf 1117015861950873696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711688377) (lf 1026943867054456890) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 6125012668180596998164) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260715) (lf 15570813112) (lf 3260715) (lf 3260715))) (node (node (lf 85837127663781805736280076) (lf 9150539909450900865052) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 119860995244116) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 127555698081814) (lf 16175145189) (lf 16175145189)) (node (lf 3490145) (lf 127557308186704) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630814725) (lf 131950455947304) (lf 4630814725) (lf 4630814725)) (node (lf 11611234467) (lf 1116987273641410604) (lf 11611234467) (lf 11611234467)) (node (lf 1008921229322158224) (lf 738665111585325064) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147479) (lf 12752191520) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695889) (lf 1008916277022687304) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 136351656640566) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769429) (lf 8191048000041778364428) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260685) (lf 792726998811541546) (lf 3260685) (lf 3260685))) (node (node (lf 14295408773) (lf 6715389547731715719196) (lf 14295408773) (lf 14295408773)) (node (lf 864796144030826654) (lf 125357211287616) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690051105) (lf 855780696156143636) (lf 53332690051105) (lf 53332690051105)) (node (lf 3506491) (lf 130854232637528) (lf 3506491) (lf 3506491))) (node (node (lf 6375596055) (lf 954857684640038952) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 136354475212896) (lf 48933703852103) (lf 48933703852103)) (node (lf 15973564586) (lf 8191264178321450680342) (lf 15973564586) (lf 15973564586)) (lf 3375481))) (node (node (node (lf 581639) (lf 1116987273641295883) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 117659287601196) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 891813890416492552) (lf 14430134467) (lf 14430134467)) (node (lf 141303956299961) (lf 936857579513495584) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2214731785) (lf 15301640203) (lf 2214731785) (lf 2214731785)) (node (lf 12013838485) (lf 12885426234) (lf 12013838485) (lf 12013838485)) (node (lf 122610245066907) (lf 7453250294686092181516) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 101166881636400) (lf 3277079) (lf 3277079))) (node (node (lf 12416376981) (lf 900805692213379100) (lf 12416376981) (lf 12416376981)) (node (lf 140750441873584) (lf 9150593972437638709312) (lf 140750441873584) (lf 140750441873584)) (node (lf 140752589668560) (lf 8781541973183208931348) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227975) (lf 15570813016) (lf 3227975) (lf 3227975))) (node (node (lf 10625756967207516225552) (lf 12885426216) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 128107132035209) (lf 9150611997831264501844) (lf 128107132035209) (lf 128107132035209)) (node (lf 1974511) (lf 1071941381091754010) (lf 1974511) (lf 1974511)) (lf 3359103)))) (node (node (node (node (lf 548875) (lf 900805696709787676) (lf 548875) (lf 548875)) (node (lf 11611185285) (lf 981902372551442472) (lf 11611185285) (lf 11611185285)) (node (lf 7449731143) (lf 693631316280950796) (lf 7449731143) (lf 7449731143)) (node (lf 132507057660081) (lf 999900282681540634) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269899) (lf 109960491499578) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 8855446056262632734764) (lf 11879702699) (lf 11879702699)) (node (lf 120960574849172) (lf 8191291192222633558024) (lf 120960574849172) (lf 120960574849172)) (node (lf 17249018049) (lf 104464611213348) (lf 17249018049) (lf 17249018049))) (node (node (lf 10403094675) (lf 1008923973604081750) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 16643981370) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832803997) (lf 7674737324360576057356) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 936845485422542896) (lf 3162407) (lf 3162407))) (node (node (lf 981871590588432522) (lf 8412616103305648078876) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907571876035) (lf 9150548940839411433544) (lf 125907571876035) (lf 125907571876035)) (node (lf 16577798343) (lf 855780696290361366) (lf 16577798343) (lf 16577798343)) (node (lf 3277145) (lf 1044949476047454278) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597587) (lf 1116978478823964700) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 8043600165833586163756) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396644407632502259728) (lf 7305586267904576503816) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811059) (lf 1044949473094664218) (lf 811059) (lf 811059))) (node (node (lf 253969) (lf 963875879145439243) (lf 253969) (lf 253969)) (node (lf 62126769446957) (lf 7822320307239519846454) (lf 62126769446957) (lf 62126769446957)) (node (lf 999917328870719638) (lf 8191029985643268849676) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3514795) (lf 127555698212902) (lf 3514795) (lf 3514795))) (node (node (lf 10537312403) (lf 1117024658043895920) (lf 10537312403) (lf 10537312403)) (node (lf 1414163272303001626) (lf 109964048269376) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 123710025162911) (lf 738671705165398036) (lf 123710025162911) (lf 123710025162911)) (node (lf 3457325) (lf 107764488273988) (lf 3457325) (lf 3457325))) (node (node (lf 121506572181645) (lf 9150548916650155622428) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027664488512367419398) (lf 136353669906516) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16175145161) (lf 104463671689238) (lf 16175145161) (lf 16175145161)) (node (lf 3457381) (lf 1071984268622544976) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221568645) (lf 94561892663307) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 7896071249239915102252) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898621072) (lf 7674593206973476683784) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7986667575) (lf 108864402407456) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302663) (lf 14228185172) (lf 1302663) (lf 1302663)) (node (lf 1080969475564880016) (lf 9150539923744552026166) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12691900407449987498056) (lf 747674506507845644) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3211535) (lf 127555698245674) (lf 3211535) (lf 3211535))) (node (node (lf 10256632915856606773254) (lf 94568469331996) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864796144030826654) (lf 8265096213702441074752) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332555800609) (lf 936849887495585812) (lf 53332555800609) (lf 53332555800609)) (node (lf 3408193) (lf 936856487383924804) (lf 3408193) (lf 3408193))) (node (node (lf 12819095703) (lf 1026915279751708712) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 8043744303011894837332) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 999881586957287446) (lf 7315693613) (lf 7315693613)) (lf 3473785))) (node (node (node (lf 1630343) (lf 900819990092513334) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 131952938975276) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043744303020015894674) (lf 882809989696618504) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140754200477880) (lf 1071967769371164704) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5436088337) (lf 16107044875) (lf 5436088337) (lf 5436088337)) (node (lf 101167016476820) (lf 1026926274868150330) (lf 101167016476820) (lf 101167016476820)) (node (lf 999920078253867162) (lf 792710506137124876) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195163) (lf 882809992380973104) (lf 3195163) (lf 3195163))) (node (node (lf 10067542152) (lf 1008892084880883740) (lf 10067542152) (lf 10067542152)) (node (lf 5033746499) (lf 117661166649416) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 855768601662275606) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 891820484265033796) (lf 3162443) (lf 3162443))) (node (node (lf 2885984291) (lf 1116998268757737512) (lf 2885984291) (lf 2885984291)) (node (lf 1044949476249747592) (lf 9150566962934502342742) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1958063) (lf 828755800259641370) (lf 1958063) (lf 1958063)) (lf 3473791)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963856091224653852) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 1008926169741606952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966989007) (lf 101166881873968) (lf 14966989007) (lf 14966989007)) (node (lf 141303419117745) (lf 999903581216423962) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 80999653353768227677749252) (lf 119852807700491) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 9150666019036560490540) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 1044957168468213768) (lf 52232775720983) (lf 52232775720983)) (node (lf 1157561459784024256) (lf 936838888352776228) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 12013723795) (lf 1117010364392734806) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1117009263874179130) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338139) (lf 8191291194421656813580) (lf 6510338139) (lf 6510338139)) (node (lf 3326247) (lf 127555160703024) (lf 3326247) (lf 3326247))) (node (node (lf 51129505521691) (lf 117658213859356) (lf 51129505521691) (lf 51129505521691)) (node (lf 125907571875973) (lf 9150566955237920948296) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577847463) (lf 8191147084731138834454) (lf 16577847463) (lf 16577847463)) (node (lf 3490139) (lf 1071965570348023878) (lf 3490139) (lf 3490139)))) (node (node (node (lf 872488965) (lf 327691) (lf 872488965) (lf 872488965)) (node (lf 1333091880732508196) (lf 864785690750566444) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 123709085573321) (lf 104462731706376) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023603) (lf 104464610787360) (lf 2023603) (lf 2023603))) (node (node (lf 385055) (lf 1080969471201902603) (lf 385055) (lf 385055)) (node (lf 91882494582086001678942224) (lf 8412616117599299239990) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798001593970114710) (lf 6051225687487578062860) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 882796792335859750) (lf 3211529) (lf 3211529))) (node (node (lf 1286293) (lf 85765799608348) (lf 1286293) (lf 1286293)) (node (lf 4362575931) (lf 8265042170506912530496) (lf 4362575931) (lf 4362575931)) (node (lf 8265145767599913156766) (lf 891794094777696276) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3359031) (lf 108863999901766) (lf 3359031) (lf 3359031))) (node (node (lf 990878240020267148) (lf 9150593952646429409308) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14430052551) (lf 131955757547606) (lf 14430052551) (lf 14430052551)) (node (lf 136904835899593) (lf 7674728322658879438870) (lf 136904835899593) (lf 136904835899593)) (lf 3309935))) (node (node (node (lf 11074183301) (lf 11543085067) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 9150449846254446313516) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933443) (lf 855780695350837256) (lf 5704933443) (lf 5704933443)) (node (lf 2023639) (lf 122058542137376) (lf 2023639) (lf 2023639))) (node (node (lf 1695903) (lf 14362001419) (lf 1695903) (lf 1695903)) (node (lf 3691405331) (lf 8412697182392592056374) (lf 3691405331) (lf 3691405331)) (node (lf 12765570287955625001034) (lf 936825693675978764) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326223) (lf 891806190613872682) (lf 3326223) (lf 3326223))) (node (node (lf 12282159251) (lf 8855211860285916020764) (lf 12282159251) (lf 12282159251)) (node (lf 175926223011872) (lf 8265105220901695832128) (lf 175926223011872) (lf 175926223011872)) (node (lf 12986944728738332016672) (lf 909831588266197012) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522881) (lf 936857586895552582) (lf 3522881) (lf 3522881))) (node (node (lf 35736342749213) (lf 981884780365135912) (lf 35736342749213) (lf 35736342749213)) (node (lf 128106595147973) (lf 9150548947436481200212) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941677) (lf 747682203089240090) (lf 1941677) (lf 1941677)) (lf 3219847))) (node (node (node (lf 79791760605864921497911300) (lf 954863185889493046) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 792728653582860428) (lf 8412670155297269645356) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972254741) (lf 127556100620296) (lf 48933972254741) (lf 48933972254741)) (node (lf 892989) (lf 828753601907441700) (lf 892989) (lf 892989))) (node (node (lf 14026940557) (lf 963886877550231636) (lf 14026940557) (lf 14026940557)) (node (lf 1396146124410372118) (lf 963880277192015930) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1810525) (lf 909828289194442764) (lf 1810525) (lf 1810525)) (node (lf 3375389) (lf 127556100948016) (lf 3375389) (lf 3375389))) (node (node (lf 12349243528) (lf 7379562406379015110684) (lf 12349243528) (lf 12349243528)) (node (lf 13624729795) (lf 131954818023496) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382426148) (lf 792716001010778134) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3211601) (lf 909834882774548548) (lf 3211601) (lf 3211601))) (node (node (lf 12013838499) (lf 14227767336) (lf 12013838499) (lf 12013838499)) (node (lf 12175256455500754599946) (lf 8855464093750886432854) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856716849) (lf 765696604954247194) (lf 62129856716849) (lf 62129856716849)) (lf 117656804573195)))) (node (node (node (node (lf 1335429) (lf 1008892084880637963) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 1026943867054456872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040714443) (lf 5682227753418909384712) (lf 16040714443) (lf 16040714443)) (node (lf 9445818464107209818288) (lf 1044942876024799258) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 95118293082253) (lf 136347495383051) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 1026920777309962294) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 855765302456254476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3219847) (lf 1044931881713664038) (lf 3219847) (lf 3219847))) (node (node (lf 1220629) (lf 1117012562409111563) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 1008926169741606970) (lf 12953526455) (lf 12953526455)) (node (lf 6376087639) (lf 1071933684510818316) (lf 6376087639) (lf 6376087639)) (node (lf 3522857) (lf 111063426596938) (lf 3522857) (lf 3522857))) (node (node (lf 33537319477269) (lf 131951865233436) (lf 33537319477269) (lf 33537319477269)) (node (lf 1026930679425286276) (lf 8855464086054305038408) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135255904026790) (lf 882806692101259286) (lf 135255904026790) (lf 135255904026790)) (node (lf 3318163) (lf 8781587038866296668234) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 123154362794024) (lf 1409392645) (lf 1409392645)) (node (lf 32438747504683) (lf 981879282807029804) (lf 32438747504683) (lf 32438747504683)) (node (lf 123709085524113) (lf 828752500516749320) (lf 123709085524113) (lf 123709085524113)) (node (lf 958565) (lf 104465416192032) (lf 958565) (lf 958565))) (node (node (lf 1187979) (lf 963880280480464968) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 119858981978166) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348809) (lf 855768600991186956) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326217) (lf 936839987864404006) (lf 3326217) (lf 3326217))) (node (node (lf 1745045) (lf 981870486713860124) (lf 1745045) (lf 1745045)) (node (lf 4362575901) (lf 116561118134336) (lf 4362575901) (lf 4362575901)) (node (lf 1004422578034032798) (lf 7674584206371291693076) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3359035) (lf 114361558040656) (lf 3359035) (lf 3359035))) (node (node (lf 2214846487) (lf 819749693805658152) (lf 2214846487) (lf 2214846487)) (node (lf 1646665) (lf 131956025983066) (lf 1646665) (lf 1646665)) (node (lf 16040681643) (lf 7674737329858134196246) (lf 16040681643) (lf 16040681643)) (lf 3359091))) (node (node (node (lf 1105927) (lf 981879286095626284) (lf 1105927) (lf 1105927)) (node (lf 90673421184014633310388236) (lf 8412616112101741101100) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698586323) (lf 792708307113869320) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583256) (lf 936856480001851424) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1140957193) (lf 15033491552) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 8855464076158700388406) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287405265141786) (lf 828753600296828940) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277077) (lf 1044949474168406058) (lf 3277077) (lf 3277077))) (node (node (lf 14429905047) (lf 100066027552796) (lf 14429905047) (lf 14429905047)) (node (lf 141300197695665) (lf 8265123235300205346880) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564942032) (lf 7674728321559367811092) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227973) (lf 114361960693840) (lf 3227973) (lf 3227973))) (node (node (lf 53330676293649) (lf 119852807700520) (lf 53330676293649) (lf 53330676293649)) (node (lf 128106595147913) (lf 9150566961834990714964) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 104463939665946) (lf 1957999) (lf 1957999)) (lf 3441021))) (node (node (node (lf 13490069641) (lf 1008906381418037302) (lf 13490069641) (lf 13490069641)) (node (lf 1062946280693858444) (lf 8265105209906579554348) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 102762974726246480931749908) (lf 882780299661443080) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105565) (lf 828759099465662500) (lf 2105565) (lf 2105565))) (node (node (lf 936845489248239752) (lf 1008922874092453972) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1396180759362191382) (lf 1080973869248479290) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 6510321749) (lf 127555697999884) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 882802289893998640) (lf 3522845) (lf 3522845))) (node (node (lf 85232590831888008332066826) (lf 8265006121918684200988) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 8265096218100487585864) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 936831191234117654) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342673) (lf 999906875724726340) (lf 3342673) (lf 3342673))) (node (node (lf 801734203301724323) (lf 15301640232) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 5436465227) (lf 8855446081551400173658) (lf 5436465227) (lf 5436465227)) (node (lf 141303419363561) (lf 7674638252865355120666) (lf 141303419363561) (lf 141303419363561)) (lf 85770966990876))))))
set_option maxRecDepth 524288 in
private def p31844 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x423e847809a8dbf1ed436f50ff8ec61ad2354c06101161aa487150fd87c2112287dc5f7086142fe85f81e6a1f318f41a550f78eca1dc63eb877085870b0c06d50f580c243d283fc0bd20fe054287ac07500120ea2879c30b06a143c63ba842ea1df01b414880daa1db0f3c21750eba136079a874c0c7059d439e01b809aa1c70ffc030836f21c5439603090e387920eaa366c0bd0d9a1f543ba84308daf1b5c05e50e180c2054286fc0c301920292869c54d21a5437635c8778a0c31b3405e47c1a0c20882319c7dd0f8218ca86dc615059d4366030822f007601ca374c0e704620a14374508786360c4a3ddc0d5019e1eea836c54d08691c561a982ce8dd30184374879f0e2a087c008800720d91ba603086bd0dd2421a86bc6150595435637286f0a0e3005c05e90710d391ca63cf87288ebf1f143af476d8e961db2847d08f01791b3e36780bc9fdb02f47f6842ea1a702f421a8fed9fda1b32868c0f5058d433e84d81e0a19b07cc18250cb8d721b12856c06d21594326149834ca18f1c743e750ab8c7a42aa862c33d05560d62861c33706a943063f587418fba1d0285fc6e50e0942f63da8726a1771dfc3a586ca8d931ca43cf86c8a127023407a826f212542e63e587508d4f1a9c3bf50b784020bc285ac291045542ce33090b18cf61f243ee87da8e3b1ef438e50af82ce0d8a357c6af0f0d42b614887ba889f113c2aa50ab8c8a1982854c32505d5429e3f587958fba1e52828c3db08911fa615983548e4b1b94392473fa1421cfc3f490508f971f343e546d58daa02f23c1c7dd0f05429609b82ec8d670d54359873ea147192c28c8688a1430b5419747e78fd21f9c82546db8db61f5c35b509f8832036a84ec4250a751c3e079870ea0b7030c064905a8e47090c05e90710e451c863ea87208e271f14389509b8e0a1ae63e286b8a1331fa439f4fdd81ae0d42361c7d70d851cce39982b68f7f18cc33d8fdd0f7d425e34490958cf63f743f3509380a6028a845c08900ca07c484582430e231c443eb8722a12306f40ca80bd0132423e36687d50d8141f60718257056d1c3e046804901451aa63b686a7817a1aa436b469b8e1e1c5434d86a70d6a1dac83e46d18da202f283ed07d00ed423605e83ab0da21d9e3e28766a11707c4110508982121a92843c073000a053a842c04d1fe9420e049841301b5420683f80bc8d4b1a9405e46e58f8a1b9283fc6e50f8a1b42352c6a50da51cd63538734a0fb00241d546e18faa1b8234fc0630d3d41ee031803b01ce41e6039905d817a417435a4305853a01b4182822aa0ef1ed437946e787aa0e7a352c6a50dce053a83ac1c3029d41ce3ea870e8ddf1f5c37747638faa1d8a838c7d70d9d41be38081e28317023c0c546a181860b1a34fc109017a1b3436786d10d361a7c35087010dde1b940f1817f0a2a0542836c14f00e641ae37087d50d6941a638190678fae1b6a832c1951009418e3538714a0c31c5405e86a70da9417e36286a10dba04920c7c08f022a063a399c0bd0e6641763ea86cca0b701440515059818603141a8505780da0a743ddc1f304551ab635687ba9f9b19143438fcd0cbd3fa60278fe89f9f023c0c7434b8c8a3f3a1a4c34b01aa0d2239ec0d706991ac6358873ca0ab07ec31d50538b6219aa357c6af0fa141463a68356a09f057c18a504d82f60692825c6450d1140c6818873e8d571f2c355875106a9412630f82a306a9411e16c82ec9f8f19547e343218caa1a3c190866ea05f1a2c8175045a00a00ca359c6b30e992a4e1598a92a08707d40298216a083193434447378fd21cda81fc32905d940f622e903b8a1e04e42445039864a04fc17650378ca61a3c81ac3270cdd1f0e3e186328f0b1f343c250338f2e1ea43a347938fd21e4a818c7e90f8d40be2d6866aa05b16e4335502b8d561cec17d47898fd21e22814c2c5057a036a813c2990495409632f90238aa6113e3e587cd0f49111622280c7089d40862c08681090d407e32682f8a03b190425d845308f5406e00e802f073912d61bb84b4a0331a3433950178186031c29d5015878e322a809c06f0cae0ef2000c009000a000420083c709360ea40a890118ed2403e3da86e6a01b163c31d500b819a034c01950098c7e15ec803c67b0f5a1f343ef500583ee18ea801c06f08360ef2800c6530a693ffe21280da9ffb1a3c3394ffb8ca219c27fcc3ff08653fde1ba82e70c753fd603483e701013fce20b844c9fe301a407c80809fdf01a41f280809fdb1f543ba4feb8256082401944b58126106c1fe44af896a18d42574fe78aba156c341453981260dcc7f345358a72035c29a4fe5882a3f927f4c06901f60f8c0404fe788260ff27f2c3dd08993f8e23384690c723f7c1754fe18cf60d543ed87dd0e9d3f7e10a820d00653f763f487d89fb707e41254fd98c7a19842bb8fd78f921eae3ee87aa9fab18e431a81c903960c4a7e9c4f909b110de21b843f01b53f4631e86450b4a177c7e7c6610d0e3f363e38fcb8fd21f9a7e4c68d1f8f0c8c3374fc5823a06227e1c6350b46167414f822a97c73f0c5f184bd17e53f0e26084c717a9198e31e86490cc53f06230846300653efe16a8fbd866e0cb27ddc45909ad3ee67dc84c109862cda7dccb3309962d5a7dbcb5d16ce12fc59e4fb5855e173412e465f8c7a197a7d9c42b178d) (ReplayFast.packedGroup 6 0x480e3e490aaa4031e0c3d585750c5a11ea8ffc51f09bd47f622f848ca3f7084417851f98b6a16028fbc32505e547d61088582a3e7196c18951f188ba122a8f7c393091d47b6348843d0ad147ae22e8488a3d30b6417751e78cb6057c18951e58a2613ba8f1c7cb0cc147863488682a3bf1a541b15021872640828dec51709b51e968de87a4a3bb19148edc7870fa2197a8ecc78508f9475e322865f23ab1f1c8e9cfcb0d11474614c834ca39f1a4c34151cd856617f28dfc14309190b0e28091be85770aec16151b789f646da85cd0b906ad472e0a282f0a3930abc13051c78e5e1d128e2c32506cd470e37f867aa38342c432f51bf810e021419f81dd034d46f63e5865ea3771a5434151b985aa0cd28dbc45509b946d602a80a49c2f385c0e191b49c2f35bc0e38e16a36b07146d851b38d861d928d8c3ab21fe01da675c28719d546be01f806301c246ac3eb91ad8dc21b028d5c19d012d46460719190a353038c0218fb8a34f14340dc51a5807a0f141d591a3a1fe01d28d0ceff1e0a0f4477d4eff878a0f2c77f519f8a621194276519d839204540c345678ace19fc2b05159812e45640f1519b8236061a8ccc0f91fdf013c7f7519788ca141429484eca32b085c16d82eca2970dc4254914aa32703948c8c0430135463e2ea85c4a31b074c29e4f9b8d02158a7c3cf87080610347c24f879f3610047c3518b8b2a18ea8c4c4d10a7d461e2878682a30b0de431d5183a0da0e72139c273014d460622a84d6a2ff030c1a345158a2a078a8b2c0f522c945f616c82eaa2f70b2c8bcc69306c5436e07e90daa2ef100c3b7517580d6073c06d5173806e0f3c30b51718c261a0a837c6e120dd45be02480a48c2f452403a460f8c2e183c341516d81b2111a8b2c05322c945ae02880a4a2d3176c13e51678526074c881516584de029a8b1c1d31ffd45861b583a8a2bf17a406d515d821a058a890c1cf00d644828adc1e3013245663618702a2af41b41d05155806e06548674fff85423ffa8a9c6dd0d8945462e985c4a29f4374217514d87a6154403c909b03c5452e21083bca25b44b409246c981da067401f86c8a2931adc36180989feb03ec7fa46c984a21b228a3c03700e5451620a83bca28715440f1514182a2403c00b513f882a111a89ec6110c161a0a89dc0c501860d3289cc0f7035e029289bd0990fb144d618c8350a2670dc41ce513180620e7a897d005042d44b637086d8a2571dbc837512988ee049a889c15121aa05fa882c4a5201943b61b583aaa1cf175c13c50e58eae19ea870c5cb0f514246150834ca11f04240de86c50d8e1b94383814f03c20bd41a98346a0bf417c04b508b81ee029a364c0970d92090a83dc67b0eae0d5a836c3750c7541860298275014d40560e2876e9fd71f7c3d385528d3f071434f4fb9810a423a3e0c0650f813ede07090908d53101c354469b80ce1a6a7dac1bf20f51f9632b84b08fc704ec7f547e181d643b23eec40320d91f6e7dc8fb68faf06fc88946d380d21b4a3eac06f22091f360df90e08dd306fc37447c5880243923e1c08521cd1ef6144908a8f730f4c80a407780c201da039c06100e501d6030807480f3018403c45798c7e15e20bec08702f9087e032821e8137021404d42438112090a0bfc08702fd0eb603383ac8757019c1d54097810a025a1fac08b07e90ea603383a88763019c1d843af80ce0eba111c06504450896032822484430194110415580c605520a8c06302a1054e0318152829f018c0a74099810a026204ec08501391206320848088ff190423f447d8c8211f21fbc08b07ed198631e86608ccb18f4332447b8c8211ea3dbc33d1f6915ee31f857a8aeb18fc2ba45778c7e15da3d7c7cd0f851cee3e6873a8f5b1f343d647a98fba1f6a396c7dd0e591be63ee86f88f1b1f143c646dd8f8a1b723b7c7d520c11a663ea86988eb31f543b747578eb21d5a3a4c7590e911c7e3ac871e8dff1d6437f47a78f521e9a3cbc7a90f2d1e1e3d487868dfb1ea437e474b8f7a1eba2e8c74b0ba11ed63a587b88f431d2c3d047918e961e423bfc74b0efd1d863a587608f3f1e7c3db470d8f3e1c323cec7b50f391e3e3da878e8e0f1ed438346a38fae1a8a34ec7d70d391d763eb875c8e171f5c385467b8fca19ea3efc7e30cf51f6e3ed867a8fb31f6433d47b38fc219ea3d8c7df0cf517463d985d08d471ec42e840178d46005a34ec69d002d1a6634c8016a19f039c03090cea0eb04240319074a23b06f488e50b580da42d2893c6530cdd409e0489026a05b1a2c8164fe581f63f921fec09307f902ae04680aa814f0234053422b80da08aa125c09104953f6e0488fda82c701ac0b140a5811a0292051c08d014502a604680a8810301a40404fc5811e3f120c4c08f0311061e0478186831b023c0c643bd80de0ef2892c651205d400e1bb9002a24701347f8508581f64212890c2a1213d447e38281e0a19f433c039511d810e04140c9817ca2371a5c341472f8f7a1cba88cc53b0a7a445e23284f2a17b175c13d46f3a17a1bca53ec51914f91dce3a587728ddb1f543765115810a038c12b8041012d444e081814ea2231544217510f821e00ca886c1f3042d442e1db84b2a21301a40268080a20f10842d246d38b5e020205ec6d301790c5e0b48316a20b03f420a80daa20703f4880c41701b5)) (q (ReplayFast.packedGroup 6 0x143c1ce52f584ce0b1a979c5090d054bc6118822f1cfd4bbe2ee82110b0d4bb600f822aa1eb1aec3b483c921e94bae2df859ca5d30a143e0469b8d360882973c63903fd4b9608d811103654b8e28481b8a5c30dac1e183a8a5bf17b42ce50f3853a43ca96ec37307f94b6e2738fcea5b3415411552d7838604240aa52d580c6071c36a52d389d212d2310c2890449187630e867d0c414b460d5921ea59f0bd41a88c72a227070c084819322254b360798080a59705e419752c980d601a40b752c78cb618ea962c461073d4b0e18d90468f0b13fc3c2520d8b06160402d920ca58309142e152bf85ba04cc17852bd89f2145c26b52bb871e0e5c01952b98b9e0cf410282ab04c94ade02a80aaa56b0a8c2fd52b398963a8c1e28ea4a5631a3c33652af811a023c0d848959d9e33fc1288eea90eb21d444a52a38b56160243ac875254623d2956c2050af545560de9154a5470c9434792a2a557194433652a98c720bb2953c647097a4702952c7c90cc121d643a88e30d2a0c94951c0cb01920d441b1528b8c5a0bcc08f847e91d31764341487590ea4a2c408487590ea216431e8501067223a42e787d91f96192404980910d0e177c2e348e98126024447452a18bbe1a1a94fc5e70c354a763d48d338f921992694c0930122463a64ecd331a52065464e5137a26e19ea403c08d01221774403529b811a0244160927ea5330234047850f028a06da94ac6490cc1442e32b910aa51f142c8f54c999a5e065464c50cb819a0324049808f219614f427850b38c7a42ca942c0930122173c4744c9f88aa11f21a3c093011e141c22f84f2834b0d1c06580c9251606941a88c9ea503052417d4c9f804e03240b18c9f250a4a044174c9f8656327c4174347834a4a2c01380c902c6032c1a3928f193e0ca4417528f91ea024c04891270cfa171264fc167193d49fe2ed827aa4fb1ecc3a58574a15f09ec06580bf059d201e108827c834b4a2c44a8149034a201c84ac64905aa0bec94c8660901b425434341a5901a069406480cb06a242ba474d18f11d142be64f8d2b8cfe42ba406c80d10e9208693f8e06901b069427b86810c7a4a2c44a8149011a024416a86491042203419b82fb0e721cec3a087a90ea23efc1aa82a304a609ec40248218192032c1a3808d193e059c93e4815904234aa0d2c0c9004e058c865928b0196069440a881d06a2327a69ac6492535327e046928f1043327c69a819919a52056064802702c606948f5928b112a032c046808f10420d1c40a880702f634aa40ac149102a05ec947c08d011e34aa40ac64905aa18f40498091102a203427d833705f61ce43d485c90b89208644a814910421a542b1851310ea192416a904b205740ac3f64d2b9a56377a89bc749214121fe32482d525352086064802702c606948f5928b112a2084403928f02f621fa410c0c9004e058c8f58149104121fe046808f10fe34b2410c64905aa4a5489b8820a52b0b5494a8649102a131c94dc2fb0cbe4a6635887d2a52f448c1b352958c920b5489bc33b02f60cbc815874290ff37940ce8cc4834b03240658351034921de3c387d10cc521b60bd9137065d06960d2867d252506960b3868306c6172409f80c9004e058c865929502ce047c31e928b112a4a5c403887710da0cec27e817b08aa1f7c37e8797034a13640ee85130ac621fa94bc63d02920b543249281102a203427d833720561ec294ac16725164a0440e5293812602442e252918a2e1362865c093011e445a3e1c03700ea432c3e1528f90ee131c43f528d811a023c28681b4a5170234047813703611abe357847c8f5f1ebc3f65289819602fc16551d9a3b21ec2904d20908f54a1e31e91c0a50b194c347866ea5071f4c3304d2b9a56067465f4c9f8326065464f4cd983323362940c08d24fb49f493fccf1032a391a93ec08f1c0d49ee02a80a6a4f307f431d527781120a0c36a527586ea11741d185ab073949ce07e844aa4e3042483f526f81c603b4610526d8a961544647526b82760bca731d26b0a921544731526b9efe1534730526981ea09a405352678396061a932c4150891498e147826724c307d4125525f99fe00fc6a947e78fce1f1a92ec57b1fae198217fc06b05fd42c6331833d2161496e19e82af1fc149662fd92578d5a1f3a8d1d1a30751495685384d8a4a70ff42e34791899e1e4435f42ff80de12ba17bc2f70c560bfa928c0370131493e26a83f68e571ed4395524d8d8e0262925c293069d49263d387dea2530114894524781220a6406d5245853a08aa36dc3d108ee01d436d8126a1ab046c7e7507f80c641fa0bec1c302fa43540a8524380b600ca920c6590c7548fe0e4811502c542060df908102a50b4607a80a685930b4406282c8a3ab4754331523d85260d4291dc679246a14643c092399f961a1291bc96b067e2ba291ac453097211f2919c6790f0b114c3c252318f4e1fc23c2c4b9214611f43c287eca45f14342b1522d86520d8a915c68f0d0548a62858682a44f142c8dd52258a16121a911c6550b661a2c336522188ca13ba90fc10f030d487631b903ea437117c2435219866e0cc290bc5d30d05485620980f70895484e3458682874b1764311439b873600841d252118f661ab42fe520f80aa48361b9839ca41716cc2c152098f0e1f7a903c68d0d054816283845f0911) (ReplayFast.packedGroup 6 0xf2c1a58c971efe156c7bc434b80be15741a580228f8307c43e0434b869615a41e583c5077e034c06086831206249c7c0455da592008c02f834b077e01bc2ae884707a20f4c7498f6c908f01bc1df8f8b079e3a4c7b7455d80de15744238f948abb017c1e88023259215742ad834b077e01bc4238f730d06240e06980c126021122423c05f00464b242ae855b193d1ff61df80d3018211223fdc4c30976240a374c23d1f7d15761df80d3018201bc7c983d107a63dc47cc8f8d192e249a1a5c0d100de1a54348834b0dd21fec2ae8f0721b63e623fdc06f18c23c0c1e98f048dd31a4434a80d107920f2c374855d18c23c3a374cf151f490d2e34883bf01a60304036834b07920f2c3fd86e908923e92374c69501a2033c035855d1ce2372437482f5069e3d7a3fdcec10aba3afa1a5c06f00da0d2c75e855d18990d2e118868d1d71017e01192c9077e01bc0348c811cf2017c6438c4d190a0f3463d82e918863a4c34a86910d1a318462d822d00d201bc6308c5b181a211c42485f70695017e73c8069077e311464683c1080231fc64b82e9188e15a4036806918a207b40358c3101a2033c02f86950d221a346308c3d18be06fc0778285045a31d41a782f5043e1c4c36887fd0ff617dc7e64c459cf201a41df806d078e0f0c6278c7d05d2311474986950d221a346308c5d045a3ae642487e78fce42aa749cc970ad139e6037806918ce31ac1e38c689903008c9648c811cf203041df80d308923a4c1df80c101a611249808fe69d273a4c74ec06f00d2322c1e18c829d27156c89e4e7981820efc06984490ab601a489e8c949abf176c3414c8f845a4ba2644c1bf03cd32061df806f00d2324c64483c31902323c64bc025003212141ce4c8f80d201bc6448c93192e0f1c6478c9f877e034c060892698c3034406082ce984713ec64f4927a27a1122490c5a511fb177c7e640239d2a008a41fc65f24721f1a011c83f00464c1c49383bf01a6030403488fd099231846118c7f07820e146468c951242169c2264c23877e308a630c023260e249c47e84c9107e0efc0128019073a0f141e483bf01a603040368f811ef23adc226861518c23bfa41fc023259220fc74a8427260e249c037806911fa132473c8c4c907f008c983892725923a5447e84c901a603041df8e93089a01bc0348c871e6e3e5403682e91abe20fa74ac13f25913a4e037806d00d23cd475c8c2b190939e66438f3718570ba46158d68989b01bc0368ebb189a3ae26b4ce9507a63a4a6b2cf8f07a63e526a1cd6307a63592630c231107d314e1e583c91ad130ae117883e985330ac1e38c2891131da43b3900f0da200340a840238a82008a110cc6118a5008e110915300464c1c06880cf00d2323426584c5097e240c48b93030cb64b3c4444d3f8b0e16ea41ac0d1018218342dd85dd0595155e0438fb68443350c41a927100460efc69f83cb1cf219943e887d30f4e1d5c2ab85530cf213dc28082e900da3a746af913d01ce01b40358dc91d7e3a5c0df803b03da01cc86786b520e608841aa4e9d81ce034c06880c100da01ac2268dc91d7e3a5c0df803b045e07b403990cf0d6a0d4c8398221059e3c3a110c06d1d7e0a141104e799a7e0f2c41a927100460efc98380d3018201b473c844d1d7e0ba474b822f109139e669f83cb1a8620d49388023260e01b417488491abf357c11782331d7e185474e4d5f9cf23a5c11886151d0534fe41a93071a7e132c262813f120534fe6a18023077e4c1c06980c100de01b47c58ebb089a18547828231109201bc69f8f8a9a87008c6a183bf01a6030403784471f1d350e1e583bf01a6030401184471f4d20d601183bf01a6030441a84471ad520d601183bf01a603040378835088e358a69fc6650fa21e9c2a984f7227920d601183bf004a00641e292ff1abe0e7c0368d430afe34fc1178834a4e301ac03481749e5b0f147965153877e4bfa476c00f07611c2e0ce91528047008c06980cf24e20f4c29e930a885b19143424023a4e20f3c1e988ed085210b41df849100de009400c8f951ede39a41cf806b00de37040368ebb004615bc2bf8e95045e00ec86c81ed0d6a1adc370870b0f9a081c006824d1f6a3d6414490271dad49c69839271099623c2938c8ed00d201bc6434c2189d214ea476c42b11da30849385301804a00642ec839ea4e30f2403483c7192930861e383c918421a4c0348c93019e034c29e80d100d24c0432d834f18e930861e083c9078e01a46108c7e98670dbc1fb4c25838649c2611c02500320e72610c02500320efc1ce83bf26320f1c98580d3019e14ec60fc5070d05307660f8c25183a06546114c1f983e30840cc8c32983f06740c98c1ea633009400c857d073d454e04c9153024d46c69878c66802b13fc2aa4007802a001c8d8475d87161d7435b52ad8b9e4ab298bc2c106cd4c56034806b02d94c4e27c9096a6230e1c34e530f87920f3c795530d8bba1a0a985c06f00d2324c1e48f92a613114c23d530780d601a41948174a34b0acc1ac491386d64692456c8ad0566244a626c06f00da01a41e383d318994c1698284b9098a22fa982c8c50976242a980c0d3019e01bc035853d260214ea981c06f00d611742594f159f62436c78a530188ca12ca97fc0d30182111a97ed04125f70d5497cc7570fe531861168c60a5ef))) (q (q (ReplayFast.packedGroup 6 0x4d1632b83b709594d0e02980aaa6830dec31d533f897a131c5f8533d81fa0b1a99dc43d0c314ce62c385830b6a0e7299bd337132a14045d4533789fe140c4cd533580a60292999c1dd20f54cc615182789faf3f5c3324d33a40234ca997c17924414cb62d3858297f3301c25c8bf8a657195c2ce53299ebe3d641e08f50a00f401c2bb53278ca21692992c6570b494c8e0bd898ea643024c7e0848709120dcc0988032a63f192c28f9096a63b48c42a9531b81ae0d3a3d2c7a50aa9443e049848709120dcc88753198a322faa985c0231195435e32390d6a60b0a64981c1cb06994c0607d8080a5ff172c94e52e982f206d296dc64d0d0d4b3e32b84aca59b40cc8db52c183ea160a937c8d50fd949b623480329737131c2648b9aa493072408a8188a46f16a491b523b8b52160291cc0fd059d48de328859c979f145c28c8bcea46b13042658b7aa41711a431d51ff8a3e1f9a8eacfcb20811b3607886cc8acb1a442b251c18d3605d200ad0a3246200528dec385203946ae2d8859ea2e707748b7d0b90cc531361608c4ca2bb016c13f508180c64202615c1dd185545662e5867aa2a713142638992a29b13142638ba0a273191485950f585664842879c38524b92e3e26284c709722e3a86bc4c12381433e32691d4a0e703848ac504d81d64532094c04502511ff607687fc8c2703843094fff81d643d27edc0e703c53ede325923a8d930a0c36446a981d61aa23fcc4270ff131f60468c7c98a30cec62842ff80820bfa7dac40f075d3e96072809882fb04240be4f9981fa435a7c9c03f23553dfe22c91fe9ef313e48de4f7381ca45ca3eec0ef0fb9311e1ff8c46984307346104f71839a3032385c03f0e153dbe34993169e2b175c9604eff839e43ca760c0e924dd3afe27f92349d7b1764905427381ee09ca3ebc0630fad3ae62ea85c098ff073463f4e9d8d1a449a74bc13725853a4e02492cc9cf3014489c4e71852e3f6a734c4250536036a6f2c5d70baa218a6e4c1f3045535a63968260825311dc0944d658baa160a6a8c5fd24ae19926a1c6390629336635a8074875b0dac1d6469ba2ba05da054c0f70151001e003869a993f10940e9853a8c4307c43104c97a46e0cdc19d897a991f13ec2818998922f245c66c8de4991b142c2444c8781fa159a3fcc3c90ff1321632c859c8f7303e4167405f80be32443dc8c9480bf017c6b24c81870a27c263fc11d25b531f603480f31ffd31ee079916e98bf07d410b4c5d88be13ba629c1cd243d314627e904c907f191441f4c4f86e24512626c6930c3d311e1b683f6988b04742758fce984310746104c43858e176c1674c3d8a1a30ee3488d5e8ffb06743fe4c3989f6115423d45f98b9617e2309c03f0c2530c60f68c8e985f1aac3324c2ba4921562614c4d10a6d309e2f385a0981b13a40c44927837e03b483f4917833a064c662490b8d1a15a2481c5130fcd23ee1ab88f78ea223563e590aa8047008c08f92c8908f071c24e8150907714e441ad20507391ff612b80968ff70abc19e83588ff33dcc1e78f8e8033030400c80a68fef14247e7470b833a038404c46a78dba1bc2309c19d22b50d7e01f80e10e150bfe12b809a850b19dc1aa421f8d4e10ca069c6390c6e12da011c3bf01a603040128019043e0a1401182ff06be0e74285844686bf01bc034834b8696319c1e88f2a86970f2c1e18c6485ff008c10f83bf00de01a46a88c6b1e6e325c1e28f2e8047087c011851305fe0d2c282850b11aa0d7c28f88fa86bf008c28982ff043e13dc1a5850b06be0ca446a845308fa1e1c3e888f10ac3191c32f435f86521fec47b84c9122d0d2e8a98285843e008c28982ff00de0d7c41a8567050a211c626834b1f1639a42a68c2a86970efc037806b260a0f441e98f6d1b7e121424b88f6850b144c2b382ff077e01a4142930507960f1c24a83c311ee121463e42858a260bfc036806b181a0f2475f8dc905d2127474b822f1075087e011851305fe01b4035806906961ff41af88350ff2240c206856118be32346188c5101e20a1424e87f705d24b54623906303da08b410f82f518ea3034613855e8ac3240c28982ff00d20f1c24a85610c26242a481c06f00d2144c17f806b190a321c6178549092e158448547f986be144c17f806f00d6249c62687f907a636fc781849712051fe60378c4d0a2601ac7c58f051b82100c118828505d235a42b08e690a9a1fe47da49278a260bfc036806b07960f2475f8dc9124e3c3a613c0d1019e1a541a74927893a240e118883a8ffb454c01185130ffa1a442b148ad915a20ea41ac06f106a314c6a1483580de01a46148c268c27152c61d434b80d601a41a5817486bf01bc73c835f079615761e48f3e86bf3cdc1adc3d31e690d2e011806f00d20d6c1af855d18c2184c1a58d6519150d2e034805f06960f1c648455d80460d6c1af80d10182183c167435b8a260efc03786830ac64bfc1ad8c61260218342ae8d65108d15762ae805f8796017a2aece9d18190d6e1df92ff00d20d6c4818927181a0f1c19588350ab9303628982ff00d601a461e8c8d1862153424e890a924f0f241e58f5e92070efc97f806f108e35941958834908f144c17f806f00d601a461c8c8724da30bc24b890a8abb0f2c648434b80d2325202fc3c91f4d008e1df92c90046017c2ae83c9078a) (ReplayFast.packedGroup 6 0x50ae2ec8eb90b8a07d4a155439866e4282963c2d9258d50de19c90a0804b00949b75435830213ba55acaaf156a131c55d54258c46509430d54319fbe509ca1854338cb2508431d5431825e0bb2a17c5d90b0550b608181bf20fd4bc61b89426987f1764a158eb882fb05f461f92f11ced17fe2658af485a30c5408c863a804b015401282d10bfd483e32d920a8bff009453d808d0bb217fc30e86230cfe50b49078373083e49ec96e80c10b0605147ef8183036550b62ff85d9004a29ec30e8583041a50ae2e285eb049550a60978032a57f29742638a5a8bff009402a808d0afe17fc907927b01824afaa13c2db05ba00ca94ec63d2539508616f942094f701548454a6394c62a442628a7aa64307440ba52f788ca504a2ffc0250bb23ae42e285ff0bd6092c018805525ed05f6990817ca81f503c2e154258832111aa10c2e1006545c620b84469d6b3bdc63b82311d692fbe8b88582979f14645f741d5979e0752a0fc3370d12430419852bf872204e445fd2bf05e20b6c0194025804a176475c85c32056091c45f5321846608b4625530b866e45ba45fd20f00aa22fc99048c5828a0bca45fd20f207a008c98588bf118a4e3e28c87e6a643143c99052f7a5ee1a0a9c4cc6d1dd64b961188eaea09f084475e41318a1e3f040988032a05714348f040258bce009262ac51324dd2f66108827e97a3196c8274b53826e0bca58bc63906212b769c78ace8fef1fdc59e8b53098a2d9a3fbd3890992131c59b40258bae08442c185a9004904c6098848883ab2f4428f8bd882fb3a6c9788c54804b175c10885830b0e00942d5901b0b12143c23192e50c75009609b940f0422024412385d70b0e160c0be80250b1202842c5858d0b56507c01982d920d905f612285d704fe0b3c06181b90fee06c2012c2110bae160ca078091048a161c2c485ab0b1a162c2f6823d0bbe027c05084491d26064417882d328421a5c34184f70a12143c0d6839d004a036c0ea85130a6a124456e926f158e193496d87eb0fda1d043ca873b1f7e0bec58b8b25165205f49484adda4de2d2a0eac34903aa05240ae8add0c9a40ac96d54238e761fb256ecb8f1caa3f4456e5421889214340d98567039a05bc03580daa83f3f44985541d8a1a481aa0dc111022618eaa0cc1170c754fe632293f8a82f3f3c0d854158cfe06caa09c50909d9503e2eb940f23e94bf615992fca81f175c10882790c06503aa08c46d09dd503e13e8279013e0a54167526fa4de10b2a06c50d2375502e59884c31699502632b859ea80f48fc0b754058c6a121aa01c5f7043d45fe062917ea80313ec55f53ff8cb2167a9fec63f25fd4fee2898566a75b4eb43ec53f98c96193456a53f7a5f21a1a9fac7710eed414e328868d20a54fce063853e8acb144c2b253f1870a2de29f7c50f09114d7e19e935ea7db4edc5b253eb89822f4a86bc63d21ad189628b864d20821fac84b87950c4a3f4a814c69320520d9a9f4c031042d4f9e31884d89faf3f5c2bb4a738982131c53953a1867a4e829f2c72d0e9d4f8e233936ca7c3119c92050a789fe145c94890a720814f7e85d842ea7bb0abc9ae53db8eb21b029ecc6af0cc91cce07885f7050e1cca9ebc38516e54f5605e879d0a4d4f4e2d88ffaa4ab192c22c851f24aa1a22336c68b0caa0c7433653d180ae44329e7c2b30bf52fb628b851917d94f363678771188d29f628b8a7ca797059c0d953c9806211ba9e3c29f25b14f16063853ca78704dc17853c181ae111a9dfc4671fbd4ef606b844aa7770acc52453b9855e0ab44f453b7864a42929dac5b71ff94ece15685fa9aa30ab46a853b1a0ce1d929d7c31d208d4eb63c984d89ffb0cac7fe53ab8566272a9d4d2bb0b014e9e8208abca74b0abc2fd53a3872e16129cec2af27394e8615592fca73f07cc2d1539d855a27aa8edc67d06cd407632391db203947e62ec91f8a72f195c9cb539b853e08aa995c3b726554e662ec932ca72f0edc2d15393a6a64e4a9cac01f00620e729c9cba909f22e9a948c45525214e46156825ca71f2b742628abaa71b13fc27d8c00a7134e245a7538b85560d529c4c4cb16612b2e56584c9156948d62299208971f4e2c5c7923527114e2e9c7938d27152f7e27c8bdea71f2f445f284c316fd4e3625e84c917114e2e5ce84bb17e94e265eb84bf17094e1e06385369caf4e1c7b085511cad4e1e2a585491ca5395672a8f5f0a9a3d929c2c1b901e605ba552c65f0c92191c5524ad18c8e19245684127824e41a40f1508980c642229c1c50f0272123a97dd2fb0d0d4e062d1859f0847108c1de537f8a32130441f537d8e9e0d629bdc5df0c354c6628b9318a6f3147c28b8bf4a6eb18d49ba493f89f224fa9bbc97d09f225fa9bac2270b494dce28f8bf0a6e301641cf536f8bb2169c2c0536d8cae18ea9b5c0ed186147568ea93698a9e150c9b3c35725f241028eac66322de1f1c2a391d4a6cb2f0c280899ca6c72d142808978a6c3141c22f805b00ae12329afc2ab1fc131362ed8c4ca6bb1aac3304c438c32310c30e535b8bbe0a8c30f5023a04619929acc5cf0f514d5e27d8bbca6ab13141c2847aa6a713ec27f8bba8ce71a2c3395351887a159a339c5b90ce54d3e00f90b4a69b1464342534b898e26329a4c6590629005628c8014a4131904904466d8b5a19b29a3c4c90cc5)) (q (ReplayFast.packedGroup 6 0x1692a8fc29d25b15476a0d8032aa3701c411d55198c76169482a9518a263007c8985519853a0c1c115551780a202aa907c33d06a947d61648e9f8bba47d2742c5dd0b0539ee90780329893119456542338a1a14245dd4221846608846244233846608c41178e84846739ec1198e9eaa2b018407482830179544e28b842c824f040c0df8126a99f143ca67547f809251faa88c053211537ee02c84869bbb0b541964cd19bf6377466850fb880a43eaa87c50f091949162f385c09bf706746684cb9833a064c65c4b178c6a2c5a69dc089010e37ea698c1f306164912003c40f000d1d7601e836d0eba037c03b46b38d663efa693c6410a061ea264dcd27193534b68a28021010132866508d2d032a34ea693cd27032a34c2668ccd1032632f26eec1991bb9495e92b85fcaa1b0ba41b3550580765412a85c03b00e9542601b8096aa0f04240a851038baa440a93cc5ef0492170a881d45d2205436693c824a9bdb107496e4de9a4f2409a61acded186a43646f45505846601caa81c49b0999313e1ea8c4eaa030dbc20383aaa9ff00dc03a4a5f8b9a172c52f54fd818653ee06b8448a9ef0074a7b54f9880a103c68754f7805e0e7a85fc1bf217e053a3b0c7610d9550762eb941ca287263428b898a9ddf351c71f8ef51dde3bcc23b85511411395e07791429cab395c72a54f58b52160aa79c1f9052e08aaa78c0f905220b3aa77d10d29db0b6418c805705d953ae1ee8080a2230f1c88854e9882210142a954e78baa170a17ec06300ca0bf2a72c67d04f1538e2ed8278a9c3057c0ba54df87fe10c2a6ec6530ce1536ea13803302560bb29ecc453097a4f62a6cc13f0915535e0a290468f5f1ebc34454d58a12484aa69c33f06ad534631c863709614e1609b93849e13149c0bf86ef0f353b667ae8f091a26409c1288ed8a99f3f0424354cd87f613b2a65c319208d53261088910a98f13f4a62c33b0f51530e18c917ca983016c7415499897a526433254bf89aa37aa87dc0f121f5005e1b68047002d52f60d58188a97700e4082819301ce05fca3d8074a973071c24b81aea96f103497054b58802126c970510181f601a40e99100a967024414b80daa963101c1b783a8a95f0f548a554ad820a06f40bf461787a2185aa55c54b03823f6aa54c1151ee11b6e01c86daa94f0dac1e191ad88ee0e223ebc70b235a1f5a62ec50718b9418e8318224a94b4be4a1d52cb85aa4b2a22dc10308b6127aa51c3f30b81042e085810308f952861e28f7aa93f0e4c8fc47a589fe131c3d25257a4ae1982357c6af0cbd527616a82f8a937176c34982c10c3552663e494978f064c22a4ac2b32185524e1c992a2a45b1a3c91647fd807e1ff27ffc4011ffd3e1e2898f86a8c31424a30520b8ba6482a63ec1d318f90bfe07182fe9f2703847c9546b8a0a51aaa08c50928214de62ee9378a437141c90d4fc98caa3f22352c0630d491a7e043869e9113018c4445491837e06baa47c3cf007a01d28d1cfff0792403c3e68013000a468a612c087184952360269044a6b318fc9ac52318aa648c4344548b8c7e1ea2a44c2bf0572036aa43c059073942e685c8660a90b07742808554a907145c82054818b8639c42d2416182c20c52907d421241d51fe07980a6a8fb0e442c0547b8dde1adaa3cc5970c7551c622a847ea89f144c2b14e7d8bb239f2674c1d306992fbe5b684ff16e52b762098446956b19642d14255956a2b7200cc0190bb233a4108827f17de143c2ec8ce90422006413f85830c0651c475c850925ba095406b944ea8ef47440e581b4a6f3082c2c14c0185c23f3a5e7d379179e3002a3acea1045e318a5f7c5d917dd51ce233837ca8e317642c34feb8a323faaa18c215286151be16c9240a8db17aca2e861ea817502c25e84c9166551ae2949220a8d302040b7544982724812a1ec17906614ce61c884610919482e2f385c28c5718ac34451358cae482a814cbaf09fe2f1a763c5d92051017609a805c9d07024ca244e7d8b064834a154ce9a87a006466ec137037109562ec91352671093e1278ec719de0954741424f99ba093c12b8ce899bb33741288e7ca22f445c2789467882e14f22acc4ff0ab1519627f8b3ea8c702fc06582c6a8c304bc0c181b6a8bf1684a049002a823060ca08545d851e0a542e1532d8bb24cb42f3945ba4c6170aa2cd20d1d71515e147824aa8ab19045d7543da87a19fc94f54538c8a1a1a9e0c0c3278151467708cf104ae3a1aa26c05b0b014a7e2ec85a7253d50f6284944d00321a84a1e90a5026e0b74a0b543da89a5144284801905d206c43508fcf224650f2350c0d50d41514600c944d28a60b1c0619450a8a7006406a9451826e14240d890d505e1513e00e8135282d3e960218fa4a89b1a4c2ec86830a121a4c00c93b7026e0c9416e81b106c6512e0e58fcea8930dcc01954478bbe43e2a22c32516a517fe2ff8afb09922c4a2ffc4c70bfd44d61b98586a053007c0189338835f040c0a84025858209fa00cc025035e08440298693011a006405380c50186031c07a9029226a0d920d7c025288a06bc8fb4f8788123e1aa22c5d9239d2b2e1bd83fc956b2b2c2658ab4a77f4b1c90793bea8870cf49c54ee798d63b9c1188eaaa7e7030c9f944d38e8218cc269832ea88311bc08982eca87f06ac0bb543d822a05baa1dc33706ad) (q (ReplayFast.packedGroup 6 0x3f3a3e0c2890f8115b61c88399090a22fa292c2dd025e47ea1aec5dd0b0d08ce2ef94e68297052c31a903a829756dc32b86370c6a052c2b6823306ba142429289e116262fc459390410fe61d5c74f95b914e92c9e16a86430c6a144c24b84ef05f605e439c8741286e2c9a5f8c6650f921d04ae08b279d3e29d24f0d5b70ada12f433287c71f964104289835d0a1218d427781790ada12f433287d30eae18dc32b95b7029614941198b271d3e29049db8aed28862782593c4bd1f9a177c33287c90e820b5419a8b1f847a539a292c50917c22c9c99f866523ae1f24289874109de05e4850833727d90d762b6814b0cae0d745f08bfd267e147c8eb435d84663a7c2b695b70a4a0d745438b198a3e433a1aec6572b6e14941ae82330ada4d4c31e949906fe16042e490b1254e0ce4ade45258ada56dc32b84bd06bb571453a42338ada47fc1ae8a170c6a14241ae814b0ada2c6485587c70e6e1f243a095b70c86278416a95c105f21ef44e68fbf04650d7631a86372b6e15b40a58b1923fe2eec284835d21561f243a081910c862c2429295c1276e294a58cc6570ca22e3c25e85ab17c1163e28f904a86bb2c64119d0ab0f8e1cdc7e5856d029656dc321863716120b540a68d350fce127428f93ed0b1e19642ee8f591e6e0d241ae82330d052c6685587c71f9615b40a595b70322194432183532082147c2928b27163e169c2ee8509223514963e38fcb208214943e987570e6e1f243a082d5066e430c850943b029a34d415282b10d3d15b60a5865717e24e345ab856d0b4e42ac5088bf30fa60acc3ab90c3163115b632b814b17e228442b68e9f14fd15b632b938d16ae190c19e938b23c61d420a5c64302964a920a6c2fb092e41020a5d5b7032218f432b86430e821e0cae191e516120b54add84bd08a6199469a91d71f9a18cc3e3814d0296147c2b6873705f20a34ae38679245252641c381250db21c84376824302fe0cd2ae3cddd2142090c379817ea93716bca4d51e5a3ca07543f351e58e822c4c16a85090c6e18d49db8b4f066e0cbc0bc91e50fcd570eae18ba8ab8b18dc0ea93b7169e4e8450455c38e8256dc31a95bb097a56fc9ac84f716124d4cae0d43702f247948eb55bf86722c22adec637276e2bb2addc657176556e69db8b4f2886282295ac5d72a5609e42ef92b4ab6f19645605415a82a0d9aab2c33d26b14e3631b93b697cb04bc0d94147841e051c1784bdfa71a2f7c5f254bd821e52f23b9c0ed2ac91bd620180e509aa05fc37a90770ee61b1c1fb8009013156d633f81b8a2ef03bc8bb55b3818a08aa5a6c4c1098e2d32ad8c3710779562e147958aa5eb0a3c97a470d83e21caa03bc3c900ed081e11781ed007601dc103870d0d79559614386d0801f10040df83c7093656c40079564ab630f1c0df849b111143b620083c121d956be2eb827e852b03f414a55ad883a13a41fe55ab82360474ad4c59b0c7505560aa90112961569e26884b4a1a7070486955a587b645129bac2df26ea4902ad1c40f0755427e1ff842e852b0a5484f55a181ce01d2acfcc7f2a3156761458242911322241d4559b87824582accc6eb0efe10ba304c6090899565e83580788d670cdc35955958b7e167aa82c0e92a09564e375876d075d56468088152ab1f12741d7558da5863722ac5c267059556260e78162ab0f0c6c856558581de55bcab6877f0dd5560e1ff83f586da0fd2ac0c36f07551b362fb86ccaaff01fc07f50d38806434aabec06901f2036a921d06d248555ee063808080ef03ac03b52eda5da02029a7d34f01011cae14582430e561792abcc3d92aad1f0604487c08efb1df4abbc79f0bc955d62488150aae709bc53d55718b1218ea668c09f037132766688c9ca86b1424a1a556f837e126c0a9556d880215441e384348f87037c3e154dfa9be1ddc3b883f48a2b070c80790770e0e054428a817eaad703ac1e9843521bb437403a4c2b867e30aaab4c6512acf179c2cf5565a0fe2224ab1c013075155867448eaf045e31b2aafd4f3241555762e9945d0bd6186a95cc33f066e259a0d0c1a12571556e1e483c1190555662e985e70c31555e02780809bdb48341cd44e189c237b2aaac20d1ac947a622e936ca2a314348f6490f863647a247fc0930122454247cc8f9097a131c48748f991f2130447f522988a612f423e50318cc640c47df4ca18d2248a248bc9171941554e6948844a3df142c8f7555191c613e446d5169811a02448b450bd811a024485e54dd86525372aa7c5050d0549fe2eb9292a4b740cc26e45c7812602442e34dd58c6e1672697c5cd24b53496046809124fd326664c8d24999b33346ea81991a5d5536065954b81920d32667c199199d30ae2808c2a9887032c05f8c42aa9306540f155478056006c1cf554588ca13d2aa1c63705d5484e2ed921292f72d3c280897aa6ef4ddc28084fd16bd550613e953f81ea02929fbd3f72875157e2af86810c3117ee2e585faaa7b09a4387553b8b964a1a94dd29b10e949762e5925caa731d8c3c550ffa1fe52c2a9bc0f72a6b104c224475b8ec61d6aa47c0eb291d54ce2e58bb4aa63192485c54a7808a529aa97d409264a0edc2dd552d8c9a0cec406552b8bae170a911c31d244554a68f18742aa4f043c7b85331866e3efc1aa823d2661549604f827eaa470cdc7f05521a9e6) (ReplayFast.packedGroup 6 0x100400786a5021238cab32c02b04225992b3fc6592cf159f60f98069017e1964b3a567b82ca0ba46d35679acee0f647f481f30456415c0b2828102d636cc79c8f63001e3d9ab3bc16b1c9559d61739242a473126c0aa431382ca0c4a5f4d23901b2591a5f1cbe318122fec25c8be8ab2f07c41448242a8f752b4a3d964c9bcf175c12385c29bbf003c7004d79ab2e05426b7cd6f038606fc6ef4d6f9ade06f46bc4d839bce360c0de8d749bcf070c0df8de6ace7267c2808bc4ace3566c8d9d1b3232539a60488e68a02b021c80a566f892e541ab36c1cb233559ae06f8006acd313242638a5cab6756cc040551d80d2012ca8e566799023ccab32c04f0745598e23284b0acc31a042e1565f975e140c4d0565d809a4652b2dc34114791b3620286ccacb33b7c68c82511e21417e01f80e304a2417a8bdc0d50186073c8bd86a0a0bf04140cc905eacaf049436e86c501314b8e97181b0acab06c40dc85092895594e8238348aca30ecc2d2564f832231eab26c03901ce01ca971d2e3031d592e16c90470c76120c8ab413380b607cc036809129e60b6482392430266455ab24c08905061b42b23c0fd089943de61990f72961591624a84971b55590e31b859eac832f2c2e78a7083ff091c0ff563fab9e1692b1ec63f0b9653127e9c7410f2a0cbc3188fd2a06740cc7bc563b89fa2e42b1cc5ab0b054d568ee9354985710ac61556378a2e4f9ab1ac41f07f9582e3cc87970e921fc4b0549bd928a0acc4de5633847a54aab18c23d241558be2f785c0ac5758ac38253e782f613f49f3562d896a2b2c259562b8dca541a8a3c0df228d4cce2809332ac1718acb055629961214044b4562781c2026ab12c1dd29a5588e0ee943a92ff3c8477085f71e5125ee4bd850309fe25fab10cb03098e2c229d4c2e12751587e72a83dd02dd1f962329221233a1f92180c30106915876208872a9a37045cac44c939a361f0c64955d1aba213cab0dc11b0319586628b91d6ac2f10ac5dd413d825a04f40195549837a55229d2c5cd274952ee0de94baa62f00f498b558f881a563a007c0ef001d58560df8152a1fb104c87e556d81de55b29aac4ff26a94d36325934caa2b0224a8a4c33880e30ca304c0fd0c1140d63479034a45f1a549175613887e159a941c3232505566e200959aa41f195c907504384d6410a9a7c0f9269d5846026910caad316b4ab454ff81be53faa71c2c129c552de24a94b6a95b064ca5654b380da52ca012c5db0049583e2ea8580a48b174c922418f8392063ab06c0f723695236034948c8c4b13e431252a78c824a9a168c2e105a11cce20287329aa317346a8560b866e0cbaa36c5d328d94a4627d9290ac130b7c9204b87970e14645c8560787aa44fa822c057208955260709548aa0f070ca8353f58812153462393f50fc154261289508abd701541b9839ea363072c9234d438c6a350a79ad1b11e69579634795e4a46331ac8428f3e8dcf0dc43735187827e47aa0b3c167224d447e28c92308f4b176c8c345618a32425a227c44f0ac11e2631d940905a657aa24fc149096d116e2298647098e13fc32f87a50f921f1c3e887830f121e9c9149309093e116c2a98045037e049407786dd223d58162ef926eac0704f41ca848aa3b319048ec52f98c96430c97c8688ac030e3424353ad89fa05ec9d65259a4b21982affc50d0ad157f61bf92a2abf717d41aa50358ca240d2afcc3410b9a1ec2436c2d510d957de22f9361225d4e462e693908c13106430455f58636536c09d9046abe707048eb55f18a6650d2af7c63f0c822e02af6c653189218ea391c0890e4557ae10c901eabd30a4c16580c32479579e18e917cabcb0c9caf1c2eb0c6e19ba0b3c45d23d6121c02c839f06e2059c25953bf85b24efaaf0c3491dc1577e09b8176a6fb48443d4855126f9547e2ea85868c670b5431953d1aa3e0d823b0d3d122f9005625c80148713010c1c4876101314a8631392a10b85577694e866523ae1f4c2a387572875576e16c863aabb31a4c90b4c9f993e33728d1c4012345575e0df81e2993f14242868c9eabab132c214851b20454f9e82587eb0e821e549f3832e92cb25944a583371291259619e833912c9574e1a0833b148d4bc603792f0aba3061c0c681cd09d9320664089feab9f46141de4c81990227daae6c5b51ac902ce266878b0f1a1d8c38283a9017202cc0f15539881a152c24a83a92a721332ae5c41307f957261ed913eab8f10242a58526a62f0f44a55909b2b4141a672b906922511b6e08286daa49f102492741b5836a01440d9522b8d220c9498b51c38bae48aa628c33b23863142ae2c10f0311570e108856d8d0215b42c355c188da11ac7ef55bd8d22485aaddd4270c7556e620f92dcab6f14aca1a50f38b9643caa76c02d003a085a975c5d3248a482c25a92eaa507195433850c78d26176c1608622847319848638238a2bf17ac8af471f8e3e4a0a9d1c5ab274550de010801f0b4a08aca7980d924a54fb6a7694c2a71b0b6418d813b05dd4d4e107814105e1479e16c831b23cd47fe0af91e3044e4a948ff8467077212ca952c31b22f947fe18d91ff23c9483e1dc859ca3ff015c0268172a3cb00cc09592c2a3c70b6418d8bd0a237530c89d50b1867e0cdc4b64bf1855e483a4c5c50313152c9e5f68bfe8627196418949e1839a))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc04e897f05c604a421383e9009a56a42cc846f221a01a463d83b5091e3f04340867f0122032c62187b904f50ed663d809d12fe04a421383e9076a0edc0f986190cba1b4c86683ab02920134100821900e201a447c8dc106361eec29b961f102a2582237c65d0252109c369809d12fe0b8c8668069254608442e4868128fe06e41f4848f0c320edc1d995a913ca11bc08e881512ca3c324f2d0cb2b81276e15982af1265186609484270da607cc04e897f05c6013403483e90ace16642cd83b3076a56a463f89e50d0219fc28692a30c3231ec88694f113b5279604e897f0252109c1f483b50766166c0f985990da60b8c026806923da15a40d994f10cfa4a8c8868c7b13b709ec0488dd307fa170238cc6d3219a0eac0a4908e82531b4c18d94f3241604a41ee8069009a07cc369831b0456032c1d5814908ce43348568329064a08640388235846a1c649fc89f917aa144c34487ed0e76276c578949d1555276e56a82b313ca52744ed4ad595c6527459649f992062f5238ccef509363bc211ac20104322d749fc89f9046a08e438c8ad5163a1cdca4e4b5d840208649fc8bb713f20acc11c8b5c9a330dac2cb412980d201340f9809d12fe1b4c18d822b01960eac0a4846701b21eec17190cd07d2166c6e08dd31ebe14fc09484971f5525fe961897e99df4f8473d4cb199de390c8d78d4a97c738bc72241299c4e1b8c8338d59020604a47a7497f8b1a01342d58fa122191b4e0268be305da18e42c6859307ce0eac0a4809d00fe1b4c96190ad20ae442ca6c897e97ab2f5424e84971eb12f567ad849b1ec925fe6a68f231e3625fc78e849b08ee2f52657c49b2ce12f8e0f9804d00d20bb416c822b01960a7c65743ab83e601340348be3075605940b482ed022e0b6411581a529b6035414f920f02c532be6ea83b3284d0eae5f183ab1b65038e6578d7701c6328a657c0ed01c232922cbc067081e42321d5c3ab03e62f8c0268069219a415c74b8c850766536c047808d1962360468c8d72875702745f1905f00fe0134034829f1b92583c2cb8d8b0b320a7c0f9910d0756562c1388d230b890eae126831b07d210641df927f22c6479406d83690396175c69185c5208632bc1d58d6c995f32bc6de84091b8532be20684071b8d0eae6cc83ab1b3e1d946d186c30ee246441fb84d5195d417e5f1905f07ba421c82b90bf8bce3212843c1f3211e08ac14f9086a11f19646c55087a0be0f745f18c852abd419623b9538a0bf2f8c04e81f3009a01a41f485990c3a42b4148936f0b360ecc8868d8b23ca3134aa54faf827a122a6c5c2d9210d36260b292c297c701342d5910d0bae07cc5f180691a42348e0498f9d2be934862c685c097c73ebc02681f30b1a16c403f86d30b220f9c04e8069215a08ac82b80cb01aa03642338d751a420b9c6c48dd31a462f8a690c069009a07cc04e822b019635d47d784670b1a415c85685b100fe1b4c1f38d211b13144c2b390be9a4301a402681f3013a08ac0658d211aeb3f04a6c4d2180d201340f98faf0456032c23380d901aa0f9c8328d211a4714fc2b34d21a0ca15040f9822b01aa032c82b804d29e642b47d7858d0b22164c1f383bf00d2423c6e7863b2b760b8c8cd836918f6363c6919239195a35c46c4905f1a41348e6918cb31aea417c6c5523981e2101416387790ece0eae1d58da0a0cb01a402681f31f5e08ac065846701b20354856858d0b6201fc369859107ce2f8c0b882e31ba718ec6e7c46d20c9119e885846724d9365e28681b297c714dc6e78dcb1b2e2f8c6e9508f83e608ac065804d1f5e1644034908ea17f36b46c78daf17c636d2847c50902e206cc17181830c76419623580329f5f01342d5910d0b1a05949618fa1a9e654aa4b0c9b71282258432482389f3b0deca374f5d85664be26e0c3b32b5600ca6bec6c50d961d9c3bf83ab085e37042a88d7c829f06fc0a7409d87ca0272786c9951342265c64792a69a27344c0a74edf9e0a39046fe8ced0aa25522508c4bd098e284276cc32506c1396619f907a9c67100420283ff1f1138be0078f0a9c4f541c70a4e05838648e26b5c40f2b26054a68ecdad09363d5a0aaca2513a20abc4f7409d813a347404e92c3013a05546b583d91baa0bb25f1c5f717c535ae82b81691b65347614f958c858f10142fb843482ab0b1c0aa90571cb1344e24d9592858f0f64163815503e608ac82b82811ece003c7ae42c7837e02741ec8fe903e635ac7d38f8f0206126c0aa94f3215a08ac76f8f1105020a7c04480ed20fe103c7d74155a5860276095806903e65304b3d967905ea59dc1ec8fe9077e59f4b3f9675011e055404e8f8f1f3a101c689409d813a020c047816b2cf659e417a967707b203bcb408f38813b032c064808d011e59ecb3c82f52cee0f647f483bf016202ec6898f8f013a09341634d139a261da4807956f20ea38ca689c3af2b02126c7d0409d8162344c71381951eba423c04e42c78196023cb3d967905ea59dc1ec82c7059604dc1a985f11a3a56142a88e27021242fa68ec08d011e34747198d19832a20420aac06903e659e4b3f967501060244047816b298259dcb3d81bf05ea0f647f483bf026e04fcb328d191c5e03bcb408ecf05063c5c7868e05093604240aa4e2f811a3b6442c4d19811a024404796591a3241947175681837e) (ReplayFast.packedGroup 6 0xa1c7cb40b7813a448c0a980c9009a020403480bf03e656cc73880fb018e030c7498313042207cc0a482390192093405d80b70cb20bd496182e902660b6474b8d231ba618ec7e2853f06ea3e447ba83cd13790dd62b38287075a37f47808efb1e0e0f3426a8b868627054c026809d03e656cc89192c302ca37141438d9284db07cc026809d2b66196469890cd060e27940b842359f8218645c7415382a6584473894e682a701a4026809d010202fc0f995b3046a09b40a9809d009a07ccad992c302d63d1a0a9c0bb016e0bd424d81530dd61db41d883692be909b611a804d013a02040f995b3190a54ac05b865905ea03ec891828704da126c6b583c707863bcc77e90cd0afe04ca136c287046a013404e81f32b6654ac136824d0cb20bd48918e9306260c1c56a8cb086270a1c77a4235813a448c11a828706260dd46988ef486eb02748918d94862708d4143804d013a07ccad9952b04da093432c91230626363c866830715aa05c2189c287016e0274026808101f6448c7498d3102ca33ac7798e3f1a8e154401f819d20e508d604e9123046a366c0b48eec846b093405d82351a6205a47944235846a013404e8081017e07ccad9865901f603747498dcd196636d41e390cd2a3205c4a8e836906ea35f48c88dba846b37446988f688253013404e81f31b1256ca04ec129026e31ec04e40c981923c2c1458ec481930a0c1438eda813b01a402681f3025205ac0648593046a0a046e485910b1a16ac09b82e7075605248478889077e01fc1f385af08de443412682f5017602dc04e83130e3226f47cb8f831a3e46cc2ce49bd937a042483a8d130dc63dd468a86c3232526f67148e21195e332a38cc0bb016e0a2c1438719137a2cb424d8d6a965b37f4ac58df2937b042483a8d130dc61b9436187051dbe562c67291931da51c6638c90750dd61b943b687050b3a3b7cac58ed6911325fca8c47199c02562c6fb459da1da54047bb446f85ea02ec05b81f32a3225fc38c828b050e1674ac58f031e1e11bc6ff47199c623ea42378f908b3b3b746fa8ed508df04246894313846a0a046e481f300d2348a11ac1f300d211bc82b8d23009a03242d58235221a09c4690430d838e1274ac8958e846b04a40f9804d019211bc09b858d02d6415c183830d07ce1c642c983ab013a01a4a8c89e512fe31ec0f983bf062608d44de43139f0e16ac886824d038e018c1df88890b3a0eb4084849d06252b564f285c088df0eac0a4846f019201342d5858d2a564432568c1bf1ca52a5e042808b198127e6043908893cb024c31d837b2a392586272841d15951c66064859307ce0eac04e80690e3225844fc89e511130efc0f9858d1f523e4473a8f131efa348c24d81bf01da0dac7cf8407111127e6064812902d60eac0a4804d03e601a42c6822b0196035406c859108ce0b9c6e9853f1e95279638c89610192164c094816b0756013403489bd85ea05241df81f30b22163409b82e70c76348c4bf8e331b06279407889bd1f463e240078e6e93cb2f8c78c49bd8116018c36b86a50eda0424a808e2892c3032403f82910b5e1634165958b2a5508d6202813705ea18ec691897f12c208d41d7950121da126c7bb42358d9a388c70d836d046925fe0478fd51ba6571211ac405046a388c2fb80f129bd1b362028063010e070c08486cd0d4a03bc72049618ed21d9c807877920ea43ec11a471983e6013406485ab221a177c034853729e609b469185c0875b0eb47b6459d9c3a37fc8d48cc28a6f177ca954313ab26054211acdfd1bbe376a064c12903e60134034812b046a0c4c06480d5006637241d990be8627013438c910d046a176c09481f3013a04dc095807f00d20c4c01983b307d210e4a5990ef18f609ea189c129009a1c64886816b046a3dbc17380cb1a4a37248648312846b013438c910d025207cc095807f0756052403482350cb208a48478537068a49fc01980db07664b7a29bc3ab029207cc04e8235211e08a432c82f5009a1c64886824d02520b9c09b812b02d63fec03f83bf00d253c4aa584670066374c1b483b325be175c1f4859d1a46036c88085df0b8a06ec0e590430a6e2584725897f20ea06543758cf319f633d43b694b692ff38347048e0b2a024044ab749619c9233f40ca8e0e8a6f25847748e4919fa3d0c798853701da010c1c484c720e5258687c89b30a3e26ba3ddc17b24a908d6026812903e604ac0b583ab029201c4034822b0196119c01983b31ff642b482b8361043208d238cc09d2c1d1b4e2ea92a28c334fcc2b343ad80c63c0c6878f851cce0a1c20581bf23510a7e7c883ad1ef908e632d84b30c7233ba094c6d3064a1b4c0f9809d12fe561c094842705c643341d58149009a01a411c871904561eec06580d9053e0ca4233861d07d218642cd8dd30a7e2584b0f8b6692c3587c5108bf5165230245e78f5c91f30aac1598a968e6718fc3208be68a6f26bc4c18975137a4be2237d08f29e50ed61ff842f2176026a11cc23912fe1b4c8668f66847304a421386d303e602744bf82e3009a01a41f48619076e56a411c845f11f2373a11cc6d3219a0eac0a48069009a07cc04e897f0252109c1f485371ade0edc30c846f221a09340318201043201c41da81b30362143c137831b0a6a587c56882391dde210439990f88a6f023c6e043b58da6)) (q (ReplayFast.packedGroup 6 0x344060806d00d2212416792c905d208842d5892b0b96349c3a783548b3b41aca83453fa60e23c42ce85af0a7d1676037806d0b5e23f42d0459b828a4aa4a8745978ca219ba2c8c691087a187a29fc06f00d2131c1f7843d11bd122e5ea8dae88df04fc902443180de01b4b02932487630ce419d8958875f17241c5436586ca3244a508f8e86eb15fc2dd4307a24605b2182c6370c72168c9e38dd482e740e431b8639027e0c9482391f70916122433f9315060a02fc06581a506ce4b640b991990b460f648844305827e47dc81c863909120c94182830706e90eb602d919487570ce419d894c871717042e2829b21b10dd633f8367224605da1b2c7f92ab6322a189caf308562c32186ca270682256a183d60329b60e346ba430585b640e2181d0031d710bbe2db83930cd619f42c0429f8a1e123a136c6352041093ea0d8483208908e60f9858283f329cc53f84bd14e904ce025808081933264666819d032632da05dc1f901760c1c11380c90b36027409982ee83f302ec04e81f9077a031c11ad38d010107ee5c78f4483f3479c05d414f99fe067472541338096547405f80808177164c06480bb04560a7479340bb82660ef42cc94f30b3602ec82a413381b2031c97640c9813a05ac064863905e104b6b348a628253106c624900281930324a7983032b5103260b580b7091604a400f83051d2605a42cd8599013a164c099867d0d0256a40dc8303269e08ac1b280d501b20ef48cd84b1019251ac92940c98a2609dc33e866b025a174c127891712ae03244a541338b32170a096c2550f12508c820412980d2020405f80c7077a04a401684692b665084ad441298102031c05f8069006607ecad481f9077a166405dc46524a502de1ec804f0b260274034957b06e20e742cd8599077a117405b812d20aa171c01940b7873a47ac3408583073d027602681f3013a0204ad980b70cb202fc03482d9230a57d205bc1f3009a0274ad98129029e013404e808100d207cc07d80b7017e56cc16c8cef0cb2374c9f980bb0b1a532ca8e8ff70ace04cc7d88153970e145c5b9414f809a020489d908e82673e047ca83c11f4d03264ed8f16817702740268081016e16340f995b30cb203ec05f806905b20c6c6e98cef0c763fec11a40b783e6013404e95b30102196407d80dd018e030c05f91231d2601a464280b702a602ec09482390266019c0a783c704da0a7c0648d911af632a42fb808521a636e429f8da9060e374a064c3c721da03243b38ca519461de42a882c6853f32cc0648dba84db10041e382f5001e126c18683af0ece1de421785410a7a336c0648e62829f196417a80dd029e35fc72f8cd71cea126c1b583c3010a103c1868597184a39cc568959f1bc5053e05f82390cb20bd406e80c7018609b40a78313093655bc375876d053e103c4769080853f3df41e1829e862737346568db7010a0f0c68c81bd1b5a567c6b8414f8ace053c24a840d171224341e190811b6d09b617a85410a9614f40a7cdcb1f5a345c24d840f010a4202099c069009a07cc04e95b3010202fc05d8129047203ec06380c30266399c0a785410a9614f47c6414f809a027404080fb02663e440a7840b1f0a09b47ab414f80d2013404e808103e656cc05d812901f604cc6df8e67037e3a4c687808500c602dc32c82f501ba42043b786a513f21c040818e2503c6358c0c88d1d02d60c1c4444133809a027404081f32b66321405d81291d26448c32c8153016e0bd407d80dd026632ac66a8d1519da342c03181bf0aa253e41e682c70ef21dd4372876f001a053a099c133009a02740f995b3258605940b58da0826702ec026809d03e656cc89180810cb201a46428153016e0bd406e8149026639b47208e5d080a17dc1e6804308621b343bb8de10d86393c04c90cd060e54640c8897f02e104ce026809d03e656cc17a87d70266359c0b58f3a82670274026808101ba07ccad982f5016e448c32c8c8502a61f5c05d8551037e05240318085080a1a944fc876f0daa004436087010eea1ca472b8191026635746a483cd058d04ce026809d03e656cc32c8c8502a605ac0998e71049a464c7954133813a05ac026806903e656cc32c91231d260b6484788891be63b7c128959c817704cc05d816b1e6d02ee099809d1d2634441898133017602dc026809d010201a405f81f32b66196417a80dd010a0dd469b8e6d0206101435281c71c9e0e2c7354375862604cc05d8063009a02740f995b32246020432c8c8502a602dc17a80dd037e1f5c6b38d5d1a9210140218fb9049a09447388d44862704cc026809d010203ec7c54133809a02740f995b30636013404e808103e656cc6428e9301f619640a9813319f2013404e808100d202fc0f995b3190a037407d82f50cb202dc0a980bb02660c4c04283751a7239d4081840f0d4a071c5688e7307170c1c6e98cef27e50dd6042809d03e60134ad982f5010203ec06e8375081e3ea21bac1bf0d4a040c6a7431380e205ac91841538afe4b0c174964a8267013404e81f32b663a4c09992c302d633ea099c1f3013a0134ad9808101ba02dc05d80850192100417a8e61037e1a940818d6102d63cba064d0ed01921d942b786c3221a09348c940c980860f041b590ed0eb60e2a05dc129009a02740f995b3258605ac6d240b7813a448c0a980b71e0a) (ReplayFast.packedGroup 6 0x2ac2436cb81115a12f43f38b8b0a26159c09b886d232d1e2657983ab025a1e2433287c71f961f243a08509155a428482081790a2613bc31c93b68f132bcc0c8812d0f122ae459d87bf8cca3f348eb82d522de1f243e984111a6a1d043ab90a11bba0d5414580ed0d3d1e2633287c90f8e1f4c3a087370eae19145978aad1bba0d54a4e82b3055e1ef2096c12d18462bca096c12d16022e845c287890b760e6c9f88f328f130cdc1928b3c825b0eac2848af3066e0ce43df88a70f1204dc19291f7037206cca1f88ed025a296a476c13719a24422453d40b09a61fda436d537234d1efe55691d70a263f342ef86650f921f1c7e5874106720cdc2848b2f0f7e0b5452c8b732a56428c11e8b6f265e0cd23dfd1bb0bae2962269c1370a52465c8d395370acd0eae5ce83ab1602264c19d8a5e87570eac5ce88a711da57bc2698af912ba2acc3df8b8316fa21b44c347bf8c8a131c3df8b9513222e6c9f38695064a2bf43fc47bf85aa229c2e587d9212e3f2c84c85130d0e42846ee85df047a1efc5c886952cc2158a3dfc8a7212e144c3ec8fcb08aa05ec3df91430d2a3e6c9504ab3914e57bc48b90a10e9223f433d495d91da2e741d584d3114e2be4af78aaf04aa2ae455b8ab312ba2e4c34a85cb08aa0c949d68afd86ce144c91e8c8729f6159a57ccafd15fe172c89c44d3914e57bc5ef864915f20b5494386650f921d0485089170b962e0c2698b9495f32bf4a9d8afe87572e744768af91a220eac19d8987049e454c4c686951a15344657a85ff12ce12f434a834115ee28e4685c3250ff20d9c91e82bf01ae14bc224856695f32e7457c8c238676261257ccb9d1a16192432f87c90f0623b457a896715f2308c08f819b064a0bb4b0d85bb1c21342e54c833b12b92e7647683251739134e8eb865f0f921e0c61c84fb09a615c489c4bdfabde2ae455b8d1325fd2e7609b8b5302ee05c4891818f28292e4e3fc82548f131e243f34917a6462e4a476c917119e297c46788ec914f229c688898694bf57bc5c28ba117462aec5808b971326229c436c5cb10d9245e1a48d1914be57bc09b8d0b0fee23b45d08ba313ea2e745ef85cb122d23b647690aa94bf16ec52f8d169a330d242dd8f669a2f330c684839b088a2cbc7aa8f63066e0c4c9eb4d1582123c22689caaf09f62aca476c7c92bde23f43d488ed16d9342657a833716612e7e6ad819d0326342470c8e93233a05ba52fc1371a1523c64788a5f173d093e12789869a23140c27e8b7c9a1f17b42f780da9a1714348d381b31d26063c0b748df91be170267ec63f24f933ee28090b299f3016c4974cef863633ba67ac46f172133ce09f890e99df04fc8234ced891a033c2318461041e082401948cfa572233c5724ceb92ee2b94a638b3491fb23f45ba4ce5803e092a66dc50f0912123c230839f19af01540dc4cd5841224ba666c50f028a332e10e829f191a016c9624cc395fa0cdc59c4cc181ea0b3a43bc87715ca0cf451c4cb797422ce4a988ab6931318e4b1f424f932612f44c440238046093a659c0231cd125fe011897e9963008c6e94caf8046373a656c02319dd32ae0118d229953008c7d744678046119a652c023208904f6011813c9947008c9d44c99804646c2645c0232be9318601195c29887008c8ff4c09804657022b6c0230ad92fd601195ba97c7008c8af4bd58046420a5dbc02324852e6601194c0852b008c14a4b89804650ca5c3c02322052d7601194ce965b008ca444ad58046536a568c0231d0529fe011943094e7008c9df4131804604c2530c023284d22fe01188be9493008ca104a278046443a4fcc0232575279601192468577008c15d49db8046458a4dec02322cd1f8e01187e29317008c7ef495b80463f8a06dc02301b510de01184368067008c019492f80463f02495c0231f85245e159937c91fb172c5bb48f18b9e172c53048ed89f62dc246fd0030b49233e19b833b12ed232e2e78a589193140c4c246338c8e114c943865f0f921e0c3198571261122b68a68b98914f13ec4c5488d847a170a444c02d279121de19c8337149102ae05592b700a6547a166d45d01ea0b32438cb8527e22e82437c0231b9e53340194849847a08ca419c5d30c3d20ae011814128512096348933a902f089c9ff47ff851a59aa3fcc32523bd1f5e34a83668f13144c91740cf819e0bc210ec145239618e424441e9823e532a0f2c2d5043a0be2057c1e9015e0792011d271064a008a3adc2b30bf51c6628295bc8d9b141c8fe46ab8eae510a352c69111d1171e0bc94388a7f04241a7444f88020ea2218c4d107f90d3e268817e819f18e424640698bae1a0a011d271063649c40118069019e0ca446540d18c924d72067c02300d2033c43786490cc21f243a08023114e482c374888c819f01a401188c9114e008c034886f10664a5415987d30eae430c44640c197aa36c2037c4c1089d01a60348e95119d01b632490b280d740ec31c91ca80d301a409b92c880d321c4037806b00da01a406080cf102e12bc2898430819f192433088a7067e1aaa060c06d097a01a429f8c6101a2033c1a78ef480d301b429f8871114e01ac03480c10a0605bc08f85c7097a21dc91445c7915a01bc0358903095d03063ff82b3104901b629f88a7260e24bc03682b3109101b6453853f260e24bc415833f24e2))) (q (q (ReplayFast.packedGroup 6 0xbb2611c1d3039e12ba5f0c95f0a022b025efcb3f0a0625e25ecc67923a92e8e4fe850112752e86281899c92574e7c4954b9f827629825cecabd0a06257a5cdc9f70a0624ea577c0a915dd2e5e0178ad484a714a41294afb95f609e25cac50b230d08762878145267208742448463131501b632e806c97271f647e590410a9641ea5c8c99f09fa2efa5c6c0f726692e2e27e8abe94ab0d0452a4b8589fa2ef25c1c503133d2e061a0833f13852df61928ad496f71414ae84b7186760ce44994b57866e0cf45214b4f860a2d361dc8a609677089c1884b3980a6015c0dc4b37a826467259acbad09fe2f12589c92f16252cce2ee8bd89423083410a892f29b128165088a0496632be49524b13827a3232588c443087645d225ec4c7097a2eca580c393270517a62f492dc95ff2c442608b1295fb2d345ab84bd169d2bee99a827a95f308346454af7867a0cfc4aa4aefa56e51fc1f84a37813a0fb24c2ca5506722bba467d205119e486a098c38d026125964b2898506760d0451b4af58062008410b4af3a6e62ff2572c4652be12aee018824a957305c40ba804b26012ade22f85071567574408784f2956313fc4fe4aaf81864f1252fc14719a9296e22f863a948324bc5c444398872110406d4317862e0c42504d3eb17c1281650284c11411289e19e8a408ec31d84176499392ee289a4c8c3710845263eaab816e930b0cfc4b2497b905606e24bbcdfb0911259e087818c92bb0c64a6b445b8a32116a48bc50f0c7229241ca91be9207047c96148fd8556430a476c5050ad2158c29584368f7713f43dd48cf871a04f2464c50309f626c2456d3f32c25229e1138ab4914713fc5d548a1995e51ba436c2d925860c6c3f182ea8fcb4b6c9ad835487070cfc693424f8676520c28b817b1fa61faa121c06d16f1042e289825280db090c0b98aad0486042c036824f07062db2392c33b2c6d093e4c28af3049e140c5b6424f8c7a480ca62824f0e491efe28291ba8e4b0cec3a090a102f62dc2036caad021601b433287c9130a2bcc3a0833b0dc758c46ee424f8a0a17248dd4243821601b44678243155a1c943718af3165e1efc47d81dd049e144c9f38cf4849f23ec0ee824f02f205ec62e8b908f7f2634394c8fb0a961f9a371c8cf0cca475c37187c90f8e1f4c3a087890eae42848a1817b166a588c5c847258a161a4448185628c67144c34882538a16158a121c10b119e090c55682530fee23ec31981dd16e518ce9a5898684a7233c579898516da12f45b7824f02f205eca358b70849f235485042438216233c556864904a6197c3e487c70fa61d043c187370eae475c7e684110dc60b548508ddd1a6a0bf417c8087038604240f88289049e090c8b787bf06aa588c0c98197124e48a45bf42438c92197c3e4863d12f62cc49ac863304861c94a8346e3919e2b944b3917315f5094e5568649119e19948eb8fcd0f921f1c3e984110e821cdc3ab8af305aa42846ee8d3505fa0be40e181f10512093c129916f0f7e0d540ed819724ee4d64394824284a705e431e8977166205ec2818b350c6651ac599424f8cca1f4c3ab91d71f9a10443e48b81131e2ce4693916f06aa094c0ed8722821701b40858137064a47dc7b7965d02ed053619c9358825b0fec2e0410b825a2ab4324819115e60534127810b0dc61fdc59b90cf0cbe4e3c28985170f922ccc59a87410a121f0696592208dc706443718b7f271e1efc5bd87e70a26152c28b873f16fa05e428492208dc706443df8383898e2dca085c2d50c9219dc33c8d09066e228c45087f7166e433c32f8d35271e144c28b851d0f921f1c5998b350e821e0c39b85092442042c17c8179066a07c40a886e324020e0c988424f9702330c59c88ad0f7d0536579806d155a053428686911abe21da0a6c50d0d2204dc0d9817921421d243f9944f209501b6036814d17422e8c55d8b010c7e172c1278993067611d42378b968f133f2c84c90410a26134c85045ff8a2e4c4a2a7d3670e7e144c269c17918b905360368173029911d60bd84fd226d0536556824f08ea01b41a4814d0a9e17fc4c88b3b09a654c22ffc13f0b9648142ff87e72272150cb1d91428bff142c646848f0c720dfc32490b724b9153e1a4806d131e32dc269c13f0b762e7a0a6caad0c92093c579847500da197c3e487d30e821d5c850817909a6475c2898c5d029a26440bd8b94829b18f42e58ceb0fd20532269c46f122d11d6036824f02e6233a1d5d4f328bd093e036812d828a336a036cb7916da0eac036812d08ea153caf784bd0bfe1e241278b9b09a62e32127c5cb049e1d24464867a849f131c8508179049e140c89c424f849e51ac4c6478984aa134c55845ff875622b45c584d38a0a134a2a7caf50bfe12f42828af709a714a43f244758cca1f2423a8b6d16ee172c464929c88eb2e044c788fd1a4d053616a86451f9a198c8b787c90f8e1f4c86781c10e821cdc3ab84111bba0be486180ed0f8101b61d5850900da04dc19281b91d2605da036c78915e6064409683ab09a221b43228475155e2e0c59882d50b9654c403690f921561f9c2a781c108221f243e387411f961cdc850814d1a2a0bea23ac789075612f423a8b9b09a62e3223ac3ab0f1212f4453812d10da0d242e5847491ab23543a14475873601b409b847508e63552453c25509a6) (ReplayFast.packedGroup 6 0x31a409d8b2d298642a46b2802506ce0d8c31c863705b64a6c67a82c5216a0e2c56a80a32ac20dcc70f4b2d83f62acc634813b064a174c7b785e70b86516462f4ab3864a07ec55990a905b61a4c2e98f6f06ce180ca2b85c295670c9434985d306ce180ca2d437b98be170a0fdc37b29860d4c19290a923ee0b6c09d8e271566359471290b52ac207ec3fc839b2a7e320467a8d0c95670dec85486370c72389c2dd85d5064a0b6c8fb813b05ba547c568838b049a3ae42f68d591bfe34a4a618e252a7e2cb40ba8ddf1a5607445c78ab30aba054c649455d9e6e15746354e2786f657926fdcea507923aa26acd0030b163ae262dcd5915851f8e0a98f4285370a6c125437b864a1f8c7fe8e270fc63ff49318e4502ee015c1bd8dfb221a085c0188c5a86f7498c15f85d70b860b9c1bd85ed23164904224805f048539162ea920d231d316e32c93808fc70c943f183671db21a3c2dd8e25041a08441a18cab0496463a3f1c32524c61f8c2dd918f041a08446558dfa8fc70c9462d922c86f7175c93f87e306f61712012c693218e009473c8d5e864f0c9caa192b09c3f3204686ce651c3e34348aa8c8298d31a4c1928c6906c5390e94b8e0e9a57562469543a18afe0e82720c3251edd38fe09982f29bc30c946f043a1a7d20e8222cc33b08b138ce1928bf29c6326f42b14e2fa34208c475b83c51d7538a68918e278fae07ea712c3251a2a3b62711c29329fa0d42710c5670a0a4fca6fdcd151bf60d8270ec6951bb5386e1928f449c331054b234e0fa2fa3836179804b1c130204700c0c5018603e41a88ed89bff45f46ef84449bfb461480595ce9bf705d48bd91c09be72e641b9820d0741378634792972bc931a61768d1b02d9316e3478fc71a29316662c83c118b5319e07381e698cb016402d82f2925718d44954bf39e8231b41e78f3297db3cd46328f2d18d10d6e1ad8c69078e319a1adc3cb06b52c9e5f68b268f671ecc7974b2797e6147c5934c65a61e0f04632464f81b23f722b0c64f0ac1377e1928d150ff11ece63583c51e6d15d632087b30e960e142ba862d2411376e1b395e906c5364e284930c8c3349ec8458618898719d433c84c31a3a364c27e8bba9baf142c8f64dd5929e13f45344dd3960e13f44b44dd1968613f44bc48c991922f6c27e89a49b9f13f44cd4dcd928213f450b4dcba8022af254fc337153d171e2e381b28d3f104434f4dc9812202348574dc783ba54c26e2ce93189533ae8cd8cea9a7316ac69c4aed89ee461a513caed066e289a6e1c3371615370659f8c39168536fe8b482bb2a4a036a6dec985250d2bfe25e8afe917f143409b91a7117e06ca6ddc13f18c136e633a8d169b6f428c5334db386923d9a45fd47f280d033e99c80cf073222fa6d8c3472aa12a36a218a8c974b2ea42608ba4898736c426584c3176536c65b784c116e536be749919904fd36b6af9936a9b53084440392ef05d60e3c1cb8a6091db584c47693f298c3318440392ef23f64ce41cc8a6095db2bb45294da5a4522d0261dc5051875368e02b8c5e9b43086cb0e43ad8b360eb26cfc23d1bb9366e53082ea9b332494161882694ff08349e1459b8b364a641c88a7e9b2b0e4453048c58b6a00621d6c8c5028a0eb42cd4d938a024a726c8c42b14d5363e19b833d147536265258d8386722b9a5c5cb8b12bd347668e89988c2f037c30b42c781e20b1a6c0c0df2a1135b60778d6c9aff039c8d14d7d8b564e5a6bdc6952bfd087694c821c919f0d1c467426d8b6e09b254bc087152d1cce31e87329a370c2468d4c438cae310a6bbc06120f1059e32981668a2b042428a46178086185a6bac1c51e1135ce0e095c69ae307048bb455f8d22157a003c28d000d35b62009110802f022c00b4a758bae503a531ca7514c531864038c60970f34a45c34a7f94fe32da53ad2bf2cd2132c53a495192a20cecb2d495192d60ce44a849478676251a6b3cd67149a0ce45744d67867a0cdc51e4d639ac62b9c19d8978931318d44c44d63867e0cdc4b44d618bb632826a7c6571a9e29826aec0590745120e31d906d0906521a6adcd4b244935661c28abc9a9f0ee42d24d4b872a0e345894d49925e3232247c487091e118409e4b7196e224dc1a089c0948724bc81d49b5936a0d04546495592aa25c41a08a4292ab0ce419d895494ef29dc1a089a49a8f351c4b9833912ad351e19d8341148935165a3833f13392ac655889f69a734e5c9cd932a9a6f074c91e445988b2147c9d64d1582ea3454ac44d31842a4e8a692c305076629825c2cb851339348e34a85689a43119429493449a3f11949a24d17991e345c27e8ba69a33346449d4d1d89f2266a68cc4fd13f5345e33c8f0c97072e0c5d64475867611d2323c6470c922b4a68ac177021a05d2689c50f028a33b41ca838d117e0824684c92f1a11344609f82f09a1716842cf8c4f28093426244960102792bce98c8af28deb3c8478f8f251c0e1bd46784ccf82560bc264dcc9b1972333c6eb4b57a6ae2eaa4c2cb5713092e865d08baa94134cfc5044b8185b60b7457bc9f923f1228e4518bc294ab2bdc52a898092672e0449c833d126533d6b3681cb19d7487c1764aed86722bb266dc395071a298266acac109fe2af2668c15d2215330e8bd836303a612da65bc2eb05e60504530482b90560bc2643c82b14c2)) (q (ReplayFast.packedGroup 6 0x28145108a150972283267ad2611d8e092a661cbc7175e12e45dc4c9b855a4962643cc8714e1324e2e689c498cb06e463281b298b3324c4c1833b15e10f3e1e78c5898a3269c4d78ebf136d21c627e8c508e4b1c944384c95809e2b423d9c2470f65324e19f833712e9321e2e68bcc9903506c01943919a9e03fa03bc03b00ed04f61c8813c98df374c7df8dd091832f8c2e1437d995e0df2447c8c1111d28f69818ce909dd04b62e18091025a00ca313c5cf129d0bce179813c8743189c1d049499292140c51e4bd389ae3eec22a8bd298cb015453646f3837a04240bf86f32b2d20fe151937a8a3753a428d883e98932a8c6ee8ae69847179c9954c1d8b9e29aa605c355118f173c525457d8afa295c2be88c68dd350ec9fb874f0bbe1d0437494e6952b142486a4a37952a302c6978b6890b328dc42c4b7b830a13ba1b2cc1d16f60d9260ecf4d18de0f2c7a84beda64247025e4c3991b292dee1e883c318e12c463c48ae695f74ca457d8f4f078e3d3257dc3c3079a3d5a55bccaf09dd29b653681b88deb385c6ce8e0702121bd2536c0a701863f3a51bc339067a2bc2466c0d926352166523833714ad14b629688591815232e6c78d88918f0cfc4ac48c1ac82132445ecbab0b9e2992447c8cb16e90df61fd837c90b3172c5e647b3aa8209e2392c7250f662f9a407d28510b11ece1c28bca8e4b0e145d742599d1e34147a882590ae629b2307cfb316f11836a8f85d515a20e2a301c4890cfe19ba2d1d3f9101915f61a0833d130514b62e58bca879324bc6ad4295ac1a53f414a95ae87733d7c63a83c91eb10ec62808bba874318fc803436598ea0f147ac42f387f62ada162cbc5098e2eb215fc3fb16f50af61d9906d146e168a02fc3f9233d013602685cd0b9629b2026cbc90b9e29ba012c32500be009402694c3057302748f142919d260bcc13f804b1fe1013602f8291009a3822148ce0d00bf324c02f4277996e08241078c8684e34f5c5bf41fb870a2ea202fc05f064a5384012405f80be0c943eb81fb058221d416282bd00be1a54192802506c605d458891750a5a159a0fdc05f064a1f5c192802500be3a740fd82bf042216ec34a8271244e0e6c1b182431c462fca0fdc05f0d2a0c941b3805f0d2a0afc19282eb004a3a7415c829103f609dc977880718ca308c64d4277864a16ec1cd82772ccd0afe1928e1d00bd0a463fc805e83f7142c30740ffa526320a051c3b12ba625d202fc025206e0094051844501fe530ca6593ed03f60a4416c865b230a478c09581f32b5200cc23282bf0b26017a15fc8cd111e203c463872511810a4616c91e883f703fc16c802527c24fb4a6183250146532c8f181f3025600cc32d8173230611145f688bc81ff009481b832502ee03fc0518025074207ec02b82e7041a08449448c8283f70e840b98325004a0bac0fd858506ca521a0fdc025064a0bac1d08173027607ec1dc948714c24bbc43a41fb81fe009419281730cae0e841758639052204ec16d941b0b4a07eca43857d15a200ac30182bf1a1e05742594603a8ae17120fdc13b05d60b6c31c86572836161c977867d03f60d8a1d0c173014616ec121839b01461114719427785d6558416d90b481ff0c9413b82ed0c6e18e49e88025064a09dc17682f3014605cc3018215042221d453083b906ca0e84a399343088a353c20f836101fe05b415091748c0711142dd839b0f6509de0b980a3088a0c94012813b04ee0b9c3018091017e21d48ed8afa8c074db4641895b03e616ec9c4805f192909de09d82eb05b6180c56a8091011a09dc43a460385d60b6c31c813b0256009432b83b906ca16ec1b0951903f60a8459990df06a107ee32b8de903f50d961dc8304860f262ca3e86812671028e0129037064a0094a708693064a0d8c05180d7247a33d2051ccf5058221d416282bd064a036c8bd80a3060e0bca051c32522f2028c67a82bd058a0b0443a80db02e63074349802503a6072c1b295450a2223a48e7824307361834640436598920ddc90590131bd1028e67a82bd058a0b0443a80db02e630743498325004a45e40e981cb0146551428888e9239e090c1cd860d06c9028e19280250d260b0415e8875058a036c6248cc30c6e0bac02b812b1be6498c2e985c30c060d940514c6598ca4bc260eccf5058a0c9401293c1183a111c8b8841302e61444675954499eb1a4c8e2460f8ad2158c07e860f082e1122148c29125b1307630784448193032460e4c9186e2404a02fc05f22663202641d13527c600ca1e7c3cf07923bea640cc8119060f441e68c909907320c1e98f7a819f15b40674c9580da27d2012c025026e0c9464a94cb05e60bb489182dd06c256240b84c9ba9860d4264acc93004931ae635839b2a8e44c40a2806b19f21222649c3252bbd32067c08fa7079e3252635c50f073500960b980248757179c92283ab241531a62f39480965b0d0489c40c9819208bc64d455d86b61572559d4f30b1a539a3f1cdfb18951ece5f9824286970d2c3d941fbaa3e2b448c74025804a07ec34983251c8507ee012832503f6383c6f083251c5107ee0128de10b7617540fd94c31a7e38047f741fb9ab234a40128de1064a4a5c0269109210a08342bf867f0d2a2b545578b8f005e21bc3f18f3f1e6e0f0479740a39cfa090a012c1fb0d26174c1a983251566) (q (ReplayFast.packedGroup 6 0x47ec31b83490b5636ec1bf8807049a19943e487410f060bc461c8fd10b1635649788f152a563ae41dd8035009e015411e92dd16660b3c06180dd233651ac99b848108f6041c1c580c9024a1b6436e86df0dda1b1435d8097186a52b4669438b902a24dc49a8fbf12710bc631b82d3100e325c87c8fd10bbe4bc4a958055047a2ccc19682a3185e2ba2129c253026e0bc453f86390c6e0b74a8f85d50c1a0e2c02a81b90a1256e467c4789ab9a0062392ca2d214228ea129d2a51a5219740b54187899230e20b5c16b030e094a358c5cf14590c362e789c484b305cc5d0425384b2191401290ab0f8e1cdc129830d0b4643e416a8657076e0be42ef82190b49168e51d834112d1094e26190ab0f921d04322854f2166168c3588b8b173a2f8434a82528d63191485587c70e6e1f243a08ddd21f20b5417c823d0bbe0864905952e8b47374c69096288a9f01342e78a3b0dc628b2261d0ab0f8e19144aa856d21660134585854f1585096612c84c309ee259485587c90fa61f9c3a087570a262bb45ce8bdf288637543e089488adb2e145858ba10f122b0a261ce250922259485590f90fce1f243e984110e821d5c26188c70b9e302c51d8a2d054a0ac484a8c252141130e85587d30eae013458584c30a9f42ac3e484d38e821b8a261caa3065f510c518425984b213dc8c38b9a84b3259485587c913fe4d644e24187830e0094a8f838f072e2984854418782d60964197951f06fe17544b286450cc243e43f387c90bbe144c3a0878329ce061c11e8ddd065a2e7431891391be62b1423d85cd099258e4515432f93ba2594322866121f21f9c3e985df0a261d5c0c38b6b22722f7c9c58948830f539ca8f8ec72b9a33d467c901b018a035406c8465030e51ac27784470cfe51b212cc16b0ada461a110c5d318d105ae12c8221098605ac19780a30e665904b2f87df0f0e2c3c33d86b1004a4fe416d863705a647dc15f811f1c123144563952d05f2177c10c9650865f597c05196410e664fe484b85130692274450293512cbe028c39996410cf61d24169839b0e4a28dc78d882513760b946aa8d3f065e064c72644c382e6088412c816b05a618e4261846f1a61130eb2093f9014604fc64684c30c7e2b845958b69180a34142a744c38cf6425c4a387490a262f3c269832e844305ac16e82db044200944fc951e84430964261816b0b46597c110945527f217642c382db05a6028c33d880d0e92177ca738cf9047a1c641968946904b285450689f50976301a110c349014608822d1d399190d130e5e4816a857f0c9401287d70ff2387469b935084b3130c15f888f23ee05ac08f85a30c6e18e412c8824911f0c9427b93371a461a543eb8e310ff1209685587c90c7a44e44a893d9160a11e6a628996857f05ac2d184c30c720b4c31b82590692259416e82db215644e43e487c70fa64cdc5cd8b9d17be2e846dc87ab0e6e1d5c15f901f06aa510c704822d14ca15ec23c8d3c875f174c2f385af104909661d7804d144a096490544c38b4605ac31b863902e604fc4b28c8d111e2894322866121661f1c5f096290f12130a512c5c9009a0ebc8018c68911f18e46c4472b8cfa376a2d1c16b05ba0b6c31b951f1aca17544fc8ab3288e237a2afd4751d0d120e2d7955884b353cc2d7959484430b240aa8c87183228920b5cccf05e2344411090a90276120cb20965f014627449fc96410e660d24b2f80a30b46425c2ef8513140a05ac2d7843d0abd05ae1cd87251e3605ac1cd824306ca400c92242219a220bc432290a902762594110867509ee2e6c5ce8bdf1a2e198487c87e70f921f4c28984110e821d5c4378355288607ac15989490e563772110d0a9023e04ec24195171c52482ca7992450bce174c1a489650c8a223c2d78de9104a0bac09683fb02d649e46ae83f1267a088412c8d0c911f191471288bd111e353a714c9651c4f013489c4e2592ca44e2241d51f0baa3594b1c939509062b442c485c09bd3179c905924529e612d42d04a3787361c947454a05940a2d2a4e8c73306920b2451b89d102aa3a047f0820514ad33e6a738eb90496036496e4b6b9bd228ea502d65f2c8225943998b6a84b3281412c4b6b940633e41558b6a9c47030c9de4a6da3960874afb48f9a9da06cc0dc805314d9055647c81549c3f175c07f40cb817e032c16790bc9c2f030c9c347118e22565a707cfc5249212c24ddc959040a26ea6f0c33f26652dae3998a259fc22d2a47cc8f916d623e46f049d193a228345128b2913dd097619e825d1c1b4f94a214e09825604ec0194e018b9a097e156825e9937173464d4dff8a12060c5f24a7f85b629fa6fdc209041e0b8c658436789fe29921b1d3b7026e0c948fb82dd06ce0d8c8b296549b7f176c6df4df3975a17345324de98b9a2c3239fc3370e7d2ca63208d2e928f3164578897526662ca2186c30d0672251a6f0c2ad14ad356e2e58b46980f285491a8a0c980b301c4dd8ae1180a05cc0bd8d5b16d134c64d084fd1781349669885ab1a492fe62d58d5897cf2fe45f34ddf847a40c26ced3fd161936562e58ac49b1f172c5864d8999b653626adc1dd0e7d2f265e4951e9a9f197c3e487832452299c2e78bb49a7f291c1028b2a9a57083457b4d0d940a4a1a682cc07137607745b44c939926280267cc96512b2295c9998a90940b) (ReplayFast.packedGroup 6 0x18b42eb820f04120c9456a83b306fa1744a628b032c422c1c357819b25210c3633c86771336531458442bf8ade05ac17982090402050418683a109ee0bbc99b8db12bb219142eb96731fb249741bf82bf07621742186c56f004a0bcc0a090ab0f921d040cb8d95090605cc2e58025032e2f1493f816b041e0824162830d07f62df2241c5c90b8a08f4476430d8b96267c33a8bbf049e3672179c56f02d608040a082f3061a259424183a117c24d8c8558bd90fa61aac53544838ade25940a085cf183a1ac44638dc7129d0c360b9816b0ade0504100830d266e0e842d183390676253a21dc0250bce16bc90586930ba60d6e931861a861b009460e804d117a16bc2638e1a85e724ec5d189c5061a2cb215fc2f30d99065e2f3949a82830afc0b582010876175c24186452156065c3e487c70fa643e43f387411f961d5c1ad86831fb24a8411e814086b7104433b85cb177e267c4758b4911de534c291835503b60a1c36a419782d610ec104820f057e120c0658caf0a0a175c85587c921f21f9c3a085df0a2604b4277802f02f2358c1ad8b13032e36548508d8e890710ec0b582bf0d22357c27b84830d07358c89c4187870a061a241c5d7194230ec34890ab0f921f4c3c1875721f2177c3e084830fa61d5c3e38fcb0f921e0c32286770bae3284348865d07361a0c40687e5248a572c1bb8349210a0d941214683965e1a0c59f83851b811f0633b869115462afc3e08aad087a41223e0cabd18b6061a21dc16b040210ec02682bf12ca0e8432287c108de37446ea93dd17211f065ef89d127ba2e0a21dc2bf087625942fad13909ee56f221dc2bf0ba61a440b58af512ca231c35890ab0f8e1f4c7e587570fca10ec38c83fd2489174685587c71f9619744af899921f2410495085df0a3e53cca978996857f05ac15f87d704ce14dc87c42bf82e60afc0268025077e150431e90ab0f921f2c2e886791a8e1f042fa8341298a28ea2fac16b0402013485587c90f5615ec3e7871d0c8a26544a7838719360ab42f0925704761f8407590dc8ba305ac10082bf009a21d444783a0857f48ac15f416ba54a04ec064816b0adb2d1c4ff899d067e239c47290ab0ba215b43e345d1867e44e419f90ab11f643e43f387d303ae076c208875706aa510c2fa82a50ba21b5a467c12705f522466ef920a907f2b4c9c78ada901b172433b87c70fa63f2c3ab8687107e0d52402c1dd11f51c9628993508d072cfc2648b2e8987117cb0488ce86b725e44b4893b21561f4c3ab90c311fa0acc4a785d723c2267a129c63d21c9065e85591390fa62f7c5cd84fd0a061d5c5d38197160505ae952816a832f430c47e82b313a230ec5c1416b8276358c4ea868306b6130c32486610f921f4c3a0875702762f641aa816b06ae510c159819704a642843928dd318762c32261cb9d08de2e2a1adc68313aa42ac89c87c90fa61d043ab835b06aa0d5c15882a521561f1c7e5904103824b6c20887d30eae1f243a085cb0b92032426193311122224c36ad5770da90d6e2e585c9158a257c3588a9b06aa588c1518ac104f230ec11e835b157d1a0e09d8aa321561a0c3e38bdf16223742341c13b215644e43e488c70e82312440690f882d713dc1aa9443056605ac2eb8683266225bc348897282d71974402816a946f04fc8f84a25847a3ef24eaca2513aa192409d89e70cc21f4c3ab87c90e8224ec89c94d3032e42844ee4a2593aa192409d89e70cc203242e486df0fa61d5c3e4874126622772506c5cb178928162e582c48c1b0e1430649d194ca140c4a749bb8baa58ba4bfc5af18450bbe27c8dce84db09b417749518c7225fa4a4c6011cf9251ea048d0a92730cdcaee493581de434a490c67926d1243e10e8ccc90df13c44374825898e4d5230cc64b223d0b7e16f8ca2893f433c84a8513093d04eea238619104a379ca6190b51bce175c09d48258c32379c2eb94c304f253cc09dd1f7215204ac09d812d104923b633b8d950b96377458648258c6e170425a85a48faf0c943eb480d8bbe58ca1d0c3a121651866a618618859748bc29782ca900f0edc18291e8890710f424147c1927657e44e2473d850e500a2a7c0fb2849130e33b854f098510fe21f957e8dbf0c344ff44f1811e024c278461990ea19748fb813702d51836264901c868f0d1c22f8b888bd318648d3405d814201721dac0e50769162609a8cd68777177ca51438b88ba32a21aec5d50b8a17a4a73435b82f64862178c0d90e790b2e94684371af50a5694488ed05950a4628781430371095629e9467084a187a129cac1168a50e458442079d0e3a841168ee0828331bc5c540c984a6041c0648e9701921974129878927863a141ae86371566050434b8d931fa2162c25a8eb8828318dc40382550282081a12ac50d100e18dc0dc80a1040f4bc47e841ff9a1e04b2064d39904a60d7412980c9020f00941928da88193094c9528d650b562acc2ee8807049a15bc1a480c903fe041c02c863705ca4bc414885a5052a318c7508f211d0e0d6c10341ff819201641298e85100e2acc083863725e22482083c12b00b23a1440381ff1c122b4483685891d7103261298e850b5636ec32e890f23f60b4c31b8ab30192191485587e721f23f443e385130bbe35641dd873729a23ae40a4919d25ba0beca3582548193243c1298e851566)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9fc87380a10da92e2e1b384f7242519ae328866a8deb208437a4b878b6e00925c1c50f028a33b21aec5b506ba583a2ffc64d0bfd014e029920a86570cac9e94b7d81ce44aa5a8d2931a1d2b462bf839a87730d241dc8b5115a1122e35c94fe818303042454b6b892a2daa1dacf4124be3cf41da8cfe96f7146498e934c96d70f0ca5b87690f1e133a5b4c43102fd2d769ed809896a30f4c1e58f56969f31f464f4b2d8e061bbc38286e50212541c0bf849109a214d2577c3712c1d2a2e26a8d7494ff065467f4a4180a61e2250dc0250691264ea738eb9096a5482301c13f0882180a4b0c68d0cdd251e2e693b291db3594b07805b0baa08345a780fe91d353cca7348c1a94a428a30ec2110191183e345861a86070c0c91b4607863a19648238de70d9a579c02b8c808c0b1434ade44418c7240fa14bca8b0556286a003c007052e179c30e44398426082c01942978bb2160c00382970c0e556214bc5d928b5001eb0783730126001caaa8c8a800f024c2098d652c1e4b741b9805b000e30245fa4007852e1104b078d6508264b74003863508720f546134439a15a07cc5cc929f241619fc5bd94b2852f1764b0784131aca4b746f6845f000e3174283820d1325035631d900502362e62003c4132c1e4b742ec80071bda4814b0785d9000e37b427086052c1e024c2ec85c3258204f2003c0d5170e104cb0792dd09d235944b080930bb20efc1ea83e3087a110421c946717c6230414b82491e2a2e644768aef000e12aca0c4007820212446b78eb5000e3be463c8db51d8235e2003ceb50c1e001c0a8900f0d7631dc071c0e700f1001e6168dab1b0e038c00340d5ac1e138406a86058c0a23a206ac0d51aca17642e1821124c1245e086906d194923fe25984af08ca405a46fcef51d6608c463a448d87660c120a1c45f0263050c098429f8a1e48149f7829f08c63192110c48d0d5e196447f8221122e296c4194221a8de196447f85e708ba08846f3829114811236246920b0bce143ca799643128e187493193c2891b15bc92285e7241653cc2d785d30a1e051490b903d11be56d431a95eb091920ce2d792eb0cb237a2029c83318be014c2848b3880a720cc62f805300ae00740fa824b01aa505a476c83318be014c02b95b50bd520ce4768833012207d42da960f13f250ac6ff853891db20cc2da81f524c623b430e48338bce20cc00c8b2d0ba607d462f805700a6092c9318a7f2b6a187a596c833003214345964b3389424032596cb3918bd20ce34588330b6617ae0fa824b24c617ac2e9861a90672ccc59680250d1607d497a824b0bd620ca599cc5f00ae014c59691a703ea45b41254b2d818a4982512c62f144a4a824ddd18f1376498213dc5db058209eca718b8d18992cae25384a1200909d6a8882751fcd0c363e487c70f2a3f2c1864b1387fe1f82588d03d23692bb63708763093a1034ab1884695d300f403a948f01ce38f2570c0d515c1293657482b3055a2932574ca7905562d42060d64501812b8606182ce95a331c41e38c7284bb0aac12e4acb81b243a2556d34107f92a4e061919a94ff03148b64a239b2229ba212c425220d2816752840d1d59275609f91ee933f267c1558a92933f273c1578a2292e7107429d496f83e20a2439145878bba082c2c3495fa1ae4dfc26085f32045058632d8160927f1754a0648ed8b7e30fa473c72d04c9239602d803291bb00949f6870c91b7476c13d4139a89204e2406c5170b4605ecb0547ff8a0213e40bf47e58cb2482c73895668f97082465847c18caa1a2c33743958b9630aa0b0c2e102c1050e0a183952a1d15d62e5857486cf0d9c535460f986e334c71d8e4f0ffe396a25ec60f17990ec625e8ba485df347417783b08e1b057c8858467044e350a110d2452006088236ac2470d050a4605082908d9b175c7ce85c08d5f3e7492245e9aa5617142f68aca8ba30e1459f451b81b20a841de85a4893f18e4656413182622d7209cd383027240f41ca85e886fb343c995412d825a1a4c1b18140825b050409682f38d2a0d8a096c173027617441008141025a281485587c90f5615ec1bf837c825b19943e887a70ba2093409686770cea172c5068d951b1e146c179412d8ba2175c09d820f0412050424f86830a2649bc2ef85c3025a09aca30449f827608047eb862d0ba2175c35786650f8e3f2c3e48795041e082401281410d9a0c344718b09093e2b02366c8db160e1b3455f449f82960edc24f46cd876e195c24fcc830c72127a357c141026e0c941b1867f03661aae91f81708d071424a08886e86fb083c1048025026e0c941b193b7255e09dc33f95b505ba0ecc0d9826f06fa512c76c45d18ade050409d8137064a0d8c8ca867f1671168e0bd929089073e84a9743bba1522e7c8fb432d8eb243c2186d51307764af2179d0ab0f8e1cdc3e487410c8a43e46ee82bf85aa1c3417c419b9b9a140449f414185e6066c2eb856f028205ac100864521561f243e387411f960afc7ec862f254208f46b1832d2c520e8215fd0ab0fa61d5c3e487410ade066c17990f90bbe1f9c20881410cee172ca95823d189223ec1aa81c101da0a1c2f287b5057e20142a5895f206225a215fc8e111ba1b5a0cdc1730c7e15bc0a082bf21561f24179816b040219dc3228fd9061a19e4012819724fe1eac2bd837f0f2a) (ReplayFast.packedGroup 6 0x3a64b24868f0ece19c2347ce3901e6312c07e80092b4119c60118ea901e61f1462542b59c7203cc62580231d5203f406e854501ea19c203fcead056a01fa338ce9b050e0a0c17fc2ff1d6117f60118ea9080603f406e914f01fa53fa15ac0231d52100c07e85950ef21ae42fe8e9b01ea03e415a8cde8bfb0a1c10f459581fa008c75480dd085d01fe756807f19be03cc07a8e9b06a2312c71c80231d5203f406e854580c21de43ba86b91ae2000c03a435181fa008c75482c7043d01fe03f8e38843f1514758407f9d5a070404280231d52100c07e80dd1fda03f40118061189601fc2b388c281fb008c75480c7077e3aac1e983cd078e312c7518ea51d5e03e407983710b163a6c66f8e39077a3ac42fb8551050e087c75680fd038240341a884a500c6361210fc0231d523aac1e98c4b01f23a6c1e38ea51d5e0f34751858b1d620a1c20283bf1c7215440798cdf010a17dc06e914b1b0a018c0df821e8b0f35042aec4431d4d03f60118ea91d560f3475183d31896013c1e38ea506e203f4750435180463aa4201808501ba087a089c19d20de524207ec0c3018a02fc52483508047037407e80f701f6337c625803700463ac40898075228e0d9c773411380463ac407d8c4b02260d9c75545458b163aba1b3c3cb1d5e162c752411380463ac407b8e39022607040de81bf1d5a3a846f58d85193e4672089c6b70d8603ec6258e3901ee337c07e8e9b018a044c6a0819d0ffa3e4c6c083671ced110e0c881951bd6043c606411381fa3a6c07b8cdf01f6312c0118eb102261f0c12882ff8b7e3a62089c6b70d8603ec62580f719be03f474d8ea70a8a3a9408983db07aa4e2475191910eba0bfc12682510ade39dc6d18e9882273a9c2a28ea500463ac422181110226462a2a2c6b50ec65402221c6bb0e0e1adc36180231d6203ec6258e3901ee337c07e8e9b018615742a28541088655247ed8c6716ee37ac0c882af031246448cb8c4f1d4515762c592e48a8b3aac0118eb101f615147558e3902ea27cc254854b1d5915162c58b6f0b2a19c44f984c113e90ba690f8dea8047008c75542b5a9fe312a011c0231d4603f474d828701f6312c03080f719be00dc0428e3901ba0f44ad086b5056a3ab420881c10edd0ad606e80fd01f603dc66f8e3900463a8c625803707a2568415a86b70d863a6c06282e91bd606546c0809706cf3a64126926085d31adc36186b501fa3a6c14380fb1896018407b8cdf006e021471c80dd05d21dbc75081bf1b0a04541b3452989d2063a1b3c0990322499a174c40f08163a949698ea6856b1adc3618e9b05fe39da011c0fd1d360a1c07d8c4b00c203dc66f8037010a38e406e82e91d4a103c75583cb2b421ad435b86bd0ec61dbc36187351d4207040de81bf1d5a37ac6c280231cee445412b81d702fa0ad2011c0fb02ee045405f8023092212ac25183a906d23292011c11501f6030c05f869b1a360c3c5db906d200a008c273888885d3313c24883d5018e0dc480980fd1d360a1c2ef80fb189603dc66f8037010a38e4174914b1b0a0d9c2058ea70a7256b426885291bd611142cf91130b4e4dc46a04367837e12441b880dd017e35dc493817d02022cac47242e981f6312c71c8eab092203f474d828700c203dc66f808501ba030c756854b0822070489593d5032206542688e0f1bd508e611c939a84e30b24120c3291dc1082e34592aa83f71d5c3f441b7841609c455881b7205207ec15590ab0fa61d5c861874a842719e406841b783f62ac40db8201040a228c2d48d64836f07ec105827115620aac126933709ee19d433c8e9719aa0d5412e874f047a1cb43a08265012a1d2ca1c8179241606dc16483491d020ba4770420b86ce2cd410581fb0cf22ac4109812d19aa228c3248c9b252a03242ef87c904021cb458f939084270d9c59a81fb15620ab4105865d266e064433a867905ea084c09d874b0f921f3c100872d0e3a1ab49c8823b04ca08dc4a385fd05160904075803701321b14389822486cf13dcaec420ba0524cdc347836283f707ec1b384f7238640a4105939309ee432ca6193ed04122282105c12d0c3a228a0fdc20b03f5084e855902883f74e4c268827103f640a499b81910cf2335432486610f921f1c3a087370e9642547df9439293a1bcca9841fb83f60d9a105ce97266d07ee9c98b8b03f6228c2ee923b041633545588b35266e19e410985452821084e0fd88a30b0e13dc99b930d219627e45f784450aba084c1ce455d86e208442ae420b83f6228c27b933721960b64105455d8bba160c3348daf0ab9084e05082130da9082e32a8587261a082c65880a10dab547c02c95b48b0f161c9bc85b72729082e1058213196107ee0fd84f721961b523a5cb0909fe2c0a36ac6552bce4ebc16c80570f9507ee5588b350cf233540fd85458a264bf4138d465168907ee59a83490ade09c47b585b117de11141cd8f611ea610ac0fd427199aa4cdc59a864d09ee432c33a8271040215143f786ad282209fc95a8269048e25ec010886e8a8b13dc86593370d0e177c2eb827f1bce54ac2e0826907f625ea138ccd5266e2ac41a486510c9a13dc86585d700d209c43f786870bbe54ac2e094f307f65654334827684e3194433a874b0d5a15ec2a281fb04e216c47488dfb1e4d151633a84ff0a8a473459f427f8bae)) (q (ReplayFast.packedGroup 6 0x7f4125407f89a201fc0888deb022e337c0ca8e38822f010401d863909a2044427a8deb00fe02fc71c81931a8201441fd8a60822300ec03f8191152501fe71c80231d5201047568403007603742a681c11d4204446c2807f00823ab424b8eaa82274f7c7d241118382346c248807f8a4e1e8438481e2808300ec07e802301ba044c71c811100823a8c1288c4b15d21ad435d86ed0e0e045c6f584a102264fcc1878cdf1c72045c6f581931a82014401d80411d46094403f80fd0046312c57486b50eb23aa405f84d1188e3a9c1bb8a60822f010475180fd004609446258ae90d6a1d6408b803b1d52030c08d81891ee20ad2187c0411d4603f4011825118962ba435a8759022e38e401d8ea9018606541878deb1d4e046c0c484d1188d094608b8e390076030c0798cdf04a2010475180231d5203cc66f81170076044c71c81111f4a1b043768ea11a3659b49f98d850a7e37aa08bc0411d4603f40118ea90322045c1a88deb03220104751803b022638e408880fd004603746258ae90d6a1aec37687070943078c2a08e171d42134468d817f021236121a8c19100823a8c01d81131c72044431b863901fa008c75480dd018a0d44625806115d23dcc35c8cdf01ea01fc04f8e9b21b24b4c74c8ea707fe59221a8c19100823a8c07e80231d52045e07c80f31d36337c7d286cb0efe43ec7588b4f1d4101067558117189603cc66f803b1c72030c020819104a306548cd8dea8083045c625803b022638e408880231d52395c384877f04a201041b88d6d1d4909460118ea91c7200ec08981110aa2045c62580f319be03e474d825120e504460df8ea11a363612020c0f319be00ec31b8639017e010401f8e771a820444a46411780e2045c0ba430f833a1aa2184d4bb1bd5045e01d81130186045c16c816284a300ec062824d04ae094473b8e9903ee092a15ac4d10569044e0118ea909220c2475181131896523c35a87630dc2566c75284a91d5636141878ea0856b311c753411386123a8c248803b00463aa406e80c301e60ad466f8e391d4a12a47558d850aa206fc0898d4106a21b1436386e50e0e541caeb8deb0322466a1a8c0231d523e940c8819518a637aa15ac3091d4603cc66f804300463aa4248959b0eca1dc436182b48613008c754830908023a94202821e86133aac7508351007618dc31c80bf009e0c24259837114924162184c30900750d46750803b18960d446c28309861241621a8c0231d5238e42a880fd01ba5664187ce39037e124407e80231d520374b0a87cd05ea00141a4835300ef154487595a08077008c7548077061e00ec2008ea50942129c31d403b861e157466f83511d46015475585fd189638e40118ea90aa203d474d803b2ad617dc7588eaf24ea55c201dc30f09220d447518e390bfa312c03b80231d5202fc00280390076350473b84e71d621a6c7528d7f1b0a12ac25189168d370c3c248855d19be38e407a85fd189601dc07e80dd0952162c6c29389037e35e2273c0050012000c18784911d56157466f8e3900463aa42a880f51d3601dc07e8287058e249c3bc8d850ece12a41d48ea4861f0d447518eab0bfa312c2ae8cdf1c72008c754855101ea3a6c030807701fa037406180bf0de63a94200870b1d620a1c2fb82c7001e55ac3ba8d85000600e401d876f0d36350473b8ea1037a04341878deb20da329427394bc8e17008c03b8ea1018e030c9f9918d0a0a15a434a90908de70d4475180c706e20ef436ac3d71d5d0d4675585fd1896157466f8e3900463aa42a880f51d3603f403f8ae90d7e1dfc1a8455d9c7217f462580371d5601dc07e80231d521544ad086b70d7e1b0c3bf80fd00463aa406e80c30e1602642178d4107fe1572354c4431a8117f6755807701fa008c75480dd018603cc66f8e390aa217f475186a9032206740ca8d411bd6110cae2832d9d4e13441ff832d188d1aa60798cdf00463aa42fe8ea31d5638e42a880fd01ba3e9436386cb0e0e1dfc21780b91cad17f62fe8ea500ee031c1b883d9077a2ccc7574671821216522fec0231d52100471c80f319be3aac03b80fd1ada1de43bb87670ee21b0c3858d41056a00241d4849b0b2b05946c242b581e6337c71c870b1a8203740618099056a06442c3c19509a2122eae28dea856b0374061870b013230cc2c3407f81e6312c0118ea91d4a100406e891280ef01dc75680231d52153471c40779d5a01fc752807719be38e4042806700463aa420180fd01ba0ad46b890f0856b0ad40118ea9080603f42fe8c4b01f23a6c1418e990b2a1de43bb87670ee216fc753836f2962493c1fb849d1bd613440c78d84856b3ac415a8e9b01f2312c71c806701fa008c75486710bc61f7424587788d1f134496e448b81fa122a338cc4b1c7202140118ea901fa35c435a94fe856b021403380231d5203f414385f7126a38e203bc07f1d4a3ab415a8ea701e6312c0118ea91d5a0bfc03b8ea285ff2c4c3bb87712b0501de7538e39038203d474d80f31896008c75480771d320a0c354407780aa3a9c07a80f31896008c75482ff00ee09ac62f857f1d5d01de625817d00ee39da17fc0231d521ad43b190e2856b38e40e080f51d36019c0118ea9080603f406e82b50d7e1ae43bf9649058e0bfa15ace39038203d474d806700463aa420180fd01ba0ad41638eb10b7e) (ReplayFast.packedGroup 6 0xdc66f8e39035637ac0de8087032200042a08ea901de078c38287090d721dfc01d8ea500ce1004895807f18961f8c071950b086a0a9c73b91651d3501fe754803b1d4a100471c80010a8206440778eab078e0c3a01dc023007655e4625403b806e337c71c81ab1bd606f4000854103223aa407781e30e0a1ae4286802300e200ec071950b1cee4184815920722ca4e241eb83748077045c7544037832201fc6258e3900763aa408b803680770cb46f58e3900fe312c01d8ea300b20004755808f0322008c1d48ea5079653fc35b86bb0d861c1ca558ead1d42105c64c89bd1d32360474d43a987aa313c20a8e9d0dce0064224432d812a000428692e884ab3aa4625811787a63aaa03fce3904aa3aa4000803b1d4601fc0118eab032215042b381171d4a0f1c200830f8b2a0b3e0df95d7093601e4380411787b2452c08b425580763a8c01183e302ca045a07aceb1050e3a6a01dc03b00ff038471c403b9d5601fc6c2803b01ea02e66f580010a820f44a7f86bb0e0e0266aa48e38807701fc6c2819101323a941e18043007603d204cce3900860644000854101321b0436387590e0e078c05c81c11d5a4b4c1fa8ea680ff010c0c8924d032200042a087072bae38e201dd4ff01be4522000c137004645ac000807f0076312c0fec3e71d5d03ce38082a503cd00ee66f8085000200ec20980f31d4601fc1df802300c253fc06f86b50d721d8c75783db1d563a94a5b8ead0896182c30a86110c023a6c7588287081e1b4497081bb0922095201dceab1d5e07f40b28c4b01e63a8c753836d000201fc1df83db1d4a101c1678cdf29fe00ec35a8491092a1d6475683f7082e074461442cf9d4e01fc00083db1d4a101c0798ea3004607f40b28c4b007a018404583bf011a0c3c0c881ab1c7237ac07395a1262e06f435a8ead0ede105c0e882b58502036a0fecea7000201fc1df80231b0a3abc1ed83e71d563a94625849b03fa00ec09941fd81e63a8c01e807f077e064430b8cdf035638e46f5859d2b4103ce03f800100ef0f8475740019d523aac07982b51d4601fc03b800081fb1ee474d40798ec61b841d4801302a100067548e3901de0004756807f077e312c09b830f19be53fc01b81750d7e07443bf8443213e3a9a01bc0ef29fe1adc361925080030ad47518eab1d5201fc1df8037032200046c28165189603ac71c81c12956413403c8705092a1ae475294ff2a160f5c66f8e7722ca4e2203cd4ab0e0e3ffc03c40019d523aac15a8ea300fe03f40008c4a81fb00dc0c88ea9056a3a8c03f83bf07b23a940fe8e38806f00dc71c4001877e000403cc6d51d49000607581c700022bb466c4037856a3a8c03f803702ea01de1f28eae806f070475480ef1d56152415a8ea300fe0efc01181651896018403c87dd0be246d466f8085006e53fc03b86b506a603f46b84079838203bc3bc877b0a8a1ae438394ff00f2542c6338cdf054a39dc8498e9a856b3aac754807f077e0ad47568549080638e41678d8502ca312ca4786bf0efe1f82167c1c101de100c2a48497059e149c268832d1bd65664b37432d821e0cb40c481cb83963a82196c1910356044c66f42cf81de1e743bd842e856b38e41bf807f056a36140e8816507d61084254853c856b3aa4755855101de01fc1df82cf056a37ac08781cd1ee20cb40c442b5859e0ad47548eab0aa255241a8ccdf061f008c8b542b59d5201fc15a8c4b1d561c143b394b51d4a0f7c75742cf837e3aa475581911cae1c0c3618fa519be06ac5968dea856b0524128c07102e9092e8b2956083fb03bc2a68aed0e02575a099d16b19bd03f614082a9059e3a6a03fceab026601fc75180fd18960f440fe8243027e04cc75591e3171d07f609f807f026603f47518eab18960f440db8c15004a4bbc3fb8a631a5e4dbc5bb413380fe3a8c01181fd0496094475481330a6a1344625948f0d6a1d646238ea7083a4c8429e424b83fa1974755807f1d46008c24891270d163fcc75483cd01fa312ca4786bb0f1e03cc26741fd8cba008c75681fd049604cc625424b9d563ab4248807f1d4600f41e88e390a961e44ad041fd8cba3aac71c912500fe3a8c011854b16d63a948018ea703fa312c1e8815309a24fd489f8ea883fb01fc75181651fca36147548497079a2dba03fc02300b207f4752824b1d560ad4756849500fd0ad609f824b1d5607f4752837f036e047c28982511d520f1c5b78499092638e42a88b7f08fe474c3c04251a8ce074455c424b89223aac1258c4b03fa3a941e5813f0046521c1b98ea7008252c466f8769236a06ac3838e39032237aca5581bd1d5a395c8b88ea884970164011808080ff2dbc1e5807e83fb016409f9132822f555c0ba41118922125c1de84211d5903f6011813281eb059462540f38aa238e203fc081189501061e5803ba1fe53fa011c11719be03cc625806101ea3a6c0208ead1c7207040118ea90a9a01fc201803b01fa037406181fd1d320444135817d01c61ad435d86bf0e0e1dfc86a81e70fba37ac154901483fb01840e0854d0806022414195152c9224d438386b903ce0acc071411180760314088411780823ab471c81c100463aa42a6840301fa0374217877b0e0e078c08b8d411c7201fc0618191032a122a08bc0231d5201047568e390a9a100c07e80dd007e06749ef80988223))) (q (q (ReplayFast.packedGroup 6 0xf4423b818c80b3000429c920502fa008c87e8eae80a3312c0008023032a14e4902817d21fa54d49c4956107aa45947528cdf00b201446f541958a823aac0008d4100723a8c1e8847700ea1ad435d87630f1e0636a5b84cd1d4a12441bb95a51d5d05f621e817d0ba637b20bfc0011a8200e420984151d4e3a941e5849521fe01d20becc4b02fe39dc01185f10c2a180474d817d1d6203a414395050d7a1cd483e82b719be093493d417f8afe016c00083e10736551c8988d48826700046a08133020636140828deb012a4b8c8ce415186e620d425a404f878e013c75241339d5200046a080e5007e595a009cfa50d8a1b7407284772252004c1c44129804646d4049837304ee49ea027c3bf0046013caab8132809f0efc1b9841b2026400c0008023096a04a427180d5009e3aa4a9a844727324a3c1cd404f884e0efc000825523d6013c1ce4133989604cc1df83732006008c25a946b18ba4884b03839d07361a04754805b29ea483406485a7097904ce1df900300463aac1e98ea90a7213a4a359170825712a4801411780023504081819d007e44b4a484099800235040c981051d5602648948c4b01723a8a033c02317aa019c74d82931d41019e0008d41020a06f4378817f09a2008c5ea80fd1d62019c088c4b51d49019e0de808700ce103c3b940fd85423a8205cc373009e0f8c41d4099800235040de8e571d5201fc07394ab0db63ab475194af0a723a9426883cb297501fe000817080b3150471c8085081a019c0008d4100460704070819d2256078c140870517aa1b940e48d85093a06ba028c0011a8200fc042840d00ce150408281c5033238e4070954920e644ac381824d05021bbc0bf911d09a208fcae58abb1d31011ea5b93b12251010624a8eaa80770e94891942e806f453c03a4001800201046c2803b1d463aac0b28c4b07a20142000c023006e00048b58cdf0d761c1c0208d850a8238e4aa4919d1bd501060958149008e37ac0e182511896012c71c80411d4a00ec751803700021504011808107ba3aa4077916b19be010c0ca915a80a300dc0284047808e05240208ea50002008c2b38175009653aa023c08f0292018c0208ea500763a8c01b8023084207347b895c501b63a9c2688281011638e40ba81bf009602041ee8ea907fe03bc9e6403d807a5682020ceab00763a8c1e18037004645ac66f80591d4e011c6c281651896185ca7f80410d6a12543ac8ead186638e40e88586808f01647538407006e00ec7518eab0786126c8b090f70ed213448079507008d0166011803722d6337c1d38eab0002150403f8d85093601645028e390132549c6f54099ac56552203fceab00763a8c1e1803702ca312ca7f86b50ec652dc75694a90171016601b8eab00763a8c1e180010a82126c8b08769201e1e74a838deb021e3dc475681c70a4e13440c6403b800200ec282807f1d4a026402c8ea70a7213842b3409980fe3a9475583c70796038c754407f807612141b886d5290d016601b8023007646d466f80010a0a3aac2a0840700b2312c0b28d851c7203841678195008f011c6f54059880e00dc011803b236a337c755800129fe010435f84950efe3ab403f855b1d5100ee75580370002150401d8ea501fa3aa4b068cdf00b23a9c04c8111189653fc02086bb092a126c3838ead1b0a074471c954905d1044604c803b1d4a01647538407006e03f4754960d19be3aac000854107c605946c28e39093603841678b6f032a465c257852f0915026601d8ea501fa3aa475583cb01c5016607e8ea900763a947558fe918960f2c07e8ea91fd2312c1b98093006e583466f803b1d4a016475594ff0d6a1aec37087070f1e0264238948707460f846b2898b021a043c6c28deb0936541a04cceab006e00042a09503099a361424a810d01323ab207ec03b1d4a3aac01b802308020f1c07e87790eea1ae48b58cdf29fe312c0b28d851c72126c0df807881fb00ec7528eab078e100407e807f189503f601d8ea51d560f1c2008427000215040b28d851a4638e42b4849b001e06fc077956d0d220a0403c870119120aa407e407f80021504075842e80a353fc1a8403b807601fc625403b80763aa41ea841500b2000401186e70d4a112201dc03b19be014475583d329fe1afc3bf86bb0e0e037c01b80010a8210bc20183ff1d5a3a9c04ccf71013237aa03fc05900460f640404051806e008c09983710daa04346c2810f1bd6070c0808eab0002150408881510dca1c1404c40478396571201dc02322d600de7558001006e337c01d8ea3008e3aa471c81ab1bd606f42a0819101de078c38286b9291e312c384877f079a159c21784051d6231f4750404780763a8c01b8cdf1c7206ac6f581bd000214340c885410046011c625803d01ce078c38286b900ea3abc1df92b3227a4992023c03719be01440008023008e10541ee80a7187a1122023cea500763a8c1b58eab00ce00dc66f8e39035637ac0de808700a206440008023014e30f403f827304de49a47f38e771d323ab402381ef296e1d94338869c80ff15040118e9b01da078c3828767296e3ab420b81fd089100ee01b8cdf1c7206ac6f581bd00a20644000802300760ea403f80e39fd2312a03fcea50a82039c0f187050e0e1ae403f8e772a160f2c755407f94f655cc13582751d363a6450295148077) (ReplayFast.packedGroup 6 0xa040008ea30022008c0238ea5082a451401580db002e05b2023c0b100163a9c2048912802f002c75381c9297e0162006c00d000205da006c00b1d4e00e4751836d002200046a0800d077e0f7475290651d5500360068d8500e63a6c14080391d460044289800b0002350400b81051bd6023c0e487d5031e467475292f716de0f0c7554017801a36140398e9b224639dc05a80b100723a8c00881c100163a9c0008d410046011c74c828b03de3a84758801722421824383808f011a150465c81e2808f00346c280731d360a0401c8ea3002200046a080911d42073c3ea8ea500ea011c7554075800235040c8819d2a7a337a039c02305060a1c7508e991d620244890400d80723a8c0008d41002252440398c4b022e337c74980011a82040c0058ea708120efc1ee800d1d4901ce80786bb0dca1c1405882810002350401c8ea3008a00440e0802300e201d4b2692b3077e3abc20a803f089a15040f38353054a436c74d403f8c2a180407a4039800200e47f4816c807300fc7f48c4b007237ac04781c91d56039c030800b1d4e004420481c10116008c2a5817f056a2df201ccc4b01ce00046a0803900c200fc0058ea7002210240e0808b09aa51eca5690770dda1b1c05e8701050207841a982a51d36436c99e824b049a025c66f40678072568484d8fda807f00046a08191033a583466f401180163a9c00884071d4a102c10f401180223a8201ec191236900de03083d101ce417401e4011800205dc0008d411d56004475184771d5a008c01b8eb118fa276c66f808f06be04146f54037800235040088ea3008a3ab40e98023006e105c4f28e99051600fc4de808f011a37ac0d88c9d19be1fd42ab403f9d3200046a080231d363abc1f390851cee07bc3648cdf088e00fc2244011806e038c75681d3004600dc20b89e51d323aac0058ea7011600046a080e700220f2c1b38ea51d62313ca57828b092250b46c2401181ce00046a080391d5a074c0118037082e279474c95a10d6e1b0c0088cdf033a025c6c0824d1d360a4c7cc8eae80231adc83386b50e4200046a0803903a6008c20b89e51d32023453d960d13b609340c88eb12b3a004409240379d563ab40058ea7000235040118ea9009e154466f808d13b63ac401b8c4b00720bfc1e995a12ad63a8c35a85f700aa1c8474d80a724d245941268e991cee07bcace4037809e337c7558ea90aa23ab40008d4100e6025475280671d4600dca5340679d5e0f940278066812b008c04689db1d62074c21080db05020a4c74d82c70bee1df2039ceab00020efc1e683c71d463a948a5817080cf3a4c66f4051a4d23a62027c0011a82067409940498b5a082a01fcc7b187a51fa006c847093a1bac3b691608017000401f8cdf009e0124028800b1d460f640a8400b80ce064402883770836002c6f5800d1d5a07140008d41020a3aac89486d90dda2da2033c03f19be013c02480230149014601f8cdf009e012401180a5001a3ab47558ea5000235040058deb020a00fc66f8191008e04a4751404f801a3ab41f980a8801b00046a0800d1d4610740058deb007e337c755804f004201241fe8c4b09a20f44a5d8e38809f0034751803f19be008c05281911c7200046a08eab001637ac08291290dba06f48348ea900ce074403f400d807e04a466f400b80163ab427481cd001a06440c5400d80e63aa4755800b1d5a107427492dd1d4600046a0800d1b0a040c89486d90ec652d408840378ebe1de46b6400d801614a4756400b80e63aa401f8cdf1d560fcc0008d410a9200dc04a8e390382026407781e30e0a1c0437294b91b0a072408a800b1d46013c0288093004602cc06d400b81de15240e081e30e0a1b74380809307e600046a08023079a44a4005800d00a20ad46b84095807e337c1f980731d52593c01bcc4b01d600da039c03f19be0fcc0398ead012a064463d80a9989600dc0738e38812b0254275803f19be01cc7568eab015250d463d960d1c72312c98b8ea2815302542718001240a008c01f8cdf00e63ab42098eab07e635045ea80df18f602a4b069335189600dc751816b01d211dc4d38e9b0bae481c909927281bf025401f8cdf00e63ab4755809307e6504471c80990166312c073803681670124a3f803301fa379a04cc54b000235041b4837306ee3a8c752847707861254059409580e63ab42098eab0002350496e84b507fa3a8c75283691c7211dc1e1953880e713a40e695ad005e3f3a01fceab0002350404a803f1c7203840ce807302663ab404c8deb09d214e4751847701be361409385411841037ea5491a71841026671c80731d5a00046a0819d02663aac08281bd00fe074403386dd2252026475187030a721bbc1a740b986ee106c801901301723dc4b3181888173400c049802d003a046c641407387e6037c0008d411d56008c07081c1033a152c09981e301721c147518767296e3a941ee807281bf312c06f803680e7106c25a8073089101de1ed8eae80e71c642234037806e3a9a028c7631d4e106c20f8ea51d6212547da40379d560144754854918960f4c20180011a8200e401b4059800235040e483091c7101460008d41189600e4011841300a2111c1df80750d6a1d8c03b80231d563a8ca5b8ea52b923aba028c5411d5600046a08c4b0072014403986b50d761d8c3c780591d46)) (q (ReplayFast.packedGroup 6 0x2a0aec0d702ba0b862578c9109610b1e90291f1251e069480b82c703a2263a163d205251e42748f8845d0912138434085c080ab04fc04681a508ba4a3c90291f1058e53dc8988055202e00cc1b892ce82cf06949868166859f1174010897707161a048ae42c7962247c20d2c45d034a536215bc0310569069622e960319de0e348c38507056a069422e910a834b05640d28032856b175c1238292853741643278349247a46d44f288da852b1a4c3d242938b8658d42e2428b93de25146f08a2082c311a417095a902c10a0e2c584b50b810a0634a87d70ff20a4c14a427b93720acc4c04275982e3f82139c9f116ee0ab49dd4045851a0112137d0350b5247d2136c2b305562a3a12ac33720f509464e282af13cd092e9ce89cc82fb0ca49e940e3849605f4071424b8496094419585190c961a2419d85010fd61fcc11c87572c462d1a128c33b0a0209540be825084ab40d41254251968e2cbc6ad863f085612fc7f540e3849614042488251206a2cbc21584bf01c62dea128c24b04e609b42b790a30fe61d5c12a9623167d092e19d826f0496094413980a9175d09ce19d85010a32192c25c82730f461fac2a986850be60032139c7831a4e4c242e495fc84a30cec13785010be215045bc84bd04a1092e19d826f0a0214642f88541179614b431f82390ac211643d18ac7178200345d784c316f212f4125426f8a0214644af4255a76a2eaa128c4bf0c31092e25f855284834a645c1423f8ca225820d0c33d0b9e1cb40d0948a80e71a2c2d98072847318fc870421f8a16352c247420b80e63ae43498349000d07f60478e9e83df132469941e7867e201207ac5e701e900ae326802a83c7192464d41e18b1a08e20e9cebd0f11066619e8198839713ec8c041c989f651c20e1c3e51b5d06be32686e8833b3a5c45f41998b9a47220cac68d1d3a40647e4890b0ac62fb41f38ff5157200740e8816283271ebc3f58571292d0636194859a83170ca4af1417f9bba1a1c11e85df04f505f60ee88c082a30d24120407380e63592099c17b24b64862038c5a70755013e90582450bce379c92285db26de01c42d3920d13f219fc0278832825303b44b740f58d16174c2d6955901ea186a093c6610f921f3c39686ad024b1edc42493a48237527c00c4117871e4a8a08aca0d1785044e06c83fc8223174c00c8a4125e60d7207ed443067a35a43a740f5a8ba4cf2078c5a91d3d03be1948b5281d3557cab440e78652180a072c39b1ea9038e2ef830281bf194c81740bda41a26ea05ac0e5022502ce4ae812c816301ac0b540a987261b4a052c29b19f102661599522812f16dca6e40958b5219aa049d45d1981023e2d988c480ff51342c140779c2229fc72540758d2201c2039c5d306b6539a038d32d253d019e09b8b530a1a2ce48ca400d8c96146400640618c7e40243ef8cfd04021e1c945405983be1564078835880a31154186404f800e11b451e4047a1561f4c3ab86772bf643e2022d5a320c61daa020c74f0fd100fe2ef92fa807b2e1c1934039836e3f8201bc1b7227100ae19e82ab25f5009e286816a804735f46b28491077e07cc1db8d3905ea008c04780931e7a3ce470895010ed2403c96b8da706163c9a011cd6503e629cc69c401797124b62008c325005e009c0168ad4801b190484b400b820a066454540019c7200340278cdf005600040308dc4800300440068ea90a9a03bc0058ea708120704045800122560644006804f19be00dc751802323690006006804f19be00dc7518055005602340008d85002e00f401c8eb1050e011474d403d801a3aa4752803d078e3aaa01ec00b1d4e0dbc3b3800d1d5200fc227403986e2108c32b84a517e9005e006804f19be00dc75180111d52153407781c10046005a000c281001a0044754854d01de070401180391d3601042f880451d62000437287050e2a079a000c0011a82040c01b8ea3005600f40084045801a013c66f80371d4601541458050808300046a0800d00223aa42a680ef00163a9c20484330ef21b94a5c8eaa807300046a08103006e3a8c0158011001a3aa42a680ef00163a9c20481c101161cf4758803908661de4372803da922211c24889911d4900e60008d41020600440068ea90a9a03bc0e082a91d5e079c2c587051d4a1b944234037805600340278cdf00223aa42a6800b1d4e0bfc6e2402b80220034754854d01de002c7538409000235041df802b1d4601141b6842f0ef21d7c8d68eaa805700ac75283bf001a013c66f80111d5215340e080011a82008c1ec8c4b007a019a015c3bf00163a9c1b78011001a3aa42a680ef081210bc3bc803f0ece113a00bc705007a078a006c00b1d4e00e475180110002350475580171bd60034268818f00fd00360058ea7011600e47518011081207040068eab006e312c0008d4108ee152c020878b008e0efc01584cc808f3aac0008d4100163a9c00880391d46005c6f5840906da01fc0238d730f361dc41fb40478392144c0058491092a48fc752914506f2490459b8c008083002c75380391d460044204836d0eb20fda00bc1050326135489486a7295900360088023001a124400b8c4b005600fc6968ea4807f0104008402b87ba00aa00bc00d0022005c03b802b80823a9200bc0710072008c00b92b31d5e105401f9050802f00e4038800d0922) (q (ReplayFast.packedGroup 6 0x9fc0c780d284d71944135427f8142021c0428cbe84d7074409a80a1096a0ff4556802f04d6063ca2580d381a602146838d01194e12744868517121109ae0508087010a32fc1808cbc83a304d4050900104d6035c0e681d1152e58b429a426b826a02844b99001152e435463f863a84d30214044832319c104d628480a1010e02140448135197651dc65f41358142022c0428089030204d467391d11a0504d661081830142020c135941307f6175c28481b9026a1a0c123826904f909ae05085090106022c042808909d6339c1238caf026a06e20ffc5d70306060401881fe84d3194465240a18142176ca6a868b0f4a035446c868b010e022c7bc85170f2e1fc413490411f8e21aa134c08701163de43cc8749035b022414840d5810e022c04488b512322c245d492cd2431028615a80a10a12238406a88ef013e021c04488a9035a37d470a826b04d20a64674827e835b020c0438089085622ec44992190e921fcc85188d715ca16c41be40d5a42a388c88b40a1835a19f406a82b50302027c05085c10b8a091c6598682856b021c045808911c222a444982b511b10b86043808b011222dc44e891d056b40cc90c41f7810e022484c81f71162486444b41f78f26021c0458f7881ab0ad40d68c210356028406a84eb0d060fe40fb90052bda195433386aa81ab06b415a81ab013e028406a40d3831e12d432980d3096e2ab406b8c4481ab063c25a826b0d16485433e86510bd20354a3485b107d10ad647081ad18421a2c90a867d0356028417082b50d1648541d983fb06e6063c1f4866902e10b860d5809f01420b841fd818f28d10b860d68c210d16485433e80a1056b0b84a7282b50d062b2c1fe42b5813e0ad46f3818116a10b8612293031ca90b3e3a48291a432224a0d6c1ad00d10a26a0e81370a1a06e4286890b0106422ca888021065232da0f7c84d0c9a507a0efc88b10d24e84418419b83324f943fd4059a06a23ca01bc169025a050401b819100b229645168a6b0c9219843e487c70e821cdc265864910aa292c51d9031293a50e4985887f03e2565c14481bd03be0424393872320ee145421487ff2049017e231845f08c20adc148803280b304b40a080590cba143c03482210d2d016601b81b700be01645d493d7158223845b99347099207bc3e487c70fa619dc3d587830e6e1d5c23d862d0c621f9c7e6916f06aa15e480f84111b59016601b856f00da0b841c288250c5a131c33287c90f5615e402f87d30eae1f443d381b71a6619dc02c87c70e6e1154318860d028204b40b4819b059e050487c95d50fce14741aa901f0bbe144c1518c311bce0b1446c42cf859e2afa0cdc19b14cd0b8602f803702d22db42658abd0cc61f4c3ab87c70e6e1f243a0864905c22eb417fc2e916050b869058ddf1605017e0db8037025a05a432e87f706122cfc0a0812d149622ac5518b2f0bae192441285d10c1a197c31684551a662d043e48b430cee172c3d587410a122b9402f8b490af20aec57382011b3e09e201bc12d006e0b8417f8afd06062a943e38fcb21460b84184c12d16890bfe17f8140860704b401b8b4105c3050417082ff85fe0b1c0a042ffa532344a174c3371f7e52743f487bc85c300dc32286610f9206dc17487c71f9605a417f814105c208e41d887d30eae475c86190f90a260a8c2ef8de7058a20cc59342e185c22c2217fcdb714d50ba632286610f8e3f2c19b8b09066e0b868518b04806f04b40b48037168a292c55181a5167e131c33287c71f964104a4185131a3e2d0a01bc141207a00da167c6650fa61d5c54d90f923ae430c2ef85130546379c162c50904fe2ce4341419b945a299485584c70f92475c3a085130a2e29a4284922111964b2c51d4037836e04b42b7897f006e045602688cb227100de4bf81150bae00dc2e582c5175a199402891d7177e144c68f4037806e04542eb90ab0f8e3f2c0cd851700a24e9a0cdc337153641042898d1f160d04560b4856f14d606940db897f022a44e419b8b0882d305a40b9819a82d305a40cd824d058f051414f41698b9e19141268965216605a44bc90ab0f8e3f2c0b485cf058e250449b89390a86412a163d0ab0fa61d5c47e96288337066c09694c32996080408f82c7036e05a42e78645215644e47ec87c9067218b43c18aff08fa3a5c4b542c7849a15bc163819b05b2530c18c94ef17a1066e0cd833d1b050b1e0cd833d067204b4573429b8b9e44e20cdc645036e173c8594169832205042e78169068208040cd913882d306441a085cf049a15bc1d0829b036e05cc0b4429b82820d042e783a1033733cc0db41698682173c0a083a115ea42ac0db87c90fa61d5c0cd81a102d24dda0d0c1a12189066e0db819b02d34d841a3415d9a52177421c87b30065002e09f800a80ab26845a581dd178d002e9478055207a0694677845d23e24814a7b82c702ba062400584af059e0b82005c1a523e253dc81e920508ba33bc02a928f058e05740c4848922620a6c1678169001632540bb41698486031c340816907722b7420c85c0859f23341b88415073e016c0b588151caa26da14dc1a523e21174677903d00aa4a3c163815d2262551c9678371073e016c167816b0576386492584bd0b763d8a005c1a523e253dc81e9205031233bc248829b1c0e3c8c7238f251e3e3534678854b0812) (ReplayFast.packedGroup 6 0x1f2439685cd014208040208836814304ec0014059915201640348083010e022c04293ed06320b64a6194cb0412196431d80731c1633dc0d5895080e71964a0d8f9d006501a62b78087010a02249f683192986532c62f8ce11bde4b440d5905a80b31f24396800300b21874a61820110ae021404485cd0082098c19c883080b31cb404280892986210c1008e012996047ca6182d927da020c4318de50412016465694c880b31e543c1808701163dfc48d87bf12463afc0b9890080830214044825e8007028403980690082021c044800300b221347e4886105861bdc84c9219109d0166034800300820ca4039808700b207744308e9d032a216c27b850524aa217202cc00300d2021c39f884e800701cc19f80690082021404480ad01a603540ee884100061bec3978199140201d436f80f504c5000e0208073067e01a40018059010e021407488390a0606a408f832902ee05c41a4870f233a32fa074c0410a160ca40ca40d581a601cc19f8087010a03540d381a309fa140c08f883d240a20e206ac6fd0eaa534c03940d380e60cfc043808501120aac06980d504c219d40d386fd0eaa4312069c0d304020aac0568073008202240ee80e901ee1acc58440f78082034c07ac20101bd03a643e80df8d1a062a06ac72f0ea64312069c07305560cfc04280891c1a096a056c073067e021404480d3055e02b40cc40d381a60804af3804081a701cc19f80410006021404480d314020aac12d87310dfa3f246cc40d38cda0102056c72f0ea60d52039c041000601cc892882680e7000c02c880b100201a440182ab010a02242e680fc80d3034c0348073015a03545d4891909fa016445a8041010e022c0448b09243204cc92a874308a218a4318890d0e76507c3298cef0a2612c4940887c81ab016423880d480d3037c0508087011201a4167879880d3021c04591b700821a34034850b11a1037e03988d8815b000c069881f015a010434680730006206c043808b236e3dfc40988190a16059a069c0730006021c04580d310363de4056c7990e9202b2069c05901a60cec19f888a81a71404039804100b2021c045808501a622c47bc87990dfe06a408f93af10d6093c44540d380b201cc16181f70ded01ce02c88a900e6021c04480d305861bdc84c829081af18fc8ac40d380e601040018809015a0cdc3a487410fe61d3c851881910021fa406f882680e7175c020805900e6035c45a40738bae010403980d7161101ce0438089243201cc043808924321d043a783370bae010406980d78d1a553a069c7e9108101ce3a386fd066e175c0208003010e021403980d31876207c6af84f70352047c9d780e881a7553c49240ad8006016404380891012486440540a180b222a2039c68b0d1a2492020c0a11262016445c8003105a0cfc44f80730e82010442540a1800620b402c88b9014224a416186f7213202b2050c0591172028448f8075125a022461d884b10ce08142e7825c81431a4405087990e9202b6039889e8143000c41684fd010e022c8db84db02162412039c0591172021c0449218800723cc02c828900060c740018073010e022c0428cf701a6382a001c893014201cc06b8349010e022c042808924321d143a48e131a06306c39787f30356355c7288003208204bc0cc80f5110d000e043808924321d243f987470f2e022c289800310fa3de4851887b25ee21e2001c087011248643a487f30e861cec0c8864d25b6177c16a8337015a000c07b81b70a8e11c446740f78cf617242e040d7810e022c428888b116a21ac19c90a10e8e1d243cb87f31ef2410485188b10a264bdc45740738142021c039851301ee035c428888b10d60ce485090c12081035e07b80d700e6144c050808701160214044812f03be4864a0f87450e8e18a4326872f0f2e137c2de819910f65354443412f810e02240f7884e81ef035c0398c210caa020c0438085275e04bc18e82d92bce32f49a0898b2085035e0398c21010e022406b83491be1035e0438089064637ba069c1ab275d01ce03980d70356034c9d783290692022476440d781a602140448ce304d20d22069c073260a028406980f51caa04d2069c0a10b7e03d40508e71088a19448d5407381a616fc06980a1010e021404485bd0336331c6098e3500e603dc71680d7059a380c2fb82e1116e22742849221283e192c48a40f7a42a03dc845868b2aba33920cdc0d30b7a02840cd81d1051e4cf20e8c1d104d6183c90a426b810e021466441d1810e021407b8cb5181e33142a5807281ef104c90a80f70b72111a0cdc087033630440398de3010e152c71540d78d16187ca3690d080e7028409a868b00e6035a0cdc0d30b7a0284135819b026a01cc491863f01ad066e04380850a9a066c0e8861f28da434465a41d185c2146428481d084d719fc345813503360b8428c81d1a44224520cdc54d10ae22a40428089033504d60438085011222d45848861124a48648e3819881af021c0428089116a289c5848861124648642e787450e921cbc33d819909ee485c49240d3810e02246fc80a1010e02246ec80d30a9637da069c087010a022445a8b0910c248643a2872f01ea066449240a181ae02840698a97010a022c0448ce71a0644ec64c40d78142034c042808b01b22a5c9818d0281a7074409a80a104d6036406b841b069a))))) (q (q (q (ReplayFast.packedGroup 6 0x9c03e816b0b120172050c31f11b9000e0019140811b000c895408b800641c2044c00325a901fe001907e80b7000c36b405780061b3a00bc05b002e16ac32c83b30b320b44694898b1ac9005e2d586590b3e321440b8229076616ac2cf85d51a523ae403f8017195e12d2020c0410b56015c7a2405b8b56229c32c85d51a52583c16f89f928360bb202bc5ab156a032404e82291e72229c1df865905ea0fb41f785d51a520e3c1cb82df002e27e4658810102320474ae58da71c22381479e40418082032432c83b30b320b44694898a808303242d586590b3e321440b809d00820fc42ea8d291d720e5c16f8cb1096901061ea960e806b0c6c16c82eb006a015c8234035806a001402d858d03e6022404582d90cb218ec658892f2882001402d858d05b219640209341000a1abc75c85ba81130244a95808881170b64012808b22fa08241078cad2a9a479a045d04700b600d416c808922fa015c0f98c82811327c4012954d114a214ca3182ab1dc1016e8f182d92692196418881cf004a0bc41a682a113124902022ca5d129a588c51c404185b21954020917d05da015c0228311004a55341048315021a00cc8c281cf21224c9a022c041000a163401280450cfa1a2c6e48606808b19543374041804a010433682c8808300d4012808b006a00940448655000a0b6417a8041062a363414e858d0b260d346748eed1dca06ec774849d1ad50106020803516ea27c404682051cfe53b4012808922760bc402d8655000a0b6418581cf22ea00048e882a11d8607c402291052b9d011677682f51dca4dd40228bb706d63b8a046c03514b1022e3e082728113010432a82d90ec20c4202dc0250052006c046954d10a6518c10b9450808300d40129223059209cc020954d1dc10106045802524460b2401a827305b20bac32a803505b208541068cb11f9214d40a98ee8800b0b6418d82eb06360b64176805719de00d40208b7725063a5c4f88025000a3d14636805b049a08240448eeb0566229459e8cad2815022684987c319fd016e16482731dd501063f282091956491201ac31b008200d41a5917d05b20274823816526910106952804105b2016c961813f0cb2455a020c02505b21964836831b254a2be42bf954d1e4d00d6012803506e21964020808901420c6c6c5954d1c1205b2050c089006a196416c815f02ae37f402d938c811300d4044865905b2009418d815f2b620bc459d40418cb20b640128041016e44ec18b408986e2022432c802505e2362a044c3bd044e478a01ac03506f251ba01ac31b0112028432c9145006a3bfc55c40a18cb2451401a80252a9a058416c9349094a028465282ea81430094b2940898cb2022402080c7077a00d415c911a806b0b648f980350621022e53995e681132fcc32c82d9004a40342c98b172692073c252851b0699021e1408024810b030c8528a9519b9020e0408d9b04122b52040c20f24d501e65dc8baf0f0a2f1a03bc2d50c7e19342298519214612e40c9856080c718fc3208acc8097406406f90851d3a1a34af191091c420652021c0e7027e487200ec01d0021008614b8b6280274ee49d58a50801f051c49740098412089c12392e6800b3a4c67f8013017e030c06380dd01f603e47a08eeb001e01ec0108165000a093412b88951d1207d462f8aef1c1100160018e4b1b4e06fc0318f450aa233fc002819100ee571405c84d11e7a0ffc00487030eee1b3c64482a91ff100263b886c307ee0024b134005837e41ccaeb800500861c1479986e52aea56c2010c013001e392c07c80fb018a3a4c6a98021029e05c467f8d531f261b1c3838f411e8a154472b81c11e92452c0958f33079a0ed201ac4a52b51003e79c801301f63d042008e4b01f23bac06e80c51d263d142a883c713e200d40b28da70936003c0df807901e500d672585511dd633fc6a98021029e3e4c36386cb0e0e1dfc05782b32ad900867758cff049a095c44a92611d11004e0098f490102012c7498d531e8a33fc72581c10a96184a009c08100964424749802116a6004a010c14f1aa5004e00180810096354caab8f3322123a2401a80210036007c00980831e720ef4254838b1b4e3d142c280bb00c6040c23b9129134a00044c386d903da0e0434c40838102555c7998035003a3a4c67f836b1c9603840418e11039a06247b884d11e7a101c5ae83f681073a4c67f80812aae3ccc0258d531c9604147a2847706bd004e21084171e723d04aab8f330102012c6a98e9319fe0f040098f4480d3532c82c405991ea04fc1c98a11019d01068848234800701043e480028083021c3a081ad0082000e8558002808322a400187c9008201644778089010604b418c8f6f00d1020e3a086f91136028444194cb023e0c643498083010e02142e995d90e32307c97984f7124623744808823035248cc48840898f921e543a087ab000604ec001808701165764044889b112e04b47bc93ed0632532c0568b088113576427b8201010e022c0448331066a19dc31786310aee137448d40ad810e022428689671ede317c6f7405980061f2402c80250c3a530ca65820d11de020c3498af70b6a043c2f58d3a80b3000c30e874111260164050884c80b3021c044833906660b544394041915201643e48003025a1d04020888311360286043808923710106001861d10ae) (ReplayFast.packedGroup 6 0xc49f806101a203dc0018a870296078c2ef899281ef2ef45e080250192083400183530322116c69c8bb081a32ef45e080250192000c49f83530322285c106845b1a72283a017c003177a0184018802f164500c63498110805f00945de8bc10192000c03090ab0f9224fc69480f7006200bc57b8b01036e034419c8a6881a318f406887a881ef17541499261022626ea06ec293014a092493040618c3a2f02008d0ab0f921d0487c80111bb9012e06e8018807f3a5c001403d8c7a1f243e387d30f523f2c3ab95fb28a5008656b80d315b100462ef888c800703dc5de81050006194481681050006414c1779035007a26644fd8b43177e2eec0ee803e800700445e0803901ee00f402183290006008425d84c500962fac74e8bfc80970ca40248039070a0ca411f81b717fe172c03040218652010c012803901ee00f45038bdb167e18fc328804912c22f740db8ba90b9610ac87a40038652010c012803901ee000c5ed8b3f134618fc328804912c22f741ca8ba8800727ec4cc803900420ca4012803d0a06012c08680030232449c5aa865100922bac4b08b6301c62d7a001c64d0a060e149b394d30e9e1d443d587830e7646f4240847b0242048c316863108ae15e417d82fd0406000a086c035157d012e281803900420e141948025007a043408c912700950466345857516c504362818039065207742ba810d224e3a743458bfe821b00e41c2804b8652009401a8f231e5e45fcaab8d1480430ca40218025006a03dc01e89b116c2232401081dd17fa012c74e8d151e4500860128b61006a2b5c3208e5929a61d3c3a687411f964b6c590810d1bb9004e009802081ef03dc00880f1178104160088bc081ef00445e0817d01ee00445df81051781043e1a48c18820b009400980f7059200e42d48095088a585c7884101804a00d450e8a0113ae27a4009864d25f6177c2d48651016d03de00880d31781011e50c8b21151223f45b04011808e19140088dd51a32323c6e986610fa61d5c47e8ba702e63742008c011007a44e2008c047002203465df85cd14d1004602380f70be2034402380f702d60854407820d15ee0044023810101ed011e0828119215600d43e38fcb008e043c2e58bbf0e4a412a087c119007a44e416c8035020a19740b5820f0412175c9498e1f079236e2023c61d007a043c30e811921561f1c7e58035020a03f45b0904b008e144c9a88c028233187401e814115ae2c8487c88d51bba0434087cb852271043611e85c90bbe170a082c61d020a050456b8b2117fa03d416a8025271e2fac0d283b717b6131c8678d350a2605242574105820a00f45dd88051331041601e8cef036e44e407e8b4281a3009401a803d0c3a01c45b1829701a22b62080c61d00ea27ec85587d30eae26640808a512c4a2a1a080d443168500f6858810506762bac01e9035164900f6082833b007a2c848588aeb113204040a094cb29864fb410485d700e6042ea2385c0820b0404858803d0cf220744be89b1206a26cc0a082d92996530c9f6811f0412320c32c89a90c764f6400789a2807b42c4080861d0422041419d897d007a26ca082caeb007a2c92080c10112a60cec51f410186720d044b640fd803a172494994c304124fb4019821106421abc36694470a5903e6313899c81ef2ef42e78a6881eb0bd40a08089168d019603285e481130bd40a086490cc243e43f387c90f8e1f4c39b875701ea1d04044894304f6482c11e8fbf12e102261438411067e534c0e080ed00ca17943f489fe80cb1ed43cf805b0112019417b40f59a8a0d5202cc0590069035ea7985c280db28245f3406381922b4401a820d042a34a41718349190600e45fc83651fea2bea022cf1d00722b4478d83c1078a3c848428c628073011401c868d0652165a01cc035004a00e4597403fa34a1d5c06b403980c600fc4c6833f0072193403689f101fa2ddc15987e925f61d3c2ef87410b8608f46ee8b08807f011407b806301f200fc07a89f101322c2207ac0f5036d03e6022863f0c822dd40c68ba880c727c4022832900922ddc159806306a65784022832900920cdc1a98be915c2492c1898f2080c700fc0228043065227c40db804916ee0acc13a8fe104de57ba01cc0fd16ee00fc07c810113e20acc02280f10086018c01c4101866e2a6207cc0fd16ee28ac157833d007e0d4c02282c900860ca40db8274807f011401f80f7008a172c2e68b7501e228aa01fc67706a60114328864d01f203f447885a904e600fc05b40fda24a011207cc0f9008a19445ba85cb205e2dda07cc0f1008903de8928b7680db175c2e9806c81eb010c022406d804a0b241398035004a0544022c045004a21dc01a8b790c3a090a022c04516f200d403640f3928e21249c84045804a2cbc5bc89f10c3a03cc5bb8075003242ac3e9875728860112079c9f1215607ec3e940e98b4e3a7a02ec4c900b9039e1d88cc281bf13f43d440dd94820d72002c00521f2177c10540d381a616cc7fe40d38cda034c82785b30d42492c1948f2681ab0d24003942a81a7413c2d9868b0bb2186c3118043065219cc4a440c589e22ada001c1c7000502ee3888620817333bc01b40958d1a025205bc8e90b3d02be2e980352056050201dc5d90b0601d4891854f007502b601a831b002d01f616c8009001d01762658ba8804f)) (q (ReplayFast.packedGroup 6 0xb7416d834905ca4e146cb816f004e00cc0ff90d513c22b842b383e71ded025e17a820127860b4c1a482c905f20864117822d040e315c172947f234d02562e586490566495c94a87c71f960bd401b8427011b4fec825407f871e34a42ea820d131637fc052829280e303546b2405f8a1e017c15b8977148501ae31e8d2f1afa01ac30e9499138d01ae31e8d2f0c3a2722031c06321f2177c038823d0b8619f4035904b0a2606dc27b856280e31924a948fbe80d719243f587ed0fe61d0439d875717e20ba2031c21305662772030c15f0636478c74b816b013a05d202ec14101ea2a9a02bd4e5048a36fa027c145270601ac9f7829f18d6336c52f404b841242a2023c287051a08da022cb01000b00d4002403f8baa0372002c02f019234a401f80050afe2842002c02f0c3a009400286450cc21f243e387d30e823f2c3ab8045008e2d24a218a3325b6177ca73823d1f7e2912023c039005e009401f80052c1e34a406480450c3a085410686450cc20b2409e8201008e049c1598d49088a288c78840478f9e1ab43e4872d008e292a022c61d019219141008a01008a279c50086450cc21f4c3ab87c70e6e1f243a08201024e0ba44e0404593a6049c4df403f805e032430e803f0baa02f201fc02f0026009401f80c9041a0854694804b06920112025c5d517f2162c1c8403f805e0324100861d004a42ac3e487cf0e5a1ab401f805713ce292c5a48047919603ca01fc02f007e00140128062807f011c01f800321561f4c3ab87c71f961f3c35687c90e5a00bc30e80c9042a0834322820100a201841428383009628b40928ac480974104a2185130d06253a023d0ab0fa61d5c017861d0192191410080471402049c4e24047805e197400c8075127658944fe403fa15600bc30e80c91a52085410682e30c8a175432e80390096013c01f8a01003201d402e804713f9013e025802f0c3a03243228201009e015c030cbad024e299202bc071005d013e02590ab0f9e1c743e48783005e187406480250baa00e42648c3906fe1604559807109a2080401c82c905060144027823a80a30aac1598a6e809f0dfc717404ba1561f243c1802f01920b8c2ea802500722cfc2648c3900a20dfc5a289e700ea00bc2ea858121561f3c38e80c9041a08541008d290c3a009401c82c919062fe4027805700960ab4a8d4057949e2c64514404f95522c645ad404b855a0f3c6a840478fa21e9c0288517290a24f201fd0ab0f8e3f2c1008127137e410428f8c83139100f682092db203e104428f852305ee0b5c03f402f805600dc0a0890f007200ac85587d30eae1f1c39b87c90e82191432e8037015e16ec0178025007a0e141a480e4807b27dc55e8bad28860bfa017c02b028200bca2480390056009459f838509920e6c1a48f50805f00e40158025000600bc59f84c923ba061a017c02b02820514015803702821434665402b807a009401f802b005e143c0a282410bae06e4af5810a805f03d44b1802f110a077487c8adb0bbe04fc6468de70c72003a015c03f004a00e485587c90f8e1f4c3a08fcb0e6e1d5c4c2835506ae011c07a81910055011e19789d8807f009401e8aa701ea42ac3e38fcb121e40f45b290a316b100f60128b47004a00e401f8dc30096192433087d30eae1f1c39b8fcb0f921d0401e81912a620d54015c02b099603b4023404b9b86009401c803d007e192433087d30eae1f1c39b8fcb0f921d04126953106aa03b40258b1514164b6c8208fbf293a1fa46d0404b832200e426480478c922c2c4ff92db208221fca1c81e50d3d00fe01e8acd13b242ac26487d30eae2a7c440819123ae3f341ab83552886144c0e085df08220a8c0768287146202346f38517058a000a01ec0f512c622045538acd13b2140c19f90ab09924a743e98757005e076c0eb91d71f9a0d54a21803d08220a1c3518056805f03d43228963154e0cfc85c402b933e174c8158a8d143d008629581850189004e2ea81e101ad000e01790351686011c5de803f005e03c42d4804b0026000c42f88ec8007012c001802f031a008401f85a90ca200ac2ef80b68097012c01780d301e219744e5833d0201012e017809713f6004e0178353012a14d4001818d0042034c078801304de012c5438a7d06523ba2025c1b727422c9c59481d4804300fc0178095008e00840788a2f0b9a275c56481b70c82026454e404780063a5c55f835305ea00bc1a480470096004c138404b8096011c5df404b93f6012c2e5863f01322c1a025c02f008600bc001941d036d011e892802f97820414017824d000603dc0258047215500be017810d020a2f0430e8b20805f2f0401f800301ee043461e8105005e018456b8bfd271e2fac81e8bdb098e2242017c105005e03dc00188b316c2046c027410d820a03dc001804b1511041607b8bc1007e174c001902b006d011e3e98757005e011a07bc03f005e2f0407b8b6314022b6432486610f921f1c3e987411f961cdc3ab92db2082510c2088b23057e3efa07bc02f020a4ee45e0803f0c8a19843e487c70fa61d0439b875701ee0acc4eb82e913bd041607b8bc10c8a19843e9875721862c1a07bc02f1685034605a8264805f00bc5e0803f025900be5e08bbd00c234a4064802f137608541068073299500be55f802500062ef40178b01174d00be0178bbd1782) (ReplayFast.packedGroup 6 0x42f410f4027803600045868d61003615bc32e800106a6002c5828b0d21561f443d38b090a321304a42822112d1007e677801b803605040008037187a04b4126801f0c8a2b144758b490cc21f243e387d321f21f9c3a087370eae10445869439293a50ec7df90c3037a04a200fc01b025a007c551802713cd007e85587d30eae1f1c39b8fcb0f921d042e5801b0282000431e94530fce177c2898de7003e2a6c19b90c30f520a8c1628dca803f1d5c3228001049a0ba404a89dc8037006c02d8047003e0b6400085d725262c346c790ab0f922b9c1c189690f9e1ab43ca808d00060adc27d935313ba320c3ad8b050bbe147c04bd4a31f75023658686590c7600045738d8f0bae4a4c85587cf0d5a142404b808d0bbe379c0da8cae812f196431d8ae7030231142e085df011b4f3c4ee405b8002011c00f801b0bae4a4c586864502760804879803900b61efc18c886d11ba1fe445686cd068a343a02dc01f0036011c6c790ab0f921eac00085d700b604ec10085770c5a1e0cb1081e908f9011e00085d7008e016c949801f21561f243c180010c7a0c7ca658e9711ba047c07e922908f1016e27b91bb036d011e00d80010bae4a4c00f90ab0f8e3f2c3e786ad008e19e433a84f709f6000c02d8bdf1692196404b92b5011a091c21685df0b820fec16c882a812f0b64104820f19610236289800121561f3c35687c90e824ad411e82470d0650f40da405b8002175c85587d30eae1f1c7e587c90e821eac82590c321f2289428982a30bbe15dc6f38201058a05aa023d0ab0fa61d5c3e38fcb0f92011c19b904b2876430c87c8239082203b40e0828711d6016a023d0ab0f8e3f2c3e48001169208e46b1865905b24d4c31d8009093e32bc5a0858f0005007e16c944700362eb400085d71606196485587d30eae1f246f385c1268227dc023801f292a2cfa023c8d3000219740b58995041e58f46588c831b71007e469831904ed006e023801f167e000400285db011a2ea4348843d00362c0a046c047003e2cfc74b899521561f4c3ab96231605007e74b8005254a0004104820f21561f1c7e5808d012e079c408801f2146265a04bc08d09fe000402392a50412083c455800521561f243c18096811b4a9474b808c812f4b0c00f811f1b490236002808d075e266a046c0010412083c0468503000a42ac3e4878311c64b0c00f811f24522eca046c3af0009011e09d869300020b04a8694ca803f057c233401ba1561f4c3ab90c326b643e2000c01b000204b42b794c327da317c2e980ae800302342e5801f003604b485587c90f560bd42b7865d29864fb418c820129de085c62f857b000207ac05d8173008e1c5c3b680970bbe54bc766808703f1025e76790ab0f9e1ab42fc8ed121da162c7654047a1561f3c356871d05ea088c11282a7008e17ea046c01f003604b443294cb023e0c6474b895702e629e428188dd27b22a0a028c4ed0005007e0b4801b025a42ac3e38fcb0ade0014a6193ed0ff2085c1a28343005210dc046401b803605a42a0801e8037006c46590ab0fa61d5c028809d0a82025a04ec09d003e294a04ec01b119642ac3e9875706aa007c547826d0495006e04e801b0a8205a451d809d003615040b4894f013a006c2a090ab0fa61d5cb118096814b143c53691cb028a23e204ece970c0a00da04bc1691495007e00d801f1d2e006a028c0a5138900be94c804e803f15bc017850d026e06740dc81b328fe05bc690818e8037025c465856f013a006c00f816b18be080402880b521561f243d5863d0af60dfc90d80df000502d62e480afa88e170a028c56f01f242ac3e487ab02d608042bd80511275027605780b512962f7c04e40b5815e253c85587d30eae510c85587c9126e2e6c0a640afa1561f4c3ab87c9015e02d40d08b9b2ac902d64e880af000a42ac3e488cb0ade18f43d48a3b0b9242ac3e9875721f2430c2ef82a30b220132057cb3f0a06292c04ec8cb0535025e0b48a6a8037001410f801b2532085c0b5405186fe009c2b788cb00a2025c026809d015e23dc05240af967e22ac9129139009e117c6e840979196025c2fa809d919605a45358a4b14761ca449c409780a2232c2b786b10b9e203c45e88c711f600d46eb8c1d03ba013c4a7405191960e1401c80510be2025c04e85730b9e42ac3f390f90c8a23ec42a871f0fa610440e080470eae0d54158805b80b61ed42f2409d88e244e40db843d22721f9c27b8564812f231c52585f502d101462b7804d00a2292c04b854102d1014602880a5185e11cc12940978ade01341c28b49149643e415690ab040a191489c85e124ae1f2428180b511cd009e2b782f50c9200bc09680370282009c1df85410a1a0644ade86610f921f4c3d5872d0eae025c163804d0af6027446590b308e602945a48a4b21f2354415685e101a102960288354813b359c5268355167d025e17a8141026e15bc32482f5005e04b401b81410a1a19843e38737004e175c04b8fcb0372410c2e185df28a5025e0c882f506924f0c1698e871d220bec17281491a7a05bc7478e3702060f9c1f281bf1d1a41a474540278c920bd40968141006e1434ade86610f8e1cdc04b850d2b7a032c2eb82f504024f0c16986490cc21f1c39b834905f20bec10c822d0292009c770855f15962b84a2e957c804f1434ade80cb2786))) (q (q (ReplayFast.packedGroup 6 0x14015801f004e18e428680371a42442c0c793cb00cd009e0098001000a00ac00f83af0022013432e802f008a00fc32b83b71a4247a40138b57006644e4a9785ef05962612022d3c3005d00fe00f8011033a00ba01bc011033a007a017c01300020014010825900260004002802b003e0ebc008804d005d0086000856c803f00440098001000a00ac00f897f009a00849b2802e8043004c008801b004100ce886858d286d009e1db932b272e0c1449594788043007c0028013000200ac81e81b7002225fc08a401f803e02c40098011003e00841d682e3004e052c052402780264e3c01940218022004c0028021009a007c0009365006e44e200fc0110002004c002865d036e01b433287c90f06007c010804d007e0d4c94e80270022004c002801f0042013400d803f8002197403681b70c8e36f2010c0010876014c2b6401f80260004002865d00da06dc323802b02d6007c90585e70b5e53ccb2193c2803f04ec0088013000201346de40118026004400f80210fce175c3df8001006614645e1403380022ed2010c011003e04ec0098001000a00ac0cb865d0cae119480280412a5e177c62a8d1e803f004c000800500560adc02080210002004c0028647000600ac00881970bae00cc00f8b85007e147c330926f0f92177c3ca8096807f000431e8bf7163626b4a998474803f00441798013000a49fc02f801e806700040098005158500460098001000a15b40088013000a0adc020803f288e000432382b7000649fc2eb802b2a56170411e83f3096a169431a86610f921d043ca813116ae2f4c28f803315a50106a79822b0bde54aa01fc013000200140158021876e195c7e8401f800219740108af300da433a008d44700260004002927f0056379ca95823d0022195c00f83af004203d40a1814b141219943e48741271e00ce5a08fbf16350086000883e803f001400980110c6a00042b685d70b820fe41fd952b048a379c93f865d0a124bcc34b95b701b6027c4bd40118bae17041fd80052a5653cc1a48013000249fc01580110b3e16942d783b707be0f5c1ed921b0c8e19843e98757003e1414010856709ca56b480681b514c1008600080f500ba35143f48ade803f000432e869714124bcc46f826702d5001616c801f00260184002804d004200cc0008e9714aa4d945da90d7178500ce0108013003e00140268061000204ec9f6821700523a5c0b9888f12aa282494e4021803e0014030808700260014000801f009a196485587c90c7a3a5c52a802114b62e843d44021800229545c28e26800b007c3f285af0009007e010927f0bae018432c863b000a007c01988ad0b8221b418d92a51a1e0af40ad858d1a8500ce32c863b001232aa010c5d700c2196431d84512156004c01981b70042007e32c863b24fe002400f88a080431f1c7e587c90f2a00040018af309ae0fcc01085c0806749fc32c807d0c7500862ef842c803f4d4c107816a8027175400280c90c3a045c951803f003e34a42ea8005022e0324106803314c218742d58c83015a004c2f785ed1bfe02aca49804100420ec400e8db2804334a42ea8117006614143df8021059210fc06d4013800a007c69485d5022e03241068033015a004c95185ab0082539c2d083d9003a0324106861d00220b248138eb48083169c2f380ad041500de000817314a900be00089552271009e00089b514ee00bc1a08027150100be000845b1359009e280851900de067c914401b86c64edca22867f0c7218dc59c912e802300bc00d861d008a2dc400280110a8201145d1861d2272527c649401b805e277400d893b0c3a009c19c89c4804f032430e8005002215040db80272272203c4fb8d2b098e37fcb0c8002804f18740088541036e324c89c401b8002064400d8b71067618744f1401b93ba06440088541036e000400d8a0113ee131c01386450cca4a743e487c70fa61d047e587572c4627b436f80fd02fe2762013c01b140227dc00884c70cca1f1c7e58645000a032430e80078b6a0834a158007204e08cc343401b802200042f8801b141618743228c9319f5006e00884c70be215040db929d000227fc30e8c92802300040028027006e006c4f68a1f13b202248a88a010082175c4f183370021010600089ed0c7a273c09c80631a5d006e01380370036001403a8a0113aa1754064820d0c3a01044e18d3900264a8c0ce89d106fe01aa020c00500ea28044ea85d525461734064861d000a01fc5cd89330c7a279c1288fe0803703240138037041a085430e80012aa6001431e89eb139a006c6978a010b6a01c201bc027000a007401780c90c3a08346948af7140200dc4e685cd02e606dcadf9138806f007457b83251c39009e0008e970636009c0b994cb023e00dc42289431416237428193d9142500de18d80410009009e013802f800227fa013ce97000a187449989fd13aa01d46498b9b2271007e10a80c8803713dc68481b6801f175c13c809304f9000600081730035000600d80010bae007c31c846108be0a4c15b8091001d007e00f85cb004e05ac10090ab0f921eac2bd837f1ac60e8427b84870035009e2b7802f0035007e013801b0002007c81e80370bb60a545a08ca1271e2d1201bc01b003e009c0598b48803f007c0a040278036000485587d30eae009c87c85df1bce02e486182a3000a) (ReplayFast.packedGroup 6 0x3e00380e90e66000c00681b7001e2cfc19b801f0fb2048c84c8e97026e171c02e400f8c82001c00681b70be2000c007810d0f521ce43d187eb00da3f8483d80ed00ce00bc03e81d901ca410496d82a529d20192007c10d0c82001c00681b700061ea43f5800d00ce428c008806e801b1a440788d5e800f01b40018007017202b40068733005e01c43d4874f11fa014a006c07f000e00bc001801500ea02b405c86410cf61d24007805f006a16d402f80350112003418d80231681005603a80ad017219043d4874f002a013402d962300c1005605687a90e9e23f4862803303ba2c22003c003024602c400380310bb201d46948019011e06dc2c18d2b17ca00540bc80b70c82429c89b8b0880631ccc0018007016200bc01887a90cf61d3c3a4800f288601c2007c0b10dc6022a003c00f0c821ccc04b8006801f02c400780318006048cade81b6801f003c74b8046801f000c3d4874f008a00bc47e8126800f006401881d3007a34ac08e80148007000c05a80ab00ea019c038880f0b9200bc0038517007a044c00791cf23f20e3c03693a1166201f201ec01901a6074ca1591f929ce107c3474007800602ac40780b5000e03d400c81d31a5600560688be4800f000c05580b500ea203c00795cd170247e41cb8d2b041a0dfc07b863b0c86001c3c18c830199003e01a802500fa01b402a81af00a5000e02980030322003c01e8677007e01fc720804300aa019c1ab80150e9e01bc3a080eb24164b1c11e8ddd00f9010e07895bc807f003c720806c8007000c08d80628023196c07595da8007003c01e86750b9219dc17a80a500fe018c07480f52056485c000806700ee01bc0018209041e179c0208390800703ac001810101fa0042001c0f500a2000c08581050021003e06785c90cee02cc06a806d00a6010c1a4803f0c9a28041088e9f001e547c0e1823d1bba1acc3a1873b01b65272021c043016500f601e8e4101ab041c059403d80a6033c2e4867700fe035417a834901b202cc03681af1402084474f951f001e070c11e8ddd0d661d0c3a480ed054a1cec3f9803d01b708b41188c4081b3193416a85c90cee036482086870a3e177c06d823d1bba1d0c39d82f904321704ad3932500dd036e32685370d0d036626987ea81ab033c06a80d90166010c01f40d980fa019c1d7803481ab01b403e880d1d2e018a067c0d5019e172c083800081ab17c405a40cf8be202d42e580010be20844007823d00a601b408c86b3008601f2066c07f036e039c984806e816f18945d4404384224a9201dc57701b601c2005c0430076000406c80250c7e40f45ca80d50076010c059800b015500ee09f8c61027e033402180d9251e00ec05b8445004a02bc1648f10819b04fc066403b827e00ec066ca370afe34a4067403b827e47c409f91eb0cfe036401d816f01b204fc2ec947d073247ac0798043273200640ac80cd08620574a1540cd819a0c1a06cc13f01b233bc40340d9a3d603cc22e91f1251e33bc1eb92cf0cae334408880d925b21092065c4f90a2e0cdc06f8fd30c52032a08ec06d014a048c090811d005e04a405980b500d6084453a852525fa547c123807d13f200d2094c05300da143c03f812101ea491490583f3047a072c3cc87970e921fc43158fbc8247047428680f50a1e13dc0298129024601fc01780710c824d7a094cb3f011219042ff81279d2e017a091c50f09ee048c092c07f00d600bc3208098824703d4286850f023a019c0fe87330bfe046a090c50d01ea145c033411d80a6043619b806c820702bc7f040459d2e011207cc0f90206043208dce9700f90466035806d056600ba005ce410015045600980f3091102561df809480730f4c01c411389a21442088c4d10a75000e2778002821b13cc001410b87f2000a082c1810005040e1fd8002820314c400140fd8a66000a07cc46b000503de236800281eb142400140f38a0e000a078c505000503ae2328002809f0874027404b85b6012a06ec47101b903964908b92801b13fc00640d381a6290206fd60b09b103760db84fb017b1efc001400780e200bc3a787eb000e01b402a90c4800f009400395cc815b02b405e40db840a00ba056c46f0159035e012805481ab01b40338de100c5007e5d48b3f1bc2007a068c1830005032e3f5868881930b5432683370f521f6484b952304aa1ce484c85230a4203b417c896f1f7d00060008bca80b3000402c4079800201e2062c001051501560008054817b000469840bb8002316205cc0010af902de00084bc816b000464340b3800214b2058c00110b1028e00080a2815f00040aa40ad8002597a055c0012c81029600088f4813f0004414409d800220ba04bc001120d025600084ce812700045eb409180022fea046c0011639022e0008af0811300045b3407f80022eba03ec001158d01c60008a7080df00045dc406d80022d2a035c0011799019e0008bc680c700044d040618002256202fc001155501760008ace80b7000454840578002295a029c001161d01360008a46808f00045504045800228d201fc00115c500de0008982806700044ba402f8002280a015c0011509009e0008a14804300044d7401f8002269a009c45f0005004615d8056800b03ac04540018002004c002802b0022007c1d78027005e05ac01082e31c3900be00980110002)) (q (ReplayFast.packedGroup 5 0x1405c80ad000602a4005835701121f6c2aa4009801a02d400280af001100360008003000a0b240578059021d00260038005017202b47f0806c80030004003c0032532013a000c0530002001c0028003001601b403780630f7600340338055118100060048005017602cc056800f000218fc001800b263e02440468099004d003e001813f02290026002806c800f001c004800500da02b405580010c7e4d7c00280b90006002c01380ad000218fc9af800500064c7c009813f191a0312004c0ab000a02e405680010c7e000c0058057005601843258de1212e18cc02d40078156001405c80ad000218fc003810300ad001e03580ad0c7e0014697806c800b05cc001c007004a000c18c8017000e002400194c327da085c01480a1001e532c2f88087023e01e2001c07d003200bc03f80530c9a003c0088009002a028c00082390e720b5417c821b00061ccc89b82fb02120bf43f59041038a4b6c2f085e30f621eb401d856b00e208e438d82ad040a4ab411d9211070e001200cc0070012003c2f8802510ea3494192801d05d6262c3958116802b001c00483250036511409b8363042a56d4053916500d20d82008c0ad000e0bcc0db400980fe001c00a94c32996047c10493ed24fe175c06e80110012006403985c504ce1f5a00cc00300ce01bc07384531f6e4762004c00724fe0022008c0730021005603e805300320824020864d000e49fc16a820f004a005431b82e305ce29841d985a50bbe4b6c3f6873b05f605240b840158bae003c104820f002a001c00180ff00de4edc031847501c602f4033401980fa001c00c804b003e177c2eb8011008202f4ad385a50c6e42a200fc019000e0bcc00a8003015a018ca96805280330054033801f036e001c00180532a5a006200fc007020e003c2f885df0906014c03780e30033511403140158c8201fa008c5df0b81003e035800f0022001c0128e41298621d417583bb0b5e1232008c06b0876001a007c325000d00269f68008800f01b40298007015a003a004c2d92482002464140079d2e014c036807d001e06dc19b8007026e365c0bc94390e821d3c08c8354801f001c0018124800f014c0088e97002200d4007800701d21ccc00180ad0176005404e931f00420c6c040870c802b001c0748733001e004405d8003015a116400a80971886024a00ac45902f61f7c3c386fd0fb21e4c01a80e90002093422a89030b4621c40e481a923b203841c3809b0d8a1e3404a4011800e03a400780110e66000c126807d015a11d401b809f01910046003800f01d21ccc0018c3d0022022402f810d0bfd0046001812300ce04dc0d981790195) (q (ReplayFast.packedGroup 3 0x3a74893867d0cfe0024005816529a223fc258918505d6256c2c5808306f5002e000865308820bb45a684ac801300040618ceb1d3a194c06380bf22320444075800911fe059417680f914c100261bb8a612019001e00080c70186001c557918901e20652003c0c31d2600d401283490ace001c0b2921f0016002480186f4801700d401283491ca9002601a80250692030441089aa800f01ec06180bf006a05c40b1802d172d001601a802506923c9a001c3290003000c0008dbb0002002403a80670006002c002851900dd0016000800900ea001c001800b00b24fe405486890fe61fc43ab87a701ae00040048075000e) (ReplayFast.packedGroup 2 0x10652000400193d30069000e00093d31436000c6318007000201240028444800f3c8401c8f22800b08fc00040038006001407d8006800b0004749800501de04dc8848085036100160028007a21238fa002c001000a02fc03d80070ca6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31844 : (runProg 6 (evenMask 217) (s31844,get4 s31844 0) p31844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h31 h38 h52 h63 h64 h76 h80 h84 h90 h93 h94 h102 h108 h115 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u51 := (R u115 Z2613 115)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u115 Z2544 115) 117) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31844 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4051 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,(R (R (R Z5145 u38 38) u84 84) u102 102),Z864,Z864⟩,⟨(R u7 Z1984 7),Z5821,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2910,(R Z7349 u108 108),Z2910,Z2910⟩⟩,⟨⟨(R Z190 u84 84),Z4345,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1129,Z5279,Z1129,Z1129⟩,⟨Z2162,Z6860,Z2162,Z2162⟩,⟨(R u126 Z3207 126),(R Z7513 u31 31),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z387,Z4567,Z387,Z387⟩,⟨Z1368,(R Z5530 u93 93),Z1368,Z1368⟩,⟨(R u62 Z2364 62),(R Z7002 u31 31),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3469,Z7712,Z3469,Z3469⟩⟩,⟨⟨Z629,Z4985,Z629,Z629⟩,⟨Z1715,Z5666,Z1715,Z1715⟩,⟨(R (R Z2607 u113 113) u122 122),(R (R Z7200 u52 52) u80 80),(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,⟨Z3707,(R (R Z7813 u52 52) u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4096,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u51 51),(R Z5176 u84 84),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R u71 Z2021 71),(R Z6716 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2929,Z7376,Z2929,Z2929⟩⟩,⟨⟨Z290,Z4421,Z290,Z290⟩,⟨(R u71 Z1175 71),(R Z5429 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2226,(R Z6897 u108 108),Z2226,Z2226⟩,⟨Z3322,(R (R Z7588 u28 28) u31 31),Z3322,Z3322⟩⟩,⟨⟨Z447,Z4650,Z447,Z447⟩,⟨Z1427,(R Z5560 u93 93),Z1427,Z1427⟩,⟨(R u63 Z2415 63),Z7048,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3517,(R (R Z7736 u28 28) u31 31),Z3517,Z3517⟩⟩,⟨⟨Z667,(R (R Z5010 u38 38) u102 102),Z667,Z667⟩,⟨Z1762,Z5696,Z1762,Z1762⟩,⟨(R u115 (R Z2662 u113 113) 115),(R Z7250 u28 28),(R u115 (R Z2662 u113 113) 115),(R u115 (R Z2662 u113 113) 115)⟩,⟨Z3757,(R (R Z7838 u52 52) u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4163 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1028,(R Z5228 u93 93),Z1028,Z1028⟩,⟨Z2075,(R Z6797 u31 31),Z2075,Z2075⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7437 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4484,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1223,(R (R Z5457 u38 38) u102 102),Z1223,Z1223⟩,⟨Z2248,Z6926,Z2248,Z2248⟩,⟨Z3372,(R Z7627 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u90 Z483 90),(R Z4914 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1520 62),(R (R Z5599 u38 38) u102 102),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2454,(R Z7097 u28 28),Z2454,Z2454⟩,⟨Z3591,(R (R Z7761 u28 28) u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5059 u84 84) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1819,(R (R Z5730 u38 38) u102 102),Z1819,Z1819⟩,⟨(R (R u117 (R Z2766 u113 113) 117) u125 125),(R Z7274 u108 108),(R (R u117 (R Z2766 u113 113) 117) u125 125),(R (R u117 (R Z2766 u113 113) 117) u125 125)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4227,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1100,Z5255,Z1100,Z1100⟩,⟨(R u121 Z2117 121),(R Z6837 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7464 u80 80) u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4527 u38 38) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),Z5497,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2323,(R Z6972 u28 28),Z2323,Z2323⟩,⟨Z3422,(R (R Z7688 u28 28) u31 31),Z3422,Z3422⟩⟩,⟨⟨Z535,Z4959,Z535,Z535⟩,⟨(R (R Z1653 u80 80) u94 94),Z5626,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z7148 u108 108),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3641,(R Z7788 u31 31),Z3641,Z3641⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5108 u84 84) u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1856,Z5768,Z1856,Z1856⟩,⟨(R u63 Z2833 63),(R Z7300 u80 80),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4067 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z895 90),(R Z5150 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u7 Z1992 7),Z5850,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2914,(R Z7355 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4362,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z5286,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6866,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7529 u28 28) u52 52),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4591,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,(R (R (R Z5535 u38 38) u93 93) u102 102),Z1379,Z1379⟩,⟨(R u126 Z2384 126),(R (R Z7007 u31 31) u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3475,(R Z7716 u52 52),Z3475,Z3475⟩⟩,⟨⟨Z647,Z4993,Z647,Z647⟩,⟨(R Z1734 u38 38),Z5673,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u115 Z2644 115),Z7233,(R u115 Z2644 115),(R u115 Z2644 115)⟩,⟨Z3716,Z7822,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4113,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u115 Z961 115),Z5209,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z2035,Z6743,Z2035,Z2035⟩,⟨(R u57 Z2940 57),Z7382,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4427 u38 38) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1191,Z5440,Z1191,Z1191⟩,⟨Z2233,Z6909,Z2233,Z2233⟩,⟨Z3328,(R Z7592 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4667,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5570 u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2428,(R Z7058 u28 28),Z2428,Z2428⟩,⟨Z3524,(R (R Z7740 u28 28) u31 31),Z3524,Z3524⟩⟩,⟨⟨Z677,Z5021,Z677,Z677⟩,⟨Z1787,(R (R Z5710 u38 38) u102 102),Z1787,Z1787⟩,⟨(R u115 Z2694 115),(R Z7257 u31 31),(R u115 Z2694 115),(R u115 Z2694 115)⟩,⟨Z3763,(R Z7845 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4182 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1062 117),Z5235,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2079 u102 102),(R Z6804 u52 52),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z3022 57),(R (R Z7450 u28 28) u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4502,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1230 u84 84),Z5465,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2256,(R Z6930 u52 52),Z2256,Z2256⟩,⟨Z3378,(R (R Z7643 u28 28) u31 31),Z3378,Z3378⟩⟩,⟨⟨Z493,(R Z4923 u93 93),Z493,Z493⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5605 u38 38) u102 102),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2459,Z7121,Z2459,Z2459⟩,⟨Z3596,(R (R Z7766 u28 28) u52 52),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z742 71),(R Z5064 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1825,(R (R Z5740 u38 38) u102 102),Z1825,Z1825⟩,⟨Z2772,(R Z7283 u108 108),Z2772,Z2772⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4315 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R (R Z5260 u38 38) u102 102),Z1105,Z1105⟩,⟨(R u121 Z2125 121),(R Z6843 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3115,(R (R Z7470 u80 80) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4532 u38 38) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1328 90),(R Z5511 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2336,(R Z6978 u108 108),Z2336,Z2336⟩,⟨Z3428,(R Z7694 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1659,Z5641,Z1659,Z1659⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z7163 u108 108),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3647,(R (R Z7793 u31 31) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R Z784 u12 12),(R Z5119 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1865 u108 108),Z5786,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u117 Z2854 117),(R Z7311 u31 31),(R u117 Z2854 117),(R u117 Z2854 117)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4080 u38 38) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z908 90),(R Z5158 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1997 7),Z6273,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2921,(R (R Z7360 u28 28) u52 52),Z2921,Z2921⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4377 u38 38) u93 93) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),Z5296,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,(R Z6876 u52 52),Z2189,Z2189⟩,⟨(R u126 Z3304 126),(R (R Z7537 u31 31) u52 52),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4599,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1389,(R Z5542 u93 93),Z1389,Z1389⟩,⟨(R Z2396 u102 102),(R Z7018 u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3500,(R Z7725 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z652,Z4999,Z652,Z652⟩,⟨Z1746,Z5680,Z1746,Z1746⟩,⟨(R u115 Z2648 115),Z7240,(R u115 Z2648 115),(R u115 Z2648 115)⟩,⟨Z3732,Z7826,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4135 u84 84) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,Z5216,Z976,Z976⟩,⟨(R Z2053 u38 38),(R Z6760 u108 108),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z2947 57),Z7391,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4439,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1199,Z5445,Z1199,Z1199⟩,⟨(R Z2238 u108 108),(R Z6915 u52 52),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3339,(R Z7596 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z473,Z4723,Z473,Z473⟩,⟨(R (R Z1471 u31 31) u61 61),Z5588,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2438,(R Z7069 u80 80),Z2438,Z2438⟩,⟨Z3533,(R Z7745 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5030,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1791 u51 51),(R (R Z5717 u38 38) u102 102),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u115 Z2700 115),(R Z7262 u31 31),(R u115 Z2700 115),(R u115 Z2700 115)⟩,⟨Z3811,(R (R Z7849 u52 52) u108 108),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4203,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,Z5239,Z1079,Z1079⟩,⟨Z2083,(R Z6814 u108 108),Z2083,Z2083⟩,⟨(R u121 (R u115 Z3046 115) 121),(R (R Z7455 u31 31) u80 80),(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4515 u38 38) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1234 u84 84),Z5474,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2295,(R (R Z6936 u28 28) u80 80),Z2295,Z2295⟩,⟨Z3385,(R Z7651 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z515 u12 12),Z4927,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5614,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2472,(R (R Z7133 u28 28) u108 108),Z2472,Z2472⟩,⟨Z3616,(R (R Z7772 u31 31) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z749 71),(R Z5071 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1833,Z5754,Z1833,Z1833⟩,⟨(R (R Z2795 u38 38) u53 53),(R Z7289 u108 108),(R (R Z2795 u38 38) u53 53),(R (R Z2795 u38 38) u53 53)⟩,Z3863⟩⟩,⟨⟨⟨Z141,(R (R Z4326 u38 38) u102 102),Z141,Z141⟩,⟨Z1115,(R (R Z5266 u38 38) u102 102),Z1115,Z1115⟩,⟨Z2136,(R Z6849 u31 31),Z2136,Z2136⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z7479 u80 80) u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4546 u38 38) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5519 u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2345 u125 125),(R (R Z6992 u28 28) u31 31),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3445,(R Z7698 u31 31),Z3445,Z3445⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),(R Z4973 u93 93),(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨(R u65 Z1689 65),(R (R Z5655 u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2566,Z7183,Z2566,Z2566⟩,⟨Z3663,Z7800,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5127 u38 38) u84 84) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1870 u108 108),Z5796,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2878,(R Z7334 u31 31),Z2878,Z2878⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4087,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R Z5166 u84 84),Z917,Z917⟩,⟨(R u71 Z2013 71),(R Z6497 u31 31),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2925,(R (R Z7368 u31 31) u52 52),Z2925,Z2925⟩⟩,⟨⟨(R Z269 u38 38),(R Z4392 u93 93),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1169 71),(R Z5419 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2197,Z6887,Z2197,Z2197⟩,⟨Z3317,(R Z7568 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z428 65),Z4623,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1421 90),(R Z5552 u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 Z2407 63),(R Z7029 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3508,(R Z7729 u108 108),Z3508,Z3508⟩⟩,⟨⟨Z657,(R (R Z5004 u38 38) u102 102),Z657,Z657⟩,⟨Z1758,Z5687,Z1758,Z1758⟩,⟨(R u115 Z2658 115),(R Z7246 u52 52),(R u115 Z2658 115),(R u115 Z2658 115)⟩,⟨Z3741,(R Z7830 u52 52),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4151 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5223 u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2062,(R Z6786 u80 80),Z2062,Z2062⟩,⟨(R u121 Z2963 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4463,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1210,Z5451,Z1210,Z1210⟩,⟨Z2243,Z6919,Z2243,Z2243⟩,⟨Z3353,Z7613,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z479 76),(R Z4908 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u62 Z1509 62),Z5592,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2450 u127 127),(R Z7077 u80 80),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3574,(R (R Z7752 u28 28) u52 52),Z3574,Z3574⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5044,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u115 Z1805 115),(R (R Z5723 u38 38) u102 102),(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨Z2709,Z7269,Z2709,Z2709⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4212 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,(R (R Z5247 u38 38) u102 102),Z1095,Z1095⟩,⟨(R u57 Z2095 57),Z6831,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u115 Z3059 115) 121),(R (R (R Z7459 u31 31) u52 52) u80 80),(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4523 u38 38) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5485,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2318 u61 61),(R (R Z6942 u80 80) u108 108),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3412,(R Z7671 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z523 76),Z4935,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5619,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2480 u64 64),(R Z7140 u31 31),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3620,(R (R Z7778 u31 31) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z768,(R Z5096 u84 84),Z768,Z768⟩,⟨Z1848,Z5761,Z1848,Z1848⟩,⟨(R u126 Z2809 126),(R Z7295 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3873⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4335,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1124 u94 94),Z5274,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2154,(R Z6855 u31 31),Z2154,Z2154⟩,⟨(R u62 Z3193 62),(R Z7497 u108 108),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4556,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5524 u93 93),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u62 Z2351 62),(R Z6996 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3452,(R Z7704 u31 31),Z3452,Z3452⟩⟩,⟨⟨Z599,(R (R Z4980 u38 38) u102 102),Z599,Z599⟩,⟨(R u65 Z1700 65),(R (R Z5661 u38 38) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2584 u52 52),(R (R Z7193 u31 31) u80 80),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3691,(R Z7808 u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5139 u38 38) u84 84) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1911 117),Z5805,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2899 u52 52) u64 64),Z7340,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4055,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z868,(R (R (R Z5146 u38 38) u84 84) u102 102),Z868,Z868⟩,⟨(R u7 Z1986 7),Z5825,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2911,Z7350,Z2911,Z2911⟩⟩,⟨⟨Z194,Z4347,Z194,Z194⟩,⟨(R u7 Z1132 7),Z5282,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,(R Z6861 u52 52),Z2171,Z2171⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7518 u108 108),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4582,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1369,(R (R (R Z5532 u38 38) u93 93) u102 102),Z1369,Z1369⟩,⟨(R u62 Z2367 62),(R Z7003 u31 31),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3470,Z7713,Z3470,Z3470⟩⟩,⟨⟨Z632,Z4989,Z632,Z632⟩,⟨Z1720,Z5669,Z1720,Z1720⟩,⟨(R (R Z2608 u113 113) u122 122),(R Z7201 u80 80),(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,⟨Z3708,(R Z7814 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z941 u51 51),(R Z5180 u84 84),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R u71 Z2022 71),Z6732,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2930,Z7377,Z2930,Z2930⟩⟩,⟨⟨Z294,Z4423,Z294,Z294⟩,⟨Z1182,(R (R Z5432 u38 38) u102 102),Z1182,Z1182⟩,⟨Z2228,(R Z6902 u80 80),Z2228,Z2228⟩,⟨Z3323,(R Z7589 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z458,Z4651,Z458,Z458⟩,⟨(R u76 Z1430 76),(R Z5563 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 Z2417 63),Z7052,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3519,(R (R (R Z7737 u28 28) u31 31) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z673,Z5013,Z673,Z673⟩,⟨(R Z1763 u102 102),Z5705,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u115 (R Z2663 u113 113) 115),(R Z7251 u28 28),(R u115 (R Z2663 u113 113) 115),(R u115 (R Z2663 u113 113) 115)⟩,⟨Z3759,(R Z7839 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4167 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u53 53),(R Z5229 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2076,Z6799,Z2076,Z2076⟩,⟨Z3018,(R (R Z7440 u80 80) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z320 71),Z4485,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1224,(R (R Z5458 u38 38) u102 102),Z1224,Z1224⟩,⟨Z2250,Z6927,Z2250,Z2250⟩,⟨Z3373,(R Z7633 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z484,(R Z4915 u84 84),Z484,Z484⟩,⟨Z1584,(R (R Z5600 u38 38) u102 102),Z1584,Z1584⟩,⟨Z2455,Z7102,Z2455,Z2455⟩,⟨Z3593,(R (R Z7763 u28 28) u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z716 7),(R Z5060 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,(R (R Z5732 u38 38) u102 102),Z1820,Z1820⟩,⟨(R (R u117 (R Z2767 u113 113) 117) u125 125),Z7275,(R (R u117 (R Z2767 u113 113) 117) u125 125),(R (R u117 (R Z2767 u113 113) 117) u125 125)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4231,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1101,Z5256,Z1101,Z1101⟩,⟨(R u121 Z2119 121),(R (R Z6839 u28 28) u31 31),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7465 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4528 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1316 90),Z5506,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2330,(R Z6973 u31 31),Z2330,Z2330⟩,⟨Z3424,(R Z7689 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z545,Z4960,Z545,Z545⟩,⟨(R (R Z1655 u80 80) u94 94),Z5629,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R Z2503 u80 80) u108 108),Z7153,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3642,(R (R Z7789 u31 31) u52 52),Z3642,Z3642⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5109 u84 84) u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1857,Z5771,Z1857,Z1857⟩,⟨(R u63 Z2834 63),(R Z7302 u80 80),(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4071,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z897,(R Z5151 u84 84),Z897,Z897⟩,⟨(R u7 Z1993 7),Z5860,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2916,(R Z7356 u28 28),Z2916,Z2916⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4371 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z5289,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6867 u52 52),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u126 Z3301 126),(R Z7531 u31 31),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4594,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1384,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1384,Z1384⟩,⟨(R u126 Z2386 126),Z7009,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3489,Z7717,Z3489,Z3489⟩⟩,⟨⟨(R Z649 u93 93),Z4994,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1735 u38 38),Z5674,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u115 Z2645 115),Z7237,(R u115 Z2645 115),(R u115 Z2645 115)⟩,⟨Z3725,(R Z7823 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4114,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),Z5210,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2047,(R Z6744 u108 108),Z2047,Z2047⟩,⟨(R u57 Z2941 57),(R Z7388 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4428 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1193,Z5441,Z1193,Z1193⟩,⟨Z2234,Z6910,Z2234,Z2234⟩,⟨Z3333,(R (R Z7593 u28 28) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4686,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u76 Z1439 76),(R Z5575 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2431,(R Z7059 u31 31),Z2431,Z2431⟩,⟨Z3525,(R Z7741 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z683,Z5022,Z683,Z683⟩,⟨(R Z1788 u51 51),(R (R Z5711 u38 38) u102 102),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u115 Z2695 115),(R Z7258 u31 31),(R u115 Z2695 115),(R u115 Z2695 115)⟩,⟨Z3776,(R Z7846 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4183 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1070 u93 93),(R (R Z5236 u38 38) u102 102),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2080 u102 102),(R Z6808 u28 28),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R (R Z7451 u28 28) u52 52) u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4506,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1231 u84 84),Z5466,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2259,Z6931,Z2259,Z2259⟩,⟨Z3380,(R Z7645 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z509,Z4924,Z509,Z509⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5606 u38 38) u102 102),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2461,(R Z7124 u108 108),Z2461,Z2461⟩,⟨Z3613,(R Z7767 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z745 71),(R Z5065 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1827,(R (R Z5741 u38 38) u102 102),Z1827,Z1827⟩,⟨(R u62 Z2783 62),Z7284,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4319,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R (R Z5261 u38 38) u102 102),Z1108,Z1108⟩,⟨(R u121 Z2126 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7471 u80 80),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4541 u38 38) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5513 u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2339,(R Z6983 u31 31),Z2339,Z2339⟩,⟨Z3430,(R (R Z7695 u28 28) u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z586 76),(R Z4969 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u1 Z1663 1),Z5650,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2515 57),(R Z7165 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3649,(R (R Z7794 u31 31) u52 52),Z3649,Z3649⟩⟩,⟨⟨Z811,(R Z5120 u84 84),Z811,Z811⟩,⟨(R Z1866 u108 108),Z5790,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u117 Z2855 117),(R Z7322 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4083,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R Z5159 u84 84),Z909,Z909⟩,⟨(R u71 Z2007 71),Z6281,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2922,(R Z7364 u31 31),Z2922,Z2922⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4379 u38 38) u93 93) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),Z5300,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2191,(R Z6878 u108 108),Z2191,Z2191⟩,⟨(R u126 Z3305 126),Z7547,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4610,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1390,(R Z5544 u93 93),Z1390,Z1390⟩,⟨Z2401,(R Z7020 u52 52),Z2401,Z2401⟩,⟨Z3501,Z7726,Z3501,Z3501⟩⟩,⟨⟨Z653,Z5000,Z653,Z653⟩,⟨Z1752,Z5681,Z1752,Z1752⟩,⟨(R u115 Z2649 115),Z7241,(R u115 Z2649 115),(R u115 Z2649 115)⟩,⟨Z3733,(R Z7827 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4142 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,Z5219,Z982,Z982⟩,⟨(R Z2054 u38 38),(R Z6764 u80 80),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7393 u52 52) u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z4440,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1200,Z5446,Z1200,Z1200⟩,⟨(R Z2239 u108 108),Z6916,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3341,(R (R Z7601 u31 31) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u90 Z476 90),(R Z4904 u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1472 u61 61),Z5589,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2440,(R (R Z7072 u28 28) u80 80),Z2440,Z2440⟩,⟨Z3545,(R (R Z7746 u28 28) u52 52),Z3545,Z3545⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5034,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u115 Z1794 115),(R (R Z5718 u38 38) u102 102),(R u115 Z1794 115),(R u115 Z1794 115)⟩,⟨Z2703,(R (R Z7263 u31 31) u52 52),Z2703,Z2703⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4208,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1080,Z5240,Z1080,Z1080⟩,⟨(R u57 Z2086 57),(R Z6816 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),(R (R Z7456 u31 31) u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4516 u38 38) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,Z5475,Z1235,Z1235⟩,⟨Z2308,(R (R Z6937 u31 31) u80 80),Z2308,Z2308⟩,⟨Z3386,Z7660,Z3386,Z3386⟩⟩,⟨⟨(R Z518 u12 12),Z4929,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1606,Z5615,Z1606,Z1606⟩,⟨(R Z2475 u64 64),(R (R Z7135 u28 28) u52 52),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3617,(R Z7773 u31 31),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z751 71),(R Z5089 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1836,Z5755,Z1836,Z1836⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7291,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z3864⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4327 u38 38) u102 102),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1118,Z5268,Z1118,Z1118⟩,⟨Z2147,(R Z6851 u31 31),Z2147,Z2147⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7480 u80 80),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4547 u38 38) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R Z5521 u38 38) u93 93) u102 102),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2346 u125 125),(R Z6993 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3446,(R Z7700 u31 31),Z3446,Z3446⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4976 u93 93),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u65 Z1692 65),(R (R Z5656 u38 38) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2579,(R Z7186 u52 52),Z2579,Z2579⟩,⟨Z3670,(R Z7801 u52 52),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z840 65),(R Z5131 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z5799,Z1871,Z1871⟩,⟨Z2881,Z7336,Z2881,Z2881⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4091,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z919,(R Z5169 u84 84),Z919,Z919⟩,⟨(R u71 Z2016 71),(R Z6577 u31 31),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2926,Z7370,Z2926,Z2926⟩⟩,⟨⟨(R Z270 u38 38),(R Z4399 u93 93),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1171 71),(R (R (R Z5420 u38 38) u93 93) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2198,Z6888,Z2198,Z2198⟩,⟨Z3318,(R Z7578 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z430 65),Z4627,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5553 u93 93),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u63 Z2409 63),(R Z7031 u108 108),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3509,(R (R Z7733 u28 28) u31 31),Z3509,Z3509⟩⟩,⟨⟨Z658,(R (R Z5005 u38 38) u102 102),Z658,Z658⟩,⟨(R Z1759 u102 102),Z5690,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u115 Z2659 115),Z7247,(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3752,Z7834,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4154 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5224 u38 38) u93 93) u102 102),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2064,(R Z6788 u80 80),Z2064,Z2064⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R Z7414 u31 31) u80 80),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4471 u38 38) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1212,Z5452,Z1212,Z1212⟩,⟨Z2244,Z6920,Z2244,Z2244⟩,⟨Z3355,(R Z7614 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u62 Z1510 62),Z5595,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2451 u127 127),(R (R Z7078 u80 80) u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3575,(R Z7753 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z705,Z5045,Z705,Z705⟩,⟨(R u115 Z1808 115),(R (R Z5725 u38 38) u102 102),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R Z2718 u84 84),Z7271,(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4219,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1097,Z5248,Z1097,Z1097⟩,⟨(R u57 Z2099 57),Z6832,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3060 121),(R (R Z7460 u31 31) u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4524 u38 38) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5488,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2319 u61 61),(R Z6943 u80 80),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3413,Z7672,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z525 76),(R Z4952 u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1637,Z5622,Z1637,Z1637⟩,⟨Z2482,(R (R Z7143 u31 31) u52 52),Z2482,Z2482⟩,⟨Z3632,(R Z7779 u31 31),Z3632,Z3632⟩⟩,⟨⟨Z772,(R Z5100 u84 84),Z772,Z772⟩,⟨Z1850,Z5762,Z1850,Z1850⟩,⟨(R u126 Z2813 126),(R Z7296 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3874⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4339,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1126 u94 94),Z5275,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2157,Z6856,Z2157,Z2157⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7499 u52 52),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4558,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5525 u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u62 Z2354 62),(R (R Z6997 u28 28) u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3455,Z7705,Z3455,Z3455⟩⟩,⟨⟨Z609,Z4981,Z609,Z609⟩,⟨(R u65 Z1703 65),Z5663,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2586 u52 52),(R Z7194 u80 80),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3692,(R Z7810 u52 52),Z3692,Z3692⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1914 117),Z5814,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7341 u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4056,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z877,(R Z5148 u84 84),Z877,Z877⟩,⟨(R u7 Z1987 7),Z5826,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2912,(R Z7351 u52 52),Z2912,Z2912⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4348,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),Z5283,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,Z6864,Z2180,Z2180⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7520 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4583,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,(R (R (R Z5533 u38 38) u93 93) u102 102),Z1372,Z1372⟩,⟨(R u126 Z2377 126),(R (R Z7005 u31 31) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3471,(R Z7714 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z638,(R (R Z4991 u38 38) u102 102),Z638,Z638⟩,⟨Z1726,Z5670,Z1726,Z1726⟩,⟨(R (R Z2610 u113 113) u122 122),(R Z7217 u28 28),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,⟨Z3710,Z7818,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4110,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z943 u51 51),(R Z5190 u84 84),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u71 Z2023 71),(R Z6733 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2936 57),Z7378,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4424,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1187,Z5434,Z1187,Z1187⟩,⟨Z2230,Z6906,Z2230,Z2230⟩,⟨Z3324,(R Z7590 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4663,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5564 u93 93),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u63 Z2418 63),Z7054,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3521,(R (R Z7738 u28 28) u31 31),Z3521,Z3521⟩⟩,⟨⟨Z675,Z5015,Z675,Z675⟩,⟨(R Z1764 u102 102),(R (R Z5708 u38 38) u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u115 (R Z2665 u113 113) 115),(R (R Z7253 u28 28) u108 108),(R u115 (R Z2665 u113 113) 115),(R u115 (R Z2665 u113 113) 115)⟩,⟨Z3760,(R Z7843 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4168 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1053 117),(R Z5232 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2077 u102 102),Z6801,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7443 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4486,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1228,(R (R Z5461 u38 38) u102 102),Z1228,Z1228⟩,⟨Z2253,(R Z6928 u108 108),Z2253,Z2253⟩,⟨Z3375,Z7636,Z3375,Z3375⟩⟩,⟨⟨(R u90 Z485 90),(R Z4919 u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1585,(R (R Z5601 u38 38) u102 102),Z1585,Z1585⟩,⟨Z2456,Z7111,Z2456,Z2456⟩,⟨Z3594,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1822,(R (R Z5735 u38 38) u102 102),Z1822,Z1822⟩,⟨(R (R u117 (R Z2770 u113 113) 117) u125 125),Z7277,(R (R u117 (R Z2770 u113 113) 117) u125 125),(R (R u117 (R Z2770 u113 113) 117) u125 125)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4244,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1102,(R (R Z5258 u38 38) u102 102),Z1102,Z1102⟩,⟨(R u121 Z2121 121),(R Z6840 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7466 u52 52) u80 80),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4529 u38 38) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1317 90),(R Z5509 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2332,Z6975,Z2332,Z2332⟩,⟨Z3425,(R Z7690 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z574 76),(R Z4966 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5632,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2504 u80 80),(R Z7154 u108 108),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3644,(R (R Z7791 u31 31) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5113 u84 84) u93 93),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1860,Z5772,Z1860,Z1860⟩,⟨(R (R Z2848 u51 51) u53 53),(R (R Z7303 u80 80) u108 108),(R (R Z2848 u51 51) u53 53),(R (R Z2848 u51 51) u53 53)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4072,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z899 90),(R Z5155 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1995 7),Z6001,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2917,(R (R Z7358 u28 28) u108 108),Z2917,Z2917⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4374 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),Z5292,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2187 u122 122),(R Z6874 u108 108),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3302 126),(R Z7534 u31 31),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4595,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1385,(R (R (R Z5539 u38 38) u93 93) u102 102),Z1385,Z1385⟩,⟨(R u126 Z2390 126),(R Z7014 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3495,(R Z7721 u52 52),Z3495,Z3495⟩⟩,⟨⟨(R Z650 u93 93),Z4995,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1740,Z5677,Z1740,Z1740⟩,⟨(R u115 Z2646 115),(R Z7238 u28 28),(R u115 Z2646 115),(R u115 Z2646 115)⟩,⟨Z3727,Z7824,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4115,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,(R (R Z5211 u38 38) u102 102),Z971,Z971⟩,⟨Z2048,(R Z6755 u31 31),Z2048,Z2048⟩,⟨(R u57 Z2945 57),Z7389,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4434,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1195,(R (R Z5443 u38 38) u102 102),Z1195,Z1195⟩,⟨(R Z2236 u108 108),Z6912,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3335,(R Z7594 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z470 76),Z4687,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5584 u93 93),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2432,(R Z7064 u108 108),Z2432,Z2432⟩,⟨Z3528,(R Z7743 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z687,Z5023,Z687,Z687⟩,⟨(R Z1789 u51 51),(R (R Z5714 u38 38) u102 102),(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨(R u115 Z2697 115),(R Z7260 u31 31),(R u115 Z2697 115),(R u115 Z2697 115)⟩,⟨Z3778,Z7847,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4195,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,Z5237,Z1076,Z1076⟩,⟨Z2081,Z6811,Z2081,Z2081⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7453 u31 31) u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z326 71),Z4508,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1232,Z5467,Z1232,Z1232⟩,⟨(R Z2264 u12 12),(R Z6932 u80 80),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3382,(R (R Z7648 u28 28) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z512,Z4925,Z512,Z512⟩,⟨(R (R Z1603 u93 93) u127 127),Z5608,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2463,(R (R Z7128 u28 28) u31 31),Z2463,Z2463⟩,⟨Z3614,(R Z7769 u31 31),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z746 71),(R Z5066 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1829,(R (R Z5750 u38 38) u102 102),Z1829,Z1829⟩,⟨(R u62 Z2787 62),Z7286,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4320,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1109,(R (R Z5262 u38 38) u102 102),Z1109,Z1109⟩,⟨(R u121 Z2128 121),(R (R Z6846 u28 28) u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3119 u122 122),(R Z7473 u80 80),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4542 u38 38) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5514 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2342 u125 125),Z6985,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3441,(R Z7696 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4971 u93 93),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u1 Z1666 1),(R (R Z5653 u38 38) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2516 57),(R Z7178 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3651,Z7798,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z814 1),(R Z5121 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1868 u108 108),Z5793,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u117 (R u115 Z2863 115) 117),(R Z7323 u31 31),(R u117 (R u115 Z2863 115) 117),(R u117 (R u115 Z2863 115) 117)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4084,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 Z910 90),(R Z5163 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u71 Z2010 71),(R Z6409 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2923,(R Z7365 u31 31),Z2923,Z2923⟩⟩,⟨⟨Z247,(R (R (R Z4380 u38 38) u93 93) u102 102),Z247,Z247⟩,⟨(R u71 Z1165 71),Z5301,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2194,(R (R Z6879 u52 52) u108 108),Z2194,Z2194⟩,⟨(R u126 Z3306 126),(R Z7548 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4611,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,(R Z5545 u93 93),Z1391,Z1391⟩,⟨Z2402,Z7021,Z2402,Z2402⟩,⟨Z3505,(R Z7727 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z654,(R (R Z5002 u38 38) u102 102),Z654,Z654⟩,⟨Z1753,Z5684,Z1753,Z1753⟩,⟨(R u115 Z2656 115),(R Z7244 u108 108),(R u115 Z2656 115),(R u115 Z2656 115)⟩,⟨Z3735,(R (R Z7828 u52 52) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4146 u38 38) u84 84) u102 102),Z35,Z35⟩,⟨(R Z991 u28 28),Z5220,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z2055,(R Z6770 u31 31),Z2055,Z2055⟩,⟨(R u121 Z2956 121),Z7396,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4443,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1203,Z5447,Z1203,Z1203⟩,⟨(R Z2240 u108 108),(R Z6917 u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3351,(R (R Z7603 u31 31) u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z477 76),(R Z4906 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5590,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R Z2448 u127 127),(R (R Z7073 u31 31) u80 80),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3550,(R Z7749 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5036,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u115 Z1797 115),(R (R Z5719 u38 38) u102 102),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨Z2704,(R Z7264 u31 31),Z2704,Z2704⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4209 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,Z5241,Z1082,Z1082⟩,⟨(R u57 Z2089 57),(R Z6829 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),(R (R (R Z7457 u31 31) u80 80) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4518 u38 38) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),Z5479,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,(R Z6939 u80 80),Z2310,Z2310⟩,⟨Z3388,Z7668,Z3388,Z3388⟩⟩,⟨⟨Z519,Z4931,Z519,Z519⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5617,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R Z2477 u64 64),(R Z7137 u31 31),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3618,(R (R Z7774 u31 31) u52 52),Z3618,Z3618⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5091 u38 38) u84 84) u102 102),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1845,Z5758,Z1845,Z1845⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7293 u80 80),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3866⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4328 u38 38) u102 102),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1121,Z5270,Z1121,Z1121⟩,⟨Z2149,(R (R Z6852 u31 31) u108 108),Z2149,Z2149⟩,⟨(R u62 Z3191 62),(R Z7482 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4548 u38 38) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R Z5522 u93 93),Z1341,Z1341⟩,⟨(R Z2347 u125 125),(R Z6994 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3449,(R (R Z7701 u31 31) u108 108),Z3449,Z3449⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),(R Z4977 u93 93),(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨(R u65 Z1694 65),(R (R Z5657 u38 38) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2581 u52 52),Z7187,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3689,Z7802,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z843 65),(R Z5136 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1894 u38 38) u53 53),Z5800,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨Z2882,Z7338,Z2882,Z2882⟩,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4092,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,(R Z5170 u84 84),Z922,Z922⟩,⟨(R u71 Z2018 71),Z6713,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2927,Z7372,Z2927,Z2927⟩⟩,⟨⟨(R Z271 u38 38),(R Z4411 u93 93),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u71 Z1172 71),(R Z5423 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,(R Z6891 u28 28),Z2207,Z2207⟩,⟨Z3319,(R Z7584 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z431 65),Z4639,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1424 90),(R Z5557 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 Z2411 63),(R (R Z7032 u52 52) u108 108),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3512,(R (R Z7734 u28 28) u31 31),Z3512,Z3512⟩⟩,⟨⟨Z663,(R (R Z5006 u38 38) u102 102),Z663,Z663⟩,⟨(R Z1760 u102 102),Z5691,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u115 (R Z2660 u113 113) 115),(R (R Z7248 u28 28) u31 31),(R u115 (R Z2660 u113 113) 115),(R u115 (R Z2660 u113 113) 115)⟩,⟨Z3754,(R Z7835 u52 52),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4159 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R Z5225 u93 93),Z1023,Z1023⟩,⟨Z2073,(R (R Z6789 u80 80) u108 108),Z2073,Z2073⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7418 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4472 u38 38) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1217,(R (R Z5454 u38 38) u102 102),Z1217,Z1217⟩,⟨Z2245,(R Z6922 u28 28),Z2245,Z2245⟩,⟨Z3357,Z7615,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z481 76),(R Z4911 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u62 Z1515 62),Z5596,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2452 u127 127),(R Z7086 u31 31),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3579,(R (R Z7757 u28 28) u52 52),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z707 7),Z5054,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1813,(R (R Z5726 u38 38) u102 102),Z1813,Z1813⟩,⟨(R u117 Z2755 117),Z7272,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3830⟩⟩,⟨⟨⟨Z87,Z4223,Z87,Z87⟩,⟨Z1098,Z5251,Z1098,Z1098⟩,⟨(R u121 Z2112 121),Z6834,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3071,(R Z7461 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z334,(R (R Z4525 u38 38) u102 102),Z334,Z334⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5492,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2320 u61 61),(R Z6955 u108 108),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3415,(R Z7678 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z526 76),Z4954,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1639,Z5623,Z1639,Z1639⟩,⟨Z2488,Z7145,Z2488,Z2488⟩,⟨Z3633,(R (R Z7780 u31 31) u52 52),Z3633,Z3633⟩⟩,⟨⟨Z774,(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),Z774,Z774⟩,⟨Z1851,Z5765,Z1851,Z1851⟩,⟨(R u126 Z2816 126),(R (R Z7297 u28 28) u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4343,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1127 u94 94),Z5277,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2159,Z6858,Z2159,Z2159⟩,⟨(R u126 Z3201 126),(R Z7508 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4562,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1365 u28 28),(R Z5526 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2358 62),(R Z6998 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3456,Z7707,Z3456,Z3456⟩⟩,⟨⟨Z620,Z4983,Z620,Z620⟩,⟨(R Z1706 u113 113),Z5664,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2598,(R Z7195 u80 80),Z2598,Z2598⟩,⟨Z3694,Z7811,Z3694,Z3694⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1919 u102 102),Z5817,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2904 u52 52) u64 64),Z7346,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4064,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z887,(R Z5149 u84 84),Z887,Z887⟩,⟨(R u7 Z1990 7),Z5841,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2913,(R (R Z7353 u28 28) u31 31),Z2913,Z2913⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4359,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),Z5285,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6865 u108 108),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z7522 u28 28) u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4584,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1378,(R (R (R Z5534 u38 38) u93 93) u102 102),Z1378,Z1378⟩,⟨(R u126 Z2380 126),(R Z7006 u31 31),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3472,Z7715,Z3472,Z3472⟩⟩,⟨⟨(R Z646 u93 93),Z4992,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1732,Z5672,Z1732,Z1732⟩,⟨(R (R Z2611 u113 113) u122 122),(R Z7218 u31 31),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,⟨Z3713,Z7820,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4111,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u115 Z958 115),(R Z5208 u93 93),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z2030,Z6741,Z2030,Z2030⟩,⟨(R u57 Z2939 57),(R Z7381 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4426 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1189,Z5437,Z1189,Z1189⟩,⟨Z2232,(R Z6908 u31 31),Z2232,Z2232⟩,⟨Z3326,(R Z7591 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z462 u12 12),Z4666,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u90 Z1433 90),(R Z5566 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2423,Z7055,Z2423,Z2423⟩,⟨Z3522,(R (R (R Z7739 u28 28) u31 31) u52 52),Z3522,Z3522⟩⟩,⟨⟨Z676,Z5019,Z676,Z676⟩,⟨Z1765,(R (R Z5709 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u115 Z2693 115),(R (R Z7255 u28 28) u52 52),(R u115 Z2693 115),(R u115 Z2693 115)⟩,⟨Z3762,(R (R Z7844 u52 52) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4178 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u117 Z1056 117),(R Z5233 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2078 u102 102),(R Z6802 u108 108),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3021 57),(R (R (R Z7444 u28 28) u31 31) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4488,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),(R (R Z5462 u38 38) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2254,Z6929,Z2254,Z2254⟩,⟨Z3376,(R Z7639 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u90 Z486 90),Z4922,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1600 u93 93),(R (R Z5602 u38 38) u102 102),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2458,(R Z7119 u31 31),Z2458,Z2458⟩,⟨Z3595,(R (R Z7765 u28 28) u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z723 7),(R Z5063 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,(R (R Z5736 u38 38) u102 102),Z1823,Z1823⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),Z7280,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4247,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R (R Z5259 u38 38) u102 102),Z1103,Z1103⟩,⟨(R u121 Z2123 121),(R Z6841 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3104,(R Z7469 u80 80),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4531 u38 38) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1322 90),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2334,Z6976,Z2334,Z2334⟩,⟨Z3427,(R (R Z7693 u28 28) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z575 76),(R Z4967 u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5636,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R Z2505 u80 80) u108 108),Z7157,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3645,(R (R (R Z7792 u31 31) u52 52) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5116 u38 38) u84 84) u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1863,Z5777,Z1863,Z1863⟩,⟨(R u117 (R u115 Z2852 115) 117),(R Z7306 u80 80),(R u117 (R u115 Z2852 115) 117),(R u117 (R u115 Z2852 115) 117)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4076,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 Z907 90),(R Z5157 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1996 7),Z6037,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2920,(R Z7359 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4376 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),Z5295,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6875,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u126 Z3303 126),(R (R Z7535 u31 31) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4596,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1386,Z1386⟩,⟨(R u126 Z2393 126),Z7017,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3498,(R Z7723 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z651 u93 93),Z4996,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1741,Z5678,Z1741,Z1741⟩,⟨(R u115 Z2647 115),(R Z7239 u31 31),(R u115 Z2647 115),(R u115 Z2647 115)⟩,⟨Z3729,(R Z7825 u52 52),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4116,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,Z5214,Z973,Z973⟩,⟨(R Z2052 u38 38),Z6757,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2946 57),(R Z7390 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4435,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1197,Z5444,Z1197,Z1197⟩,⟨(R Z2237 u108 108),Z6914,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3337,(R (R Z7595 u28 28) u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u90 Z472 90),Z4722,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z5587 u38 38) u102 102),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2434,(R Z7068 u80 80),Z2434,Z2434⟩,⟨Z3531,(R (R Z7744 u28 28) u108 108),Z3531,Z3531⟩⟩,⟨⟨Z696,Z5027,Z696,Z696⟩,⟨(R Z1790 u51 51),(R (R Z5715 u38 38) u102 102),(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u115 Z2698 115),(R (R Z7261 u31 31) u108 108),(R u115 Z2698 115),(R u115 Z2698 115)⟩,⟨Z3780,(R Z7848 u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4199 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,Z5238,Z1077,Z1077⟩,⟨(R Z2082 u102 102),Z6813,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z3034 57),(R (R Z7454 u31 31) u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4514 u38 38) u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1233 u84 84),Z5471,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2267 u12 12),(R Z6933 u80 80),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3384,(R (R Z7650 u28 28) u52 52),Z3384,Z3384⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4926 u38 38) u102 102),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1604 u127 127),Z5610,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2467,(R Z7132 u28 28),Z2467,Z2467⟩,⟨Z3615,(R Z7771 u31 31),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z748 71),(R Z5067 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,Z5753,Z1831,Z1831⟩,⟨(R u62 Z2790 62),(R Z7287 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4322,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R (R Z5265 u38 38) u102 102),Z1114,Z1114⟩,⟨Z2131,(R Z6848 u31 31),Z2131,Z2131⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7478 u80 80),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4543 u38 38) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5515 u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2344 u125 125),(R Z6988 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3443,(R Z7697 u31 31),Z3443,Z3443⟩⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),(R Z4972 u93 93),(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨(R u1 Z1672 1),(R (R Z5654 u38 38) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R Z7179 u31 31),Z2560,Z2560⟩,⟨Z3661,(R Z7799 u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z817 1),(R Z5125 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1869 u108 108),Z5794,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u117 (R u115 Z2864 115) 117),(R Z7333 u28 28),(R u117 (R u115 Z2864 115) 117),(R u117 (R u115 Z2864 115) 117)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4086,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R Z5165 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2012 71),(R Z6493 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2924,(R Z7367 u31 31),Z2924,Z2924⟩⟩,⟨⟨Z268,(R Z4391 u93 93),Z268,Z268⟩,⟨(R u71 Z1167 71),Z5310,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,(R Z6881 u52 52),Z2196,Z2196⟩,⟨(R Z3315 u127 127),(R Z7557 u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4614,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R Z5549 u93 93),Z1393,Z1393⟩,⟨(R u63 Z2404 63),Z7028,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3506,(R (R Z7728 u52 52) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z656,(R (R Z5003 u38 38) u102 102),Z656,Z656⟩,⟨Z1754,Z5685,Z1754,Z1754⟩,⟨(R u115 Z2657 115),Z7245,(R u115 Z2657 115),(R u115 Z2657 115)⟩,⟨Z3739,(R Z7829 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4147 u38 38) u84 84) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5222 u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2061,(R (R Z6784 u31 31) u80 80),Z2061,Z2061⟩,⟨(R u121 Z2957 121),(R (R Z7402 u31 31) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4459,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1205,Z5448,Z1205,Z1205⟩,⟨Z2241,Z6918,Z2241,Z2241⟩,⟨Z3352,(R Z7608 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z4907 u84 84) u93 93),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u62 Z1504 62),Z5591,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2449,(R Z7075 u80 80),Z2449,Z2449⟩,⟨Z3572,(R (R Z7750 u28 28) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R Z703 u94 94),Z5040,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u115 Z1799 115),(R (R Z5722 u38 38) u102 102),(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨Z2706,Z7267,Z2706,Z2706⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4211 u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,Z5245,Z1088,Z1088⟩,⟨(R u57 Z2091 57),(R Z6830 u31 31),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 (R u115 Z3058 115) 121),(R (R Z7458 u31 31) u80 80),(R u121 (R u115 Z3058 115) 121),(R u121 (R u115 Z3058 115) 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4519 u38 38) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1251 57),Z5482,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2316 u61 61),(R Z6941 u80 80),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3390,(R Z7669 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z522 76),Z4934,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5618,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R Z2479 u64 64),(R Z7139 u31 31),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3619,(R Z7777 u31 31),Z3619,Z3619⟩⟩,⟨⟨Z761,(R Z5094 u84 84),Z761,Z761⟩,⟨Z1847,Z5759,Z1847,Z1847⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7294 u80 80),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3868⟩⟩,⟨⟨⟨Z164,Z4332,Z164,Z164⟩,⟨(R Z1123 u94 94),Z5271,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2151,(R (R Z6854 u31 31) u52 52),Z2151,Z2151⟩,⟨(R u62 Z3192 62),(R Z7491 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4554,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5523 u93 93),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2348,(R Z6995 u28 28),Z2348,Z2348⟩,⟨Z3451,(R (R Z7703 u31 31) u52 52),Z3451,Z3451⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),Z4979,(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨(R u65 Z1698 65),(R (R Z5660 u38 38) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2582 u52 52),(R Z7191 u80 80),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3690,(R Z7804 u108 108),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1897 u53 53),Z5804,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2888,(R Z7339 u108 108),Z2888,Z2888⟩,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4095,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z938,(R Z5172 u84 84),Z938,Z938⟩,⟨(R u71 Z2019 71),Z6715,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2928,(R Z7375 u52 52),Z2928,Z2928⟩⟩,⟨⟨Z287,(R Z4415 u93 93),Z287,Z287⟩,⟨(R u71 Z1174 71),(R Z5425 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,(R Z6892 u31 31),Z2212,Z2212⟩,⟨Z3320,(R Z7586 u52 52),Z3320,Z3320⟩⟩,⟨⟨Z440,Z4643,Z440,Z440⟩,⟨(R u76 Z1426 76),(R Z5559 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 Z2413 63),(R Z7033 u108 108),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3515,(R (R Z7735 u28 28) u31 31),Z3515,Z3515⟩⟩,⟨⟨Z664,(R (R Z5009 u38 38) u102 102),Z664,Z664⟩,⟨(R Z1761 u102 102),Z5695,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u115 (R Z2661 u113 113) 115),(R Z7249 u28 28),(R u115 (R Z2661 u113 113) 115),(R u115 (R Z2661 u113 113) 115)⟩,⟨Z3756,Z7836,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4162 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1025,(R Z5227 u93 93),Z1025,Z1025⟩,⟨Z2074,(R Z6796 u28 28),Z2074,Z2074⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7435 u31 31) u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4478,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,(R (R Z5456 u38 38) u102 102),Z1222,Z1222⟩,⟨Z2247,(R Z6923 u31 31),Z2247,Z2247⟩,⟨Z3359,(R Z7623 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4913 u84 84),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u62 Z1516 62),(R (R Z5598 u38 38) u102 102),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2453 u127 127),Z7090,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3589,(R (R Z7759 u28 28) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z710 7),(R Z5058 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1818,(R (R Z5729 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u117 Z2761 117),Z7273,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3833⟩⟩,⟨⟨⟨Z88,Z4224,Z88,Z88⟩,⟨Z1099,Z5252,Z1099,Z1099⟩,⟨(R u121 Z2115 121),(R Z6835 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7463 u80 80),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4526 u38 38) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),Z5496,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2321 u61 61),(R Z6961 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3417,(R Z7680 u52 52),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4955 u38 38) u102 102),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1650,Z5625,Z1650,Z1650⟩,⟨(R Z2501 u108 108),Z7147,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3635,(R (R Z7787 u31 31) u108 108),Z3635,Z3635⟩⟩,⟨⟨Z778,(R (R Z5107 u84 84) u93 93),Z778,Z778⟩,⟨Z1854,Z5766,Z1854,Z1854⟩,⟨Z2825,(R (R Z7298 u31 31) u80 80),Z2825,Z2825⟩,Z3876⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4344,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1128 u94 94),Z5278,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2161,(R Z6859 u108 108),Z2161,Z2161⟩,⟨(R u126 Z3202 126),(R Z7512 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z386 u80 80),Z4564,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5529 u93 93),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u62 Z2360 62),(R (R Z6999 u28 28) u52 52),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3458,(R Z7708 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z621,Z4984,Z621,Z621⟩,⟨Z1712,Z5665,Z1712,Z1712⟩,⟨Z2602,(R Z7197 u80 80),Z2602,Z2602⟩,⟨Z3696,(R Z7812 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R Z859 u113 113),(R (R (R Z5142 u38 38) u84 84) u102 102),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u7 Z1981 7),Z5820,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2909,Z7348,Z2909,Z2909⟩,(R Z4050 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31844 ok31844)
