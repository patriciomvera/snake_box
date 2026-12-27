import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s30781 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819740903416971292) (lf 90117) (lf 90117)) (node (lf 95119098552483) (lf 963870382527004726) (lf 95119098552483) (lf 95119098552483)) (node (lf 954875284410613892) (lf 7305577262904345001996) (lf 954875284410613892) (lf 954875284410613892)) (lf 15638249640)) (node (node (lf 1663115) (lf 981886982677020730) (lf 1663115) (lf 1663115)) (node (lf 6862972516324592599178) (lf 1053958869091172436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062963875027648652) (lf 7969849211738563002400) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2023603)) (node (node (lf 14295474325) (lf 8264979106917989695528) (lf 14295474325) (lf 14295474325)) (node (lf 864788446912544936) (lf 134705744871444) (lf 864788446912544936) (lf 864788446912544936)) (lf 1761367) (lf 3227927)) (node (node (lf 87971467575444) (lf 119859653066816) (lf 87971467575444) (lf 87971467575444)) (node (lf 34638576148511) (lf 1103492972668338246) (lf 34638576148511) (lf 34638576148511)) (lf 15101321375) (lf 3490133))) (node (node (node (lf 1204363) (lf 963864887586111532) (lf 1204363) (lf 1204363)) (node (lf 127004935774371) (lf 981886980059775034) (lf 127004935774371) (lf 127004935774371)) (node (lf 5973352519) (lf 1044926382410612748) (lf 5973352519) (lf 5973352519)) (lf 16175177933)) (node (node (lf 253969) (lf 119856096542810) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 1035951067651424352) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695943) (lf 7305793449980110340134) (lf 1695943) (lf 1695943)) (lf 7986667575)) (node (node (lf 7896026205551422750854) (lf 11543543852) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691405351) (lf 1103478676466827296) (lf 3691405351) (lf 3691405351)) (lf 135804653068439) (lf 3195173)) (node (node (lf 10805829783) (lf 117661971955796) (lf 10805829783) (lf 10805829783)) (node (lf 12819292335) (lf 134705745428568) (lf 12819292335) (lf 12819292335)) (lf 1585320401457250336) (lf 3391845))) (node (node (node (lf 9463472261) (lf 13690830859) (lf 9463472261) (lf 9463472261)) (node (lf 2751782921) (lf 963875880085143616) (lf 2751782921) (lf 2751782921)) (node (lf 129206509478091) (lf 1044953870738587668) (lf 129206509478091) (lf 129206509478091)) (lf 1892559)) (node (node (lf 1695919) (lf 10469802012) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 1103478674856214536) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898670284) (lf 1044939578966261808) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1999084)) (node (node (lf 118757994430600) (lf 1008900882584829996) (lf 118757994430600) (lf 118757994430600)) (node (lf 1107989974220062870) (lf 1103478676869480486) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 66526963769429) (lf 3309873)) (node (node (lf 10805829789) (lf 14630551642) (lf 10805829789) (lf 10805829789)) (node (lf 106115624206496) (lf 7305658325498614562824) (lf 106115624206496) (lf 106115624206496)) (lf 7181492323) (lf 3441009))) (node (node (node (lf 1122439) (lf 15704612970) (lf 1122439) (lf 1122439)) (node (lf 1044931881915957412) (lf 981896877006602316) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1495239061920104516) (lf 7674728322658879438870) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 132506789224625)) (node (node (lf 10134659219) (lf 100066832859176) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446953) (lf 1103473177566429196) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430134419) (lf 1044949476047454278) (lf 14430134419) (lf 14430134419)) (lf 3211529)) (node (node (lf 8043618172539877081226) (lf 131953610063926) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276699) (lf 1103492971191943216) (lf 105015911276699) (lf 105015911276699)) (lf 122060489244826) (lf 3350935)) (node (node (lf 6644129827) (lf 15436021862) (lf 6644129827) (lf 6644129827)) (node (lf 1613893) (lf 7674737322161552801800) (lf 1613893) (lf 1613893)) (lf 1612353544697462822) (lf 3187075)))) (node (node (node (node (lf 286731) (lf 85771236081692) (lf 286731) (lf 286731)) (node (lf 774711505958748292) (lf 1035927976699265078) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98531217821735768159698950) (lf 8191020978444014092300) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1630370142498865226)) (node (node (lf 81000833945388945089052676) (lf 1008911876090232839) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913991695749628042) (lf 1008923972329013334) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6376005711) (lf 1044928583044513828) (lf 6376005711) (lf 6376005711)) (lf 1108019663920054450)) (node (node (lf 1237015) (lf 8634085125178692206632) (lf 1237015) (lf 1237015)) (node (lf 1080969475564863656) (lf 1103486372377247766) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 52232641470535) (lf 3195163)) (node (node (lf 1302559) (lf 128655746220096) (lf 1302559) (lf 1302559)) (node (lf 106115691405487) (lf 1103503967784779846) (lf 106115691405487) (lf 106115691405487)) (lf 14967070927) (lf 3359067))) (node (node (node (lf 1597587) (lf 12214255623) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 1053944574500438074) (lf 100617059360931) (lf 100617059360931)) (node (lf 5436383241) (lf 7969786150348663422988) (lf 5436383241) (lf 5436383241)) (lf 16175161575)) (node (node (lf 385055) (lf 128652189565034) (lf 385055) (lf 385055)) (node (lf 130304007577741) (lf 128650914381924) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192783) (lf 7674737338654227218470) (lf 62128917192783) (lf 62128917192783)) (lf 16577781975)) (node (node (lf 10805764233) (lf 11543707692) (lf 10805764233) (lf 10805764233)) (node (lf 3691307031) (lf 1103496268653133856) (lf 3691307031) (lf 3691307031)) (lf 9076798002144061571222) (lf 3211559)) (node (node (lf 12819095707) (lf 126458065109076) (lf 12819095707) (lf 12819095707)) (node (lf 4362592305) (lf 7231754255613330292744) (lf 4362592305) (lf 4362592305)) (lf 123710025179297) (lf 3539301))) (node (node (node (lf 10000375941) (lf 14362402902) (lf 10000375941) (lf 10000375941)) (node (lf 3288670217) (lf 8634058116775067467840) (lf 3288670217) (lf 3288670217)) (node (lf 120410416439491) (lf 1044923084546768918) (lf 120410416439491) (lf 120410416439491)) (lf 24696987728)) (node (node (lf 3288473613) (lf 10469965852) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 1103492968507588616) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 1044949474571059248) (lf 5839167571) (lf 5839167571)) (lf 1827007)) (node (node (lf 85232590957989897410068490) (lf 1053936878858616876) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120623145) (lf 1103496269055787046) (lf 8120623145) (lf 8120623145)) (lf 14564384981) (lf 3227961)) (node (node (lf 15100813471) (lf 14630715482) (lf 15100813471) (lf 15100813471)) (node (lf 6644342851) (lf 7305676339897124077576) (lf 6644342851) (lf 6644342851)) (lf 15772442819) (lf 3359091))) (node (node (node (lf 1122313) (lf 983051) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 112158239916108) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1044953870872805398) (lf 114912724082885) (lf 114912724082885)) (lf 974931)) (node (node (lf 12013723795) (lf 116559507521576) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645491191824) (lf 1103489670241091596) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1744981) (lf 1044957173836922968) (lf 1744981) (lf 1744981)) (lf 3178765)) (node (node (lf 15944730714125) (lf 116560715481146) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155389082) (lf 134705745100848) (lf 104466155389082) (lf 104466155389082)) (lf 1826911) (lf 3342663)) (node (node (lf 15235063971) (lf 7084387493895012302902) (lf 15235063971) (lf 15235063971)) (node (lf 6778626117) (lf 7969930263337716285448) (lf 6778626117) (lf 6778626117)) (lf 15638257863) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 954855489039663144) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 8043645209526441345082) (lf 1368103) (lf 1368103)) (node (lf 963883583311200390) (lf 7231799293808627335180) (lf 963883583311200390) (lf 963883583311200390)) (lf 15772442827)) (node (node (lf 112710479093893) (lf 963886877818667092) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131661) (lf 117655798054998) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 1044943976207532068) (lf 14027448523) (lf 14027448523)) (lf 958549)) (node (node (lf 10256777044239291965446) (lf 100067101294636) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11289668611578869858322) (lf 1103500666028621846) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 103367511432038939215151126) (lf 3391773)) (node (node (lf 6375612447) (lf 117661435084876) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372703) (lf 134705745313866) (lf 106115691372703) (lf 106115691372703)) (lf 8265145767599913156766) (lf 3162463))) (node (node (node (lf 1409359877) (lf 12483354682) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707362447494) (lf 1080966173204283450) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1477229060987322376) (lf 7969930265536739541004) (lf 1477229060987322376) (lf 1477229060987322376)) (lf 1974503)) (node (node (lf 1302667) (lf 94568469331996) (lf 1302667) (lf 1302667)) (node (lf 1062946280693907596) (lf 16443572347) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7584096337) (lf 7305703380186586021930) (lf 7584096337) (lf 7584096337)) (lf 1693419988264583256)) (node (node (lf 14563942549) (lf 864785693166534700) (lf 14563942549) (lf 14563942549)) (node (lf 100617327796375) (lf 134705744969760) (lf 100617327796375) (lf 100617327796375)) (lf 1777753) (lf 3162411)) (node (node (lf 14966841503) (lf 119861129461846) (lf 14966841503) (lf 14966841503)) (node (lf 4362575905) (lf 7231799291609604079624) (lf 4362575905) (lf 4362575905)) (lf 123709958062240) (lf 3457383))) (node (node (node (lf 13221666949) (lf 15033491552) (lf 13221666949) (lf 13221666949)) (node (lf 97318121824393) (lf 105561170149440) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634004080183119200394) (lf 1044926383081701398) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16175177961)) (node (node (lf 3288604689) (lf 864776897073512476) (lf 3288604689) (lf 3288604689)) (node (lf 1433771) (lf 1103503963624030216) (lf 1433771) (lf 1433771)) (node (lf 6107586627) (lf 7674737355146901635140) (lf 6107586627) (lf 6107586627)) (lf 3260675)) (node (node (lf 120407060603027) (lf 112162400469046) (lf 120407060603027) (lf 120407060603027)) (node (lf 1405189058732671016) (lf 1103489672254357546) (lf 1405189058732671016) (lf 1405189058732671016)) (lf 1794139) (lf 3391803)) (node (node (lf 123708011454621) (lf 131956428636256) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161584323) (lf 1044931879700398088) (lf 14161584323) (lf 14161584323)) (lf 1603345245797105732) (lf 3506547))) (node (node (node (lf 1138699) (lf 963870384875814966) (lf 1138699) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 1080976068808933452) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 7969849208440028119066) (lf 112713566560397) (lf 112713566560397)) (lf 811059)) (node (node (lf 7748434236364146507923) (lf 11275108392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 1103500665357533196) (lf 132503030849709) (lf 132503030849709)) (lf 12544308434414017740820) (lf 3211535)) (node (node (lf 10478020867438799962124) (lf 12483067962) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094124077) (lf 1103496270666399806) (lf 4094124077) (lf 4094124077)) (lf 123710025195735) (lf 3391821)) (node (node (lf 12013887651) (lf 8043645207327418089526) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 5682263784414951669772) (lf 55531042086981) (lf 55531042086981)) (lf 127008828350631) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 1035920282600914984) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 918836585276473402) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 7969687071156861091852) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1062978719843958954)) (node (node (lf 918820095354028164) (lf 116557561659476) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 26941055082509) (lf 1035947769116541018) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 1044931881713664038) (lf 13893198023) (lf 13893198023)) (lf 8121147479)) (node (node (lf 14429708439) (lf 116559775957036) (lf 14429708439) (lf 14429708439)) (node (lf 12550824099) (lf 1103478676064174106) (lf 12550824099) (lf 12550824099)) (lf 122610110881943) (lf 3522845)) (node (node (lf 4228112407) (lf 126457528238156) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309471) (lf 1103503968455868496) (lf 105015911309471) (lf 105015911309471)) (lf 53332689952801) (lf 3440993))) (node (node (node (lf 2483134469) (lf 12885426187) (lf 2483134469) (lf 2483134469)) (node (lf 2751782949) (lf 7896161332227578953792) (lf 2751782949) (lf 2751782949)) (node (lf 99740291179273090748661770) (lf 7969687075554907602964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15772475599)) (node (node (lf 1433735) (lf 112160655638556) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 1103469878763061256) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353743) (lf 1044942877098541098) (lf 132506252353743) (lf 132506252353743)) (lf 1007677)) (node (node (lf 972865490509791368) (lf 954857687056285740) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 855784546461073558) (lf 1103490771363348516) (lf 855784546461073558) (lf 855784546461073558)) (lf 6510288983) (lf 3522861)) (node (node (lf 53330676293661) (lf 128657222615126) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691323553) (lf 7969687068957837836296) (lf 106115691323553) (lf 106115691323553)) (lf 1859683) (lf 3457387))) (node (node (node (lf 73735) (lf 1138788) (lf 73735) (lf 73735)) (node (lf 128104984289445) (lf 8634031101774372962380) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535388921925) (lf 8191210135125922136086) (lf 44535388921925) (lf 44535388921925)) (lf 16175145137)) (node (node (lf 1543675923) (lf 85769960849436) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 666609718919331852) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 1044949475913236548) (lf 14295916739) (lf 14295916739)) (lf 3482023)) (node (node (lf 6862900449933387776138) (lf 123157516910646) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 94905178124558541550665770) (lf 134705745051690) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 12765696388194831515674) (lf 3162431)) (node (node (lf 2617548835) (lf 16107044964) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 7453367386077380771848) (lf 15235342531) (lf 15235342531)) (lf 1892455) (lf 3424633))) (node (node (node (lf 614411) (lf 100064887078966) (lf 614411) (lf 614411)) (node (lf 129204227498147) (lf 981901275053113428) (lf 129204227498147) (lf 129204227498147)) (node (lf 1062963875027697860) (lf 1044953871141240858) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2007251)) (node (node (lf 10537312403) (lf 11275272232) (lf 10537312403) (lf 10537312403)) (node (lf 106114751766697) (lf 1103489670777962516) (lf 106114751766697) (lf 106114751766697)) (lf 1098997070630109332) (lf 3326223)) (node (node (lf 88521223397517) (lf 12483231802) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094009373) (lf 1103496271069052996) (lf 4094009373) (lf 4094009373)) (lf 123710025162959) (lf 3375445)) (node (node (lf 55528357404707) (lf 7896161326730020814902) (lf 55528357404707) (lf 55528357404707)) (node (lf 116561924366530) (lf 6272559594774731063308) (lf 116561924366530) (lf 116561924366530)) (lf 9076843046387410583718) (lf 756690508633669660))))) (node (node (node (node (node (lf 155653) (lf 864776899690758172) (lf 155653) (lf 155653)) (node (lf 95119098552453) (lf 8486466144289054965814) (lf 95119098552453) (lf 95119098552453)) (node (lf 116561924366468) (lf 7453151215494289850380) (lf 116561924366468) (lf 116561924366468)) (lf 131957033582760)) (node (node (lf 1155085) (lf 1053944576715079738) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 1080980466855444564) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695823) (lf 1044926384021225508) (lf 1695823) (lf 1695823)) (lf 1859795)) (node (node (lf 14295408773) (lf 837761896379007016) (lf 14295408773) (lf 14295408773)) (node (lf 1080961229026328744) (lf 1103472078725873686) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 52232775721031) (lf 3277079)) (node (node (lf 87971467575436) (lf 123158187999296) (lf 87971467575436) (lf 87971467575436)) (node (lf 96111964126363120197550110) (lf 936857581996605510) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 122610245099727) (lf 3359063))) (node (node (node (lf 1335435) (lf 94567328940076) (lf 1335435) (lf 1335435)) (node (lf 100617059377319) (lf 8634058113476532584506) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436399625) (lf 7453250294686092181516) (lf 5436399625) (lf 5436399625)) (lf 16175177901)) (node (node (lf 385041) (lf 123154631262304) (lf 385041) (lf 385041)) (node (lf 95119232770189) (lf 1080987063925211232) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827023) (lf 7674728331454972461094) (lf 1827023) (lf 1827023)) (lf 2023655)) (node (node (lf 10805764245) (lf 126455380754476) (lf 10805764245) (lf 10805764245)) (node (lf 3691405335) (lf 1103486373048336416) (lf 3691405335) (lf 3691405335)) (lf 135804116066455) (lf 3227941)) (node (node (lf 12819112095) (lf 119860995244116) (lf 12819112095) (lf 12819112095)) (node (lf 12819292319) (lf 127557845344344) (lf 12819292319) (lf 12819292319)) (lf 12986944728738332016672) (lf 3424613))) (node (node (node (lf 10000343173) (lf 13691347020) (lf 10000343173) (lf 10000343173)) (node (lf 3288670245) (lf 963875881427320896) (lf 3288670245) (lf 3288670245)) (node (lf 120410282221763) (lf 6051225692985136201750) (lf 120410282221763) (lf 120410282221763)) (lf 1892527)) (node (node (lf 927837191354269830) (lf 126454307012636) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 4228243495) (lf 1103486371437723656) (lf 4228243495) (lf 4228243495)) (node (lf 131956429430990) (lf 7674728336952530599984) (lf 131956429430990) (lf 131956429430990)) (lf 2023647)) (node (node (lf 1269787) (lf 1035922479141126188) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 1103486373450989606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8120901717) (lf 3277107)) (node (node (lf 106113677910173) (lf 126458467762266) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953452704) (lf 7674593206973476683784) (lf 12953452704) (lf 12953452704)) (lf 15772475619) (lf 3457393))) (node (node (node (lf 1237127) (lf 16107233392) (lf 1237127) (lf 1237127)) (node (lf 1044928033423917192) (lf 1008918473428697164) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1495239061920104460) (lf 1044942875756363798) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1085497268139327664)) (node (node (lf 10403094675) (lf 102265856147496) (lf 10403094675) (lf 10403094675)) (node (lf 91880723694654925561987088) (lf 792710508083281932) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698569923) (lf 1044953874094030918) (lf 14698569923) (lf 14698569923)) (lf 3227913)) (node (node (lf 1286173) (lf 12214796342) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 1103496269726875696) (lf 105015911211163) (lf 105015911211163)) (lf 122060489179290) (lf 3408193)) (node (node (lf 11208532131) (lf 131957099724906) (lf 11208532131) (lf 11208532131)) (node (lf 6778560579) (lf 7969885227341442498568) (lf 6778560579) (lf 6778560579)) (lf 15638257891) (lf 3219847)))) (node (node (node (node (lf 548875) (lf 11275427880) (lf 548875) (lf 548875)) (node (lf 92370051022980) (lf 1080963973644058678) (lf 92370051022980) (lf 92370051022980)) (node (lf 127007486173379) (lf 1044916486805815308) (lf 127007486173379) (lf 127007486173379)) (lf 1630370142498865194)) (node (node (lf 81000834017446539126980612) (lf 1008911878976176192) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1035945568885309526) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 7969786163542802956324) (lf 5302214727) (lf 5302214727)) (lf 2007157)) (node (node (lf 10256632915856606773254) (lf 1008898683561574440) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1466419) (lf 1103489670912180246) (lf 1466419) (lf 1466419)) (lf 52232641470487) (lf 3244315)) (node (node (lf 2214846491) (lf 131954281152576) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405471) (lf 134705745281094) (lf 106115691405471) (lf 106115691405471)) (lf 14967070879) (lf 3391835))) (node (node (node (lf 1597603) (lf 12214919222) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 1080966172667314234) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973254153) (lf 1044931879968833548) (lf 5973254153) (lf 5973254153)) (lf 1974507)) (node (node (lf 647199) (lf 131950724448368) (lf 647199) (lf 647199)) (node (lf 130303739076749) (lf 134700912828448) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223437) (lf 8191246172719034187814) (lf 6510223437) (lf 6510223437)) (lf 16577781943)) (node (node (lf 14563942551) (lf 819749696892747820) (lf 14563942551) (lf 14563942551)) (node (lf 34638307581975) (lf 1103500666699710496) (lf 34638307581975) (lf 34638307581975)) (lf 9076770979996205891734) (lf 3227943)) (node (node (lf 14966579355) (lf 128657088397396) (lf 14966579355) (lf 14966579355)) (node (lf 4362592289) (lf 7453115184498247565320) (lf 4362592289) (lf 4362592289)) (lf 123710025113761) (lf 3359079))) (node (node (node (lf 11074117765) (lf 14362435670) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824421) (lf 981890279936835648) (lf 97318121824421) (lf 97318121824421)) (node (lf 129207314800843) (lf 1044925283570057238) (lf 129207314800843) (lf 129207314800843)) (lf 24696987696)) (node (node (lf 2214731785) (lf 7084369465202851627036) (lf 2214731785) (lf 2214731785)) (node (lf 1450159) (lf 936823497136144392) (lf 1450159) (lf 1450159)) (node (lf 6107603027) (lf 7969876249829001691198) (lf 6107603027) (lf 6107603027)) (lf 16510599358)) (node (node (lf 102815008792731) (lf 1080958476622889004) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120705065) (lf 1103500667102363686) (lf 8120705065) (lf 8120705065)) (lf 15101272279) (lf 3277113)) (node (node (lf 123708011454623) (lf 15033204832) (lf 123708011454623) (lf 123708011454623)) (node (lf 5033746499) (lf 7231916385199915925512) (lf 5033746499) (lf 5033746499)) (lf 15772442787) (lf 3391859))) (node (node (node (lf 9740061023700435124228) (lf 1138808) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 58827831877675) (lf 8634112166567665778764) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323595) (lf 7969714100451206758426) (lf 130306155323595) (lf 130306155323595)) (lf 1007715)) (node (node (lf 14161207443) (lf 117659019165736) (lf 14161207443) (lf 14161207443)) (node (lf 91882494649641645491159056) (lf 1103490769752735756) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 48933972254741) (lf 3195149)) (node (node (lf 18143888187405) (lf 117660227125306) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816283967642) (lf 127555160989744) (lf 102816283967642) (lf 102816283967642)) (lf 53332690034775) (lf 3408201)) (node (node (lf 11476983971) (lf 8043618185729653817398) (lf 11476983971) (lf 11476983971)) (node (lf 6778691653) (lf 1044949471886704648) (lf 6778691653) (lf 6778691653)) (lf 15638257831) (lf 3441021)))) (node (node (node (node (lf 1138821) (lf 963862688294420520) (lf 1138821) (lf 1138821)) (node (lf 56628540153895) (lf 864793389747929146) (lf 56628540153895) (lf 56628540153895)) (node (lf 1035941177349128326) (lf 7453160222693544607756) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15772442795)) (node (node (lf 112711552835717) (lf 981901276328181844) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538124898341) (lf 1035945570093285462) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448519) (lf 1044949473765752868) (lf 14027448519) (lf 14027448519)) (lf 2007253)) (node (node (lf 84023517546408279781031942) (lf 102266124582956) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550856883) (lf 134705744887830) (lf 12550856883) (lf 12550856883)) (lf 103367511405016791359471638) (lf 3440925)) (node (node (lf 2080595991) (lf 119860458373196) (lf 2080595991) (lf 2080595991)) (node (lf 12953575607) (lf 972891876573773904) (lf 12953575607) (lf 12953575607)) (lf 1843297) (lf 3318163))) (node (node (node (lf 2483101701) (lf 12483387450) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 8043699256020504772672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1477229061658411016) (lf 1044949472155140108) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 1974479)) (node (node (lf 1433739) (lf 100066027552796) (lf 1433739) (lf 1433739)) (node (lf 1062944631225090188) (lf 1103458883646619656) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901350691461298487312) (lf 7969786166841337839658) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1007723)) (node (node (lf 14563844233) (lf 864785694508711980) (lf 14563844233) (lf 14563844233)) (node (lf 105015642742935) (lf 1103473179177041956) (lf 105015642742935) (lf 105015642742935)) (lf 53332287348821) (lf 3195179)) (node (node (lf 8191210140627843104918) (lf 123159664394326) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738221944865) (lf 7305586267904576503816) (lf 35738221944865) (lf 35738221944865)) (lf 123709957996704) (lf 3359083))) (node (node (node (lf 13221798021) (lf 15033524320) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289447) (lf 8634112159970596012096) (lf 128104984289447) (lf 128104984289447)) (node (lf 8634058124478226456714) (lf 7969759134248457289750) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16175177937)) (node (node (lf 5436088337) (lf 918820093944234012) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 134705744773128) (lf 12819226791) (lf 12819226791)) (node (lf 6107586579) (lf 7969885260326791331908) (lf 6107586579) (lf 6107586579)) (lf 3293443)) (node (node (lf 120409073885339) (lf 116560447045686) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 1103490771766001706) (lf 1531963) (lf 1531963)) (lf 52232909840411) (lf 3440955)) (node (node (lf 15101075617) (lf 15033368672) (lf 15101075617) (lf 15101075617)) (node (lf 15235326147) (lf 7969849198544423469064) (lf 15235326147) (lf 15235326147)) (lf 1603345245797105700) (lf 3252619))) (node (node (node (lf 106507) (lf 963870385144250422) (lf 106507) (lf 106507)) (node (lf 102816082665643) (lf 8265105231896812109908) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323589) (lf 1044942876024799258) (lf 130306155323589) (lf 130306155323589)) (lf 111830139851395718072385586)) (node (node (lf 1220629) (lf 126455112319016) (lf 1220629) (lf 1220629)) (node (lf 106114751783081) (lf 134705744805900) (lf 106114751783081) (lf 106114751783081)) (lf 12544308436063486509076) (lf 3244303)) (node (node (lf 10478020865789331144716) (lf 126456320278586) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094124061) (lf 1103500668712976446) (lf 4094124061) (lf 4094124061)) (lf 123710025195727) (lf 3457357)) (node (node (lf 15235113123) (lf 864791192066850870) (lf 15235113123) (lf 15235113123)) (node (lf 55531042021381) (lf 5903624713299868942348) (lf 55531042021381) (lf 55531042021381)) (lf 16577781927) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 1080956278874701864) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 918836586618650682) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436399685) (lf 7674566187574735667212) (lf 5436399685) (lf 5436399685)) (lf 16175177963)) (node (node (lf 918828891447050372) (lf 1008923973604081750) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11068316686594672508940) (lf 1053962167626055770) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14966972619) (lf 7305766428382346068006) (lf 14966972619) (lf 14966972619)) (lf 8121147447)) (node (node (lf 14429905047) (lf 117659287601196) (lf 14429905047) (lf 14429905047)) (node (lf 12550824083) (lf 1103490770692259866) (lf 12550824083) (lf 12550824083)) (lf 119311441649815) (lf 3178785)) (node (node (lf 6375596055) (lf 128656551526476) (lf 6375596055) (lf 6375596055)) (node (lf 12819325111) (lf 134705745363024) (lf 12819325111) (lf 12819325111)) (lf 53332287299617) (lf 3490145))) (node (node (node (lf 4630618117) (lf 12886040640) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 954868680830386240) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 1044925283435839508) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 15772475567)) (node (node (lf 1695879) (lf 116558702215196) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 1103472077786349576) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353741) (lf 1044949474168406058) (lf 132506252353741) (lf 132506252353741)) (lf 958525)) (node (node (lf 118757994446996) (lf 963864884968865836) (lf 118757994446996) (lf 118757994446996)) (node (lf 1107989974220161190) (lf 1103496268921569316) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 66526963769431) (lf 3178801)) (node (node (lf 10625612834976808796176) (lf 131955757547606) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115624206496) (lf 7231862342004387381256) (lf 106115624206496) (lf 106115624206496)) (lf 6913040483) (lf 3285391))) (node (node (node (lf 188423) (lf 15436144742) (lf 188423) (lf 188423)) (node (lf 128104447385737) (lf 954875279242330188) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388921869) (lf 1044939577221431318) (lf 44535388921869) (lf 44535388921869)) (lf 16174948529)) (node (node (lf 1812111379) (lf 1035913684256079900) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605737) (lf 1103464381473275916) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 1044953873959813188) (lf 14295916691) (lf 14295916691)) (lf 3514795)) (node (node (lf 8043492070650799079562) (lf 12214632502) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 94905178124558541550665754) (lf 1103486374122078256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 122610245066907) (lf 3244351)) (node (node (lf 2885984291) (lf 983140) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 7674728314962298044424) (lf 14161633475) (lf 14161633475)) (lf 1612353544697692230) (lf 3449251))) (node (node (node (lf 1155211) (lf 1053942377691824182) (lf 1155211) (lf 1155211)) (node (lf 129205167038635) (lf 1008922871475208276) (lf 129205167038635) (lf 129205167038635)) (node (lf 936861435992506508) (lf 1044925284241145888) (lf 936861435992506508) (lf 936861435992506508)) (lf 2007219)) (node (node (lf 14295408787) (lf 7084387486198430908456) (lf 14295408787) (lf 14295408787)) (node (lf 132503030833321) (lf 1103490770289606676) (lf 132503030833321) (lf 132503030833321)) (lf 9002984002601856041108) (lf 3277077)) (node (node (lf 86322065875085) (lf 112163071557696) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 1103500669115629636) (lf 1564735) (lf 1564735)) (lf 15101321431) (lf 3391829)) (node (node (lf 55528357437477) (lf 8486457137089800208438) (lf 55528357437477) (lf 55528357437477)) (node (lf 954875284410613892) (lf 6493920523659648335884) (lf 954875284410613892) (lf 954875284410613892)) (lf 132506789404841) (lf 774704907143184412))))) (node (node (node (node (node (lf 286725) (lf 954848892238331932) (lf 286725) (lf 286725)) (node (lf 774711505958748292) (lf 963870383869182006) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1630279) (lf 7674512144379207122956) (lf 1630279) (lf 1630279)) (lf 16108036264)) (node (node (lf 42334217805837) (lf 102263910498362) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633913991695816810634) (lf 981902374564741206) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465227) (lf 7305676355290286866468) (lf 5436465227) (lf 5436465227)) (lf 1859763)) (node (node (lf 117108525670533) (lf 8633913988392851816488) (lf 117108525670533) (lf 117108525670533)) (node (lf 1080969475564880044) (lf 1103473178237517846) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 52232775720983) (lf 3293463)) (node (node (lf 86321998758028) (lf 12885721152) (lf 86321998758028) (lf 86321998758028)) (node (lf 11732417495893667069982) (lf 1103496271203270726) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 14967070935) (lf 3424599))) (node (node (node (lf 1597579) (lf 1053936880133685292) (lf 1597579) (lf 1597579)) (node (lf 127005338443943) (lf 981886981401952314) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973270537) (lf 7969759128750899150860) (lf 5973270537) (lf 5973270537)) (lf 15906480301)) (node (node (lf 647185) (lf 131950455947364) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 1080990361923141732) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 7969876236634862157862) (lf 1712209) (lf 1712209)) (lf 2023639)) (node (node (lf 10134659209) (lf 128654404042796) (lf 10134659209) (lf 10134659209)) (node (lf 4228309031) (lf 1103489671583268896) (lf 4228309031) (lf 4228309031)) (lf 9076798002144061571270) (lf 3309861)) (node (node (lf 14966595743) (lf 123159530176596) (lf 14966595743) (lf 14966595743)) (node (lf 7084410014100092207262) (lf 134705745477726) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1585320401054597152) (lf 3457381))) (node (node (node (lf 11074084997) (lf 14228185172) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 981890278594658368) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206375243971) (lf 6125012669280108625942) (lf 129206375243971) (lf 129206375243971)) (lf 1080992568866095278)) (node (node (lf 1140957193) (lf 128653330300956) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 1103489669972656136) (lf 11879702699) (lf 11879702699)) (node (lf 131956429430988) (lf 7969876242132420296752) (lf 131956429430988) (lf 131956429430988)) (lf 2023615)) (node (node (lf 50031738724379) (lf 94566053871660) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362526761) (lf 1103489671985922086) (lf 4362526761) (lf 4362526761)) (lf 8120967257) (lf 3424567)) (node (node (lf 123705863954589) (lf 128657491050586) (lf 123705863954589) (lf 123705863954589)) (node (lf 1597507) (lf 7969741112153366380552) (lf 1597507) (lf 1597507)) (lf 15504007363) (lf 3482023))) (node (node (node (lf 1368199) (lf 983047) (lf 1368199) (lf 1368199)) (node (lf 1044931881915957384) (lf 1008918474770874444) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1495237412451287052) (lf 7674737329858134196246) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1007735)) (node (node (lf 12013707411) (lf 105564391079976) (lf 12013707411) (lf 12013707411)) (node (lf 91882494649641645491191848) (lf 1103478675124649996) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14698569875) (lf 1044953874765119568) (lf 14698569875) (lf 14698569875)) (lf 3260681)) (node (node (lf 18143888236565) (lf 105565599039546) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155454634) (lf 1103500667773452336) (lf 104466155454634) (lf 104466155454634)) (lf 120410617757850) (lf 3547567)) (node (node (lf 11476967587) (lf 15704457322) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021443) (lf 1044943974328483848) (lf 55531042021443) (lf 55531042021443)) (lf 128108608643239) (lf 3375485)))) (node (node (node (node (lf 286739) (lf 819747500218302504) (lf 286739) (lf 286739)) (node (lf 94569074278532) (lf 1035927977907241014) (lf 94569074278532) (lf 94569074278532)) (node (lf 127008023044291) (lf 5682272791614206427148) (lf 127008023044291) (lf 127008023044291)) (lf 13355992207350703931434)) (node (node (lf 81000834017453136196747268) (lf 954875280517398604) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941055131685) (lf 1053959967663226966) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 1044931881579446308) (lf 6375989323) (lf 6375989323)) (lf 991349)) (node (node (lf 10256777031044682629126) (lf 92367030616104) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959873587) (lf 1103490770423824406) (lf 3959873587) (lf 3959873587)) (lf 52232641372183) (lf 3277083)) (node (node (lf 2214846487) (lf 12885884992) (lf 2214846487) (lf 2214846487)) (node (lf 12953575611) (lf 127556637384774) (lf 12953575611) (lf 12953575611)) (lf 14967038159) (lf 3440987))) (node (node (node (lf 7158066364012550996100) (lf 12214255627) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 102262635266106) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973352457) (lf 7969876222341210996748) (lf 5973352457) (lf 5973352457)) (lf 16175161551)) (node (node (lf 647215) (lf 92369446043676) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 134704134053968) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7583965261) (lf 7969930279830390702118) (lf 7583965261) (lf 7583965261)) (lf 16577650871)) (node (node (lf 14563860617) (lf 819749698234925100) (lf 14563860617) (lf 14563860617)) (node (lf 93696104730988573316399126) (lf 972865488697360416) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 9076798002144061472918) (lf 3260711)) (node (node (lf 12819095703) (lf 131955623329876) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 7674476113383164837896) (lf 35738356162593) (lf 35738356162593)) (lf 123709622460577) (lf 3408231))) (node (node (node (lf 13221601413) (lf 14630838362) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 1008911876358930496) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314768067) (lf 7305658333195195957270) (lf 129207314768067) (lf 129207314768067)) (lf 202317723467824)) (node (node (lf 3288473609) (lf 7527091322972686172188) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 1103496267042521096) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 7969930293024530235454) (lf 6107619411) (lf 6107619411)) (lf 3162371)) (node (node (lf 120407194837147) (lf 102266795671606) (lf 120407194837147) (lf 120407194837147)) (node (lf 171528109342760) (lf 134705745018918) (lf 171528109342760) (lf 171528109342760)) (lf 15101272277) (lf 3309881)) (node (node (lf 12953329821) (lf 126458870415456) (lf 12953329821) (lf 12953329821)) (node (lf 13356277955) (lf 7674638242969750470664) (lf 13356277955) (lf 13356277955)) (lf 1053968771877191842) (lf 3424627))) (node (node (node (lf 11342520453) (lf 918834388870463542) (lf 11342520453) (lf 11342520453)) (node (lf 90067113590792198824411146) (lf 1035940072535146572) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 7969741122048971030554) (lf 114912724082829) (lf 114912724082829)) (lf 1007699)) (node (node (lf 12013756563) (lf 119858042454056) (lf 12013756563) (lf 12013756563)) (node (lf 97318524526761) (lf 936825696159399948) (lf 97318524526761) (lf 97318524526761)) (lf 12544308436063486623812) (lf 3244301)) (node (node (lf 33537319477269) (lf 119859250413626) (lf 33537319477269) (lf 33537319477269)) (node (lf 855786745484361882) (lf 1103489673596534846) (lf 855786745484361882) (lf 855786745484361882)) (lf 105784551419033653416149022) (lf 3490121)) (node (node (lf 12013854883) (lf 8633913996089433210934) (lf 12013854883) (lf 12013854883)) (node (lf 5704818693) (lf 1044953869933281288) (lf 5704818693) (lf 5704818693)) (lf 128108608413863) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 1008898684836642856) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 864793391090106426) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 7674521151578461880332) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15772246187)) (node (node (lf 112711552966797) (lf 1008922874092453972) (lf 112711552966797) (lf 112711552966797)) (node (lf 24741897609229) (lf 8634085152666482901082) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 1044953871812329508) (lf 14966989007) (lf 14966989007)) (lf 2023543)) (node (node (lf 12282159251) (lf 105564659515436) (lf 12282159251) (lf 12282159251)) (node (lf 12282388643) (lf 1103469879971020826) (lf 12282388643) (lf 12282388643)) (lf 122610110882003) (lf 3473693)) (node (node (lf 4228112411) (lf 123158993305676) (lf 4228112411) (lf 4228112411)) (node (lf 12953575599) (lf 1103500669920936016) (lf 12953575599) (lf 12953575599)) (lf 53332690018385) (lf 3342687))) (node (node (node (lf 4630585349) (lf 12885426183) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 8265060184905422045248) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1044953870201716748) (lf 1663051) (lf 1663051)) (lf 1974447)) (node (node (lf 1695883) (lf 102265050841116) (lf 1695883) (lf 1695883)) (node (lf 1062946280693858444) (lf 1103463281693196296) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085573325) (lf 1044931881982099498) (lf 123709085573325) (lf 123709085573325)) (lf 1007707)) (node (node (lf 14563942537) (lf 7822338316140471222316) (lf 14563942537) (lf 14563942537)) (node (lf 135802505322663) (lf 1103478676735262756) (lf 135802505322663) (lf 135802505322663)) (lf 5973401685) (lf 3244331)) (node (node (lf 1318945) (lf 14362116182) (lf 1318945) (lf 1318945)) (node (lf 4362477601) (lf 7674521149379438624776) (lf 4362477601) (lf 4362477601)) (lf 1013431976446263456) (lf 3391851))) (node (node (node (lf 7231862348606289805445) (lf 1106020) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402121) (lf 1053947873974894656) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634058124478159274122) (lf 1044931880639922198) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175177905)) (node (node (lf 5436219409) (lf 1008892085149630492) (lf 5436219409) (lf 5436219409)) (node (lf 1433767) (lf 666609718516678668) (lf 1433767) (lf 1433767)) (node (lf 14430150867) (lf 1044943978355015748) (lf 14430150867) (lf 14430150867)) (lf 3318163)) (node (node (lf 120409073901723) (lf 117659958689846) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638710399019) (lf 1103496269324222506) (lf 34638710399019) (lf 34638710399019)) (lf 12765696389844703002698) (lf 3473723)) (node (node (lf 1008911880453079196) (lf 15435874404) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13624729795) (lf 1044939576281907208) (lf 13624729795) (lf 13624729795)) (lf 13134604253569890156580) (lf 3375481))) (node (node (node (lf 221195) (lf 981884783653765174) (lf 221195) (lf 221195)) (node (lf 129204361732267) (lf 963886875201421396) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724033677) (lf 7969885237237047148570) (lf 114912724033677) (lf 114912724033677)) (lf 2023669)) (node (node (lf 46731190509573) (lf 128654135607336) (lf 46731190509573) (lf 46731190509573)) (node (lf 132503030849705) (lf 127552745070604) (lf 132503030849705) (lf 132503030849705)) (lf 117112149942421) (lf 3260687)) (node (node (lf 10478020867438799912972) (lf 128655343566906) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4362575917) (lf 134705745215550) (lf 4362575917) (lf 4362575917)) (lf 15101321435) (lf 3490125)) (node (node (lf 8338730055520019054755) (lf 918834386253217846) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289283) (lf 6051198665889813790732) (lf 117111747289283) (lf 117111747289283)) (lf 15503777959) (lf 1138695)))) (node (node (node (node (lf 1335431) (lf 11543863340) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 8043735281518988918842) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973270597) (lf 7969732107153134878732) (lf 5973270597) (lf 5973270597)) (lf 15906726093)) (node (node (lf 918828892453707914) (lf 1008926172627337306) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11068316686594672459788) (lf 1035951066443448416) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1695947) (lf 7969849215037097885734) (lf 1695947) (lf 1695947)) (lf 7986798679)) (node (node (lf 118209782145171) (lf 119858310889516) (lf 118209782145171) (lf 118209782145171)) (node (lf 837769598262853778) (lf 134705744920602) (lf 837769598262853778) (lf 837769598262853778)) (lf 135804250415255) (lf 3244321)) (node (node (lf 6375858207) (lf 131955086458956) (lf 6375858207) (lf 6375858207)) (node (lf 12819325103) (lf 127557308473424) (lf 12819325103) (lf 12819325103)) (lf 1585320401457315920) (lf 3514795))) (node (node (node (lf 2483200005) (lf 13690830855) (lf 2483200005) (lf 2483200005)) (node (lf 3288670247) (lf 954868682172563520) (lf 3288670247) (lf 3288670247)) (node (lf 113813212455107) (lf 1044926382947483668) (lf 113813212455107) (lf 113813212455107)) (lf 1925327)) (node (node (lf 1433759) (lf 117658213859356) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 1103473177297993736) (lf 4228259887) (lf 4228259887)) (node (lf 123159329751244) (lf 1044953872214982698) (lf 123159329751244) (lf 123159329751244)) (lf 208915397509180)) (node (node (lf 118757323341960) (lf 963864886311043116) (lf 118757323341960) (lf 118757323341960)) (node (lf 1107989974220161174) (lf 1103500666968145956) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 8120901719) (lf 3211569)) (node (node (lf 10625756950164884652048) (lf 14362280022) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12953567408) (lf 1044925282630533128) (lf 12953567408) (lf 12953567408)) (lf 7181475939) (lf 3375473))) (node (node (node (lf 319495) (lf 15436177510) (lf 319495) (lf 319495)) (node (lf 128104984289417) (lf 963882477154910284) (lf 128104984289417) (lf 128104984289417)) (node (lf 42336231399437) (lf 7305793441184017317910) (lf 42336231399437) (lf 42336231399437)) (lf 132507057856721)) (node (node (lf 3422724115) (lf 94569274638376) (lf 3422724115) (lf 3422724115)) (node (lf 62125695672361) (lf 1103466580496564236) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698602707) (lf 1044957172494745668) (lf 14698602707) (lf 14698602707)) (lf 3383707)) (node (node (lf 8043618172539944263818) (lf 126456051843126) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 94905178115550791936065562) (lf 1103489672657010736) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 122610245001371) (lf 3277119)) (node (node (lf 3422855203) (lf 128658296356966) (lf 3422855203) (lf 3422855203)) (node (lf 15235375299) (lf 7969876220142187741192) (lf 15235375299) (lf 15235375299)) (lf 1612353544697692198) (lf 3473785))) (node (node (node (lf 1269899) (lf 1080963975187660854) (lf 1269899) (lf 1269899)) (node (lf 102816082649251) (lf 1008922872817385556) (lf 102816082649251) (lf 102816082649251)) (node (lf 1062963875027697804) (lf 1044926383752790048) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2023651)) (node (node (lf 117108525670547) (lf 7527109343968265453608) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607917) (lf 1103496267847827476) (lf 132504104607917) (lf 132504104607917)) (lf 1098995421161226388) (lf 3162391)) (node (node (lf 88521223348365) (lf 116561118134336) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356244535) (lf 1103503967650562116) (lf 35738356244535) (lf 35738356244535)) (lf 123710025162911) (lf 3424597)) (node (node (lf 55528357404677) (lf 8634031089679745056822) (lf 55528357404677) (lf 55528357404677)) (node (lf 112163408068740) (lf 7010429357724455305228) (lf 112163408068740) (lf 112163408068740)) (lf 16108036326) (lf 10470088732))))) (node (node (node (node (node (lf 155659) (lf 1008892087766876188) (lf 155659) (lf 155659)) (node (lf 94569275629730) (lf 1008906378800791606) (lf 94569275629730) (lf 94569275629730)) (node (lf 6912925767) (lf 7969660049559096819724) (lf 6912925767) (lf 6912925767)) (lf 1925227)) (node (node (lf 80999653353768227677749252) (lf 954868683447631936) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633913990596238000266) (lf 1008923970986836054) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465223) (lf 7969759141945038684196) (lf 5436465223) (lf 5436465223)) (lf 1728691)) (node (node (lf 954848892909928580) (lf 954855488033030184) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1080969475564880040) (lf 1103478675795738646) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 48934106488855) (lf 3326231)) (node (node (lf 87971467526284) (lf 126456722931776) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115691405495) (lf 1103500669249847366) (lf 106115691405495) (lf 106115691405495)) (lf 122610245099679) (lf 3490135))) (node (node (node (lf 1335443) (lf 94567329103916) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 1008908577824047162) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973352517) (lf 1044928581433901068) (lf 5973352517) (lf 5973352517)) (lf 1080994218401956012)) (node (node (lf 385035) (lf 131950724382820) (lf 385035) (lf 385035)) (node (lf 130304007577765) (lf 126451891093604) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223439) (lf 1044942876830105638) (lf 6510223439) (lf 6510223439)) (lf 2023607)) (node (node (lf 14563860629) (lf 131952938975276) (lf 14563860629) (lf 14563860629)) (node (lf 4228309015) (lf 1103490771094913056) (lf 4228309015) (lf 4228309015)) (lf 8191327264458147414166) (lf 3162407)) (node (node (lf 10671579287) (lf 14227898452) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 5460866824533992112136) (lf 1581121) (lf 1581121)) (lf 123710025179345) (lf 3506533))) (node (node (node (lf 13221568645) (lf 14228217940) (lf 13221568645) (lf 13221568645)) (node (lf 2751766537) (lf 8486484164185122619456) (lf 2751766537) (lf 2751766537)) (node (lf 129207314784459) (lf 6272613643467817746454) (lf 129207314784459) (lf 129207314784459)) (lf 1974385)) (node (node (lf 2214731789) (lf 131951865233436) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 1103490769484300296) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 7969930285327948841008) (lf 1728595) (lf 1728595)) (lf 16577716415)) (node (node (lf 50031738707987) (lf 1035922480349102124) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120705079) (lf 1103490771497566246) (lf 8120705079) (lf 8120705079)) (lf 123709622509781) (lf 3178809)) (node (node (lf 12953329823) (lf 131956025983066) (lf 12953329823) (lf 12953329823)) (node (lf 4765294659) (lf 1044926382142177288) (lf 4765294659) (lf 4765294659)) (lf 15504007331) (lf 3506545))) (node (node (node (lf 1630343) (lf 1106040) (lf 1630343) (lf 1630343)) (node (lf 1044931881915941000) (lf 1035940071327170636) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1495239061920055308) (lf 7674755344256643710998) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 974947)) (node (node (lf 10403111059) (lf 112161460944936) (lf 10403111059) (lf 10403111059)) (node (lf 91882494582086001678942224) (lf 792710508485935116) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8043744303020015894674) (lf 1044957173300052048) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293449)) (node (node (lf 18143888236557) (lf 112162668904506) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155454618) (lf 1103503966308384816) (lf 104466155454618) (lf 104466155454618)) (lf 999919527894007962) (lf 3260743)) (node (node (lf 12013838499) (lf 16107110512) (lf 12013838499) (lf 12013838499)) (node (lf 5704884293) (lf 7674755336560062316552) (lf 5704884293) (lf 5704884293)) (lf 16577798375) (lf 3391869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918826692289069096) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569275629700) (lf 7527136375461634375738) (lf 94569275629700) (lf 94569275629700)) (node (lf 127008023109831) (lf 6272568601973985820684) (lf 127008023109831) (lf 127008023109831)) (lf 15906726091)) (node (node (lf 95118293049477) (lf 112159515148364) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538393350187) (lf 1080981565830103126) (lf 33538393350187) (lf 33538393350187)) (node (lf 6375989319) (lf 1044939578160955428) (lf 6375989319) (lf 6375989319)) (lf 958565)) (node (node (lf 10256777044238822162438) (lf 1053934679835361320) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3691405331) (lf 1103496267982045206) (lf 3691405331) (lf 3691405331)) (lf 103367511432038939215151174) (lf 3293467)) (node (node (lf 4228128799) (lf 116561923440716) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372719) (lf 1103496271471706186) (lf 106115691372719) (lf 106115691372719)) (lf 14967038111) (lf 3490139))) (node (node (node (lf 872488965) (lf 12214951990) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 1053944575440011322) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1477229061658427460) (lf 1044942875085275148) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 16175161519)) (node (node (lf 81605370723245044590002182) (lf 6862945485923151052828) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907620) (lf 134704670924888) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192781) (lf 1044953871946547238) (lf 62128917192781) (lf 62128917192781)) (lf 8121147481)) (node (node (lf 10805747849) (lf 837764096744439852) (lf 10805747849) (lf 10805747849)) (node (lf 105015642841239) (lf 1103503965234642976) (lf 105015642841239) (lf 105015642841239)) (lf 9076798001593970114710) (lf 3309863)) (node (node (lf 14966579351) (lf 14228062292) (lf 14966579351) (lf 14966579351)) (node (lf 4362575921) (lf 7969624018563054534664) (lf 4362575921) (lf 4362575921)) (lf 123709958062288) (lf 3424615))) (node (node (node (lf 11074183301) (lf 14630871130) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402149) (lf 1053947873035321408) (lf 128104447402149) (lf 128104447402149)) (node (lf 8043708269824413548682) (lf 7969741119849947774998) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 202317723467824)) (node (node (lf 5435957257) (lf 7527136358968959959068) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 1103500665089097736) (lf 12819226795) (lf 12819226795)) (node (lf 5839151123) (lf 1044953873557159998) (lf 5839151123) (lf 5839151123)) (lf 3195139)) (node (node (lf 102814874558611) (lf 105565330604086) (lf 102814874558611) (lf 102814874558611)) (node (lf 171531867521078) (lf 1103478677137915946) (lf 171531867521078) (lf 171531867521078)) (lf 123159866687700) (lf 3359035)) (node (node (lf 15100813469) (lf 128657893703776) (lf 15100813469) (lf 15100813469)) (node (lf 13624713411) (lf 7969786148149640167432) (lf 13624713411) (lf 13624713411)) (lf 55531981545509) (lf 3473779))) (node (node (node (lf 92368171745412) (lf 954863185889493046) (lf 92368171745412) (lf 92368171745412)) (node (lf 90068884478223274941366282) (lf 1053954471044661324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871749) (lf 7969759136447480545306) (lf 130305886871749) (lf 130305886871749)) (lf 811091)) (node (node (lf 14161240211) (lf 123156577386536) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 1103496267310956556) (lf 106114751783085) (lf 106114751783085)) (lf 12544308436063486623764) (lf 3162383)) (node (node (lf 10478020867438799962132) (lf 123157785346106) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362575931) (lf 1103490773108179006) (lf 4362575931) (lf 4362575931)) (lf 12913153249393488019486) (lf 3342667)) (node (node (lf 15235080355) (lf 7896071254737473241142) (lf 15235080355) (lf 15235080355)) (node (lf 6778560517) (lf 5534689831825006821388) (lf 6778560517) (lf 6778560517)) (lf 15504007335) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 92368305684520) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 7822338323837052616762) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575865442438) (lf 6272586616372495335436) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 129207851638955)) (node (node (lf 774704907278172292) (lf 1053958870366240852) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538393350181) (lf 1053962166686482522) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712335) (lf 7305676356389798494246) (lf 1712335) (lf 1712335)) (lf 8121147495)) (node (node (lf 12282224791) (lf 112161729380396) (lf 12282224791) (lf 12282224791)) (node (lf 12282388627) (lf 765696606900404250) (lf 12282388627) (lf 12282388627)) (lf 122610110881991) (lf 3490077)) (node (node (lf 6375596059) (lf 13691027532) (lf 6375596059) (lf 6375596059)) (node (lf 12953575583) (lf 972891876976427088) (lf 12953575583) (lf 12953575583)) (lf 53332690018337) (lf 3408225))) (node (node (node (lf 1409392645) (lf 12886007872) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 8486421113790339317824) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979623499) (lf 6272568606372032331796) (lf 58829979623499) (lf 58829979623499)) (lf 1925351)) (node (node (lf 1302663) (lf 105563585773596) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 1103464381204840456) (lf 1433647) (lf 1433647)) (node (lf 132505178595533) (lf 7674728333653995716650) (lf 132505178595533) (lf 132505178595533)) (lf 1007675)) (node (node (lf 87970997764232) (lf 918828890037256236) (lf 87970997764232) (lf 87970997764232)) (node (lf 135802505322647) (lf 1103489671851704356) (lf 135802505322647) (lf 135802505322647)) (lf 66526426882133) (lf 3309867)) (node (node (lf 53328528777233) (lf 126458199326806) (lf 53328528777233) (lf 53328528777233)) (node (lf 11806208975238779502624) (lf 1044917586049024008) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 123709555343520) (lf 3441003))) (node (node (node (lf 1105927) (lf 819211) (lf 1105927) (lf 1105927)) (node (lf 97318121808009) (lf 1080969471739166784) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 7969849206241004863510) (lf 1679437) (lf 1679437)) (lf 16175145169)) (node (node (lf 1204243) (lf 1008892086491807772) (lf 1204243) (lf 1204243)) (node (lf 1564847) (lf 1103463281961631756) (lf 1564847) (lf 1564847)) (node (lf 14698586323) (lf 7969930296323065118788) (lf 14698586323) (lf 14698586323)) (lf 3416479)) (node (node (lf 120409073868947) (lf 119858981978166) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576050203) (lf 1103500667370799146) (lf 34638576050203) (lf 34638576050203)) (lf 12765696389844703002650) (lf 3522875)) (node (node (lf 1335331) (lf 15704342628) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 7305793433487435923464) (lf 14161600707) (lf 14161600707)) (lf 1603345245796859940) (lf 3408249))) (node (node (node (lf 352267) (lf 1008906381418037302) (lf 352267) (lf 352267)) (node (lf 102815948431523) (lf 963886876543598676) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886822541) (lf 7969903251635556663322) (lf 130305886822541) (lf 130305886822541)) (lf 2007267)) (node (node (lf 1243008891726479364) (lf 131952670539816) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 132504104607919) (lf 1103478675661520916) (lf 132504104607919) (lf 132504104607919)) (lf 1098997070630109380) (lf 3293455)) (node (node (lf 88521223397525) (lf 131953878499386) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362575901) (lf 1103490773510832196) (lf 4362575901) (lf 4362575901)) (lf 123710025195679) (lf 3178833)) (node (node (lf 1351717) (lf 8486421108292781178934) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 6124985642184786214924) (lf 117111747289221) (lf 117111747289221)) (lf 135805189808295) (lf 1105931)))) (node (node (node (node (lf 1597575) (lf 954857688331354156) (lf 1597575) (lf 1597575)) (node (lf 100616656707747) (lf 963872581550260282) (lf 100616656707747) (lf 100616656707747)) (node (lf 4765294601) (lf 1044925282898968588) (lf 4765294601) (lf 4765294601)) (lf 15906726061)) (node (node (lf 7527046286980775231620) (lf 119855827943514) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 123153356193888) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 1044939578295173158) (lf 14966972615) (lf 14966972615)) (lf 7986798647)) (node (node (lf 118209782210711) (lf 123156845821996) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 1103472079396962336) (lf 1499191) (lf 1499191)) (lf 122609976533143) (lf 3277089)) (node (node (lf 10805829787) (lf 13691191372) (lf 10805829787) (lf 10805829787)) (node (lf 12819325087) (lf 1103503968992739416) (lf 12819325087) (lf 12819325087)) (lf 1585320401457315872) (lf 3375461))) (node (node (node (lf 4630814725) (lf 13691314252) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 8265105220901695832128) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416455883) (lf 1044949472692011028) (lf 120410416455883) (lf 120410416455883)) (lf 1925295)) (node (node (lf 1695903) (lf 123155772080156) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 1103475376321282056) (lf 3154468903) (lf 3154468903)) (node (lf 131955422773452) (lf 7969849220534656024624) (lf 131955422773452) (lf 131955422773452)) (lf 2007277)) (node (node (lf 118757994446984) (lf 981879284820557868) (lf 118757994446984) (lf 118757994446984)) (node (lf 1107986125593821334) (lf 134705745002532) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6510288981) (lf 3244337)) (node (node (lf 10625756967207516225552) (lf 123159932829786) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953567392) (lf 7231871349203642138632) (lf 12953567392) (lf 12953567392)) (lf 6778806339) (lf 3408241))) (node (node (node (lf 581639) (lf 15704580202) (lf 581639) (lf 581639)) (node (lf 792726454291169416) (lf 963882478497087564) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535388872717) (lf 7453367393773962166294) (lf 44535388872717) (lf 44535388872717)) (lf 132507057660081)) (node (node (lf 1812127763) (lf 7895981175048344272936) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446957) (lf 1103469879031496716) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134467) (lf 7969930297422576746566) (lf 14430134467) (lf 14430134467)) (lf 3178761)) (node (node (lf 8043618171440365453450) (lf 128655075131446) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911276715) (lf 1103490772168654896) (lf 105015911276715) (lf 105015911276715)) (lf 122060489244874) (lf 3309887)) (node (node (lf 2886000675) (lf 131956831289446) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 1044942874816839688) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 13208400238163494748198) (lf 3506553))) (node (node (node (lf 1400971) (lf 1080963975456096310) (lf 1400971) (lf 1400971)) (node (lf 129205167022243) (lf 116556286427220) (lf 129205167022243) (lf 129205167022243)) (node (lf 1062962225558880396) (lf 7969786161343779700768) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2023635)) (node (node (lf 10537312389) (lf 7822257249148155150376) (lf 10537312389) (lf 10537312389)) (node (lf 132504104607913) (lf 1103500665894404116) (lf 132504104607913) (lf 132504104607913)) (lf 1098997070629994644) (lf 3211543)) (node (node (lf 720662262378037388) (lf 117660629778496) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34638576148527) (lf 134705745264708) (lf 34638576148527) (lf 34638576148527)) (lf 15101321423) (lf 3473749)) (node (node (lf 10773096719422698307588) (lf 8265105215404137693238) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 116561454579844) (lf 7231790286609372577804) (lf 116561454579844) (lf 116561454579844)) (lf 131957033582760) (lf 10470121500))))))
set_option maxRecDepth 524288 in
private def p30781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3502686c0671a19113e040844e813f01ec04f409b80f6026a116c06504591146040845084670194119422f80ca08ba118c06504610a2603f8288850301fc140428380fe0a0a67fc07f19fd0a1e03f828689f31a4c27c441380ce104a090c0630241026603d8098812f01ec04b409d80f6027227fc69309fd13ee34984fa89ef1a4c27b44fd8d2613f267ac07d19e9056e03e815a82b301f40ac415f80fa057a20ac0670829105e03384168823019c2084d2987aa34a2677c06519dd387e16b83a49c3b0b5c6da4e1b85ae030a398c73104dd375e6eb806a9c3317240164e178c3a1b026c5c0cd1b15385615e80d1075a0b8a709c62508f1374e0ca805d0656374a708c02b0419383e2d684c28833019c20c4de1847e37826eec7010eb51d7e3c9875e9aef0b0c02e81951bba1cac6bb472f86521cba395c72b0fa61d6a3b7c7610edd042e06c810a9c1b00a400a83fe9b1f03646c74d1b808a346a705c1a10185382601584009be7128c6f94e07822a03c2702c1e3041134063308251058e0efc18346f580fe3402037c0410bf601ba057c6f5015d380e24980c29c0312540614dff84ba01ba6fec12d0a491bee3dd86fa9b9b01946e6471d8e3a06fa6fdc059048201ac00282149b2336440574df9857e35da6fbc07f058a030a229c08108a5364e0578d93021937d62a585b688ab020422a4df380ca0b1c0614df183a60f026f6c19500ea37b26f7c32b0e5d37b606f832b1b5d37ae6f384549bd300bc0454de7803e030a37cc6f9015d379608b833c9bc70a3417146ef8dde02ba142c285042d1f2e3f487cb0ce53786066872e9bbf016411d803300d537761ab83829b3b1b8c39f4d85875a0baa397c0591b3a1e4c3978215001a00146c24d9d80b21b9c3828d9c9b23364410d475d8f761d726edc66106051cde3c987369bb3079415847698ec21da2102c1e50409375e6d881ba9bab1b8c3764dd381be042a136c35704d93746266856b0aad373e03b826c8ea31fa43a8471d8e021c726e6c5ed082d36ae03d82a51b55372e0e681809b93074c2db4dc78a9626e26e2c1b5077d370e163822c9b8314bc09585249b7f0dec1df46db8db61e0269acd3b0b3d1e2e3f4878a8fb31f6c3ec46f78dee02ba3bdc7e90ef51cc63988d3505c536f6111833a9b77089c19d4db983a20f026dbc1cd030d1d3e1ad86dd8dba1d3a6dac497018536ce3e9872a9b631c74371c7d30dc5362e02e823f1b1536be02d80af1b26044a375c7e30dd535d66ba82e69a0719cc35e8d030f9135fe2e986731afe1e7a6d6c1e90ba51fae3f586bc9b57012c04b47338fc61cca6c8cd910e5536a60e883c29b4301746d04da782520f0a6d2c0c905320b9a6d1c07b0082025a379c6f3015d36860ef82169b3f0f2c28684088e83016c3a04d9d80d6000c0854d19808a34626cdc08705c61cf637587e30e7936660408d978922030a6cacd93015d1d063a080ae8e031f4c3804d938e0236463e986f28e831bd4697810a8dab1b543a04d8f80b60d3408587470dfb1f8437e4d7380d602bc6b986de8e1b1eec3864d81839a0f0a393cd810e4d36360c9810a9b1700c40354d898fc21c9a384c7e30e111bc605787090fc61bc26c3c05d047a0ed410a81bb0e4e1f8438d415d80fa0572381c7030f761cb26c2c10b00d6360e37e8d818fc21b7a6bfc7f30f91083e03f820e9a4f02046934d7d80b6042a6bdc03d03fd35e636a872e8f6b1fa43da42858e5e02bc36a86f6841f0b3c1424207840e005c107416180fa05826bbc1df0429058607381609aeb02bc39d8d738fc21bba6b8c06505a6078c11747c38c961b6636c87c29adf011c6884d6d847a17726b5c4a508f135a603e81609acf074c1e14d658d5a046c18a833c9ac715142588d3c83df07b40f786888db71b6c3ef4d618d261b026afc11b067d342e34b86b08fcf05140b746d78dae1f9c6854d5d8d621a346adcd530fad35266a4874e8dbb1b743f2c7e50d7935666aa859c8a1f1a74203850e9a9f1af42d08d4f0fcd355e2cf8d558f2e354e36b87e70d7935460f3802c9a9f1fa43cb4d4d8d2613542a4810109f11f363e686728efb1f6c3be47798ef21e263f987889a971e246a4c7f30fa91e0e3f987829a8f0d9c1b4831905050bde17b80c29a8b194436045cd804e00a42e64d4383e60b441414d41859a0a0a69fc61d088e11e269ec6b10b3a34ee3ec87db0f3134e63488535099213b269bc38d06cd34d63f0873a9a67127c0d7851f0b211d663f087589a6310845f247678ece34be3dd87029a5b02d405d802c9a571a3c2eb81e98d7a1e8c3ed87ea83cf079c0f486888a4f1aa429380670932104a694c06709321042693c49b08a9349633182cb1a47128c0614d21834a1642259c48509651e463f087909a3f16ac24a84c29a3b02f40ea4d1b80c2095c0374d1980c2096c037452d8a5a19fc2934d178926345603383cd0825344e24984c29a2301840374d0f80c2124c2094d0d89261042685c68d0d79342633c86c09a0f1ad421b8d058aaa1af43c48d038fe61f92680c2d1050933fe0f5828099fb1f5c3d0c7e90f4133ee33c8cf98c4a1b0267bc6870cfe089c19f4cf581de056a679c4d909b600b2678c2df0c9d33be0f582cd046533b635a856b099a155251fc53d0a8a28fa4ffc53d0a8a27fa358c68d0d6133ae25684b114c9) (ReplayFast.packedGroup 6 0x6940614f3d8942105a5e8cf3d17a2090464c4f3d847a09245e34f3b89ba3b3279cc5bd0ba93cde34d86b09e6b1b643ee4f338bea08ca043cdd5010d3cc60678dde9e5f01fc16780c29e5b036406f8bf09e5703b46b44d9380b6364a794c05300593c9e2e286ab0d111cae39583849e4b0304791c22f1e43005c6884f1f834e039c0904f1d8a2e3c6e24f84169e0f12647834d95831a36540884f198552026a78bc38706260d9278ac095030d3c4e78983c29e0b074c7824f139c8e16da788c0431a21313e1938c4e9aff16ec2e946bb899214cc27746b98d761ae42dd8d7e9e1f13742b04f0d81c60562785c4d709ed3c2630d86c09e0f0f542094f058b6e16c41e18e47077d3c0e2e88f018ee21eda201c05107f90fe61fc801908053bfe16f8efd89623bee3e48ef98db2193a77bc04d1deb11c41e783fa9de71e043e74ef189ae13e2777c4471d093bb63bd87a10ba219bc2764eeb89ae13f2774c11b1dcf1ab42974ee58d5a0cf2771c4d509f53b863e487b10c193b7e26a84f89dbb1ab408d833c9db709ec1b54ed98ad2158276bc67b0d813b560e883be9da7111c2af4ed18f2e1672767c6ad023615242944ecd82a61582765c77d09dd3b2617f83c28e331c6435e4ec7820a13f2762c7950fc93b0e2a084ef09da03cc1f08187090206d425285a49d83135c2af4ebf85e2030a75ec6750d813aee31a8eb98c66030a75bc6350185194e32986c0838b07140614eb5820213e2759c2d70c893ac617e83c29d5f0bf41e04d5b9ab61ac2756c27b06c93aae0f282829d531f643db4ea785f20ef2752c4af08c505c60dc81709d4715ac6e88dc58f161e5c6e2859e9d4316f43064e9f8c3e1b0274ec4cb0ab13a6e03d80c28f9b1eac3a1476788a611541e784808dd3016c28687cd0ece044a085c03700b6031c74d810b0dfa1ba274dc16b010d3a6615e83ad07053a5e02080989d2b0b2c32d8e93892e1912748c5831d1f13742af4e8d834e039c0ac4e8b8c4a11fa6edc2591bb53a261938d7c9cdf011c7374e87875a063c6eb4e8589ba15c42af4e83824214640a0417781c6067c0bb81589d0305640ae80ef0abd39fe280856e9c33172c70c4e7d85920c1273dc57b0b5d0f661ec83d70d1139e619580d91bf21c0c6be4e77848237e273ac493082539ce26a84f69ce3196c1824e6f84ba3442736c305060219641314e6b83b207fa734c4a10825399e03181ad01853996352857b0d95398e6ea80889cc3187430c4e5f865235f272ec3291bf1396e0098d109cb31d7c1c24e578596030a72ac3251bf1382e0318e0a9ca70f342f484128cbf12fc32f86c09ca30a9c3604e4f8b560752726c2a90d81392e31182b29c930104688438b8716030a723c2c91c0306c47004e33836238ca722c5c30c31390e31680c29c8318843604e3f8c3e0aca71ec0e1024138ee02983fa9c7300c40354e1d835a018c70e4e378dba0d626d8c49f1b6138d61e684109c670b5c6914e29893e38a2718c703043538be30d86189c53147c20b4db1879a38a20decdb1037938b624f84109c570ca46c64e298a3e1042713c10d1c4b34bc3684e2380560ff2708c50d02251bee37d86d09bff079c1064dfb894234526f6c74b069937a61948d9f9bf21c0c6c64d9b8f0e19ca6c8c0451a21361e23a809a9b0b0f341ff4d318c3e0ac2398c077051a076c39847f387a60f4434447358742030a391c2ab0d8109be01e81db04de07fc39187348fe300bc6eb47ed85761fb23f1c0c900720a643f147ef9af21b9c03543418eea1f3a19cc3390d020d023f6c0d11b0d1cc615c87308fd3006470847e380e6366a142c05d05091f8602e8d908fb7032c6fd45278a4e14a2136c07704d91f4e15e8d848fa30b0c6f647cd891a367a085c18d021501be030806e8f8b019c6ff47bb80ce380a3dcc0731bd11ece2168d3080d70164035460d8d661832305c6b30c15182635986088aab1ad42aa45d58d1e175210ac05d0429022e039808a811b01cc046426f80ee09ba0a4c0750291021e0398086887301e421c440980be102210cc05d0431087602e821c842f017410b421b80ba086a089c05b0225043602d810c821f016c087411180b60442044c07301111ebe257846089e71a4427944f18d2213c2277c69109dd09c603b8270887701e421d43598d6e0d622acc6b50ab1155e35a855686bb1adc1ae435b8d6e0d6a276c69109d9175e34785d68ba31a3c2e845d38d1e174a3d1c7db0f991e763ed87ae8f0b1f6c3c247458fb61d123b8c7db0f451d963f487708e231fa438847498fa61d22391c7d30e451bbe3f086ee8d9b1f8436647578eca1d5a39cc7650e711c663b287188f371e743cd478f8f3a1e3a3c3c79d0f0d1e063ce87808eeb1e743ba476d8f3a1db238bc79d0e2d1ec63e287b88f571f143d847738f8a1dca3d2c7c50f491b4e3f986d28f2b1fcc3d947938fe61eaa3b0c7610f291d363c9874c8e4b1e4c39243118f760c423a5c7bb0e951c7e3dd871e8d9f1f8c36747218fc61c8235ec7f10d791f3e3f786bc8f931fb435e46738fa219ca3a1c7cf0ce51b4e3e4867286231d0c188400f8da6003a368c6d1001d1b3e367800e8d9b1b340074dd7819601646eb4e2186ae065416083829bf301746fc4d8d81be016c6c64dcd892637326e1c0651b85374635a8dd09a8701fc6a14d4180fe)) (q (ReplayFast.packedGroup 6 0xd9a7c2c019003e00940158cf309f534b669684129f0717b47a64f8188e20f3c227455b8ab635a27bfc1ef04593df62a9814881bf064c06f81129d13066406c8e8887bb0f743444f7b857e08727bcc19902253dde21f8e909eeb060c0c380e31ad137ae0408dea9edb127430883dd08a11d3e2a38bb91ee2048c3a74f678c82030a7b2c7c90f6218227b0c065045e008c0614f538fae1e842e84f0389b20ff2765c3eb1d8b16f42e84e4582361ab46ad4dbf8d4e0e4c3654d5b89ba157c783852e98ef0fa42e84c7583463cba638c53f18df0fac7764c6b83060604024809a988f111c23f4c458b76310e2e8846118331dd43d34c158f921dcc2334c118b7a3c0c304434186821eba607c5c10c1122ae3128095056122762a68ef090ff020403f8e44902f059c61c887f02ce30e4040807b00fe21ac44e88ab0c3e186440b82b1056616e416c81f70c96226c2e948ab816a02cc322489d869220ba44dc7710f8121fe455887f0692206a44bc7710ba522566858cfd1afd059e419816710d5224e2568648911b020403e856290f721ec60a8459182121ee22d845d18c121b62588754909f195c26146dd895e35620b3c82f103a01c443681670dba1ffa3a7c4d50af61a9429446dd90061a34427830d06e21adc03d801300fa051435e874f0eae21ec1ad829506f60c9419383bd188a3d4c621435d85fe359a0b3c81d0dba01c443687ff111a059c44a826b061a0dc4449874e82cf09ac18683710d1a01ec03f81b70e9e0d741938c0f02ce074c623435d86e20c34135874f028a1a3403d807f113a3dac44d853706b9223636e8853103a01c443687ff06e21a3435b807b00fa306444b8875111a021435e875710f6224e0a288771125306640e869b06e21a3435b8d530fae150c3584c0d83a60efa43dc30d181a0c9c1ad4875810201ec01280130c3a31aa439c3f10ba121be1f886738ce620063c084ec8dbb207436e8c7100f601f47b3880090db01ec03e8f668dbb20741b8868d0d6e01fc03e86dd18ea21bc3f288030f1221d40a28dd110e615142a4886d18de09ac43d486d8d2601ec03e85491832021470b886c98eb2074638c68d06e21adc6a987d70a8a3cda629c5bb0bb530de13588798b7a182a36ec81d0a8231c43c08c370cd21a6c27683eb10f10d761b886b70dba0d7261bc54106e21a3435b8d5a86bb0c341b8826b036e0d741938c0f18a6059c0b48c47026230da638c3710d1a31b635b87ce910f18844434c6b87fe11fa61cc07b00fe0bf4373480780f601f44034bb98a8e3b7a58bc80b03f62162443c08100f612ec23e4877810201f42ba8562900f07440c14805899613ba401c08100fa1fee26b85648ff300bc03547f58ad21b2a038c07110d5178e2f186888eab1f2436c86488e9f1adc03f807d06ba2c5c36e474580f6004c03f802305620acc17c820a8dcf188c158451d8f621d52269c7c90f4a1742268c68d07031f0c3e4437f83f635fa196c5bd0ba507ce762860a836f1adc1b881f281eb1adc0f9407181620084090807101ea02cc1d2851d0a321b2a07acf650ffe20cc038832d01ea04ac35b8373028a0efc1bd81b6865b0c3441741b786b61d5c34686bc81eb008405881211ed6213a038c0b1004204847b5884f0162008409081b71dbe3d9441980b301ea0e940388e65016207542694071804202c40908071068e39944434071900601fc03e8145065a31bc638812905820e0403840f58162008409080f503a63dc207ac3a70162008409081b71dbe3d94419807b00fa134409487ff028a0dfc4378877187230645dc80f5018a1d141a6806b0e9a1b9a3a2c0b3004601f411a8241045a31b21bfc7ff10a60c340a283730d1a1adc3a78021025202c40908edf06fe0e040388541108d01c6059808100f601c4011807d187231dc60c8bb906920c9401b8059018a01ac63686df04661bbc24585f518e913460588021024206dc76f8f6510661344269c80110ee0514196c07b00fa0cb461c44d19b7e1ffc1868f76865b31ac0b58c18836f02c401081211ed61a347b288330d6e0424059807b00e201fc011807d024604947b68f6106f60e943528f71109e1fe426a831d0d1216e43fd882f061a1a6c3fa87ff10a60dcc0a2835b18d62ee460c8c6f06921d4c0db802f00d61d143d186df065a134426981df0d991fee2a288528ff303cc34686b707861fe443b830d0ff63dd440347fb8d1a1adc2a08f7510091fe634686b70ff2200443783731d951fe634686b7061a3ddc40284cb09de1e043e7834906e21fe417c87fa9eef1a3435b8f7586e605143a74f738fae1ac27b8c57b0b613dbe261847c9ec3048c1df8f609edb00840098693020d200e1a388029ed7020403e8f6989ba15927b2c86b1eca02c4059807b00fa0e947b3c1cd03053d967b0888b839a0efa43bc86f0a8221da443c8870a82222a7b1c07b00fa073c0c14f61905e0d1c41d4f5f8db613ba765c4cb1d961faa779cef309d93d7635a8d529eb71a3435887d71eb31e846a9866b0ba53d5e35286ca9eab0b340f5822e9ea7092c7024f51809a026a71bc11b09aa13dc294852b093e34520f9c26b1c6d07c60f881f30d113d3e34481f306d53d360f1824f045d3d2e06f8d929e933c3c22a4f4780f212343774e6b847639aa7a2c2a101353d0e0d4836302b13d060d180c29e7f) (ReplayFast.packedGroup 6 0x433e2cf8d3b9a761ac2763c3f71d8d4336346868f13b5432e0bb85b0a19316ec83d50c7a0762622862c68d10cd430e1628288a18307447ba4ed18f163b4285fc34b11d1429e00c820a803f007c85350bd85f20ad285dc9af217325f41a38952a16f41ac4c2509fa13e260a85ac9c9216726041a38956a163070406150af8cce1ac2853c0bb08a93b0e3eb87df0ef61e6c761502787c23e8a05cc0b9204e429a856c6a90a4942ae11c85dca1531e043d350a7893a0b44144802b08a942964618377130d428e19e81a701ce056a850c34712b9427e1a38958a13b0d1c4b0509b873640ea820c38d2081417e46483771319303e82f8c0ea1331294324471982860d9a0bac71902e9425e2dd84d2a12b12c46aa50938f7e1922848c5c11dc1423e258864887330e6419e5027893a409a74ec4e10d111de626587791d3942361a489588ef31de42764f018b7a3c042e8508b89c20474773508980a60ffa813c0b9204e115400f82730102030c1cf86cb0d020d9a843c39f1fb142160dc8d56a0ff0d2c4564d4b9a961ac283ec8ad069222ca829d05520a5409e1b18fd8817302e481350778a8213ca05cc081088610fc04a907f20fa06140c1856109ca02e415a81e5009e41da05cc0b9038237da83ed07d20fe02e421f814d1e5e4102812c989204a27927fccff9027d420e47190818692253205cc01d01720a22815d02b106d41f683e8081087e41fc04a814d2102411a780cf010c19420600e81e51d7e0ad283fc15320fb33ec2b0507b880e176a83cc3eb1a71409e813906ea0ef0a2405c802ca0eb042428850738fbe1ac2838c7810fbe342a837cd090ac141b64638377131541ae1a3895aa0d3074c2d950678d1a1a444d75065833e030a6cac05b1b293b863598ee0a0c706e46aa5061918e0dcc4bb505f9d52342a82ec6651aa5225e44b87b6a0b740a482cc96506e622da82bc98506ee230282ac8bb06ee25f2829c9a7135641463479034a09f12c4327504d918a0ddc4c4416f837205ba825c83706ee1ff2824c1e5208f0b44144504585fa0ef2821c1eb059a0a22820c6cb0d463fd281fc7d90d6140f64c489e520770d1c4af5039931625841a389e6a06f2cc45d285991735409e21f8081206e3f62597d0270b2a166c5975037859e3d0c0d4801b018540d635985bd1dc140ce4b88373118140c635b86b312e940be2a08533137940b641b886720570d1c415502986ee0dbc45a5027965616645cf5025869623d2811c97506e623127ecc6c11f9319d436541bd819606f2741c1af1d053e3635f8f8c8e5f09043974c4587d2311271bc5491c6d1ba60cd86e89cf3066473c4de1857637827d6c4a51f591f9e1b987e69f7f187c7ec408b8072022a039c05d00e5031e02e80c69f7b3ef47df4f7d832e3df2735c0331cd53cce1648f4084db0b0413647d381a21f4a102c053040902260d58fc8806f00dc0444e4f85aa3cca6a1c1a51c9d1ee606287b88ab706ac2ad46138c26350a67fc2cd19fd408602983fca03f012c106501d85a20a0a80dc45308a2135c1e784fc850f114c228802b07b63b34143501987fa13da80bc1530ac540560a985610d0e0daa809c4a320230b44061500f895e1672806c68106c9402e0e985b0a01307442d9500782a63fb2802c6811a6d400e189833aa0031efc3254fff804e00541054ffd8d0a17e2051c3290482036401880a31afa02a405087ef8fde086a051c03104821c146978d790dca086c051806a9ff71a1c19f4ff99c7a05027fbc28d1c293fd624e82d10c2a19127f9c1d9047208527bdc1df1ef53fc635284dd0b0a1492787c5851e1d3f0602781069e730fc479c4fb986f224a27d6c4231f811ece7d68beb0f662fb27d6cfb91f5929ae1f48a6a985f30bc5ef8087805e021a2adc0ef0ab53fbe0ec82c30429081612c829f04093fb626b85609e1b06ac7864feb8d121fcc7f4c5c700593f9e1e68d0c9fcb17a47344d4183d63502043c0c5010e01aa7f1c0cb00d53f8645688b103f623027efc3010c460c1a7eec031019a01aa7edc1e304653f6613d82ae9faf013404b4fd5803210427e9c6790cea14ba7e8c4cb09d93f3e3cb85a49f6307647d84fcd8e52085a7e5c7d70ef634e26aacd550b493f262ae815a9f8f2124203885a9f8b066c7e1c50d02193f0666a842919c11b3e0cc8fa4811305ac04440c780ee077c3674089818e02221a1c6ad068501ce03982bb01921be25dac41b17693cd679a8648837b06f4035408b8532022a36dc6db0d6115be38387610add000e066823f05761bbc6c986df000601aa7dfccd50856338a7dec41f084a336a7ddcb8508522dda7dcc425084633927dbc1df0509368615f8da09c6f1ab471b4fb597ca10745ef4fb38c461b027d8c2371f152f9e00f8011175b1a4c1ff445d97ce11745d64f8782a63e1a7cac6a71f293ebe0de8dde9f5b33842168ce29f571b4c3ea4fa98d0619f42954fa788661db43ef4fa5858637ba7d1c625012a12027d0c0bb003e3e827a5c1931e953e6e3528f9a9f43188430d84509f3f16ec2e84f9d899213b27cdc06700c613542954113843a1c0c0894f9982a606027cbc38d07813e56032806307360c4c1a14f9383ee35fa7c8cc711da1366e34e8d9b0a1d3e3e032806307260ce27c6c20b05653a660c78e989f170aec1424f898d061a1c0fa4f878626))) (q (q (ReplayFast.packedGroup 6 0x3b1c8ef51e982a645ca1eec6b307b9479e04881869f2314fc7c851e58a6643c28bbc98506ea24821eec43707b9225e2669176852f12bc6aa428f8b7a192c1478297112e21e28f1c68f22013d3e7a7914aa3c31ce43d451df888645fa8eec0ff012206128edcec707ea45fa1c0c2df06ea0e028ecc89b0c9d2a5e35a86b3152d3e462588f90a12712c4638909299db475c8cd914b06d60d9c00e82cf19d9475e2c4843f0ac5126e24d85908ff7054c3fd4ea18c62261a3bcc43707e23f443bc877f02861ec4750836aa3ab14fc8434a8987e22a228e9c6a11a05474634790dea39f42a42eb4de787e2379a7bfc2d51efd412e359904aa39b02fc25e51cb8982030418251c9829645c28ded1bd0b39471e05f84c09ad710d46b551c585be0dd477d51c389be1a228e0c3751ab946fe3c48556a37b1e6c3e351bb809a06128dcc64505960ef23dec7930f7946de1ba898ca2e70e348b951b5893611428d9c0f3030134e634c86db1a7146c61f38d38a13b42744c546fb894a15a42ce40f78df603da8d7c1e522e946b6352916c8ee714fc1f384ab09da11843b9877ea3570e3444551a98996155a1a1c11b0685382600b8e08952b1ad43598a94a34f19a477951a58b0a3cea8d1c98d06ea24a287bd1a3068e43da8d1c8e10696253a4fdc69b0d2e27ea8d0c2dd1df5467e8cf89d30a7e26ba8cfc5450a8626928ccc2df1df53dbe03d8081016a3dba544c4c91de529ce539902f0a8a466253ed17f06c909f600e81f504fa030a539ca730a862a22539ca730a7a29f28cec06300c204f28cdc07d0046452a544c5351511466629c8a76a32f151429c89bc9da337442b58ed0a32b245c1ba897aa327170430551918d6a1acc4e2518f8d361a644aa518da13e274a871d0e31319462e492837513114626472837511b9461e0d18180a30b0b14181518386ce0da403f917ea30301f403f83689a43128c690517f86320c6c016517d80fa01ec0c2517386d201fc8b95005a00a45b28bdc38d077d45e62588cf095371ad43598a9aa2ef15ac6834a498d6a1acc52450d1a1a211fa8bac2c5050545ce1c68d4705a20da28b8c4a30b2145be0608590a2db0e34365516b879e11428b4c4ab0a8a16728b3c1011b6d36ee3558dbaa2cb131c27b51638bf2454e25084108ab3050c2ac51078626454a78bc3871e2e1ab488351618286457e189839b06cd4576189839b06c9449e35a9126a2b70c4c8acc39b0d4e454a86ec387077d410682090dca2af1ad46ae51558b822a9a8a9d10706c9450635585c70d11439e024809688a7439c8a08452a2a30d2c475514f930e0dd449150a1a142261a8a6c09107ee12028a5c36b06ce0b3c1415149820213f28a3c4ab0b3945162a285d3228733f43585141803e44fe3498e40a27b1a141b250e7803e135c2b081550d26439c3604f058a9a3c120b8c08502e144ee1139116a273188c6b04feb8d563faa89bc53109f144d626b8053009e13f2899c2fb05690c8e29d8322a2630d1c4c4508787d6379e765880190021e9a05cd0ff11620dd445b401f9bce44c405c801f0102127422a802b0c6a0a0c8068ced873e030a05cc6211bce007c04080b9210e18cc75f43238ad633b43c687850f460c8c28851319bce114e24e8452a25f43d44cf512d87e23bca895c53f07d613b2894c1cf0b65449e2658ef2a24b0fc477650f9844e43e2891c8f10692256a825c3750f9d02e682580b9115544860138282a23f0a0c1b250158a1a30226f3d11f1bcd0a1e80a849d050d447e81e90e79f42020424e8eb69d4309a475050dd871a40326e1c0171b8540f60aa839f0ac23c0633f86ca9bcf379c7804fd992fa43cc4a98347135d3d963ee87ab0bb5379e8738de71eca23148738fd9116222dc1ba88c10d2210d486e4f659bce3f648798f652079084e1098c829ecb3f6487f869121ce18c421a90dd1ec9447634b895ca2370bfc1de51198596198a88bc313222b1aac19f4ef38d223bca889c6ad023614a2888c4bb0b65443e17b83c2a21b0b441b2510b897616ba884c2f50185441e6a09002a06b1a3c86e4f658d66275482b85c11ec93ce61a3898488cb24441a38914813f012c04f43dd87e21a443e787eb206a1dd43b88465052a3ce21edc3db07b9441629b8541150d440e1a38910a20316f435984d2a1ff0de41bb8914a1fb127406150fb86260e1c1b350f98d56400a872c04b01313c068798fd92175379e8728f0121ce43e4806839f010218cc6f38450a1f3030417884510562006404c50f78692239287ac97b068e2542874c2671d2e0ad2848c34b11cd414e27281570ac13c067ec8f00988b12ac6224fd9871a3f62828c49108a13c0613490e521ce10d431890f320a643a4828904d20ae3a843db8f010ee20ddc76283f112f54146348909120a2431a879c39b0d4e1b2a848c9d721222752878c3f11f393c0645c88c107e23c02877c3131e4d43b61ea849908a143ae3598d52a1d3276c82f905113c9439e0a9906ea1cb02e480a904aa1c723e41a28962a09702e4825801f010240341cf86331c35403680686caa1c30d940d4815aa1bf1acc2de8daca09710fc0408435210e3f641ce86c1071a1a2c061904b10be215486ec6b30b7a3d9286dc469092213dc26c84d708a9436629e86b0a1af1a9434450d5892216ba869c56b1aad434622a84910901) (ReplayFast.packedGroup 6 0x466c43381c58f4616bc2db857f038919ce149854d04f9184e1e6841487bb16f43044287893a37aa00ec01d050509f61498dc504fa0a1c18990c714aa0a1c189867b061609f453c8e410c261acc2de886f0d1e43d41f883dd123a2444265869b0ce50f761ba83dd216521be3478981129e25ec265869b10dd184e14986870c2529e6143831304fa29e4881828f213929e652a828706260c2c343827d0526184c4c084cb0b7a1acc347894f0d363eaa143c28704fa456c0a5919b20563aea52ad15b217209f2143c27d050e456c84e4287850e09f453c8a8114aa0d1c8ad895e94ab0a3c52a891c851f1acc1474a8192320b7c1498a810af63f62540c9a10d321f0e35887c30fb929e6143897d1312260452ac4cb210d24de34c8d5c84fb09f414989371497152c4a4c1cf1ee124de49b89399b8a0a4a49bc31306161a1c8d182930ef3184c54d868f139227944de89631a9616f48e946138aea3b3213ec9e5135e09f4525861305261de44e447e5871a39923bcc5711e751b468df87e4853b478414e431186221b420a5c39f02960d9a309c2931b8a09f43098a55127225243bc893694ab184c13e8d4b0d6a29e45408a5514de0dd48964a798c2609f44d78a4b8ef2267a309c27d050e292c54d8a79150a2a24530427d8526466c54a86b51d6e372c0e89173071a45b41e0814b06ca15fc6a082c50c260a0c0f2827c9d6f19d472089e512520a3c4f34dcb952a26bc49491b7209537160e8917a9a97132c2668a76952b0a1c4e44a49873a44323d1c4b501850a1e149919b02a615d41b3914b207a405c1ce801d050e475c06143238d0e476a149c32313963c5c1498a4923d21a046e54293852635341498a49152a1e8c1918d4b0a7626d26a5c9c11b8a26d2676c53b14e9292652483230f460c4c85b4a49a2b21e8c19190b68f47276c191c323139e33b4191891f10a6352c3d186b306261a0484f917322da372c0a5858d14911e8e4e98323864633b44f2831312be1a6c42f88610d021e8c1a3898922e645b46e5814b0ad2163475b8d6313c51e8e4f2895f02a645cc89843239e2e0c8a232c6d922f10c8e6768681064647a46e543238f4633b418984650526352c3d18ced062642cc8cb83229a9733b4343815305263b342b285890202441a3d1c2931a9a1a3c676830b06261acc2de82931a9647a43d14dcba2e647248b647a392c626f435089c9099a1e8c3c68dd1028604046e5510789fa0614238901a9a970a4c676868710d6219c6a589c9200e054c2b2858923be040480d506b8d521a247f4c5c51fd108862e382210bf13d3e1f091649dff14f44d94ceda35633b48ad918c9d470fd427e4de7937235344d54ceda35633b26e2cd37071a050c7514ced99da37146a691969b8b467c676cde70d6a33b43478eff231626243e7878f052635341a3895f1b8a26e277fceff1e2f35341494effa2b6379c676829308ca0c8e8c786b5064647044a743238d26463c2de86b50d1e0d1c4bf856b099a0c8c21b90f51c82358c4c54de7a356456c1498ced152a42ca676c2931a9a46ac6764dc5a2c23742676cced1a971ad414986930d1e2794494898d137a46dc2b584cd1a0e267c7208eff13cd33b614989c9152b054c1b3869309ae401c3638f4e9497292c1ba893e938f1ab46af42938526272c4e38293152a45cc0a1815319da15046a586a522da15a42a0838d1b8a27026a5c38d13823a8c4da4ced8526269a54ac9c7052626148ad906a938f0a4c4ed46bb81e61aea149cced0d4a469414989c722e645b403e814b0b1a247c54a89cf14930a3c4e888511d6d271e149891f0526271c67691a5152a260c4e785bd0d1e292484f4d038b7a1a3c0f94a49a2ba09a41ba81f2938f274c149cced234a1a941498d03138e29246f3917322da3c5c0a185690a82247448891a90d36352a6f3c6a5122a0d1c883891094930e341cd8464938f0a4c6818ced1bce271c52491a50d4a4644883854106ea1a3c6a987d71a160d1c4af90a10c620a3c84e49c79bce0a4c6818ced234a1a948b685690b1a45cc0a5814300fa15044e38dc59b8a46a286fc69b1055271e8c8884d138a3adc14789c694931a948838989234a1504524894f0d3647ba6f3c2931a0633b48d2838d073642cc6f3854106ea412e1f591269bcf0a4c67691a51a060e341cd90b309960e348ea89889a0733b48d282931392279426591d4851f1a3c1478d530fca437c3df87950c960a3443c429399da1a944d78d0322e645b403e814b0ad2163478b89530d36358c6f3428f851e1efc3d087b5065a0a4c43c4de7908a3adc4d64d039a061a9488390b89a070e6c85c4ceda356456c8c691eb1bce33b48ad9103231e340c8c885412381340e0a9915f0a8240ec0a9915f0d66440c0a9915f231e4702676cde723d633b454d868f125226f44e4902f13ca0dd4825856b0f021e3c6ab91a90d7606d40a191b299db379c8f5815322be1a3c4948963137a40bc4f283750d42132435985bd1de6340c1f8830b19da267a6f3cde723d626348ad8a490a8224544c4918f23df33f43588d5d05261f5c3da88789bcf47ac4c685411bcd3eae7d586b09bcf054c8af868f1312463c4bf86b30b7a13246ae86b11bce1f5c8ca87cb061633b28f6c6330b2147ae4d7915b217133b60a98cec99fb1ac467e832ca3bf054c26b8ced0aca)) (q (ReplayFast.packedGroup 6 0x197a922c0bf097d490e0758120a2d712448b5523d802a48f2920c30d06b548fe0d58158818f0afc063473197f62fd43988bf8a47b00a41fe523b805600a418e87f28e3b063438e8d7c9b5736ac15081f49f9b12641ea8418818f031c7e652398c460aba91bc4470ac948d62ba8560a4670b5411850d58ae643542af521183a615ec90885b4a463046c09f522f8ad6167a916d2231d6e271a915c0530419488e2e2840d0bf13d6e3478f5b0cce19946d64fc78d0e1a042944fa1895a0fa4324889b0ba139de1f585431c23450c2eb47cd844e0ce22edc7cd0bb5380619c8129077537ae0e383910775365e226855e9a9316f43d287b12446174a655c5851d1d326e0cf807d1b2d31660cf8158989b0ca473b486380c2380242dc07f059a030a41fc0e701111b6e0cd8e108d77169c6f545a3895e353a299c2fb041913a6424885109d221142d1882b0d421424433902d0a721ac43ef879b00c60184299813722f6040441887fd0d6e0dcc6ae45338a7202dc00d81b5039a167c2b4856b22da21340ac84d7189913a642485a310561a8442888490a6613a443386db0d75168e424885110ce1a6429d8f8f106e3e54418836f0a120194031833f0cf60c2c343833906f6216c43186b10fae1f7c3a8877b0f360d6c0a186bb10a220dc2d184ab1c8220fa2d1cc4d00c601842d1485b9092219c34c88510a763e3c41b8f9510620dbc284806500c60cfc185868706720dec03086b109621f5c3ef87510ef61e6c1ad81430d7631342d1d1fb0b461ff40da885a989b15a42b58c9a8d772124428806300c2153c42286bb0279216e08081368d8f05146e8450b9a920d6a284c85110ce1a9433a867f0176019c03188490a761a8c42d86c70ad215ac4268c4d0a1614242af86c1086a3e844318c0f10be111c41f84c1095e3192626c6a510922144353882b0d46216c433853b0d2a342c20387dd0faa1eac3c185130652177c2dd88548d8f1a9c415806700ca018c62c8fc719561b1c6264fc78d4a1a8c7e34c598d4e20ac03186c306521b141928c589937158442646c78d8e0c9c64d5229883e336269ac5451a6a342a913c6a500ce018c26e85850a5d48963ee86b08cfb1a1433e833e9ebf3d7c358522390f207dc13482ae9d17026415a4ccf8bea333a0b7c37702dd37861948de081930254745408b8192022a623c61d188d39b61658e6c9f5f032c7d75221864a3fba90fc18d2351487639686e5243701ac0028216a43301d47a552178d1e354a7acc68f1eb1485617780c2a427152c7b852119cca0e5c1ca8db49d2b3a541dd520f80a20fea906c2d114920da4076815aa417153427c43b786ea0b7c1db52098d6e0dcc6a95207887e157a902d2010d960efc1de920385963cfa900c397072a030a805c54d201547fe2ba85b2a3fb0bcc1dd51fb8372167a8fcc04d00a205fa8fbc07b010211fa8fac07d010215928f9cfbd17d9047608e852b220e14a279dceb71e7547c62a7813a997f045419f4c818d56089c8b14a43826a061a51eca4314792a265448cbf076a32028f7c21f03e947ae0e7817f028204dc2a58f1e8be717cc34444f1899613c2748c55f0aca3a440d580c2a3d31aac2fc4d27a2fe349a8f0c119027d477e26b84db1ad1476e080917c9a4f33cc693802ca3af067c6b4414f805a053c8c151d58626271a8e1c6ad2385381e07c8e06948714d452151d386de244a3bcc5430ef146ce2a288ee913b040444e4e9d8d523a72659c07d00fe0daa645c0ff00a9321e04091b2985306c41b34c25984a32cc614829519153096643828d05323092643cc1d0522321a8e4c0b3060147061628280a37f09ac1ac51b7817a0c028dac1a91ad146ce1e7802ca353036408651a585fa0ad28cdc4a10a5d465e7d58928a2cb12ec04d515b823e0cfa8acc11b138e3b94898c2d3045d441e24f8412a20714347a550e38a6214b453950bfa36a159285cc14d0ac1349e69380fd029e03c409581809217241c29f890aa13b1aac75b8688a0970f346964e839d0604da815d15112fd3f6685f897c9f5725e413589e49e771ab474e4eb7862a3ada6c3c04d1b0d3c5e0d7813e9d9b125c25e4eb7862e00b26f5c4950979333e16a822e98f332f4667835718f105e60bc817b0281000e02e80029b9712ac2d24dc58696238a6a5c14d03820602693ccf3005a03f427c4c7f830e06140e08d6898c3046c889852d09be104a62ec09508f92ec608d8338952b1a1c19d4a8987520eac63f4a79830604c40c24a5593a623bc1a58982871712ac1c54939a1ee438a1c5c3e70a7e335a170c98d13ce0b8447c438987120e2a3b3c4e308a1007649c801c838b14f44dd401d84fa14c40e2831323360a4c8ae814b003910f623e8767087a349a0e2c1c504fa14c41498a790d261b0408081cf14aa13fa53cc53105262524437c5430a7a26823bcc53d147111ae23586c086470fac88041c584fa0a4c52582930a6207148d183230d0e0c2c3bc432385260c8c433919b029629243d14323852614c448e41c5838a1a1c27b886710d60c8a0e2c86f038919ce6308bb10846317213ec673052609f48ad8a78950b16f463b4a799a9a04040e78a791e3e0602306c2690c192a060a9856494f3040409d4a5588e616da306c4350c1924760e785b6838b0a4c8cd814b06ca0076168801d038921be1cf839d0526) (ReplayFast.packedGroup 6 0x2552582c0a90772028c21e812b02522e5456780cf006226f44bf915106960964129806b167a2d2c37087211cd60a2c73640a9814610f4054812b02522c145674b0988462e1a582cb730cea19ec58289550676094c16388eb048e2cf47c181e304162e1c029841f16f52c164de8349064a23ac1298b4a815319d433d833d137a25541a492bf04a623aa051d2c304a6096412e8235087a03cc33d89c701462e549478b4b027a2b3c59e8071019e377c36f86e11b121c849108e6b16e60a2c1dc82c91e6618cc18240a3a586094c33d89c704b2097411a812b25524afc5a183a705fe17f42ec80a301522c246c78b0496130b0c58440a9815206645848b0496874b0c129812b0cf6271c2a580f3205a4b1a584c21b0e5a362469786df1d122adc5878f311605028e5a18b0901462b0a95fd2bf16860ca458452c78cea19e432c85fd0bd214bc8ec81a522fa0752954c6750cf2068c1dc92a9059240b4962c0c30b1a466a961c6590c094b0617e8206a57f0c9c1928b04887b10f495252b18d2626bc34988e992a60d2447452af8cf6008c03f801300f632cc7c68166a557033c0668b6289d70364087443d89d6074c21e853125564abc49c52ab89d6074c21e902b137913ae29880f309d6050260cc8ef139607ec48f4a7788ce30642eb48db8d26268408d895289d703cc275853102761a4c46d8a7689d710f42758d6f164a2dfc275853101e61afc72492790c0a061c95285b71ade198459b92ab15d13f860b58fe0a55705ac15a8fe0a4f3011410581e5040e1afc7248d1b0561495633086049cf7399473d8f7105ae4a4c6da489183a216c221ec43d0a6203cc3498891233e074c92a813a95632dfc029929691b749548cf48918a6203cc349814103a6467a21ec675087a236c03692b1252e22442fe825d1a321a4c1ff802507f20f8403085310d1619e45589279025226f42928119233e276c2bc8571018616dc168863b094a11d41568a9b234644043aa89e2a4f310f403692b1252e14c433a86790a5626f2558c5310cea19e4955854314ee14aa46dc43d00da4ac494b869307f20f8435f8b8b08422e6c23a8af311b609341288b3f16d20ad414c92791231236e5798ab101e619dc33a868b0bf24afc0948a771662061c2a1816b20be276c84b88daa57f2d3429886750cf619e4589852b067e0ca49558a04a56310f403088910a6203cc33a867b0d261afc9588b7f09d610742138a7721762e2c5cd813b067e344c24984bf0392088c8fb87a2a56310f4349825504ba4ac44be854313194ac6958867b0d26271c95f84eb21754afe3498b4516ba42ec1da8543164a258c094832916154af6215842d16f149960ec82bb042d10f6448853101e61a4c09e926514ee10f42a1886b257a36c495f85af233d4afe94b8053027a05040d080630926345c06182250bd2098a95ecb7f257717a42fe443d81e614c409e8891087a29dc0a086750cf2150c2168425170a347c29289bca5731b7c035526581e614c4932443d8a6203cc21e8ac524cb13ac53b813c887b1a4c1fc8ad3112214c4079813d0282467c958926500e210f423a8e7a887b06842fe85e90d260fe45f386750d7e19e42928d1f0ae215e421e863b018529de34990bb02364aac53b52b788ea0fe295ac19923512246952835d254a224473292b0a56707242be85b0a56326f4955c6930a862682448c531254a4aac95792a7074222442bf88491096030a448c531254e1a4c88585af07f2195c4248b7f1b6a13ac44852af8cf24ab62bd9112a55714c495292a7255240b475d52a98cf602cc65983a4a54f07240d885b0a54b1a4c8cf52a394fe14fc54f529b8a864a6a950c6770d261afc03f8013004a01ec04080b51ed618641ff90d109794a7e35f9119251e19d433c8d2501864a762508524a537151453d5299808e361294bc6931b094a5605f86bf092a3492949c6750cf206940d08528a52307340a040718cf601c2947c6750cf2018c033852a80e332cc038528d834a067c802528b85b23522944c5671d1a14ba943c3931d4d4a161c683bca5070e6c87c4f0d8aca3c342af52819dda3dca711c0171c4533162148cc49e773cec016527f872636fc901c3bf077a476625192028493091c12491d90bad49f62239016a4f71a942c786ca985306ac6144feb9d6e3faa93bc5bb18ee1e9493d9277123d49ee93d874f123149de3ee92770a8a24a293dc5bb18ee1e943ee927724f3150c49452779a1624a293ac92312e609ac4ee47e3875a0af43f15249a48e09149244deb9bd63aea939c4d524e31ab408d852a9a7b1a642b58d3ca4df153427f526d8082026a767c4d51d9d49ae7658543228549a65dc854724cf014427b5265823604f2931c61f04f60da41b2868501da022430c52618cb23fd292fc07f05a236d254ac67f1529497630a8282a4b70b4c11652598c8a128c3654c998926105a58acb150472090c64c4b15991a08f46414adda4021b2a0b4c6911aa505960b28b1502d62b720b2c16902ca2b7a92ad25523fb0e4c1df438f9a1a009400c80c31a220e3c8fe5255878616dc2d881af092a018c92a8021002a030c1798d10a4af07ec4ed52558b6206bc7b88120a4a7256c0fd8910a48f00cc9235251847e4872927c02507f949360d483631d01492e2f5822ea49336741715247848a01aa32fc6c108e6)))) (q (q (q (ReplayFast.packedGroup 6 0x59449c811b026e49e472492cd167e061c15a8af31fc22cc20b2c3c30d7e05943318b6916622e6c5d083b51f9d05961e1869311b642ec4148b0502ca042a414c3c30d2642ec2fd8829129e1a6c9634829878620a246dc6750cf6357c08d8255026d20a61a38693160642ea0b2c34702ca25841a3882b24ee39ea0b2c6750cf63492085cb29076a2d8a01ec0a301e60b640b283a7068e00f40a0813711b6042c2a5851b0236427c4ad80a90cb22584180cc712001042e0b2834712aa028c079803d026e05041d3834b021619d433d86930a9e16cc180833b044e094c78e80a88603212c164857f1ccd00f61d3834b068e042c21e86750cf601b4128825704ba00f47c1833e807b0d1c1d3843d0d2642ec4ad882d10520fac5d08b4d16622cfc5bf812d03b200f41ff8b13078a0364712921e821703cc33a867b0d2623ac49c8fd911e2357c08d82c7026e39246888301008e0fac1458b0b164a042c5744165814610f45a185b31a463d9c0b2898320fa24e47e49036a0fb16cc4c1825d206d059603083bf059241f417c825d072e059403e80c31f06466a0b2c5b301e606046d18165206e22fa83ec3bf01e645441c881a9030239240b2907ca2a30efc16480610cea19e48a892af0186466c2508dfca2a3018433d86791dd2344400b801322b2103c0614fc98cea19ec33c8d5f1dd217b43004f678b6625fc4d9903704ba23ac1a48dbf12a9348e0518b430b6603cc3498141026e153c031851b023604640388fc90592348c054cad301522e6a691c6591ece17f25a1c0a3087a03cc5a18d230282146409b4d238cf6348c1df8edd1272253c128825d257e3e0e0968ba09a47018416481b11a4620ec2c680c29a4706c416480610cea19ec7c18d5f04a234440098d229f0701846eac38d0b1a4ac49004b43814625fc1df8849109638ca590c3ab07522c8256dc599032206fa05dcab9076a2b02051d2b51f062d0c56d80a3087a21ac05d47b99baa1ee205dc9e710ce06d4960898d1d124a4c05d91509d131a4c4d789db0a963a244e952c190ce0ef490092c10b1a3702960c40f0bf94ad67c18adb10d6028c43392b5077a071c05d52b5887a028c56d8b431f06263434989af13b60fac96685fb2582454409592b4a5832b6c7c1886710d6068c05dc2d70176030a95ac9db13c216ec34989af0cf63b744b1869f257e08442ee8eed0f5945465b283a916e53e0e56d89bc96872b6c5a189bc9b070fac4d74b4381461afc3318adb087a2d0a56dc0a3087a1afc7c18adb12fe360c3318ba117363f3e4c5854b0962260a6c1cf8315b620ec4bf843d0cea19ec9668d831abe3b7411192c09b072614349897d160b253c34d92c495b73e0c05181b5087a1a4c1a38adb0c8e2c146c190bb205a25544ad8e7b0a962564744c4b118e23f3a73dc347105e2e542588e7b213d360e30285fd259204ac5ca8b6501aa3a22582cadb0696028c6c18b0522a1360e21e8b051b0549de2a584b112b1360e5d08b9b0962152c4774b05887a2c1256dc34b014610f435f8adb0cc623dc582cba1026a2c140fb826695b71a4c56d9151134226d44dd85fb136e1a5c935862b13712b6e1a386750cf62b6c4b08d25a56a357a56dcf83259a0d1c34985fb15b642ec4ad8b0392ba1a5c935862b12bd2b6e0518f83259a17ec1a3834b0cea19ec6af811b1dba0194111824f04aa4b3c581803d15b62b0458392ab1a4a01aa581cabb25562c0a56dc6bf056a2b6c06c810f0dfe34bc37586e51fba2acc14c808b124649dc4904adb8d7e0ad45878ab715b6035471c82990dc224843758d82a59f068c03d80bb1d35360e35f82b515b6022c14c927712452c0e55d8d8316054b3633a867b127218042f58d5ea597108c59c52c98cea19ec95a833ea58f18ac9358988a58b0fac9404f8381460ef41c98f82a58319d433d8d5f00ca046c0d1919b01854ad630282270bf9370633a86791b814aa633d86bf00fe01ec65982b102cd3e0e7c180a325520ef205dc6750cf202ec95a8e3325394ad6095919b817619d433c8e3323354aa60d186750cf20e341ca92a902564ac496286750cf2019c364852ea5631afc3a28166a55319d433c86c90a52149403884a11c153e0e05183bd034610f47358b951f06074c2748ebb071a0e4c947cc3902cd3e0e0e98f31936612c44dd4e898bb208d433a867b063e089c5a5833f0576086c0948d89159e1b7c71c4e6b8d26074c2a74d8f893a157a6c1ce391a4b03646c1810e960b2e6c59f8ad31563108c2148ab1171502a62118b8a8147028c21e8ba101462e6c21e80a9160a08d4095813516262b4c06c80cf1c721b7c37e810f256a0c7c9548b749687279c5d08b9b0962152c4e94b05960a23e45d0813517362b4c123824108462cfc5a68b8b03c6333a582cba101e619d433d86bf0cf2152c58289391dba357c0d182c903aa0c04183806522fa3afc69284a11dd12c1609a854b025619ec34983b91dba4ac45828349257e23c4163822d07d6005c01583ff16fd2c16470895917362b4c258824712c24b0459f40a9814610f433a867b137a02a44759151069225fc5d08955077204ac19e40a9846a26f405180a9025604d45cd8b1315a6036401880cf00d61b7c37e810f256a0d1c5ba83b912fd02a621e8ba08147028c05483b9160a19d433d89bd12fe45441a38253067e) (ReplayFast.packedGroup 6 0x184061432f831e0af437742c180ee0b0437940a58c0e1cc2044c089174e120c08d80a5180a121c60080ad9c6a02ae2148bfe814b02245d380a5015a120c08d811700c60cbc600848b180602ac0408bf706630b54061432f863e2b5c71a8c9908222ffc2ec86ab07b200d41988bf704821fba044c12d011102ae05580ad063e0cbc5fe833717e60eac1c2875b0dc636cc3ed433782561094603432f891e460a044c11b15ae04a43bc8c0501122ff419783370fda300416b88628fdb0f6468647798236121c2428c0118062fa47e6408982822fcc08d8115022e018c18f80ab0906301c1d5838f1802122c2478c031812020406182d505a20b2c5fb8bf917f6077c11e87ed1aee058c0448bf0871f0e3c6868fe71f0a1de451e45e78fe63ca2174c05f090a01e4069841b08422ffc60380471cde2fec8ac919b0dde1c6c39d909f09620ed417582e9047a090c1458bf70bce2fd28cdc18d025a2fba8c1c6c9181145ae03e8e3286670ccc5fb51538d922ff27dbc0791816106c5ff8e6f17f645647db8bf301a6121c02f81910dde454a8acc2b705720aec5fc8bf703d6095492551539f6e2fcc2cc819108362ffc6058e6f17f6034c8a151518576121c02f80d5094612746048c0300f23edc5f981910b321bbc8a1c71b213f0ed40df507d825a301a839c5ed1815218e24788631811405612a8c0a91bf04d46b78c07083a2ffa283c2d900c2101416a85eb04aa3d5411782311e9a04d45fc8023062a2fd41568c0702520a345f782430a0e237c2968e331db93d0e6f785071e853fd60308e0b01862fbc0d290149f6f108c2108ba71e8704d46034dc385a2127430a8ff508a200ac7d98282850b09446e18d10837736345f8400580ee3eda000d21d0e3e1cbc0dd8bef02c600041928bfd000a01dc03a8bf917e2039c7a140058dde0a1436f80051fc5000610d87e11b12000495c4e0588d245aa431c48b090e300c602808110c537be0948bee97d317a4605483f9bde2fba0c5c1b5031a062c5f78bf1030e20fa2f3c24d1c09178e2f385e297bb2fa45ee842319ad2fa620d841f17d1288e3598a22a0c70dc41ba8964a06f08c47ed82668a47148c3444ee59d6e3b92800c11f1ffb1ab42944a238d6a1adc5114787808a078c10545118a221e1c8394fe18a0e0442584cb0917293f3e02481069deb01343498ef49f931a4c95b4f8380a2041a7b3d2cb16750bc632c82f097cf19ec19f42f185e2196c5cd42f185f61294178841b08522e2c5698d1100860064580801f0a02454a178c2fb05e239245f38b7f1def013494b4be7894a02a2178c623094a19ec34982f116fe0fe477b847d056618545f383cf093a37dc1ff8017051230a42294ef78d260fe4029847d079e0ffa770c37720c5320e6418247178d3a261b581a906c939ee0e485b09c9703b40ac4e2f8846106c5ef4e25802e349601583fe86fb20cc1b8881c81eb0dbc186837d01e914ce69285330dcd37d63ff8379103937563468d569abf020403f8e2e9a4701f40408563100601ec01280131a3e348a611c4af0b49305e264853709dd220e135808100f601fc03e80851846305c21b81451105220635a86b71101349603d807f1c9514ce00980230a66082a691c3ff08f52d0e05a8025082121fe30f887e8dcf01ec03f86e6960b2c145554b1f80f6004c03f802304160ab2582c38d16070be40b343a5816602c40b383a4955b1a047fe4725862632ca0ffd181251d003e007872503fd2aae8c08ea702cd236e7838e7508f920a6015802906391d1e34c816c89d700a4271834f8aca48fc2af416da2863b120b2c1011e29042e085827714f9042e01681572305028e21f85730abd026613d8099056500f61bc8d52803f028c21e80f3007a21ac4de810b1bea274c0b683a7003e0ec41d5816510522aaa0b6c03d137a10f40518aad01e6042c4c6834f02da3a244f38ec91d6223e4494820724ae2c7a1a7c693135e276c1f589bd01e60c7c08d8829069e04dc3a386fd1a2213ac0238b0a82db0efc1cb83bf059237d44e982d910ce21ac07980c3160623240b688db0c66279a581c3bf0592219c0618679030245ec6ea919b093a157c0b04aad9bea274c079886710d62e5409d8b2f02362ab44c68dd5077d2ab609d811b165637d44e9810b07620eac0b28aab8d2626bc4ed83eb074e0b644338679037223240c388db13ce0bd489389c91d22352c7cc8ef7074a2db246dc68b09622ab477d48298cea19ec6af811b04a204da0b2c3a71272046c09d81370a9639244e981870372232200fc10b0d2626bc4ed8b2b15562ca42a589d3095612c41f5899f13ce2c9400f82fb1272046c5988e6f026d007e34989af0d1619e449491a31aae449c7798569139219bc2af8447086a279400f8fab1dc1042e34989af13b61afc1e1898d1642042c0b2854b13a612c41f589e70cc64b344148b2516461b2446d81370176146c2118b2691b719d4349867900da04b46c2852e90530ed42cc8b5b0d922d9a0b2cb65076a2caa01ec0a3087a00f40b283c312fe0d1c4aa8b2110921a4c42588db076a2cac4148b2291b71a4c1e1897f068e2554590884910962d945ad88298a9e16cc0d8857f0e690596051803d078603cc35f8165130a0d2c1a3810b11e2256c08d88db0276198c2a589d90962272a0b2c0a3007a10f41e180f30d7e)) (q (ReplayFast.packedGroup 6 0x33c28687d08197302c0658ba701be2fcc05b8bf715ae06ec5fd82bb01a204320ddc0bd04ba19841818cf92489043605b8bf7075a30241b681bb00ea001c5f881a703522fbc5fe810d06560b921d6c3ad035e2fba1d6c1ab17e206c45fe80b717ee0cac6e982e58e060b921b6c48f06da3002172c0b717ee032c5d38d19147906ee0658ba71a322fd405b8bf700ba062405786f71a5e35e417281bb17dd0b9605b8bf7035a2ff41928ff28377032c5d38d1917ea02dc5fb805d0312043479681a90e562ff2086c0b717ee062472f40cb816e2fdc0868bfd035a06a45f78bf1019634bc71540cb981604345fe81b1181206a40d18bf3019606ec600836d17e201d405b8bf700ba06243728ddf17ea0b94057436d891a0eb460142e5816e2fdc05e82bf05760db20ddc10d17fa06a45f8807503462fcc06581b1181206b45f78f2d181602dc5fb8189017a123c2868fc50006440c6978bfb057e1b945fc8ddf05ca2fd2086cc0b016e2fdc0c480bf058606ec5f781a7035e06845f88c0917e601d4065810d17f619841d586ef0e3606fc2c984c28ddf02dc5fb805d03123d1c3778c03091e30041d6c3d51fc904360dd8bef03422fcc0658c0b016e2fdc0c480bf047e0eb408681bf0b26213a086c1bb17de06845f980cb034e2fc403a81af181202dc5fb82c300ba062438d871f0dde487424785d9021a30020ddc0b717ee0cac16181890e6206ec5f980cb0e5d1cc605b8bf70e0a35e412080b717ee0cac6058189017a3e947f78df9019a2fd41b6cbf917f60b9614f8dda83e3196c26141eb83e20a22086c48d05c902de05b81890eb21bf40f58bfb04a22e9c0868ded06da2ff460486e50e3e1cc45f980cb075606fc3a68593180a196c3f7c0bf09851cc60d0821d037507ae0f5821781a203340bacbf301be2e9a086c7590dfa05d40c481ad03521fbc5f78f2d1802043410b8e4e83d707ac1da83a917e6068c5fe41eb83d61cfc3718730870700ac20941eb85b205d405b8863070622bc60081eb17ea099c2f68cef17f20ae46f148af87061d6437e80b710c61fbc5fe82bd05c607ac16c8175016e2fd4133828d17f217ac67747ef831206b40d481b117de3cb47e18c088eb31b7c398c36d174e0e0e80a80b686db02dc6058253049e2fec5fa81ed819a491a0bac0b702ea07ae1278c0a82eb02dc5fa81751b3d06ee0d0819f037505d60f58ba700660c7c4318189019a01ac36f87590dfa07b40ba8bfc83db06b40d481bb83762fba0bac0cd07520af4924838305160a340ba41eb816e089c18f818901be0944126811717e62fd45f781eb0e0a36340888bf10a0206a479e8bfd069a30020f5cbfb17ea0c7c431875f0daa0e8c5fe87311d323fdc0bacbf906a633fa05bcdcf0fde005c68880b71a022fba05bc7ef17e6068c5fe819f17e2218c05f80bd016e02c456a8ad903da07ac5fc836d06ae42c40e388af11f60ddc0ba4def817e3f54688486390c61f6c11a80bd1e45218e05e8ba718161f6c7a688628fdf02f43f74ded835e06945f78d0117e5373e05e81170fb608c26cfcbfb1aef094c6054d0f80ea1d02680c1b5021204da10bc7db0a0200ac20a821718012b6e2fa841491bf06b40904863848e2fd23a6c0cf15b51d2e25087499a2a02aa283c0df17e6034c03085070bb2302c1748c03093a020416b8e33018630240d4850d17e201d46cf8f4b17f20aec9308bfa8a0f076406f8bf3031a018410c872d1a5e04446be850d1e5a45ac604434d81be2fcc0c6805f0a0e301424380d30e562fdc1a682350486302c5fd82c71a22005c925434d80be037c5f9818d090e034c3958bf7064e0eac6f687490e0a1d341a6474981be2fcc0c6805f022235f428680071e5a3024057807d03560af46f98bfa8e570c9c0ec8239058608543968db31a5e1bcc0038d7c8a0f0c9c06f8bf3075606342838bf703b208e4161872b04291cc619383ab0516385439f87490699141e06f8bf307560dec60582551a020eec5fd824311c908761938bee82270d4468740df98160874600811317fa037c5fd825d0596196409a8307180e0e9c2838bf705860c940948bef03323f8472c87048a0f19642f585fe843b08745fb82550e620d4600c8d10843b34645fa821d17fa141c11a825d17f60c9491083a90e5a34bc3a581350252301c5f78bfd03320d4429e81108a0f344400c8fe481bf141c5fb80df11bd044e4318bf711be09745fd8113092e45446024a3d9fe62fd2431c863202a3442431d015002e0b4c3f7c7db045d0d56718811085cb3c1c60140df9a322fd411a92211b661cfc3968d2f0e521ccc12e8bfb07520c9416181d905ca2fe403f82d106aa02fc0cf81a11fea037c5f8435585a201fc030925f180a454406142e59a322fd456a8ad9051a373c17282e306aa03543aa41139a322fd40ec821100c2068c63a8bf9057e1fbc11a825d17f60ab4089828d042a1ca439687331a5e373c1a9821d18020b5c0618f4300fa0e944108bf10236037a3f7c061034634440098e1a843b01840d182d71fca128401280c282272fdc1948dee801b066402d832b00121bcc6d78db3001a0872004c0070012044a3f6c07703be3ec47c58bf5046a08fc6c88ba6842f14348c141db83b60afc11d82168fb717ac60540df81be2fba3bcc51f18111d6e2138c068e6317b47928412866f) (ReplayFast.packedGroup 6 0x3ac5fb814905a603a45f7819b00123004286807517e203bc07685f301ae009c56b86db0e0e1da40578daf00ee01e40058bf9180610241b185d9208608cc30b83350d1102be0138217015e055c5fd414981d62fdc0138bfd032a052410b8bfb058e02bc0abc5d90e3905265fe80091802035c0748bef032a1b6c38387690e0203ac5fb819b0a1a01d45f880ed00b617cc0138daf0582002c5fc8409059a176411986a7067903ae0758bfb01d22fbc0cd8009180214342f980d705961cc46c9810f80ea2fc4014802700ee01e45fc810f180503ae0748bef03360024600850d0be6035c10b80eb174e037c5f98d93004e01dc03c8bf91806052430a9046829301d45f88009180203a45f780d706a60d8c5fe832b0db6377474c40eb842e03aa087c49d0c2a0a240ab845481d703a45f785f303361cba03ac0eb00ea2fdc0748bef032617cc010800d05961cc408783370e5e2e9a087c0091802127425184970a4503ae0748bef00ea2fdc1948bfb01d6085c3ac810e81d7085c03a8bf701d22fbc0c98009180217cc06b802901820b5c1688bfd17f20cac1ab80eb021e05242458551180618fc22a40af801230040748bef01ae006c010800d01a6030c6028495092230243748c0280eb009c3ed8075042e2fec163871c80eb01d40748bef032617cc02d87db032e02bc69780d7004e0b54119831f1af9065e00d8021001a120c198410f81d22fbc03a8193016f035c2f987408013043c05b80e917de0ca4004410f8052104c004831f01d22fbc01380c104660ca45fb40098012127c60480e917de120c0cd8493180a034c06b85f30932300c03c8740801303a45f785f3005200540068411082614042ec8009180a043c5d380df0dde2fcc688818d046a08941aa8bf6821f065c5fd82170052104c2ec84110be6043c6979251016d00260048c09014e2e9c01484110012302428b83ac8013034c01484130bb21044270850101d22fbc2f980d715ae066c2448daf00ea00245f88bf701da17c2087c0e917de035c280810e832f03a45f780d7005217bc16382c9058a2fdc5fe8bf90822104c28085d91ef21c0c7bd419581d20872075c70f0ebe1cdc3858db303be0cac136821505b63882074c5f301ae00a456b80e701d203ac5f880750876065416582d705a20b545fd8bfd17f22fdc10b835700ba15b40cb8c010ec230242838c031efa1234378419788760b2c5fd82d517ee08f416b8bfd05a22fe472a843b05aa2fdc02e80e717e20b5c5fe82d117f20d5c0ef82cb17f6085c0ca80c100ea17cc06b80290e5236cc39987090de609c40a4848b0c0e065a2b6c0eb01d215b20cbc55108aa300a0cac0e717e2006c0108197032a30247198bfc887717bc21d8bfd004212846008e1d09461274291c6bb180910ee2fb8bf700ba039c5f8807501d217cc06b802706f60654398875b0e1a17bc24184a10946127437c8c011812300c3b785531efa0f2c1ab872b0875141e20a85070a451d8628f84148eb7039c5f8819500ea17cc2fb8bf700ba1cc405787598042006c006848301851d3630886c30d111cc600d8021001a034c061849718091cae3038bf906ce0a222fbc1150e5517c62f885f70d111cae56b80eb01d2009c2f182328e3b35dc11746ef8036008470145f38be61b9624b84a1094612746028c010d77302460184231f6e2e9a2f9c2b70bdf006c010800d0185178e2f785f28adb2b5c2f18c0a8a0f12743088f488667016c02e833317dd129e2518dbe87ab01740698241064a37e46d982c1031e06645f98bef02560eb62168c068757128400682cb066e004c3e28c0a869b097400680611cb60b961658db481970b2c19b40a781be2fcc030800d093e029c0148019079a0f5460587c517f605d4065813b180e0ed428f838f024105d61e68bff180a1d6c086c5e91e39032e2d386bb1a26188423f40b7a0e62fda053cbe9220d00360c480b717ee032c60280d305ca2e9c06f8bf3001a30240d781b103562fbc5fe8bf11e5a0b0c19580750e82129c0ba400d819630141728ba701be2fcc2cc848901a602dc5fb805d031200345f781ad034e2ff45f882c300ea02bc38f80a6801b032c602848905ca2e9c06f8bf301a6043460080b717ee02fc1a681a917fa0b0c195800d0bb2105c7838501180601e46ca434d816e2fdc1728ba7069a0aec5fd8d1b17ea07645f880cb180a037c5f98599091204346008189017e0ca471582390e0a1c1c6bc87610432176420b8f070a02300c2a9856c869b2fc403a8f2d0196301424480d3016e2fdc0c483290e810b960658c05021a300405f842917fe394c605417587561c72053c3ab037d003605b8bf70196301406980a703120b0c0868c01065600343f08501046a37ba053c0cb180a034c0868c01016e2fdc05f807900ea029c6018bf107aa069c0d48bef17fa0034280841081a7033c0698174821b032c602810d0377108c5d3410d821a2fbc09680cb180a1084603410d8196301424380b717ee06240868bf301a606ec2868c09036206ac5fe8bf11e5a0b0c1958d0e8377032c602810d17e6034c24381bb17fa06a45f89219016e2fdc15d8bfb03762ff40658c05090e108c5d380b717ee346c5fa82390652141a0ddc0cb180a108c5d38c0b1a320d345fa410d8196301424380b717ee037c0cf81a503462e9c5f88c0917fa))) (q (q (ReplayFast.packedGroup 6 0x149c09185b483bf097c1698232818f077c06345e5a4da04da2f1d2030d95166e1c6920322d916662c2916c8adb1adc18687ca8aa3161472245238b0a1374769451d81a61a0c91b45078a7633f2254c3e10e8d126e26486991ebd126632a86c0891f14e42b58d588907135c2238f0d09f911c63598efc88b7480493d8eba887705640af81ab0abd10265ed845b17b106f643d8c5e807700bc01c803b177506360c681bc87ab094411743ad8d461b2a1d5ce1f0d950e661228e86871f016411f82bb1ae50e163f5866b0ba10db629e84071eca342a1b1c1d31d610d5e305851d06b1038e071815a86ab0f6420a434d87d216f462143358c320acc24e8f808667320c120823917790cc62bb90b8865719d467c428185a20a02174c5411ab90a7614e85d285cf187c13d82b2859b12bc32442c18c46080c89942bf89aa13646404291822e0c4c1cc428d8c460bf433142718c5e390a136c3f709f9089626f840d0a55011602780450279087631282b4842f0e4c73242158102019416a90fc801b00346158c1f051a309a102c1ab093506ee0d58d68833b19fc343833c832f101c2f0419597ba10a45f1419383722cb4770418b8c46189425f4005857e00120bac3e102d9055e2a48ede821f14dc87840ef85f20f0a075c37112dd03a61ba921681af187c13d861881a7111c73040cb805a33cc75140b78c3a189414940ad81220fdc23f40ab8c4a3172052c2d71e8102260b587e280ef0c941c2400d801a32d414a8c8c801b0a641488c8880170b2c7384009809a321a003c4711ea100060758c01094200240008c0501d6300400380ad174d00260058bfd001200340658bee801b000460280eb1802001c5d3851b0759002e00480eb180206640ce80b6801300245fc807f01d63004033800d0dca4042004c001180a00240758c0100ee02ac5fb82bb000e2e9c11f8217000a17643a5400981a6302403b80ab17ee0aec10b8007174e08fc00480a517fa03ac6008067001638ca004c0eb1802002400680890242147c60480d38912035a065c19b230502ae16a80d7181602ac0748c00814f0ae405340ab8bda0034065407797f6302c08780ab17ee0b1c2f680768157001c5d3824117f6043c033800d0dca02ac60180811cad02ae0698bf501562fe45fd80ef0dca055c0008c05021e019c6058007174e003424283d517fa0b2406185e9103102ae0008c0517f6302c0038ba7040a02aa069c001180a2fec087806701de001c5d3800d01a5055e0008c0517f6043c03380ef1816001c5d3800d04b2094c5fa8bf701a7034c36f8d8903b62fe42508df681a7001c5d380d31bbd052667c84be821f03ac60040ef800e2e9c0778c010002108c60240ef981617640778c050cc217f2077c4a1000e2e9c2ec87488197128406540eb80023014074c0070375037e16583068197019c06180250825001e0038c0a816f1de45f740a7851a0b9a003c0df17e6029c5f7805b031a000460280d3019608d412e825504b62fec5fb8bf522b20ed41948ff30e5a36cc6bc8d2f0e3e1cfc6be80b705d6001c25486f68197000460280d301be2fcc0538bef031a016c0658bfb22b203a460085e91fca3c1c0ba8c0318123d1c2cc914281d30004602841b1ade2ffa065ce5b0002301406f8bf3001a0eac0658c0105d2300a053c0a701af000460240b7842e427a053c0a701be2fcc05b81911812147c60082e90316300a05bc00d016e2fec12e8e5b0196029c06f8bf318060ba4600851b01ae301a065c49d0195029e0968c07014e000460084211809029e004800d024204b460380df17e601840538c090322035c6028493071e0ed41a68bfa81af02dc5fd8e6f084e2ffa05bc0b722b20b6406f8bf301a61294004800d01ae30041da812d014e06fc60485b50e3612240748d290242300c7a3833307762222074c0df17e60ed40df871b0f22029c73f8c0881af108483e40b781be2fcc2cd907c80ef12840068077181502965f78199107d01d632b84971c1d000603a8c0b17f6195c24b800d0002301c06b919d018601fc5fc80a517ee02be2f585fc814b08f46038657014a02dc1da8bf301be02ba052c0a51b4102de11e82bb042e02da06bc217056e0b5c16882d517fa2fe45fb8325075208f46fc80b79b661cfc171828d17ea3464057cba7085610945ff8c0100f30f347f240018cae125c2618bfb0b4e16b46048bf306da06441da807917ee0004052c5d90bf901e65fd8217001a019416a85eb1ec2216c1278645046a0292000c3b5042e003402e82bb047a1fb40008bf9174e01fc168833680eb302c24b8ad700ea0d342f48ba71802107c32f8bfe80ef094c7b040759816195c2fe400b8012008c00980250102300c605848b180217a4696400995ae00a40048c0100ea2fc407680ef0016120c247848b1812300c2ae874d08a9002e0058c0900ee085c05782cb17f501de0748bef001630240a480e917de01e45fb832901d22fbc2f980d700ee043c3a04077816e01dc1688bf8816f03a405b8bee80f30b5403c8ba700ea2fc40778029002a006c010802715ae4054116822f01d6427203cc0091802108c03c41498332454a075c5e5181501e60058c09003600840068078815f006c010800d01a601e606184951809002e03a8bf10292002c18f802701d62fdc169823315ae03bc07685e28017) (ReplayFast.packedGroup 6 0x17541cd903113ca0bbc4e7854502ca1d344f145d593ca0a1c4c4836f213625d22ccc2ef139e05944f1863113ba279435286cb0ad234d417789cf0e3a26ac4eb86db050e26240dc88c502ca278c4f283eb0bee17544cd84ab0b320ec439545f793ae1c744d583eb13ca1b6c143898905de273c0dc88c5052640c42fb872a8bab18841f581b51e2a025436080f305e241dc15a877f0f0207dc3d287df215e1752395d1a705d11c764eb86db050e262417789cf037223140b289e313ca1a4c6a689b90d321cac35887d70b3a39044cd459d8f421a3463b866b1aa515562ce8d6b0aa91b6e143898905de273c0dc88c513ca14ec2a08de682cb0bbc4e784b10766279417789cf02ca26ac2a0868d050e262439786db075e0ed46aa46db8e3a27741d989e505de273c0b289ab0a821a341438989204a0d1c4af82270db61ac434c89b923aa25d41b78efc8db7275c4f282ef139e05944d585410fae1f7489286d91336193c25289d70766279417789cf02ca26ac2a082870db63bb4813904c8e5f0ecc17789e50d1a0a1c4c489250bee466238ec9e505de273c0b289ab0a82342c3ac87d68adb132476143b393ca0bbc4e7816513561504332866d232240c47af86b101e61f7c3cd856d050e262417789cf036a06e47cc88c482cb0bbc4e78287131205944dc85491a9a231482681b907651c662c28ff121da3b021d9c4d513ca1a3417789cf09ee1514258871d0cca35520b2c9e505de273c14389890a761a6435887dd0fbe1b643cd8735118a05944cd84af0e5e16943279031076635720b2c2ef139e279429d86990d621f7c3cd8735118a279435887df0f361f7436c82ef139e0a1c4c4871902c91cd617789cf13ca14ec1438989037215b2399c2d9094a193a397c9e50d320bbc4e7853b0d621f7c3cd84af1a7a16744e28569200d185e2dd91e5215221ca2ccc3e705de273c14389890cda4644818877309da10d43bd8797228e16942b481b9202e23120b2c5a519e206d40b2892486ff33e4149428793ca166414389b90d320bbc4e7853b06fe278c79a86b08b3f1ac43a587dc8b330bbc4e7837f0962278a143c72f13ca1cd42cf88c505de217c43082870d5216643ad89c50e6617dc30b8d5c8e670bbc4e7885f10c2189404a8d611356132c76187328eb71cd442f88611eee161456e42878b3e231439a82ef06fe0a1c05b86a5071a1b0492c867b14910a1e4f289dd0d2e40c435289e50e6a167c46282ef10be21842f18395072e030c7bb8287092e02ac2fb8d5c8eb331c44eb473593361cd44f2474b8db20b3239ac7350fba1b641bf89e305de0b344e7473590be2184399c6b10c2f1a6c93f895e8b3f167c2cc86db06fe278c17789cf09621e5c3eb859d0ad236fc4af8f3713c9167e352816310be2184811838d22da49ec2c2858d241a030a2b6c4b10b490dfe4eb872f13ca1d2c4dc82ef139e1ccc42f88610eb218c44ee8d0b0fae0dfc2b589c5242e40c480281551d750dfe17789cf13ca1d6431889dd1a161f7c3cd87d70f4216ec6df895f0e9626e434c868f0b3e06d42b6892506fe185a2b6c7351d5e15b41c689748eb3218442f8759232240c42c58589071a0bdc1de475993ca1d2c4dc86990e6635723a5c9e50e661d2c2ccc6a523221664818473589921cd23a6c9d70e97485c3eb8d0b0c6227723a4c6971ab91d0631982fd0e6f48041de473385de17dc39990448e6b44e44d547338e660e34811473385de17dc0e68eb08e630e34822472f85de273c2a289e48e570bbc7d985f68e3b0f844eb871b9aba1ac43358f528e330bbc25889ce8e1f131c83a819c8e1b3d541b24701845607d236dd21713ad0bbe17789e48d771b6c83c462fa48638f427c45119e263b52177c62f10be21842c0857f05de26241a3895f0e6a14422abc101028114462ab82ef13120d1c4af90250c5e15d44e2857b1372133434c857f0ad21aec3808a950672042438589ab0a6e1442385c54d1d691c0611182270c89155e1778989068e257c353862f0aea1c043178575138a23142bd89b9099a1a642b48975028a155c3c687d921b11c263538701a2be0c4c1cd90a285df0bbc3178575138a15ec4dc84cd23221a342b4885f10c21c0446287070f9e25d43c7838d0b36155c34087188e0f051436847018c5e15fc42f886124023b52177c62f0afe160435d885f10c20bbc0e7870122f60f0c4ba921506e22492380c989231640941b7834712ea257c353915d073609cc87c925885df217c43088c5209a408c1bc917b250a24941778f3e8df334a470946f38836314a32fcf0b1c0a3b02317c9e50cbe371c32f86990a6215344d586b10c5e1f5a32fc5b10cbe074c4c4465f8cbe16bc2d8885f10c21bc624b80a48cbf1b2c32f89e48dd30ddc3f546bb93ca1ba435d863113ba217c43085b10b5e1bc44dc8c990a7a101c32b8ce28de339940d18eba8dd314c431889dd0dd2266c2a5854d13ca26e44d59071236107a634781e88ddf105467141e98b7607a463b46e98d76217c430911103923aea372c54b0a591b6e85485d08d771604430885f1d75197e353903a8c5f1dec83c89d68c2f3b2447a4195832a337a2fbc92506e20de44ba8293118917ce0298d25041917c61fc83ff009a11f20f8c49703e117be31e80c30b162b722dad1d90cc5149e26b8bb90a8e15c474283cf1c0a)) (q (ReplayFast.packedGroup 6 0x3b4a492ccf91c2e00723b3c575246a1d9c2b148a59d02158a44fc01120120b946d4487d83a647fa400c3f110022132438c0110d46190456e48678f7e0b3242ac3b5184521461f885991003199c33488010ba121368928f729093004444385811d751d060088c390e81211667c82f1028e22ac0f2862b208d156604a80c9030a10d42ac48378d360ba2418c625012a0aca415c6d92516192a409c371237d1cae2a0872a9023004493f480d886e3042402c01124091ff61b987488fef09ec89e80d68feb0b2c18247519da649f434180d3888e034c92685628e27004443d8d97005918462ba86830c22157a368c66b1ea6342a338c6890cbf004470c460b89ae15d42a690d509ee3b042d7865f08d2142631584be89e71acc0b244e9802215d443b8be2893745b433f90410abd10268b686750cfe0e341d6900d0abe1b0482086211b850f2630e8d091da50d6e1c9888a86b315d42d841e1875a0dec1ac86710c1503de1bb86d080cf1ad4682406587ea13da031c2c5060d01862048ba880af107c651401b8b8241ea008c01b002213a200dc86700220d6c298806300ce015c00d87fd01e60f240e988450fba1b643eb877b09e620141f5806080c7015c7c7871280c3015c17f82d9114a227c4eb864e8037078443380110ffa03cc1ad85310792204c24d881080231fdc3a888450ea2219c033805700ca018c030801b002203dc0838137036a0ee419c90df0a1221442a087f5219d03de42888670a82015c0318061039a04dc079880d0cd21ac43eb877b01ed2036433854100ce0b640f0805709de1dfc3c086d90fbe1ac434d880d05fe413c415480d80ae3e3c406482b80ae3e3c43e47e78cca19b47af40f7a44e2494426406780ce0f243f3806780ce015c00d80111b02041a033c06100c604dc0da87fd027a153c298885110ce015c28480670ad23e3c86f90ce80cf219c033806301ee14bc263884510561a6c35887d70ef644ac42a47fd80ae018c03081d3026d07860f088668fef152c1ad41e18692078441547e789d21d462a48f9a8e2721c43584237846e2af235dcf0905250fb61f585bb0d750f262a6835b80ae018c03081d3027d07867c7805682ef1ad43f54147812a087207bc06700ca018c2fb8ee680af019c0328063205a17dc02b80f709d2142429540f780c2018c433813f027a316c424853d0d32073c3fe81b501e6018c03285f71f2a05dc4189235109a1f9c81f871280af40b4033806500c60ce42fb805709d21b247744057906e219c7ca883106de1adc3fb806500c61a9c19f830b06720dec2fb8531218a015c62d854d1092211434c84c90d621f5c3a8877b0f960d6c1ac81e101ee050c91a884c81ef13242768c1707920fb40a2814701ed316e03180650bee019c2bd8ee898a30c9c1928c50947b28f464f4c498a6e3e72621c27f06d530ae02891ba984f187c76b8eda98271a3c84b4c0b92420de4460459b871a46042cd48718d321a6c4384a7787d229da604c5891fd9301e5f28beb24523382602c2d70779300e34286810d0e3dfc2fc47db859e1f6a600c3e91c212f967d68e2f17c9179678f85e497ff07dc7ad4bfd9eaa400a5fdc3a324f52fe6315829297ef36dc7ef4bf580fa41925f9c69314e62e820bfc17f052635a23c3ccdb19c6106c672424d849a1e1a5f7c6ad0a563ea43438bee97e333cc27e4befa3863cea078c15d01e1141e34c850690f71394271802c837b21ec0de8c1308be319a5f4c2471fc52f8e36585b10de216ba5f0c6b5212d2f7624e80d697b722dc81480b904f64574459834720bd2f664bd837711712f5e1b988c8977b33bc12f4bbb84f634c25dcc07f20252e9e0d483611c95172e2e485cb0f211bee69f86fb1da52cb61c6836495b3342c754919295af114c7604ad58322066c6244a3d8652316a4f2c4dd0a51278e8ec86ca93bb11f47eb847893af12948ff49cf8b7631da4e2c2790b9647ba4dcc6a70aea1b2a4d5c539099a15ac6cd496d8d6a1adc4b6499b8d1e48224c4c4af0c9d1cf6045873d1b4925d626a81570a921da43c883cd09ed24962a088048347068c93d415f82be05740d48edc91eb1a3488048c58026493a457c4b11dc12226352857b0d963dc40d183aa8afb15f4800413990c604e2439c07b0559218e0148019020d21860298d8490bf0804101802c8ff303143fc485ba12225ea427c9cb118206e44c2483f8976198a40cc4dd0b0a3c3c3528e8d0a511fb67b6855e8fc3050c76c47db8d0219ec34381ea8fa315144ac47c5917e0dcc4b7415f81da057a3c8c0fb020600b23c7c1151fd51e368c08d4686ff385c1bf44eb888613aa3bcc2a123090f5616383d48ee7152c95942fd85fa48e23b4c54924e51d8635492228ebf08e4910475b80ca216a3acc6232349069e26a926882c3069c0b0439d873a48323a6c4dd1d2105c61ba81708e6b162c81e472f862a450238ecd291fce11f2102c55d04091bde0278d5080b7016c0cc86f68db7013c10645f78cfe3fea0cac19517ba1094210841d17b506560ca85f70856109c5f045f799a210b45eb4195832a334a2eac2d3046116661f8854125010bbe34687eb1aba1dc43338c76850f15148a387970f321e843ec90af18ed05964f282ef139e0a1c4dc853b0d321ac40b289e30fba1eac4eb863121922772143c9e5050e26242cc834712be) (q (ReplayFast.packedGroup 6 0x35de05a8d7694fb460453e401b8d3a006a13ec27d1ec91836418860d019116fe1f185bf0ba13efe9358669210d3ede2a1853d13f13ec617682609f5b06a42b14ba78d0e2e9c91a4fa98d121fcc27a920e942f0fac1f48a168123024402a44a98a7a12a27d2c58d1169383e7078a229f370d244b04f99871a49627cac91906ea25f27c7c2931ec93e2e149892792ee0dc44934eef93160dbc4bb49ed9dde2612489c6b70d6627b245ac6a5100906b67fc81ad027d22c648988b106e222d27c3d24112e13e161c683ac9d673acc7324a018d321a6c5004a098d361a5c50442c1811e0b027c0c1551efe158c3438c289eff05542b24e8b802e08047454c038cf6300a7bcd03704c927ee93d8cd2920b1adc359890493ef19a434d869713f63de44fb4a7ba20a29ea7bec39f24f53dee34d911c9ef344b45044a038d2e280a7b8c94d06e224427b6c97106e224827b2d06323a624522bbc1cb0aed244e1bc83731225280e34c869b14053c4e78982ae836706cc7784f618c4a35825d3c575174e1b2a2f2cd4d020207340c385e5030138563498e149e0b152426a80650f22055a48ec1cf1e0a24727afcd511cc93d4e4938379118d13b633684ec9ea314f42a18a749e9b0ef41df81c705ed3d2e05e916e9e9318d46db8d948fdb1a0c2ba87ec9e8f1a6434b89b69e8749b40c34f418afe030a6f2c3a31bc93cce7aa8f32809f012c02781869e7f2fec66946e582361b9208ec4e1023921ee43d855e9e7732247974cb583a6359c1df85b1196a16da79bc1250bed3cd605e83029e6708bc16382ae9e5f1e4490545778aee16ca796c1c9026d3ca625c8e6687230e4475c411d8d5a0472792c1b91b953c8e8e681d49e274394158428d851a1bc48224f11896e030a786c0bf03a936de35383a31b6d3c263498101039e153427f85b71f663c166c381869ddf0dbc4b8470d85f63efa1a1c3130e1a0d0a679ccf30cc53b9e00a809a94531adc5144ee582763c4409f4dc98a9a372276cc1c3077d06ce26b8f0c823f047c0d94ec791c60dc446e4ec3809a061a75fc693191235f2676c12b067d29ee6768a7a9d770dbc4b44eb9822e0ce275bc6bf0cc53abe75484f909ee0fd43c84ea989b232243c883f709fd3a6e2e386830b8a1e4427c4e47855e391c1584e999a6203fc09b4e9185e246da742c1a71d093a1e93384f89d0b0ff47394e81825616ca73fc3772109378e0808de29cbf135c72f4557839e155a65fc57b17c515ce18b8cbe889315cc2af80a32012112422590509cf70e6c7c34e718946030a737c6430c82030a72fc693226a37fa72dc377130939662b48ece94531acc5144e5786f60d5a6ccc4df1b3120fe310883e9cab151c7394e5386f2485a4f2c57113c9392e25d85b69bbb188c17d82ae8a4f3bbc29349e39bba02544f1489185f2359a288c1d1100e1444448463b839e06040b0813a8c7318e431d80c29c8f012c10544d38d1e134a722c6310c01126624c8dbe9c8744e434986ba9c7b160473d4e338d4a16143654e31877638be17980c29c431a8c6f74e1f8c7e18f4061487999be0ab23cac79f0f2a21e270dc6a30b35386616c84d09c2b13546cc4e0f89ae3bc491a857521953816136802c9c070bb40614bab8b1a030a4f1cef109f2136c63f445d8772278a030c06108ba116422f8baa8ab704042ad4df39be61b2a6fcc393074a35426dbc5810d95156e34986c11b6e19fc26b84db039a156c0c04db789fa11dc6db4ddd9de213e427f84db09b237722add1b50ab61b2a690cd210d9537de8da927b1ad137ce76091b49bdf19044024ded9aaa36a26f5c53b126d309e2b58d4e981304040e7854d030e16dc6c384fe8ff7054c3fd8c09184e406a0c5c693039e1b042a685b10b6e15fc0c547338e663e8a6f3d23b07f9378e76380ca9bbb0ff40268c7e9bb70c1c15742bf8d060afa6e9c21f0059373e0d491868933160466943c1871a373c0e38eaf078212640d5862b22e512668b686750931373e1c6918119a5371e946917a88b718cc22d4dc3a2e245b26dac6a70b3536be352859a9b4b1a045964bf1871a3032204c575081100460088bf0977300445dc4bf580222fd25f7c01117dd21ee008887a8b3700442cd4be380222f8a39bc0110e6d172e00885ca92eb00444ba46f780221bda4f1c01113c5217e008885e8f2300443c8478f80221e3a378c0110de1144600885108bdf00442f745e38022178a2dac0110b69367e00891089b3700447f44d99802241aa6cbc011245936560088eb884e30044138445b8022116a6c9c0111b31002600880088bcf00442f342e580220b92052c0110149032e00880ca9b1b0044772410b8022042a6bec011213935de00892949ab300446f54add80222b7253ec01114f9355600892149aa300449004d478022484264dc011193534d600891d8829f00440a74d31802242c23a6c0110e99349e0088d26990f0044643438980220e223d1c0110f4534be0088eb69a4b00448874d13802245fa63ac01118e9343e0088df69a0b00447974d0180223cca67fc0111e0933ce0088ebe99bf004474d4cd380223aea668c0111c6532d60088e4685ef004417b40c38022030a016c011005932260088cf298cf06e41bb90d298bf0e6c8798f8723d931763da87ac98b714dc34c884c98230e6c7324ba986260e6c76e49d78aea) (ReplayFast.packedGroup 6 0x34c78047138aea414c3894cd78c3a3582071d14b01c6335605e82831d110cc619880c2983b03041194a83892612fa01dc03b183a00cc5d749339506296c66b492f926624ba52bcf171ff11fbe3f78d92942b026c63f493386e20dd450a492f925e0dbc4994a3194ae0dbc5184a43a4da290a663c19504b619ca53fd29b25451e1e29a8a7e8ce71e1c3398cd908423352339c427083a338202bc67300ad2ed65da8266989f3bb43df4a698efe1e043d287df0d62199c2e84a5b94b629a453f4bbd9d2e2ef2140c2811cc129a61f383eb14d1296e1f483eb14b52a265448c4f13e52f4e6638bd29b3b1a3c6d64d99805211341a74cc3817a0c12512c6b50d6e2892510c6b50d6e2882304c3dd22aa182261cc4451cc12f3e6fd87b2926b0fa41f589348a8f151c72a83cd1d092f3613385ed04bd2f165e2852e954733ac53884ab15452f160938524977f2efc5e24bcb979e2f2c215842d19852f2e5e6842717952f3e61c8bce999b125425f4ccb81820c0a663cccd0852332a662cfb523e532b674e8d9900592fb65f68cad0856109c5f54cad97be10b466c4ca588f23c1c6034bed99b633942148bec99470f0c37883bc98cb354474a4bb58bd6097a5d9c601051b0a347584673865219cc6328bb51765327605983029787187c85e4bbf977e2f0c2158ca2977f10b42138bbe950733ac5388a8307162a8a62bc05107fd30e66628cc6851b30e41464bc5978a32942148cac989f313c194832518ad313e6278c9c85d70bac6ce806a97833cf41ef405780ae2f027eaca031ab906b61dc81ac9f7b102c06146e3819a0aec171873f0dc636cc90d4ca9853e46ba650c1ad077d2f065e18bbf08362f0202bc0570852108c650405780ae32a2000c031005e0002632c429083e31920efc1df07793d3e2588f4e9f6b3ef47da4f4fa37a193a191c68f06453ce616586449e4f0fac8e790788d231a443e487a507d617443378ef29d531ab42a5811b13c937e635384e8909312ec42485b29afb0e6c4dc4ba79b6e39ba4fbc6430185183626b860d079e15924a4c31309d634ba221cf271b3635f20f5c14710620b140f5415199563c3c221815100590c3e34c830e8a4f09141ce44a98d6e3bea007d0c7216e12a485d800f0d1a2e9c19185270a96003c4a489f6974f255434c926a92af484c4aa44a9a16e003c29384a913ee1acc34691e31aa60f843eb8e5512ad166634c90d8895315346a6810112aa12a427f45278a4e42ec2cc8fbf216d149e8c68545216e003c359852723c635741f086991ce62552293c5270d2633e46cb49f79fbe253a3fdc9f71ab9149e359800f0d1a149c3fd8fdf174d1fee3fd918d21ea42dc42890ba8ff7149c00786b30d1a35340808df922721fec3f587d912af25548c790d88ff70dbc4aa895912a225844a687fb095e2fa44ab4df98d661a347ea8ba78f921e9487a8a85216d149e007894e870b12bc67842e98a9632fa13ec7d70fb21e841c2400fa18e0d1c007427780fe01ec159417587c23fca007c00f02ea09dc2938ea884ef003c525800f1a9a05d4359869b1b2e0ba20bac27d001e05d413b85278a9620ec65f42778d362e9c6fc905910763ce42a484d509f23c1429382769ce715247394175801e1a6c6a681749d5302e45d3cea90d36152426a84f707c22e9a79cd26b20a93aa6359869b05d1149e26a84f707c21a6c2938ba7a31a3ce42a2816c85d30ba48c6427da25e09f434d8f391fea150c85d427d84fa1d3c007427d84fa15148c64599a31a150485d427d84fa16623f0d055109a2f622ccc69b231a3ce485d859921e909f634d8ff1001e353434d86b10fae1e8413e400f868e003a06dc53d1321031e06d80c682df47ec3f0816e947f150c4d0853b134920d60808cb304ee1e42369c3e11dd50fbe059830487c72e9c344430f8b820db2007c69b001e05d679c926b2175003e79c883b106a20e44bf8175116e0d2451f854d0d661a6c346853d0e8e33f435883e107d20fbc1f187d70faa13dc89787a11d521b4c0eb830f1ca6003a369c6b30b7a17447a786d29bf3396c4684a3f82ea1a6c51f88b71e721a3435887d71d9624543ee87a1150a37e489790390c4a20aa765c6b3007937e635887d70f421acc7658e53217644e448a427d9bf2415a13bc31904ee0dac74480e282eb09f434d897f1e7214f493590bb020215340ba84fe9feb0fa40b64f039e0613fa7f9c1f70e650ba617490ba84fb28fc34d827d1fe31ac43eb86b30dad1ed62b585548c1b135c85f8fec84fb1a6c35887d70f6a1e8479c85bd19fa3b140fb83e104fa1834542912e9fdf0ddc45f4063828e018c4184feb895626727f4c2b321860ad2055cfa3190e02aa7f0c8e503f62452399c733028d3f7e1bb88b29fab0dd44884fc58b9a435a7c7cff11e0e32aa751ccbf016a3aca6fcca8517b1298e2588a629757163c5d5427d84fa3ce2379c6f30c91365e7c780b88aaf15342ab4cbf8d4a32fa69ec38d1bf121462a0885097d314ec69e4ba78d022e9a3edc03317d10ece35983b286bf0d7c3ed4d7389b23a8a383c6b70e0d07ce35981f2870b1a3c1c2448f8d6a123a681c6ad1b2d0e7602c8d72871f03341c74399817a0e72197c03307310b0e3598d0281a303441974077858601da04cc61f01311d1e29e87469a8f152c6a34fc3a1422782085d1810215)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe5431182fd1d160a22368c8b1071a166c942911b0d2a0b643e18f5285df1d6432182ef08cf0be436842ef8eb20d8c17786310d1a151448f89d1132a22fc4bb80850f9e1dd4233475985de15141778363139a26543ac896f0b3621e63528dda8eb31adc0f446858d6e3672177c2ef05f21a1432186d19d4e0f0c1cb864110f11a1617782ad05de4a1c17c82fd177a1d62177c6d10d0a199434c869b05de26444a8811b0f9b0e4c3e646d18da2245c34686850cca1a5c6a9899910ce277a342c68d0d62357438d87d70d6605941f488430d0a45ec0e38e1e922f245c332869705de2662368c363132a1b444e686311d951b463a483e90da13b2e4ca89d105de25de31b83b28e971a3435b866512ee1d2c35849178d621f5c13e83e91d96245a1c3c8bb10a222e2156c5fd05f2405c1338261077a3a5c1568cef070e410a233c99507d2119a69dc6b10b3a1f5a14bc68d052e308c3328d3aa02f0be430f90e8a00f0fc419a4ff787d209f4358866505dd0d8e1b181d323f93fce1f58d38919b1334383436386c633344664f73a24623a473a918f109a14dc475834912a92336466912311d239d42a188009ceb401c47348cd86c633344488ff318163fdc80b8f7310021a6c73a88cc9ee7405c8258f729fe722440e9906520e21f948bd863710de059c7f9507186c626b4823899c90f331d443c5065a0ca074c8388cff077e0e3440b507186c641946b382d903a60efc7cd8f7b0f860e3440b8d4710dd4196448906497870be430f8bc31d163a5c0ef46f38de62a144cc5065a0ca0d8c666cdc9199a402a832d0650fca21ba832c1d30fca280c838906523fd41c68bd88b1143941ae1cb83be943b1ac46ae87d70d6a1adc5108c6f143941961b19063892e12fa82cc2f3160a030a1b1c3630c66074c6cccd3d077d30e626b8d98823b00a408e47018b8e1c022e4c5c91871019626c8064a0a701f406140f78d6a03da5f0c68f17c13a660098e9893571ad44d5470786e61c1a7c5cf8b1ea5227e403889e8ea31b243a84e9d90b6267a1b6c69906d92a9603f8389041d2a760cf8fec8e971f5c3ee874b0d09299e54e8aa5059a299a47ec6b7120a23f45eec61f1ac1298e829899c8d0b22e49048966889f09ec931900c8893247c48b885112310cc6302800c81af201c2248330813309ec04c8a631d3a005400c8eeb01ae1a148708eda81af035c5ee844ea0a7274442889aca0a30b744c4504b98de3fda53bc02702b520a60428a7687b720a41ed4d398a8634e2823c54307ce0cd281dd03b1dd121ee643887aa0772eac698c3a104462ec2645c0131a6247e2047c08f19153a4e74985b29d8726e48ff83a11d2508a61148f329c1f03fc76141c5a3223574384905a81b7383c82d8f470d1a40ec3e486d9038a224c06d503b9c1e40ea822c83b0696202a820c6a706260e6c886925882170e6c0858708a07f1e44775503da04a1acc5fe903ba0b635725fec6a707362ff48ae43358d1a0cd43eb86b10cca469a19ac77b06693ace2a1905489e713cc6ae488f9d6615ec447503781723572816c11b0a9604f2814c9191f3a246a773c015020a31fa656cee7218131ae0e88c6a8e030c54380452f995a00b4343840d0a5d409e0998a429c03380412f5023823604f493880472095406e2c28dbe93d736dc70f40eba062357435887dd0db203aa493c6b50d6e27aa075c0eb059a249a4fac64113e9249e48b837112cd20de493883681d703ac48f4ff3876635748c78d471fe5119e25684669f373e6c47b4969917648244b4435986b21ad42a189a2a02f150c7fb5015a11a23ba809d1b306921f42808c3491221401e1a489509d971a3445c8ecb200318ac0b24ffb8a8a247a4b5c53d12d53fe60e58cd2906f05944d689d112c21acc41b43598a62074c1ac47e58fca059c6a34ff792320de445d4ff38d1a35746a9869b12a2219c4ac4ff18a8a27427efc54513293f162a288bf06f2247a77fc54513993b8e0b38e209ceb0de448b4ddb8a8a3bfa3fccd3d07751ee63dc87f894c7026402682e6942b06ac06144ed828204f40d08120866b13b46a942299eaa08a46ed4073831201ca025cc7f0096285213cc2790669283666286570329240e48186889417337c531490383ea3222480c5a70f460e8436548ff8a923b8a3caccc51cea2fb2102c20520810cb63ca832c91fb23fc481890110a223f24facbab15b927be5058a07059a27d24f4c4b12341235629186a509ba161436582d70c8a128424e928889df1a343f58d5d0efa19a434c869b09de27e2363c9ef0d8e27a23fec8d5153a1ff451346a18d42281434e8a0c8d431a7c3508a929a8718cc40245b59a8616d27dacc8924153dae1cb81589d4702f405f86449bcb21dc5d34c458962123a531c7a308f928463538de49267152c7518875197d22262a58888823f030c5d583a3023d22a62568a62914310dc622488f89421b92442c6b50d6e2842441c3f914e6153c2628932904f22a44048885104e223c44188a089c313847e24f1785aa08ca517c6b70d6628ba758c58b21713a7604c804905cd29ae35887d70f42175c67e8d7f14d53a560098dbc9d0b15ec2a58c609cab0cfc09282629b7b00941ff91f69b5b1a9c1d08dbc9ad70c1412f4a8b8d321a5c54541519ed605424ebc5b9050118463248d6b181d034e2ba861113ae) (ReplayFast.packedGroup 6 0x1adc4b74297852e0dcc1ac81d322f6420a1acc89117e222c214bc35902de07dc8e8829702c90d660b781f71eb60d641f48d2a86c7388c915422f8bf60a320c9c8b30d3622dc0b781f7045e064c0b285bd06c6451445f43638ffe33fa0c9c8b7116608bc34d87ff02de07dc14b88bf069a22f429d86b10fae1f743d086d91afe0b340c9434d8c7a22d214bd00b1b9215fc284422f8ffe05bc0fb88bb070e0fc445f85d71a8e1e9c45e8781021d064e4618629118d05be0b78997032605bc117834d20ae26d44e5884f0a7637ac14b86b3200227621a6c22f02de415c3888193136a1a6429e8d5d0d6a1adc14ec9c11afa25c20c9c193045e003c334829d02de1a34460816506ee43ac3cb836313963b3c2b49168832705bc357822f053a0d34334868d1182272c42787110a923b3c2b484ab0a8a064c6a78f23172d1c460b7822f216d1abe334816f045e0d8c85b4669853a05bc46089a706ee411a1a6ce5b17b50bbe10f89c6853b08bc0b788d11cb60a7434690b71d9e15a41b18a4d22d215143cc879b0fb21ac433287ce853b08bc0b788d11cb6411c51d416f845e05bc5ec816f05de0ddc14e834d11790a76117816f05de0ddc5ed904d053a2a147f787a7095615143cd83b10b490bbe11782ef12fe0d36117816f20b602e41f487471a72413404c905485df08bc0b780b920b60a744c1885120aa026482684ab050e0d342b48435086e3b044c0429d845e05bc14e8c1120b505be33482ef0d5e376c3728755117226544c881b90d32433c35885690ad61f5c3ef89930e221e6c26b8ec102de169407984b109fa26741e786330c5611423aac22f05de25ea334c2ef0d5e0a7434687551d9e15a42c28669117226547ef899303721ad46ab4669853a08bc17787551d9e1abc2c2856910b61a344678a351466151435a8d5d0cd21a5c3838a372506283a3aac2ef0d5e467c4c7873187d60cd2357c2ef0e621534357829d1bf226444c986990a7a455a398c6af05de1b964c78ff313211abe11782ef053a152c08d885b0af61b947fe84a119ee3a122f0ca731fed0bbe17785e105de0a741f18ecf1fee0fa436888f50b0a26fc0b286b503d218fe31b8efe8bc3376c7fb4547930621444be43e3a33e3fda1bcc9831bd625fa177c29d06f20d8c35382ef07d20ab447a89b102ca1ad40f48637136d0de61bc822f208e3f621bcc29d045e0de482382ad13410de608d854b06f2152c08d8ea90d1a0f8c3578db7182239942bd896d0742444c3728d530bee101425087ad0422030c2f0885c87c7401c4d488470d2e36dc70f81c486f333dc95643638a8e1da2177c69309ae1fb41f1429d845e003c14e8bd90172416c04c90551d66200214ec22f053a4634368912e853b08bc14e912f0e9e090c156c53d1fed0a76117912f208e42ea121c97f068e2552117c22f048621644084243855a448c117c2431b6a090c117829d06e620cc408429d84861ffc4084243855a39d4121822f055a0d8c80a8f9b095e0bbc1a488b306e6253470d83491ef62574324829d0f810bbe1b182ad202a214411788e1115a23a434d837306f2238c46e809902ca404c7fa4243845e090c1a488b306e60de44a687311221090e156822f115a0dcc1bc88e30e622372117c3630d1a08bc31f82ef0eaa354c3df8759133a3f7c7ad82430c951d663688363055a08bc31f82ef0eaa27443468605098a12b477d824319251d56359874b8c6e0592368c5451fed18fe156863f0da2203c40846d18da20ab4177863f0e961d5415683631b6a23f23aac68d1aa61efc40882cd10351d2e1b182ad0c7e205440846d1855a239c1b182ad045e18fc17786d10d1a1aac47b859b095e18dc48287548da330648e88637121118fe1568363045e1a3480a8e7505de3e6c257863f0d46166c3aa86b7210223f231fcf9b1cea405431f834924a640447ac87bf20a118fe351859b0c7e1adc471463f9f36405434684d19aa6219a1c8d0131fed0bbe318822f855a08bc1c88bb307261a9c25383bd0bc63ce403f807b1c7d0a762dd87710f3a42ac6bf422f855a0d8c1c8829d0a8a1a9c2cd839305de18ac31f874b045e3d1c6ae42ef82ca40c41618d5d0d2e49d214ecc1905de23bc4e6891f132a22fc3cf86970b7602143c98d6d05390e461b182ad1ef639d48098d3a845f2ec46b2822e85e723cc1a4895c84e302f413842ef983235fc4e642ad85de0ab435182f30b3640ca179c2ad0c861a8c17786310b360bcc1138393094e0e44700863705b228a426888a701850bce5de82ad05de0d8c318868d122e41743df89170d3627ba156c2ef05e6302c3ac82ac85e70d8c17786d10d4e166c3fe88a3139614ec17986b71442406c50f42f39b7e0e4c3468d530f7e0ef416c82f30c96229c5d58a8e91470bfc6ac854511451ff6353859b17861ff451386b70cca28ac2cf8a18944f1a346ae8d530d2e1efc53347fd8ffa1adc5134bc39b7e15a4353859b07260bfc3158d59077628a445181b51ba91b46177836312ee1b425dec2ef06c625de2a289ca8da30bbc50483630da2245e3588d5d0fba1adc36c89cb132e27644b8898905b24a12368c2ef05fe119e9428a091aba1adc4b842ef85de1d6436886a30c86166c23388b08f8725341b988b28eb34a1c6fa88108da30bbc1b182ad05fb3f1436842ad85f23a9c1568bc3250a)) (q (ReplayFast.packedGroup 6 0x18cc6a84359813e0a4c0b383bf072e16340c08d5102c30e1c7bb864102c20d622c6c3bf072e0f0c2c690591f36405484988e88b1b190425084970bfa19cc0998c068a6f027c149853689df23a42cf87e709de3b1c1a48f708a6f280c35887dd0db2192c41b45098bfa3292270c18123be13f20a5c14b149239c48b6439185f236020b0c58d1eee12840b08fd2870f3c7c8f843599bee3cac27040ff81fe479a190c447029a158a173c09f05ce0c842bf8d3d1da90b9e4038e170cea0b9c2c08e1e8643201c0e8900910e212d463242e7900e402425a8adc855b00ac85340099c4648f4004414f870e053a14bca631312263a087c9b3134a043c4ca427998d632b46b441b387f2336c65e893507d2285c1f5826b14b1027e0d98297231a15140d9800f013e09e434d86b10fae1e8415682e70c6e09ec7c98fc285cf06cc13c869b0d621f5c1a38321116d0ab60d98297231a09e434d86b10fbe1e6c1a388b70fae0ab4007809f01722454729871b0d6a0f8485984d70df509e604f82ad03660a5c00782e706b2463487b800f04f2090c34c86b10fae1f7c3c5879b0722135c3158ed3207215a46b14391848642cc1c8922f037222ca13cc61d0a9218ac40c8f6f04f10b9e0d9809f052e463405c8509053e40e4156800f1eb607dc41785370486463c6f586b10e361ad43ee83e105cd14de34984d50a92055c78286a51d0e172c13f831903de240a284c1b301720ab4007862f124e1d2431b8fc28643266c4b242ad836642ec007809f055a0c841acc63704f63f0c0fb8894864306cc179c0b90e610b9e85986d905cd0ab60d9905b0e6242ea14bc1b3013e0a5c156874f0a7a090a156c00f217621d429b82e904850a5e0d9809f001e335c04f81b3001e034c14b90b3217621d417482430d320ab413d81f71ced0ab635a81b3206d0a5e04f81b3001e034c44482430d32416c8ab90b2836706cc1a482970a620bcc156859b071a21e48c08320855b166c15686a5147d0bce14b809f05e61a4c67c88b106b214c43478ddb1ce620641f0896d23c6425c31f816486b31a4c04f8cf902ce14c4190c74f2016074c71e857f0b910bce14b81b30692467c156c2ad016202d440590591acd0ab62988cbf10dd0a5e04f8297250a166c70d838d22f61a0433a9181251a2cb469b8d0f04d20b1470f81651c820d640ad802705060be456c82f2852f06cc34d809f052e1a4c67c88b10d621f5c3d08483064240c46ae429783661a6c34786b10a121f5a0d9c1b3055a0a5c156809f0cd21a4c89f92850b3645ec67c8cd70d024a348b98b2d1a1e45d41ac8a768cd30ab40d9809f250a166c1c6917b0d0219d434a86a523024a345968d37058a343c24b8e1f1c82081435887d706b2056c013828305f20a84474847b07c23bb21acc58909350ab60d987d1055a0d6449387c30d1e35743e486670f4a17441f08e73231d0d660d982ad0d26027c67c862f12b20d6448987c30d1e21b44b04359855a1a4c04f8cf90c5e244c3e183591ab918be04f8523064218dc3d28a0324490ab615687c302ca0c8c4a942ad855a249c3e18d5d0c6e3dea156c09f055a244c3e18d5d231e244c6558435206a1a444fe43598d2a4a3c6a142ad8f86148c31b8fd50d6e25320d9cbf10366074c29e89568367027c0d9869303a6402c2a68dc9092a484c67c858102ce17220d9c2ad12be06cc49387c303a6484c6ae83230d3227e2156c09f055a335c43a83591f6d17262e4862f1dc917262c08d5120b237c2156c7c30366249c0e992130c6e3f520d9c09f0b920ab42a681b2855b17244af82ad11d2074c2ba8877242621c4501926a855b172404f889103a6059c2ba82ad23fe12d44388d511d4641641dd45c981a6027a13cc61d1ce63b7c78285cb040209e2265c4cb0e0d167e4748541202914266378968890722c417e41b38366436c6e442e7a13234fa13dc27b05ce024c2e4807b1a263a2470f439193e21b1c465438784fe29f21bbc91907d640a2156c4bb05590dce31284471c2e1d1433a86770c3209d42f743598c7a3d7a190c4d7088e120c1a783e1004e275c2e842fd8d1e25b46a942ad9ff247fa117c4470ea21fda0c9c02902b5027e04f90f5013e064c4a8869b02de07dc156809f032618dc11742ad82ca3f7c67e422f933216ec4ca89510d3605bc0fb91448327027c4a8869b108605bc0fb8cff1cee263a04fc09f074e003c0c9822f0da24632117c09f074e003c0c983a7208e0ab485d874f0485064e1d3837717b5027e117816f03ee253c34d809f231a064c1c890388327253c34d83871d41027e117894f0d3620ec87b800f032605bc0fb809f21fe416c10182010c3e18dc3898d61214242cc82a85bb1afe132c3cf86b90f260c842ee409f845e20ec87b800f02de07dc04f8203040218dc85085bb1b3a1ad435b90b50e26259204fc193045e0a7c0b7800f013e2454042863703ee42842dd8d9d0bfa2bd214fc62b001d08be1178192852f166c35289fe845f05bc1ac8373045e081c84192850b360a7c6d2422f86b20dcc14b816f03ee08bc17e82f9250a1f14830894d0d360e462a2859e845f0bfc94287c511622534117869b12e60e1e2dd914486b30a5c1c8829702de07dc1c382f906b10e1e14b816f03ee0e1c7ad8ff1095a20a47fd4387852e05bc0fb82ff06b34a141f486d11a56) (ReplayFast.packedGroup 6 0x1f743d08387074a07dc1ac827b0c4a13cc836882b20990d6651f86b10fae1a3c82d8d530a9e2e8a19dd13917ba3d847a38ddb0d621f7436c87ab0fae1e840b683e902ca1bcc4ce43178d621f5c3d08d7f1802266208ac2e7129236b450880c280ab01b402a40f1862e045407d8a1101e10b8e0fb83a4859f49ac31590248583046c15680451b1a34bc6b889c6852340ac144cff31fb100ee144863100761802144c03b0c09086e51f902b14aa3f6434c856d0d6107ae40881dd8046004c10540619d3a29544288fd8807700ec03081dd05f6188c2a5821b03d605bc1578cfb221615f45dc421b8a96073c76b923104aa271a0f5c623049e3b5c4e341dd8bfa018401d81d78d5a152c08d8cf70af614a2030d2870076023c01d80610c4a17f47b781c1844e046c5d88cf7052e0e8481d840f0185018601d8061011f14cc79f407787d6263a030c03b023607048cf80770d5a08d42fe84c5044e44542b9867d0cf60c540eb82ed04b209741fc808f02c60a2c0ee807d00f602044218a7900c1075e2fe803b0382089c08d9115062a19ec33e86ad0ae62ec41d081d704be0d6403681dd975614ba0ebc227222a0c5433d867d222e467c35681f70406075c0ee88430d9214ba0eec3e91c22199c7d041d79dde3d6a0e0c0771a9a00ea03bc03b02de07dc12791d500ee416c0c2d19f1eb501de5d886c91d9d00ee01d859f0c4a01dc13a886f011a073c42481798d2a17f2046c077011a025422b82350516153c67c8af10f722b3a046c25d04b6051a043c8450522317a03bd1db02023c540e08095030a35cc34986a7227217f41138639250615cc8ef885f03d500ee2cf83910b3e00ec7b1869502f100ee03b81dd0a9e0fe40bc85fb098a376c35582270ae6167c0b18297043609740ca8d29011e2d0c11383f9177e065411a828b1c06102c1fc85d9063e00b40eb870104323d14394803b0dd601840468baf186210a4616406187d201840438c2c84370d64737407783ba153c1fc81790bf613146ed825904b601da050c3e90dc901de35582270ae6176411a828b063e0a5c5e58cc7177e0aec10d872d1b661d7439f807717a60e845a18fbd10bd01de15d83a900ee028417141dd82f2167c0d8d1db0d2905e62cf85fd0c460bec16081dd02f23af4167824f04aa088c10f82af056a020c0d8828905221d6c25c84a3225106c631186c10cee19e476b8ebd07f214cc31684170eb6045c31f833d01f206c4016912907be129421a886f1e8e1ac43eb876508c61b92167c6231dae3af40e7853305f618ac2e481f704be0abc19f833b025a0b3c79485b68b9321bc7a38a6a82f307740bc81c390de3d1c37283e902d905e60ee854f10de17f47a386e5109a05e42f0870d038505e60ee85fd05f63d1c2cf81f704b617241898bbb02f23b6a2e4c86f0dca172442681c28c7321fc31c459fa50e167c32586af0c4a1ae674a86948d5f21bc0b781f70dca19a42e44695844e0a5c737466990024152325c59f0c5e17f231fc1171e5918be3158f4710de0594935905509e5179637285c9109a41522e4c86f1eb5167e0ee85fb0ab70e8c31284548a6f01b469744eb844e36ec54a83151e5d115611382970c6e13ac2a68de50c82190c0328455141647dc1f081650e8e212a275d2830c6e40c482d868f1bb635741bc8699136626ec45788bc87e71a4c26b84eb0e5e1e4470243e5a0b62ffa1d1c16f03ee4a0c82d91d10e95024e0b781f71bb63d6a02ac09302060fdc02a431187ea11145e0429787463ae20eed1390bf905d64e889bb0ada26b2087c9ad135235fc0ba8f9e81bb3d1c51f86b10fbe1e6c3ee86d90fae1dec3d0868f063e043c14b884d1dda25ec4c88999108220f41f983e5182e13242dd8d7f0a221f643eb87eb0f960dbc0ee80dd0621144635a86b7132639ec4b3429794c6263c4be8855052d028e8fa80a3018511de1cd9002874b35fc8528f5a870f05bc0fb8f47147e1f847ad435980fe21ca154c61d229a053c30e83f5088a11e213ac07d004a02cc05a91f719160ffa107c831028e09d418341c39d7625f20d9c133026a3c520b0c1c306b103ae04f80eb0366201c6d4851105f233fc2a581611ee506ce107809f039a03ac1e183910366459c1548d60841f03ac04f8161839a02540c1807d111645ec1cb8cfb078616342778d5481d7027c07581610a22152c76a8da9100e17947b98c6b035238bc76a81a90afe227a075c09f02c217940e681b31d92027c0b085e5233e027c0e683c311160e5c0b081b320b218f407541b3a02a23a44288e7481d7027c4458397039a0f0c164917b074a058482c81b30c8212743a68a230ff63dc47c5869b01d506ce04f81cd22f6222c10783c302c2153c0d9825d194105860b08693013e24942ad42e789ae13ba0b0c2e7013e07340b041c38386387a0b0c16106b345ec0b3838682c30d6404f829302ce0584764845b0a9e35bc6504161813e0efc1cb83950526059c0b084771a12030c277c589240d11de04f83c3077e0e5c149835907c211dc2378187195603cc51f84ef20b21904501816d82da05920b0c09f077e0e5c1e1829302ce0d642c684771aa23af4684853702c2060229bd19f013e0a4c0b38d5105b2388436484a1178a14da2c6c187030603e48da435986b218748fb8387877e0e5c70f4359813e0a4c0b38359077e))) (q (q (ReplayFast.packedGroup 6 0x7dc0c5816e80c7021c8158289010e40ac34c8a550a7602840d88063010e40ac34c8a550a761ac43eb87a1208a018407c822b037a005401480fb00220f8475f8ec50b8640920dec06101f208ac043869320561a6452a853b01421ac43eb87a1208a18dc8128ec507c2071426b83f321de40fa0d8c08714aa40ac03081f70a0e05d631b902481f3021c815869914aa14ec050904500c21aac2b98637038a11dc1f940a18d621f7c3cd87dd0db21f5c74e859d1b960ec4166898a810f018431880610d56089c2b982350076021c08d81d70ec22ec44e38aad081e028403e807f002601ec04084c30d923b3c0e1847b108601dc0de8ca7197237a463940a190be05d2043c087014201847b18ba6814301841d186250ab61ae2043c0610d56089c2b9803b010e028431280951ede03e42a78bf319f103e635582bf2292378c38e82208143021c6ed8061007606c42a783f900ee336a043c0610d56089c2b985d900760a2c18f8ddb010e1894050854f17e608647b780f8843332bc11a8263192a01b40ec81070432310439487211af503e611386ab0076080c42f8d9b23d20f6418983e48143021c312845500c1021e1d1806180760184043811b0a96093482282c10142188c07c81cf1dc903e60b780f91c95093603080870a9600ec05086230a660bec331849718c23344360867b1db902860308087149601840438e37126638dc2a5811d023605bc7e0902d049a271c2bd8fc6810f028410d902b00c2021c7a3803b1e7a14f42038ce30a9a0b3c7ec40f98b6a442a050c061010e02847b18f488143018401d808705f620fc7a3816f03ee028443785e48143018401d808705f620fc2a68f4910862314425853d07d2336a043c061010e0284815818b0511028603080870142073c78a80f9012a060c7b186a7034627ac6d68ec324b241048da40a180760184043818b07f202845bf8f63039e36dc3608e9f1d8641047ba82ab023e3d0474941b384460bb413240879e8e018401d8087205614f435887d70ef606cc10d840704523f641f58c488453153403286ee8437261c1a588f2836705bc088c1f7062d021e7a3806100760a2c11a808708ae1894088807b01023a548fb847d0a9a0f84252884b0a7a30d435887b91f4d044603080870c4a00ec3538db70222047c06187a30afe2f8c2d98f3d026a02a4360411180c2021c353811110de3d1c01d81f70366083c10d83e11c21086e3128ca5090204b41268be70e45083e6db86a7120106ce043811110de189401d8ba10d8101561018054822300ec047806081bb13dc79b84fe811f153403286a71b6e2f8c2bf80c31b5a047c1018d2e810f01840b782010406023c2a68087004a02d4462841901b712fc663408f82de07dc7a3886f00ee3842043c0610a9a32247da8f3b09ee0f4c34986a71f520c4c74f80da80c300ec04380dd1a9a023c8228061043603740438d4d011e018404a86251fb241140b1803b0516044415682c10366236c84483eb17ca30bc5ef834b0492262a088c625041e20c413d822906be271a047c087011e08d404380dd1a9a00ec145811108ae02548cf8cf917422bcc0d987b915a5068e33d8cf881ff068c00a80ff23ae47720d1c6251a9a09d45d581c31f461fbc0644111810e037401d81110e4a210c6a6919f098a0fe403b8ff719b212b47774111810e03746a6803b098a0fe408d8501063e34c403b8c6319b2068c0888bab19b904460cd84890ade04420d1c4b114c501de1f4807682eb271c29b826281bb021c01d80dd208a05d410d81a284f73b745d883151e65086e3128bfb0c6a18cc7888cf28347021c06e81750c4a068c8ea83431ae208a20d1c0dd010e38dc7ec83eb14aa150482d833482eb4114030816f0a920b0206ec08701ba008c0098021004a01ec04080b50e4a14cc82d8d2d09861da41ff83e308f6210a06ec0871e7e03720afc3eb16fd047e1118fb081bb037401d80871c6e046c2a8870902be05d410d827b05c6047c0e1801900da04dc1338f0d1a02104c0ce8ee8823f34c4171811b034601b409a811f09423ba484584df1ba617da171cf1d0a2a40ea13dc5510e12057c31281310266098c111821f1756047c05f84a121163f3c70f8fe88437046c08e821b027634747868bab18c1086e43181071f0601b43ca4175810e1544384905b02ea2ffa0d1c1371a3a3c3426181a2838736141ff83d11dd1068e6038f0708f6068c66f4175810e38dc8cf40dd810e38dc8cf816f03ee3d6c3348bd8810f3d1c043802300fe004c010807b06b2476c2998a3f01ba1ac431280ab11561f740ba84a505b23be2043c0870386188c13d82e300c2025410d42e3a272070a13dc087038618ac81286b314aa40ac5fe905b1bd5070e0438a55205614ec7a381c30c4a09ec04a8d61043509ee7a3808714aa40ac29d81c30d621f5c3d0868f207a0e940fb82e3241209ec6e2896485c741fc45b40f1805a322407841c39d3a1ac43ee86d90fae1e844e7889313bd043e171816e810f0d6408781c30d4e021a0e1c33b038618ac087c359067628fc7a386b10fae1f743d0878b0db20374312809502ea043c77683e11f461ccc25281f70c9e3d6c6bf85d3075e19bc1c38cfd14a50e1e0648095188e111442f80f90ab2291a087c7dd0db21f5c3d0810e86b30cec317833b147e3d1c01d86b10fae) (ReplayFast.packedGroup 6 0xec003872509050546113911482230e4c2538db71c5e37c2065c3931371012e08d83931aca2ec40ce8ccf24e1001e408800705d200ec003804500963f6452a854101963f847ad80e997523d92065c03b000e01140258fd90a820d2c8c487308097001c174803b0196001c022804b007602e48cf80e917522214348897c8097032c01d8007008a02e48cf80e90e62012a074c6ad0aa23c3c11392830ae60a5c0ac40cb800e0ba4003803b008a467c065897d07d631bc19a87d71eca342c94189868197001c01d8045019603748cf811b1a6203a402583eb18de0cd43eb8f651a164a0c8a7404b8d1e3e5448c89a513461ad43e487490db226a48bc804a81d33ddc0a8806d1d31032e00382e9019600ec00380450a8e25ea065c00705d2032a06ec31505dd032e01d8007008a11241ba80cb02de07dc0c240cb8076001c022919f07c6263c2888690808b011471b8f05062a08ac4e3404589aa15246a6869302361ab40b780451bfd012e31889ac800f012c00382908097001c437804b1e8e1ac43eb8c6f135208644d0404b974e001c437804b007603747a386b10fae1e8406580e91d4225f41f58f9e81d300ec4378f470d621f5c2a7877b06ee03a45578e40819721bc7a386b10fae032c4c18c7112f9032e4378f470d621f7436c80cb0432044206ec631007621bc9418f650c6e40c406e89370d2228e206ec16501ba26844d983eb0e55037634c86b124d61f744d689a508ca2462003c007227e012a003c0dd20561a64003804b0076181429e81a7036208a4203821a834f1ac43ee86d9017229540498fe11eb5037601d804b038a1534757821f03ea17f430580dd034d08862a68eaf043e0c543538db71b5a0cfc3d1822081bb012c2a68eaf03ee019420a85fd004e001c349824d01ba13d435386f681bb0374662424d807602e47ad868f09f2131c33f8a9517c60e6c29e856912d626c438388bc834f098412381a709f1091e1308263024a39f419c41f58a9a3abc10f831500ca06c42758e9b222a0b5c08b87a303ea096c11081410c82382a110c54d024616da0fac21f062a07d431b92830de9071612380070442376c7a386b10fba1b643d587d70f4217f401d80b90d2604440e281f7049a120c35383131aba0d540658407171909362fe80cb0b763e7c20383e10bbe3c2c77582110266098a123c03b000e02e402586ab044e15cc0f5824d048e0de2126cddb007602e434782470f92357436c86990221091e941896c83d71a4c26b83f303d643bc397879083d71a4c26b83f304da0c4c2214007809600ec0808d73000e3c246ed81eb040e40ac34c82471fc233f481286290436180420a84071921091e7848ddb20560d2c34c86b10fbe1e6c3eb878b1e1229543108101048e0f848a48eeb098e1ed44764247a3121c6a0f5c04b000e00ec08781eb0443261c4bf82198b760db20f5cf091bb63d1c35887d70f4207ac7848ddb1e8e1ac43ef879b0fae08647848ddb02020f842e791491dd6131c3c586210442091c35a855501d215ac48d424793660db44e6422193620db44e142198d621f5c3d08f9f229e1c6a087c1011ae61aac11385fb057e32042b985c71bc5001e080803b000e043c0e785571c92061a087d02b0a7a1a6435887dd0db21f5c3d08a5501263f8467e90251afe18dc10d4093869623dc8bc88dc800f012c01d80071bb600ec0498f470d621f5c3d0810f03d73d6c6bf914e838b35fc065410f8076012c0038101038a043c1f08eeb130625fc4c081eb131507160498f470d621f543c187dd0db21eac01d804b000e043c1f085cf2292131c33f86870389024e01d804b0d56089c04981f71eb611dc7b241eb89622fa2003c1010a9a073c385889d1d5e13fc341863b030e001c00e827f1cc107167a3803b0222032c20385130bbe0424108833e822326ec7988cf11235043e025803b03ee024c7a386b10fae1f743d086d91f3e261c065c9cd124645e44ef409382021aac049822707ee15cc06587010c6e007437a404b809600ec43786e51fee20047ca404b809600ec050816f0a9a0d8c27b84ff09b21e440f185f7024a3d2427b84d9021e17f43ca410f9ac218dc31340a1839e04047a185568097012c6ed86311e8e04443188f471bb600ec0b781010d6202843eb914f0f42273c8ca40a18d261aec35887d704fa1b4c17e4093844e04048a484ff19ee2a5409682d71ad5012e01d810f1bb6024c02581bd14aa40ac34c80a0837b089c0de81c38fea097a0dec10124da409c0c38eb5025233da0d3ce7d1529012e01d809302021aac1038e5f044e15cc941804a812702e4049410f80763d1c2fe8ddb0d621f5c3d0810f062e07dc0ba80a114a905d6080817500da409c7818eb482eb098c1338223060904f631282a702dd03e603f807b0561021e12387b8807700ec1ad8087007605bc31282771021021e04381eb0075021e943803a80c7087c100826080c31e04895403b80760184043904500c6046c07c854b02ea3f642a183eb1742336c09e8c5700a200ac2068bee827b35bc09e4175834e340c115897481f3021c52a806100c6151407c8fd91f7e05d207cca55208a1a4c26a8ecf0ad21cbc1438f051d39018e031863100c1018e043902b208a018401d806301f20a240d8c6ab0a9a019474d916304563aba07cc53d0d323a7462d8c011fb2)) (q (ReplayFast.packedGroup 6 0x44e40038009002200b434a803b098a1a3c82f85fd154605945ce91e30f920fa436c864914e100ee031803b1d9e163c70f403b8d1e045c82f8c39009e00ec51281e880c703ec081879110be34bc4e2402d802244e4016403b94be29944698a1b14c215ac466402d8012001c82f8011007618946b980551a5e335c01685fd021628bc056811f01e20f8410f806309fa43443418daa815b015408a402d80aa1a9c113857310be00b438082690586059201dc009000e417c34780ad007602dc0b291e307c20fa47758174807702b4003800920be1a9c347822725060a5c2b98159023a00ec47f817507d2043a056c0070012417c008868f0c6e02dc2fe8117015a3bac0278a2503d205d208bc31307363ab2056c3e1002218dc0048007015a289408f40ada47a135c7788c39069e02b41fe844b00da030c08b858b153a04da08fd05f02d900ee003800920be0f840874011802244fc00880090172001c347811f030a00ec71b817e807703ec08186a701721a4c11392831b3618dc37a803b033a1a1c0a7419d844e040c35386931bfe13dc09381330672097c1d083048077040c34983f509ea34bc01d41858206045208fc0070022002405c868f02ae047c0bfc9d3137a272462289e6829f240c0fb91d102c9047e26b826d022900ee3c781508023002400380b9002205fc08f862b153600ea08fc0b9002205fc0a780fb0206047c05c803a823f1a9c26b86930d66047c189867102c9047e3158a2e8023053c0c286310172004408f418581ba1da42068790823f1a3c0ba83e9023d004607d8010829f1a5405c817f0076053c3158a9a829f02e401d866b1de23bac29883e10ba21e9c3cd814e82ff13142fe803b15462e720baca5f14e229945308ceb091d053e4e9898d133e3c94464411fa3c61d2a08eceeb0c6e1832087d1e302c9012e34787c90f4a35fc4f0403b82da012c01d40b781ba13542a488ff023a408a025c68f0f921e940b6804b1afd013e0278aa08097173c63b899e80231aac34984d71ac2189c2e186890626183c1a7400980960e440258f610096040434980070d1e00240fb82010406004464483e1247a3ad435391390bce0c4c34a85fd0bae1e943d087bf015a02dc51287c9146233ac32440b79a9621ec2c480c2815b0e8411181750365002602581011a9a1a4c3539139098a1a542fe800906260e6c1aa833d015a13fc0968c06815b1fcc1fe806d1c1e04ac3d9400980961a9c89c86950bfa047c05684c502021a4c4f1810f247a31fc05b800904ce04d40c08d69035637ca087c6a70202353434991490d0e136c50883551ad2301c09a8180816f48f47268c7e815b04046a580c30123162424e8ec080970d6c025404f953229b454984ab091d012e003868f00961a9c8d1804f1282024449f8e5f033902466a6893d0a721ad4266856b091e1fac25887851296143c0878946809f1a9c080804b1ae6001c048817f0d0e36b40c2801d0736457c05b814f0552013c64d80ac830b040402586a7000e02440bf86871422397c0d884ff030a087c67684e08363001c72f8a2503ee0f848d18d2a82ff1a4c1368dfe812304046b9809102fe00741cd814e82ff0404048817f229213fc008821f1f1217dc37a812d0c56070a0bfc19d144a04046b980911a5e28448d186a707c205fc644821f1f121bd40d3c63702d905fe0808d73012234bc6a686931d6a1a242dc85d10f3e1ea43c48739034e378c32f821f0cfa33b4096817f04be020c16c8fab0535069e70381431392274c6e889bc833b04046b980911a5e36b450882e70185061680f8ee719110246080806d07ee02420bac12d0671012e00391a3009605d40fb819d1c86289431591d1030a34aa0cec1f723461a9c0808693033a13e427f868709b60f842f38d2b03ca4574512419d8d4e04046a6869306c613148a48687033a17f41aa8a43180d06760fb91d1250628946958637030b0fa4537417582ea18ac8d18d4d0d1e274c4cf89bd1392225c0b24175837a17f40ba404b8d4e04040038e5f1dd6135c73d83e1125e012c0de816d0d6e25e20b6c68f212e2782025ceb119a500ee1f48a6c800f001c059807b002601fc011803b02da08240259045103a201c0b7888706060cc2025c03b000e05b403e819d21f60df440e8b17030a06c40d3804b0a623d6a0d3c03b000e28fc0d341b186b606720c2c19d02da001c40181850a92012a0c2c185000d0676003904502db067401d800702da074c05a8d98833b0674003803b02da004c011820d016a020403d802506b605bc1ff847b09860bfc69e83bc834f01f487d837d0162020442590fb0d321ac43eb87d50f060bf42b288a50ad20e4c387419d800e05b40ce811b0f9a38da0cec803030b02d405885911b7d05b601d80070026008c1068185033a211c2a18847103a004c011820d00f601fc7b1816f110e21d41f78c250a96212c34c83eb02d906760ce81d71c6d067603d854d103a01fc7b1816f110e0fbc612853d109506160038853030a211c2a08007030a211c01d82f3000e214c0c2884710a2210c01d819d034e212c5d48f6511021a420d3c6990d621f5c3bd8c1701e645f20cec853010201fc03e8f690a3a212c6cb8293206237aa0c2c00710a602c440191db03aa06143b587d70a8a1ac434c884b1ce61da42a4923107c210140348430830b) (ReplayFast.packedGroup 6 0x2764016862513aa1a744f58117134e34e41f080b6811b3d443c340558d2a00b402285fd011d0116003802d008a189404a80f1139626d429c808d00aa153c06586ab044e17e42b985c501b5032e00389b5139614e431280fb080e275202acf61005901160038811219a272c4da853913b212c4022854f01964a0c31b89ed145224dc02a40cb8a7217f44ea8ce5080e32646714045800e20444e589b50a72433425886a7008a4a0c31b8227145215cc0f580cb00ab23647708a50808b001c4e584b1005a01544da8cd7008a0454065cbe9138101962b589c0808b2a7c5488aa7015a2aa2016c007022e032c07b802d1e9200b403280cb03ae001c8bb802d00ca152c08b8007008a27542fe85430d2e05a2032c0cb022e001c07b80651e9200b20b4cba31ab901960658117005a001c8bb806502d2265c0509047134d05a601681cf022e001c06589b50d3214f48bb817922ae2702032c007022e032c4ec89b50d3214f435887dd0db21f6449091770d1a00b40328997208e12b40bb89a719e2182c5224065800e045c06588c1136a1a648bb868d005a1ac43eb8065134e05a490486b50539019600389b5005a15340fa806513aa17f420a840719c5032e0168499000e045c4ec802d03a643747b680cb0726288470c8df0816f02dc0b241798d4e05e20bfcf1b1f9a10541eb855e8217075c085417989d2083c8ff41758d6a15ac36e41518d6a319a05bc6b10fba1b64308402d805a02da049c81101ed00b608b8093000e276401686311752275434b8150805b001c049811713b215143188a8b13aa1ac43ee87ab02a200b43158211032e17742e08a8c82a3045c2a286b10fae001c049881113b245dc346862b2062354a07bc8f106962612074c69301ed024e00389cb022e1514258809306961a3411a817502f2054448a82dd0c9e1f043ec86b10cca1a6407489e882f3024c08b84b106961a3411a8811122a260416e86b517d23bec074c0e9205505d604981170696001c0ba89851b7e406c2b48d630d3226d20bac1170a8a12c4049834b046a204448a898105ba2fa47a78e59205505462588dbf203615a453991bd211d045e00389da81ef05e471b4093812602de00389ca812703dc4089189022e024c8158ba9016e1adc6e288fa816f151434680b711c9024e2a286470d321ac43ee86d90126239208bc0f7000e2432022c007008a269a07bc811022e1514346800722ee03dc5d4811b008a05d4113815117620c2c1bd8637206202dc4988a4f036e284a0bac007175215144ea86970aa2287207bc00722ee151434680f7250618dc8188deb016e290207bd1770a8a1a3425886470bfa275407b8f471a1635743ef8b9d0f3632642d28b8d076a101c5204117902212c408b40b7896202dc77d4117a346001c8668a51128a0b7c07b9283095228b207bc6470bfa3bec3fa8b6a8013321c23e4007800e21ac0ba8009000e03dc17489bd022e062c4d78db707da39bc4f0411791f224a460481fb1e4e26ba07bc007001205d4464881102fe417c4c6868f01ee26bc1f5832302ca045c4bc86b7034d03de353854d0e9e182c5f189bd139215a4266870701ee45844bc417f931a23e46db8207125207ec16d8cd3037905d60048007030a20440bf81b112f21adc0ba9139135e360c8cf819c836318c45fe417f801220440c28007234623e449481fb02fd061600480070386279c47c8811038a06c44d7818513a506c60f2800713a6279c6a68101096226f400389e713a60024170864f0f8e1e6c3df898d03620ec42d285a10a6215ac77889c88363001c4f3868f0362354a0f2c009000e25e40ba86b705c2279c4e9868f1df907160038811038607144bc800720be002417089e713a61a3c08b84712049071600389d31022417c00482e113ce1a3c35b8efc830b467c0c241c3800e002410389e711f224a416e81fb102206f61848605191906c608b83b2833b3bcc33784d2830b0fac63884b10ed60924219417fa3a240020bcc4d50e5e25d20bac36f131904160828c2b09f905b60e583be8207187422084b513b902de1da909480770fac08140098012001c435400980760ba400380b713c200244d783ed1379053e4c6836f12f1047e1fc8c06823b132429a9086821727ac44740b7974e00ea025c92906e225e201dc0b71e7e001c00480b71b06012c318803b0efd040e203869d1f3a1dfc3d58c5281f7025404680f119c5018603085d0815b02b484740db90be036a078cd290e3a11fa06dc26104c601b46cd91630bf207c41e686f8816f002400389e7135e424c4e9404b935e012c7ce89bc80c319b403087a6815b1ef400d40638bfa3362025c9d3205e26ba01dc7a51f3e2782016c6a708ed0026004811100123d24004803b005a05e4047402d80121a9c2a68be30afe36dc02580090a9a1a9c5f1857f007600440278db71c0600b42fe8264809f04bc25f85b6805b00b4004403b801200441108009002215343538db70e9e2f8c2bf802d0bfa3c6c01d804b8446030a01dc24706c6036a016c6a70a9a2f8c2bf8db713ed00462a6920b0cfe1a1c6db8be31b5a3d02004c811007644fc008802d0d2a00ec02786250206002400386a720be17f408a8a9b009607dc03180650266099c54d811f07c207c4284406382061e44697821f1ca9013e71b85cb00c61364188403b8022)))) (q (q (q (ReplayFast.packedGroup 6 0x3a66e780c28147028c00380eb013e03a40de8d4d032e071410785450d321ac43ee86d9211d03a62a2800701d603a442883eb1fe6075c0cb8523045229a47e841c5838a001c14f429b8362276a14bc6931d3e0a6c0038d4d001e0aa414b429b9a9a21ac14b854905363abc38c85490d4a135414e811907322eac94e80c2853b152435284d5053a14a2154d1ad071a16148c0829d87322eaa14dc54909aa005c013802b063213e441a8e151f1d0a5e2a48f610d4a001c26a86931d0e379c27b419394fa064c1b442919bb20ad2144d05f013e415a143c2f11d6d06960d28e7084ff24f4075893a843b0fe41ff804d043909f63d9861317d909ee3d185ae849b093491e4275882a105c0158c1c81fb073465040e58a7a001c07489b481c7009c07e80e501c509ce12281f484e30dc4636426d80a637fa132c9e1000e03ac06d425b925603ac496424d804e00847578e0c8493001c4aa4247893a114202ac0ed00a9090e0038242845f02cc13841d7800e43d207fc1d701fd08ae50186a0843308644f34229800e42d2113c0330a4d085e10b87e4835308fc371414b97aa090464f411f81d6272a06bc0071396034c07589d281a7001c8c640a3800e03ac8c6401b81a6006c3218575075a190443b80a3246a06a406b40a381a6006c3218575075a190443b80a30e6a035e3d180d6814719e405180d30aea006c1d686410d4621dc0528de523fe0eac2358fac81af02948ff40d38036190c2ba8637075a190443b87670352030a00dc0d723fe125c2ba801b017a047c92286450642034a08fc0d723fe125c08f82270cea194a00dc87719a621dc17480a30aea052c33f86a70d8a157c91a8f1f0bfa006a0a5c87701ae47fc24b814b0185006e21a82e91c3e0854007801a844f15d4365814b0352414a111cad3033f2e2c20f8b7e823f15d431591110ecd035e003811f01ae21dc31980a4823f035c2ba86cb0cfe18cc31a8bf52469035e06b857501461b2c33f9235033e21dc70f800f0abe08547328f1f086a17f400dc17913c2257c502801b18ba182206bc0d7014621dc2ba82d70de216bc09a85fd1ef203da06bc0a310ee1fd406b8d0110ee15d4378849d012212842d7855f19f604d42fe811e81af15d4365867f0596157c24e88770aea2fd40528f012469028e0e980d70446028c3fc40d38aea034c888864481af035c8ff82230aea21dc32d82e510e23a8c06984be81af15d41138db90d960b2c06b42278446028c69e422383a6125c8ff40a38aea1024111822b044e157c051849110f9028e1158877014608a474f8675029617ba115c2230aea21dc804814d092e37b2051c0a319f108a62ba84090446089c2af84510052056462c857710e23192113c67f09ca3dac36542238aea48d42b1867909c633ec24e8e9f08a1088683c90a9139d087e0038166819718ac06541e58d8219ec1b240cb844207943108223019618d439a821f1e22004c4018dbc8197054c06586c08443088422382238c42088c83786c10cf61b241b342238aba114a110c6210d8219e47bf867b00fe08845248f10844319e454081e5043f18844ee41e58c42087c1108f810d820bc40f28bb9055d079611086210d8214cc7c0821f044609cc15181e4844719ec2998cd106c9088610f86210aba10fc360867b18520d9c682836a843f087c2af86791c81087e11784528437001c4b141cb839639ba06bc67f01ad08664ec820f838a068e0039038829715d416b86ca828f068c0a581cd028d052e6848eb123ee334a0a3c1a323ee052c0a383c304130b2c18141a38c4a18840d1867f1b02332c64e8804834713bc8fa8d511115051e418814701923e8c67d82c51d62364a0a5c207012a1894064837319f6068c75e843f1d62052c6aa9049056108062cd80f683f71f4c068873a83eb0a643dc41eb96021b020f2cf1108f9075e00380eb2245071600380ea838714d40cb41c1979e2fb20dec007217506de003912e83670a6449440a38aea19e433a85610d9606a416b80a28363001c85b41a7869226f20cbc007048626f20c2ce4f00562b6a0bccc51147905de364888a82d3001c119411b840e2cfc08bc8f924ae24a208acfb91191042e281850d18d103fe00390f681f7001c09040f7800e24e2074c0eb001d037603d808108f9036e0038fc2819719ec1b540b7813a2b8a049cd291932184c23c408d820249ba031c5e91e7901561b0831c809f02f41834011804e005410640078022001c42c40458ad21b72016c3b91e25004600880070126045a008c02d1e7e0042016c011021600b4008811b022e001c26280451a9a0fe440889d9132e269c45483e7208e018c89d89ec808b00b408b80070022204482b8997208e03a44d3402d802200b4022801101ba3c1408b800714fe20444ec89cb096207044ea8d0b0fbe1e6c42785a4808b2ea469881c10aa203fa008c117000e00444da86310c5627541878164802301140088007136a269c4ed899707ce34e2008c055005a01142a686a71b6e00445f1857f009e27dc6db857f0bfa06cc061405580aa011400384c514e6220c2a7808d0d321ac4047c7d70ef6269c8d88996811b0fe45438a750716297202ac00713b201142628007139622a434a805480cb1ad46134055936a17f44ea840719c23f3478d8ec100ca339a022c04500aa1a5400389b5011a) (ReplayFast.packedGroup 6 0x1f5a08fc00701d604e4504813d05b225dc08f86b101fe1f7417f86d9209e276209ec00701d625dc09c800701d6302c2334139800e04f409c8643002218dc0a3838d1f0a1e342c0815c828f00440758637152e04f46058139028e05944b8868d0f921ec435e875704d607cc0f086670af608b20a3c0eb124104f609c86410c86051c6db928701862c7c09e8744828f03ac42c81390c821a8c0e583c3011f023c6aa4139800e03ac09c838d028d04e609c86a3000e03ac00886310c6e2a5c0a6802d1d4e300c0ac82a90555056600380eb028f00443188637152e051a09cc6a3000e03ac00886310c6e2a5c0a683ad0272051e819814682733a9c0088d33055234847168f97003204f46888d61027105366058146828b1a34460920912e100b601681450bf603fa0a2c00701d600b40088e1b144240cc0a2814792ee1a346ae869b13b221b45034145805a181470d800711223b8a077c6410c861a8c3d1808f8b022b72016c5fd0c020d74003801105fe4a140758a09077a0dec819895b1382230406b89710a8a0c340a2850b0d61004607f820f0022087c94380eb10b1004600d80a30022161404780e5000e280401686b0811f162c70f402d841e28a43eb802d20661b5a016c0110b16162400380ff20b23602008c08f002218f44468add0cfe3ac470f40119b7e023c10780110d9618f41cb83c902de00b40b382071c5e1cda016c08f00221b2c1e4863d0c3e03fc01680ee80231b1400880ad9d4e0082008c08f0d8a083c33f8ed302de18ac00d86a50c6e1fa420a80111fda02b2008c011040e056462c91c70776096412b8363180d02b671d854f0bfa1314339408f815a36fc0758859011e33e433c867509de2b72047cdbf01d6256c34d88590036035c0a389a70a821ac404789b50d4a3a3c24e8804828f05940568dbf01d6083c3498ec1052e10d40728c0f13aa1a8c320829c815b083c6df80eb14521a347b68167044e050c0a380ad0c4e3af436586bd06f61d5c7c3895a815b02b46df820f02ce089c0a68cd2828f36fc10780eb1eda084c2778167028e3af456e4147815a36fc10780eb1eda084c2af84ef02ce089c0a6846f028e38bc6c04213841e03ac514801b0425089e2b085630cfe127456e40ad9b7e083c0758f6d1452006c056816f0fd2004411382470426159a113c15918b241aa056c0ad041e36fc0758f6d1452006c1098560815b02b43188dbf041e03ac74682270d4a356a113cf6d01ca28a47ea40ad841e36fc0758f6d145202b432188d5044d08b60728d5c844f03947ea40ad9b7e083c0b380ad072e229421f80c28427135c26e8a7b14023572056c3ad0d96191433f80ac841f006c1c68213041e0a4c113900d05a23aac0b780cb0935089e1c691810162162410d420f871a4604058863d041e162c0aa90048437371c1074213871a3a9c058420f9c5e4a1209cc54f0271079e34981e704da1b6c27d415d82b644840ae41fb841e07ea104c20f1c4d0806107822680b7083c02d41ff841e0e3a068c20f01a10706107839c8007083c00141a7841e1b320bcc20f1ae9010e11a8007008600842ea925b004607fc07b40438382010a0a5c4b11fd5010e10081a7008608f411c832502f2084c104814b1a363302104c043034e08241008239064a05e41098bd1046a3642104c20102f208d41044213846a2c54647820985920c0a0bcc1a700860ca4192823904020d2411a8179162a0ccc6478c4b059204a40928c7b0412392461d8c1f056605ac5fb88c8841330ec63d8779183e05ac0c388c882f308d407b81a700860ca4120823d02f2315468d8bb682f305e46d38bd082f30a9c02182411a362b4c3604043808601a46418bd1169a39440218069046a081c6414043846a03dc11a8bc71c9230840d383491b2234440bc804318fa061c61e816b119108060d38349068a263411a800700420e349478209046a18040d38349046a080407b886b04131a8c6a14201846a001c919820082f30ccc58a81a7077204a40bc4201834e0d241a28235131a0a34103811704262782016cc75005907fe01083971cdd070611a8e450c09069e11a80ff043501861f5866b00c105269468f9681630e3401040ad8b12363a010c0f7034e0efc0e383bd000e00840a481c11a421a8c1608d5501fe278403e80b10432274c31e80ad02c9070607b81a70382008407f89c911161a941008979052e178c8338809099622620e0c02101fe27240a489d30ad215ac36586a500f9069e05880f704120ef20a4cc0d01ed02c607b800703fe18cc7a6409181fe23e203ec249034e23aa010c0f7057e071c71980211cde01f430180f7057e071c7198cd30043001c0108025016202d4090841101ee004c68880b3000e008c1169181016a009404882bf255e059c0ff81491a460fec02b882e80fb024400d8e330a9e29cc0e0807d00fe460463c88328383024400d80f71c66153c15f81c71cde0b0c167849709420b340e042cf882e0bdc261827d059b35bc3394091900603dc2f182bf01ee071c40186a30122387c66991b885870ef407b42c1a302205a15fc3bf01ed0aae8b68c291b850a7e14d83eb0379064e24a8a1482bb05740ad801503250a761ed845084e309c43ba8ea4810b267c46480851251083e003882d10d20d1c41c800710d203ac42b41d788da026a0e2c00719dd)) (q (ReplayFast.packedGroup 6 0x19841828e210bf9047e16286930d7e002412e8acd08362b1405fc3f908fa0f3c1ff801724b9002634986bf17362b4c20d8b7f07f238347128047001101fe00986931c4a470405f82e5001607c41c4816c804b02cc35f80830d2601fc1fc80f1004a047c6b7813d0846057414a8b3f24aa2cea0aecb5924aa2d5209ecabf052a2aea08fc0b30d7e020c349807f07f203c40128013023e14c45398cb5038606f208fc11f0516001c1f080b305b21a4c0ae81bd032e468c20389e10c6204f400d9127045105763498e0d07f2004c05986750cf61afc33c880508ba2cb42f184ef11be163424b8f8308fa04dc1e7806d07fd01fe04180b30d7e057404080f100fe0092040c69302c101fe0ae80830d7e107c03f8481016a0a545ac8081157d02d659f8abb0103097492a407f883a107c145869314b605bc03f8295167a409c55d407f96ae409c55f402596720a545a940138d26008c03f8013004a01ec1ff80b5041a02040ce815d15d1067634986bf1d2a05860088a5a82bb2cdc14a8b50810302d434986bf00fe19dc04086190166208c4128821023a207a05ac0b3016a0094208815d0d261afc74a82f104ee12fc12c825701510576009807f004601ec7c6867b1966087c8e4414d822e2cf206fc11b05e2037a05fc0bf05c9044e19389f28123010c04840b382ba0b240b08113029a02ca0b0c007022619ec6598b03255d0576003811302ba2aac957415d82260efc0e380b302ba103c16580c282bb044c1df8d351b81053633a89f4822702cc31881130fe904f6349815c822703dc16c86930536068c0de811304b204f40a6830101a61dcc2a582e50b5d053634981bd053603dc2b484a31f22380c3b980d282271a4c0de81a3053603dc17682d90d7e044c2b483eb1f222dfc06983f90ee615e474a8e028227068c34981bd05361afc1f5830116fe034c1fc87730a963a5413d404f9d22013a059c1130bfa044c05982d90d260ba40a6815d8536068c0de830101a5053608980b305d219d433c88b51f4a07c42508fd31bfa053208fc693002102ce33b86bf00fe020405980b50c321912089c693022600444354113833a047c089816102ba06920b0cd9f02bb35dc2508fd28227047c0ce815d0cea19e408982f51b3e05846bb8dfc82270574096811f033a057433a8679253e044c2928d77034b0bdc07b419d833a057208fc15d023e067612e8600823f0bc408f845b236d047e17f811f05361dcc051411f823e067408c8b4d16260ca44b1419d8cea19ec8ad41618a361eec94f414d97360534569415d85e2057417f82070c022cfc0afc0ff022d057632c811f05e21a4c0de80f70536098c3f4908902bd05360548dfb029710a45bf414780a236120a2c6930852108c5bb801f079e315c57d411f828e047c0a282530a96001c1638693046600ac7128e6903e2301a0a2c2c70289051e1ea82511e41047e163811f028b001c118411f858e094c0b48693004600ac08f8d9f253e12dc7048794827b1afc13b83ee823f4a4c8f040f98296035a030c3eb0a7e01840ce403b8632310a008c0f9000e04f47b182e90022047c31b81bd0362065c132886f007504f6003809f027300440d840ad8272004435180db02720044056810b0d4e1a9485b90f50442090a09cc9db015a267c35289bd0d462784110810a815b02b433a8e16815b1a94353810b023e26f405689da823f0044007410b935e00440de40b1816203e600880a303610036006917a81631a8c4f086a50cea035c4de89af016208644ed8617133e03e4494828f1c2e059207cc9db0d46278435289bd0c2e0cac4cf40b1935e1a944de89db0c5602b608e8164805b012c1498114804302c407b400d8b3600441c69181001a38cc0e98681004234dc88d821b040a16247608882801b0e340e6928d001a00b43408b2d1a6e0b440ad8027015a0a0a016c38d230245b41cc81a4801b18dc006862b0bf90036016800d05f2187c07c815c801b00340e38007005a2c1470f400d805a073404e81d3000e18ac3038011250a059c1a6800d0fd20d8c262841503c10036003823504ce09840978cef098a2a8c65d800d187e332464982b904dd00b6008804311f100460168011072e3b62008c02d039a0044016810b023e04e4149800701d63db454b80ff1d920f0c70c89d8827304e41c691811c3d04e6016811f000e059c0b0411f805a07340a3410b805a042c0e88146821700b408583971da9042e016801102163b541c68278821700b40e883bf100e0e543d18f41201100b60088139023e04f4016838d089e042c195802d002204e408f813d071a113c08586811a6e2cb40b78ca90292056c7538ffe82170e647cc402d827204f4016814d0216418c0a281e11e7a128473480251169051608f802d02720534085816f027a418c0e59287040605141fc86931bce1b141de41e1980e04d433941cb9b220ab47349021180d051617c83b90041042e08f8145023e18940a6813d01f2042c68f849706562b72085c007023e04e408584a11e0e3454709410b823e189407c80ff180a042c0aec63d1aa23a9a085c139027a191425180eb023e3d840a6802d1ef204a444881350a5a438c6748ce3021626d20acd0890439053608f81478786051617c80fe827b047c016828c823f047c003813901d6282410b81d3136a45ec29e86b1028a) (ReplayFast.packedGroup 6 0x115c74a84750fd20ac4559826915a6093c55e801505a2068c14d81bd21260cb406984390f461dbc03940498d260fe401c80470fd20a2c021800908ae11d43dc8ae5084a2bcc578824f0bfa01d457085d915be0ed40d4404780a62eb2020c693079e11a4200403f80a6002434986bf040e0ab4105840108ea0a4201cc1dd002a03da012c0091ace130a009c3e10d7e125c009801923ee005200cc693053d00560048ca2802700240058d670981002e349829b037a0fc40db40098012002c12992c280170024005801915a5002600a80b30012004c79e80251716001c01c82f904fe101c1328942807302cc03f8196804b19642fe40138012002c00a801301661a4c012825d157a001c01c82f904b60ca41928ab7158638740d68cd120d2153a01cc007001602cc349829b037a065c1f58ac51f9638342cc8963000e002c0598329064a2adc46f8ac2804b0024165800b002602cc33b86750d2617e48b18ad3169a128401483cd066e2dfc012803905f20a7a01cc007002a02cc3fa825b038e0ca41df88df16250096003801505e20bfc314800f1251002600580b30cee19d400492c322c60d4456940098016004c05986751e7a18045c58ad31c920024172865b092e07c4027808f1e69006600382848017002c05986bf1a5200940788ef708f234340148679007e032400984930072380c33d82a11d1210ec15280410d26006408383c50126176411a80630bea2d340f58b1d018e2d6201fc00b01661afc694802501e23bdc23c8d0d010600e43f48048804b02cc00580630d260fe4005803f1506009201fc0b3001618c479e4039801600e4249803f0cb612fa01fc00b016600e492a86931fce015c5d0854f1932004c07f80ef01bd00e6059800b1a521afc01c80bf01e100e6961869307f200960a58b9a8017002c01292c317150096012800b002a1a4c211841f17362de430283f905e2115c1038039010e2cea012c00b24aa010c012400b802a004c11a802504b2094c01f8b39168e011c33085fd0bb20b940f892450392115c59387b90fb6002c57586df054236240ed8b52808f08d40128259007e2ce41298b4703b2001c019801501661a4c35f8b851f76033c1fc8e0d00d6115c36f86e10f721bf46c4872115d61d7c6bd8ef516de2bec2f888df10c605ec5868e2b163500fe11a802504a6096400a80b30d261afc2118425083e00fc59d8b7916922e5401983f91c1a001c2a784570f72164c0238ef50be2025c0908b0f0652017473581cf0536027c4b1405d961e01a43498b29026e01740c640978b26001c03486930312072459485b31f5e036c02ec16310c500fe20f8425084608d40128259002a004c16c86930cc20b9492284570f72002c17c829b034606f4627864c804b01a400a8693033e0fe422b80a908ea1ee4579401788ea1ee45754015816619dc33a8693051600543f482071a36422412c824b22c610541114015851602cc00b8025002a00fc005804900c62b4a024c0b30016343400c8fe7046a1a4c020804900ae2e842a785a70b5a2bcc5d28b31012e45940c881630fea0e9c6eb405788562dfa024c0b300c5010601a8033166d002e01f80130082198400585fc80832bcc6c38222807f09741288049007e2bcc02081d6807f02cc34986bf167e2bcc5a68b8b1722361c02e81d907962dfc20e803f01b1012600980b31932002e710800a802b009402b801504ba2e6a00ac057002e0094023828b00922b345c2842517362e54129801480af005c0128047051602d402480a9004a0a2c00b8047016a0124129809b002b1a4c059854f004a0a2c00b80470092001c06090e7012e3f5c00a80db20d216cc14d812b013e015c4b140db8b523a0a060c28b225205dc736409b81661a4c0ca8e0d1fae001c27680fd02fa16dc52b8b2f01a5012605986bf1a523bdc23c809b013a006402484151c5a104406080b30d2644a42a78bed252217ec18240b581661afc6d1926d016a34a405fcef708f102d6128825d0cee19d42fc8b8b04ba02cc34986bf08422e842a78133225207ac0bb801f00ff101c06d404781661a4c35f8aef00fe2ba41fc80f108fa2bac1e7842307fe011c559407f88522bcc12e8ab2804b005c0128039a5862e6c5798e4901522b4c01bcef7029500961458036802f0a2c00b8025006f495401b4025802e009414580b30d2600e4302860100fe0a2c00b801301661a4c07f8117167a03dc65a8a7280ff153c07b9069181a18a42518aa480730a2c00b803781fe046a00bc025051600e40418017006e05745c54037858a004c05986bf01e234343dd8c99005649143148282802f00e404180b30d261afc00b8b9b171603c41fc8b7f0852296c2138ad302de409c5d040178072020c05986930d7e094c12e8017090200dc5668ac5084e117c52d8acf036e05bc2a78177225100de05980631f75005e1628083002602cc34986bf07f2115c078847d158e2e1459c8b47079e031421680071bbe315c1ff8b870dbe1b8457d80170a9e36243758037050647ac3af8b27020634045b74039858a020c34986bf0072107c211807f017e2de203fc2c5002604f403f8b7e8073017c04180b30d261afc08f80b500720574569807f04a22dfc5a6841d078e076406ccba10a9e04cc2d385ad025a07ac5d28b311626064406c850d041105761628013027b))) (q (q (ReplayFast.packedGroup 6 0x240cd80170a0a1434003800b16ca2e1c6f081851695002e349854f00121a4c25d84b91ace0fe40058b770c62105a00bc0030012001c0cb92a90029004e33a86930cf22b440098ab7002e2b3c294850514e616c40e98196802f000c00b800500121a4c2a784bb0b5a0fe456283c30015005e0098ad100063f4c2a584930a022adc0cd86932542005c55c8131097a2ad422b91a90dfe1c143758d7900522b1414f804300120ef40e38c7501862afc1698e5d157900a60048ac10d263bdc1e690891566022c55d401780122b0434981b5076a0f0c09b897d05360fac0a38ac480272b440098acf0052140421e8ab5002e048c55c85b10b2e034a014c003000e2b4433a8029156a038446f86ca8053004c567800701e610f42768503005234345634013800e0024093812b078602ec14d80131e3e060401bc09f1319004e14d80090176152c051898c8007004c00180370a02014455b8acf003e049c55a40518012001475b8003006e0144280801300ae2e54093801f15f9015e00480051d6e000c01b80510a02004c33a8679084610a402b8079178a007c57d405796f6146c0294051961e3f4c03c8429161500de0018013000a002475b869300c600dc55b8acf1d02153a01bc6931612153c2d9812b161e108c58640038012001401b8eb70006018c028805300261a4c02b8ad1159e01a4563405780123adc03185fb0d26015c2118b95173201a62a7850d06ba065a02bc00700121a4c35f8b89170e2d7c0cd854f1bc216cc0e48b4705aa08cc10a802b0be1014e5bb8b7908462b12028c009000a3adc01b800300c61a4c1f08a0d0a9e0d7414f40038d261afc0048005006e3adc2fd81091fa63c1c03c847902c2002400280371d6e04247e98fe5005601e428085fb16f22b145ae8b7d0912066c0018b45009f0b540b44037821200140048eb7006e3f4c2f48600806f001403e804300123adc3008629006e03fc48640378d2603fc483811d121d004e33a86930cf214c42d78013021214a45394025801200da009c013004900de95580d51581009629885af000a1a4c5668037004a2bf201bc5310b5e002475b86750d2619e453992bd00f22f12009c5310b5e10b45688ab7002600dc00b8ab4806f1a4c012c43d0a0229ca00bc00902460f0a009c59501a5001601280170012097c349804f00a22b1470683f9006e004c56680d5002e2af401282350d7e4224029802b079a0f3c3f48ac708fa02ac151848708423f3c55f8acf15a62ad42fe85d9000e007c00285010312153c09080db156e143456840518026013c566841b158e4aec569404f802601440278b79083e2e1495d8b9a809f004c00b8051169200249558025046a1a4c35f83f91c1a2e6c2fe85d9009e4224029802b079e1fa423e80ab05463e0c5aa8afd1b421c9c71c4051802e10a42118051169a2d1403c8b4680a3108c01b8025046a004c0278ab10bfa176402885e91f75014634986bf07f23834844805310c200ac1e787e908fa02ac151886316a62bec6d087271b15013e0358024806f004c0048b63158210a42118b5d16be01e45b440258026009401b804f0c0a2e6a027c6051561009601280378c0a2b4a012c013009e18145cd8037004901260248051157608fc5994051848a08da024c00915822cd411d8b40802f002435f804900a217fc7aa8017167e0abc0af401780121afc0f1801680a3002402880490bfa099a028c00703c6012478b404f8026181405440498bea004c2f580a8806718546a04025967e002435f82b502bd004e0128013001200cc02b85fd0c0a176411a8049159e013c562841d179a2b1a027cabb159e002456086930d7e0fe423a84571d2a2acc952808b096a1bb49538db3018649941698abc8093004c01980570c0a00242fe8bcd046a00243498049009e2d940288b8680af2b4c59f8ba10082013a019c02500260024034805700e618145b48b3f16620914019807f033e020c7f185d900122da436f8d8924ca17d45a64083892600245b484171e3a104c783851b174a00ac5c88ad5226212340ff8b4c80ff00245b482450d260fe423a845703ea2bca03ac5f50706393a039c01300d7002413380af04bd015e0098ad30c0a015c2fe4069825601a2012c009004a0b0a034c6931a3e16b4261854f09263f4a02ec00916be2dbc59387e315d50096012801300af00245da4051883e2dec1fc847508ae07d4578404f80121a4c215842516ee2d7c1fc8475048a115c0fa8aea80932aec59c84251679011e0048ac108562d72020c4930d7e015c71a92970a02014421e81ea804b19d401286ca8073002406680c515c900962fe8ad3004a2dfc0cf842b1e3a2e82012cd170bfa004c59f8b751716347c569803300122da412282bd0d261afc598818f004a122c5c88ef5079e11a4579920f011207aa012cad300122da406681c0802f391c103401383ee12940098039002e2b1402084050926009433a8693053606f42eb87a70eda1e042178531233e14d40cb843d15f213c411489e50ae2048c2d8404180122d7406680430d26067c5bb824f0bfa10945a285d916f60aec03a921d07862c9438f81a3053606f41da909301a606fc2d3819116f9005e3498053252e010456380470fd20a2c1fc804308ae005a020c04900a6010456483cb09160024560803903ee1a4c35f83f92112) (ReplayFast.packedGroup 6 0xed44c640038002002433b867b0d261afc33c8005026604d41e180d3053606f484980a30346000c8fa8cb30dce3a546af917d104d000e34980050a9e000409680031fa6002409a83c3053606f40699093034633444fd400f87520ed4591400b800e00245ae8b2516162db41da8112800700240008005026a0f0c14d80a3003204b400384a1000601d45a28b5d164a2c2c1da832913e50016349919f000e002400280a305364aa400740058d26002c03d800f01a60a6c0de800523460182007c00100120ef400a83c319a204bc09480a5173e2bfc58884a1003e14345c340058002001403686930032034c14d81bd16f6424c1fc83ff1dee068c04a8475170e218c1438aff00de007c20389e08017002400086bf15e2003c00582b4801f00245b2800f03662cf2007c001001734645d040058086000400486930d7e392493c80ff056a242c0a6400380021a4c94c400180020014001800b0856003c00b80250082147c6d88e291b9a011c2fd8629168a039411f88f8801f004c001800b084a10ac2168005001e12ec5c240258026000c00585310002001400b85ab027d005e0048eb700f24af2009d2a50005002e00180050d26004c00584bb233d002e0058ab700060004002869307f22b1420e8a5b158e38a428f862901c9002e0058013800600140048eb7159a10842138ac700f22b12005c109000614c409f80010d2616ac8cf4003800a000c567802f158e002c562841b15a6195c566400b80062b3c00086931c1a002c55b81af0a3203ea005c69307f2000c567802f158e017c0048ac10026002c00b803108ea013477a8acd07fe0094019803505760ae455e81c5157d00d655d8ac9090a08d40048ac1000200143238035006e2afc05386c90daa016c561403780560014168862b050500d611a8001000a191c00486bf05160abc0bc8189177100ce349804d07fe1afc1fc800b046a3a5470680010fd2093c04a82a3157a33447c18abf158639e455a4031802e000c009800b046a2acc34983f908ae002456080050c8e1afc32b847d079e42240ac8abb0e7a0aec15c8abd00662afa00bc00315a5002e3008ad28007000400486930016127c00b802f16ca2dec1fc8ef7079a345422b8af12112000c0fa8b3c805f000400280090a2e00bc2d380631d6d005e0058429002e00040028081097600bc32b8ba0805f1a4c28b854e802f000400280091d6e04345ca400b800a1a4c00583f9033e003c214841f002d003e34983f9001d002e005800f083e00140cf8429002f195c5c2400f833e001432b80528017115c004869300162e1c5af800f08ea2bac00b87b905160a642f98b38802f00245af8235048a00fc59c400f80122d7c06686930d7e3a5400080051d6e003c2a78519161a005c23e804d07fe00ac0178b47047e1b3c6688b6e805f0b542f58168802f1a4c2a78501028a2e12007c0090d7e2d7c3498e95000216a4593800f17020f3c77a8c5721122bac57d8f6719a205ac122805c801f00042d48b270b262e14002800916be033422b80590c8e1214259877701a21b245b7400b8d261afc74a805900020014211800f001612ec2d480170be22e3c245802f00622cea017cb2900122d8c00080050c8e0ab411a802e80632ca40048b6300b200040028647048a00be0fd8cd116e1005e594800916c6000434983cf1dea315c8448aef15fa2cec668816b065e2dc2005c6930846003c22b80010012153c28c800b16c62c3c00b8b8f079e3bd48448aef04e62cea00bc4230012001435f8eb70d26000421a847d009a0ffc015801300124aac300804f046a2d2436786c916e1004e318800480171a4c35f8e950846003c000854f0a32002423484750072002c5b48af316262e44668802f09162dd415e81990402070459f8235007d003e5ca8ba10017195c0024003848a01242f68b3e8003002c001800700e2005434981bd0006004c005800f00020fe400b812b024600a65bd8af90a6a10f200bc00916ba2df43498b2503220ed400b8af9024e16c48cf8b7a802f0a6c02180070062375c0b1803680030014001800b001e002434986790976467c0008b6716ba2d940938e0d08d211d4095854f0abe2d840c381190452056c2a98b1880031a4c00180050976467c009800b001e010c00b800101c2049c5bd8b9f165611d47c18191076a2bc40b187f08003000c009800b0086001400784bb0d26467c00b800700e205042a781191e2200a4018800108ea2be2014c2b705361a4c0de80430c8e00a41d78323045e059200bc0cd08ae04ac0d0812316f62bfc0ea847500623f740b18e6315e1003e00c800700e20052005c0130006001432380090cea19e400585010a523f4c249800f002e00d4021854b254200641d383bd0786071c63a813101860adc1698029160e2d0457b8b4f033646a43818c4c805303341754017800a000c009800b1fa6003c2498009002e2d740038b0b0336378403a8b44802f0014001800b1fa618c468b400f8cae2e92005c013000600140058017173e003c5c486930a9e107c25d83f916f9003e00380090d26124c7f384170a9e2df431484bb1ace003c52d40178016004c001842517123f9c2158b7c8017004c0018017001600a42128b0c80533f9c2158b0a8017005c0098003000a1a4c588800b0a9e107c25d83f91615005e0098003000a)) (q (ReplayFast.packedGroup 6 0x48fa00dc6b5005d002603e800900060104030802f0d6a3d743b191c5094a16cc2d781b5076e0dec365854d0159002603e803f00fe000c00d8047010a002401e80408013015c35a86b302ca00240388e1e810b00fc06b80030082013c0b887150db200141c2821880ff035c1d380030082050c03f86b50d660594002821905be0024027806d095e020600b809d15cd0026039800880ff000c020803f000a086401ec0d7007a1efc8bc407d800a086200dc00300820d4c002801a80f700bc06b8005043215a40418a73201d00262b1800880eb15940044073888e0022038c1550011018e226800880a7160c00440318b0e0022016c153001100ae27180088053224410b40218d520892001c0030041008e0dc85a28043013c0148165001616f40028fa10431006e8668219008e0dc435b886d01ad005e0028cc3007e01b402481b9013a07548e58c1a802b01b4576400f80d6035c03b898911363e7a002c021002e001400d8bf8800b001c002800f0196013c0058015004600ac05c81e90d66400200ac63100d5003e00786c9002a0f84011802b0172002c315810e802b001c002862b08a618ac00a86570ca20594004802b08f2002c0db83e91019003e004802b0036003c7ab807a801f18ac0078023000e001431a878c801f18c40d5862b001e18ac00380050356056c18d80270046006c3528f4b223d00ae00383c10009008e3158623000e01cc17d81650e82002c86682890d6635243e44015802a00860038004802b0054029862300e2198a00ac01b002a19fc05880210056008c09984fc8057005435280530c6218cc20b8c070047006c1f0863100d6002c31581650d6600b46094021802a1a94029863104fa015c0118015003602c433f84f90036005405886810c560a4c36186c50caa2b5c1b2836701c63504010815a8047014c88c86630c660cdc00a862b003602c4340863119aa44fc0158e23006100563158023063240740318014804718ac0118635196633546ca4023804601d46148cd280eb01d43654053802e196c00d862b052600540a48f7d00a6032c004807ba19a035c028803f009214e40a84063873e02f43c681ab2019014e00a801b2399008605e8eab04c20082007c15b19ea03b4007401580ae334a007c5cd001d00168008017008e010c186860700c6006c06b863100d61704040800b002a1a94042858500120014450804e802b005c866804700860c3430380630036035c318806b0b82005404080511356101c004817f0dea0c34318806b0b82325c1928356802b01fc3188cef00fa094c1278087055e18ac818816500fe01f4127825304aa18c4035800b0b764334677821100a6010c023804100c61a7c18680150d4a014413a84070bbe32146588bc90f5a07f40fc81ed0f421f2c36f85bf099e069a00acf17002a131c03d408780fe01f4127825304aa18c4677801b0c36188c310865d02ca4334005804f01ae018c04484ab07d2077c7118cb680fb18c4035807f00164334043861b0c4618840b2804f0086011c0208089061a446c1bd881300fa1d4a043c07f219a18c467786351fb618ac0b28ddd010e0bfc044c043008e010407a8048810f021c3198663003612f2043d13f00fe18d431882330c5605940568015098e18cc011801b001600ac01386350c62104c71280891e22021c1cb86c91cce438c84381bc8113198c1288c06810f02b43658f1113f6162c27340859cae1b2a041c585001101fe040807f00e6057a040c0690e82012a03fc00b0c6201ac2dd8685008d006e002804f0036002400586310c5601ac0b2843707ba1edc03ec771139d01ee3a187b1186d01d61cf8cd280e71d0407b407185f60082037c4d50a9242b2005c00b13b500b6005802c80db002c042406b80162782034c00b029d018e00591968097002c02540618016045202fc00b17ad017600591a280b7002c82f405980163ee202bc00b10d5014e005886480a3002c4de404f8016267a026c00b11ad0126005898c808f002c4bc40438016258a020c00b125100fe00588c8803b002c00e89da8073135c004400b800e002a01bceeb001100d621a80338abe0022018ce690cb619ca009c013080500be00d8008800300046a2402980023a7a012c0010ce1007e0008e16803300041bf401780023eca00ac00103dd004e00087f280230004360400f80021a22005c0110272027c08081390146027c2a6808d03162472004c9c90452001c07589c0800b0004720400399f200063498011000200240018d6701ee01b434981bd0032001c33a867910d600140e7800f026604942db85b119a2002c6c28fc90a56060c0cb81930a6a0b54544400f800600140e780091ace21ac0008019030e003c09680130b66125c7e4800b05ae03a2009c001001e04b40018005039e06044358007094633440d580c305aa4afc4b1400f800600140e7818110d6001c35f85b1027633440d58f1f01ce2ee42b881e50375001600186930012359c0de886b000203dc03680070cea19e40028d85001e04d4094852b032e14d45c38b1112c614341938b9f19a22dca007c0090006359c435898d1642232400985b119a2003c5ad40138d2600240018d67037a006434585310a96065c7ce877d003608a435a86e8800b000c34980091ace06f400c8b5d002600145924013800204d40978028800b) (q (ReplayFast.packedGroup 5 0x2b2a008c00d000e00241a98069004a06dc0008051001e00e429c86b7006615a486686dc801f14e48668174801b00241a980690d6e001c2c990670f9e1e6c012804f0216008c00c83e7098e01ec01a8340800f035c001800700120d4c002800d02ce333400d80ad1bdd00360058005005100260238009005e00340698027008e003400780110029004e3e7879b00250046023800f0006004401f401381e6004a004c009007e003c0234015800a086400e804e8023164c0b1800500820864024806d01f20b7c00b80b6801300ac001805902c6011c0088027000a0104024804f00a213340048071013a001483180148013001410c816300121f242b486d900ce341c0b28637001601ac5f0845919e100ae0068046804f011c00686b5005e003c001800500820864024806d01ae03e416f80808027004c3e7877501e600e401e84fd0a620f8407c8c1508c205ac21a804d008a00ca009c4af184601940094025800a068a010c0f90085004e01c91368023003c6d78001021600fc8338049001215a42bd808301ae1ad429f8e7e80030a5c00084d50d4a15240f3400180021294002874f002603e2000c021000239cc2398010804300043a78ecc80030004009c1570a9239cc12683e109aa3a1c6a6800b052e1a9401691e302ca187406e8f050b96009418c8637004e2f8403540019ce6000414b802c8003016c6e4803b0026000403c806e80270f8400591e302ca004c35a80848027388c46285491a9a001c018805302ae018c01580211d1a148409180991a4a004c02b80551c61016e1f08d4d0a9200ec26a829700021aa403c852501061ad402d800b0d1e013c0368c14804315240318021000300042fe403b809e00ec00583e919b20f3414b8d4d0a923394670842517d63a5c0368c3280771524031402d8096003c03040298092010434782190d6e0e02011c10b233e0f9c779401d8092016c01f80090ad2008a00cc3e70051003e001801d052618dc00280032356017400e8019052600ec005868f001e00b435a87c90092035c36c81a3070a013a007d1ab034646ac00e8019001600ec024804f05be003a00cc01d0031018e26a8e87203100760018011003a018c03f805d005e1ad4005807300ee0216609863700d501fe31b801a80e7000c0504063800a189c008401d8006187400e40578c0a13140af82071925010e29c8ed08077000c020402b8056018c03a402da3b600b401c8075007604140318d26805314fc893401b812201ac00585bb0d1e074c00d8057005e00a48bd811100a2011c021822b099a101c18685da80e30864256804e807b00e427c402780e60a0403a8033004e) (ReplayFast.packedGroup 3 0x3e80030082000400f8165051e002a000c0030002419c00380090d6e0d4c002804b04321344027400180020144006800f22ce00440808037039a35847078f191b010046007800d000e001408081cd0302050c2c98020801f002402f80070b261adc0028219009e00fc0078039219a000c3e78013008201b438b817304e2050c21a8074801f0014003804f0432002402f800e801b001c01281b7001a00042c9800906a601a435b8005098a01240288539001e00e400884351a5200543cb8c23037200fc8a483e1219a0d0200ac4af0eca354c3d78b9317060f8420f80370266)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30781 : (runProg 6 (evenMask 217) (s30781,get4 s30781 0) p30781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3910 := (m.poolC true [25] [2, 4] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h36 h46 h52 h54 h64 h72 h76 h90 h94 h100 h110 h114 h119 h124 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30781 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4064,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z891,(R Z5475 u114 114),Z891,Z891⟩,⟨(R Z1763 u114 114),Z6894,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R (R (R Z2716 u100 100) u114 114) u124 124)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4392,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,(R Z5784 u124 124),Z1070,Z1070⟩,⟨(R Z1976 u110 110),Z7457,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u76 Z479 76),Z5108,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1229 u72 72),(R Z6162 u52 52),(R Z1229 u72 72),(R Z1229 u72 72)⟩,Z2189,Z3425⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5344 u26 26) u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1565,Z6630,Z1565,Z1565⟩,(R u127 Z2437 127),Z3713⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4220,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z947,(R Z5560 u114 114),Z947,Z947⟩,⟨(R u36 Z1823 36),(R Z6969 u52 52),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u7 Z304 7),(R Z4644 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,(R Z5845 u124 124),Z1105,Z1105⟩,⟨(R u119 (R u71 Z2022 71) 119),Z7605,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,(R u57 Z3034 57)⟩,⟨⟨Z545,(R (R (R Z5202 u26 26) u90 90) u114 114),Z545,Z545⟩,⟨(R u28 Z1343 28),Z6306,(R u28 Z1343 28),(R u28 Z1343 28)⟩,Z2234,Z3489⟩,⟨⟨(R u71 Z736 71),(R (R Z5373 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1597 127),(R Z6694 u52 52),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R (R Z2478 u46 46) u64 64),Z3776⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4271 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z978 28),(R Z5619 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1900,(R Z7168 u52 52),Z1900,Z1900⟩,(R u127 (R u119 Z2868 119) 127)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4946 u26 26) u90 90) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5986,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2080 u72 72),(R Z7703 u52 52),(R Z2080 u72 72),(R Z2080 u72 72)⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5296 u124 124),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R Z1392 u92 92),Z6406,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2254,Z3550⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5391 u26 26) u90 90) u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6811,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u57 Z2518 57),Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4300 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1018 u92 92),(R Z5730 u124 124),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7267,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2923⟩,⟨⟨(R u65 Z415 65),(R (R Z5073 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1200,Z6050,Z1200,Z1200⟩,⟨(R u121 Z2125 121),(R Z7825 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3352⟩,⟨⟨Z651,(R (R Z5324 u26 26) u90 90),Z651,Z651⟩,⟨Z1485,Z6510,Z1485,Z1485⟩,(R (R Z2344 u110 110) u125 125),Z3613⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5410 u26 26) u90 90) u124 124),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1712,Z6864,Z1712,Z1712⟩,(R (R Z2638 u52 52) u55 55),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4116 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z913 u114 114),(R Z5494 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1791,Z6898,Z1791,Z1791⟩,(R (R Z2740 u54 54) u55 55)⟩,⟨⟨Z269,Z4441,Z269,Z269⟩,⟨Z1075,(R Z5800 u124 124),Z1075,Z1075⟩,⟨(R u7 Z1986 7),(R Z7510 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z493,Z5174,Z493,Z493⟩,⟨(R Z1234 u72 72),Z6198,(R Z1234 u72 72),(R Z1234 u72 72)⟩,Z2200,Z3443⟩,⟨⟨Z705,(R (R Z5348 u26 26) u90 90),Z705,Z705⟩,⟨Z1581,Z6642,Z1581,Z1581⟩,(R u127 Z2441 127),Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4253 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z954,(R Z5573 u114 114),Z954,Z954⟩,⟨(R u36 Z1831 36),Z6988,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u119 Z2852 119)⟩,⟨⟨(R u7 Z314 7),(R Z4716 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1118,(R (R Z5858 u114 114) u124 124),Z1118,Z1118⟩,⟨Z2038,Z7613,Z2038,Z2038⟩,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5206 u26 26) u90 90) u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1349 28),Z6330,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2238,Z3500⟩,⟨⟨(R u71 Z745 71),(R (R Z5377 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u28 Z1611 28),Z6723,(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2487,Z3783⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4278 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z987 28),Z5628,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1908,(R Z7200 u52 52),Z1908,Z1908⟩,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4950 u26 26) u90 90) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),Z6006,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),(R Z7725 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u127 (R u119 Z3257 119) 127)⟩,⟨⟨Z625,(R Z5308 u124 124),Z625,Z625⟩,⟨(R u28 Z1403 28),Z6430,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R u76 Z2272 76),Z3583⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5395 u26 26) u90 90) u124 124),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u1 Z1669 1),Z6822,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u121 Z2550 121),Z3833⟩⟩,⟨⟨⟨Z141,(R (R (R Z4307 u26 26) u90 90) u124 124),Z141,Z141⟩,⟨Z1023,(R (R Z5741 u114 114) u124 124),Z1023,Z1023⟩,⟨Z1951,(R Z7288 u52 52),Z1951,Z1951⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z5078 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1206,Z6070,Z1206,Z1206⟩,⟨Z2136,(R Z7849 u52 52),Z2136,Z2136⟩,Z3372⟩,⟨⟨Z657,(R (R Z5330 u26 26) u90 90),Z657,Z657⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6526 u52 52),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2401,Z3651⟩,⟨⟨(R u65 Z847 65),Z5418,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1724 36),Z6874,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u119 Z2645 119),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4150,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z5513,Z917,Z917⟩,⟨(R Z1813 u100 100),Z6909,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u119 Z2757 119)⟩,⟨⟨Z291,Z4556,Z291,Z291⟩,⟨Z1079,(R (R Z5805 u114 114) u124 124),Z1079,Z1079⟩,⟨(R u71 Z2007 71),(R Z7550 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R Z518 u12 12),(R (R Z5193 u26 26) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1256 u26 26),Z6218,(R Z1256 u26 26),(R Z1256 u26 26)⟩,Z2212,Z3452⟩,⟨⟨(R u7 Z714 7),(R (R Z5364 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1585,(R Z6666 u52 52),Z1585,Z1585⟩,Z2449,Z3750⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4258 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z968,(R Z5584 u124 124),Z968,Z968⟩,⟨(R (R u36 Z1842 36) u52 52),Z7027,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,(R u127 (R u119 Z2856 119) 127)⟩,⟨⟨(R u71 Z324 71),(R (R Z4921 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1126 u94 94),(R Z5947 u52 52),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u36 Z2047 36),Z7636,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u76 Z585 76),(R Z5241 u114 114),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1381,(R Z6342 u52 52),Z1381,Z1381⟩,Z2242,Z3517⟩,⟨⟨(R u71 Z751 71),(R (R Z5382 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u28 Z1618 28),Z6756,(R u28 Z1618 28),(R u28 Z1618 28)⟩,(R (R Z2503 u110 110) u128 128),Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4286 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1002,(R (R Z5641 u114 114) u124 124),Z1002,Z1002⟩,⟨Z1920,(R Z7225 u52 52),Z1920,Z1920⟩,(R u119 Z2905 119)⟩,⟨⟨(R u7 Z342 7),(R Z4985 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z6018,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u57 Z2100 57),Z7798,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3323⟩,⟨⟨Z632,(R (R Z5316 u26 26) u90 90),Z632,Z632⟩,⟨(R u28 (R Z1419 u12 12) 28),Z6462,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,Z2295,Z3591⟩,⟨⟨Z800,(R (R Z5400 u26 26) u90 90),Z800,Z800⟩,⟨(R u65 Z1694 65),(R Z6837 u52 52),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2581 u52 52) u54 54),Z3840⟩⟩,⟨⟨⟨Z194,Z4334,Z194,Z194⟩,⟨Z1049,(R Z5750 u124 124),Z1049,Z1049⟩,⟨Z1957,Z7366,Z1957,Z1957⟩,(R u57 Z2946 57)⟩,⟨⟨Z436,(R (R (R Z5082 u26 26) u90 90) u114 114),Z436,Z436⟩,⟨Z1212,Z6086,Z1212,Z1212⟩,(R Z2161 u46 46),Z3384⟩,⟨⟨(R Z676 u46 46),(R (R (R Z5334 u26 26) u90 90) u114 114),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u62 Z1509 62),Z6582,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2428,Z3672⟩,⟨⟨(R u65 Z854 65),Z5435,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,Z6885,Z1729,Z1729⟩,Z2655,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4172,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,(R Z5536 u114 114),Z941,Z941⟩,⟨Z1817,Z6928,Z1817,Z1817⟩,(R Z2770 u125 125)⟩,⟨⟨(R Z295 u72 72),(R Z4584 u124 124),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1088,(R Z5830 u124 124),Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R Z7586 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u76 Z526 76),(R (R Z5198 u26 26) u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u121 Z1279 121),Z6250,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2222,Z3458⟩,⟨⟨(R u7 Z722 7),(R (R Z5368 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1591,Z6678,Z1591,Z1591⟩,Z2463,Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4263 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z972 28),Z5608,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1894,Z7064,Z1894,Z1894⟩,(R u119 Z2863 119)⟩,⟨⟨(R u71 Z328 71),(R (R Z4941 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z5970,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2064,(R Z7665 u52 52),Z2064,Z2064⟩,(R u62 Z3183 62)⟩,⟨⟨(R u76 Z594 76),(R Z5275 u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1388 u92 92),Z6374,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u36 Z2247 36),Z3534⟩,⟨⟨Z774,(R (R Z5386 u26 26) u90 90),Z774,Z774⟩,⟨Z1640,Z6775,Z1640,Z1640⟩,Z2507,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4292 u26 26) u90 90) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1009,Z5713,Z1009,Z1009⟩,⟨Z1925,Z7262,Z1925,Z1925⟩,(R u119 Z2911 119)⟩,⟨⟨(R u1 Z389 1),(R (R Z5045 u114 114) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z6031,Z1182,Z1182⟩,⟨(R u121 Z2117 121),(R Z7810 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3335⟩,⟨⟨Z646,(R (R Z5320 u26 26) u90 90),Z646,Z646⟩,⟨Z1469,(R Z6486 u52 52),Z1469,Z1469⟩,(R Z2320 u46 46),Z3606⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5405 u26 26) u90 90) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),Z6857,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2613,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4348 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,(R Z5766 u124 124),Z1056,Z1056⟩,⟨(R Z1971 u110 110),(R Z7393 u52 52),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5086 u26 26) u90 90) u124 124),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1219,Z6138,Z1219,Z1219⟩,(R Z2185 u110 110),Z3390⟩,⟨⟨Z680,(R (R (R Z5338 u26 26) u90 90) u124 124),Z680,Z680⟩,⟨(R u62 Z1520 62),Z6610,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2432,Z3707⟩,⟨⟨Z871,Z5464,Z871,Z871⟩,⟨(R (R Z1759 u100 100) u114 114),Z6889,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z2663,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4072,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z902,Z5476,Z902,Z902⟩,⟨(R (R Z1764 u100 100) u114 114),Z6895,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R (R Z2717 u100 100) u124 124)⟩,⟨⟨Z247,Z4408,Z247,Z247⟩,⟨Z1072,(R Z5786 u124 124),Z1072,Z1072⟩,⟨Z1977,(R Z7499 u52 52),Z1977,Z1977⟩,(R u121 Z2961 121)⟩,⟨⟨(R u76 Z481 76),(R Z5109 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1231 u72 72),Z6178,(R Z1231 u72 72),(R Z1231 u72 72)⟩,Z2194,Z3427⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5345 u26 26) u90 90),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1574,Z6633,Z1574,Z1574⟩,Z2438,Z3716⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4232 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z948,Z5562,Z948,Z948⟩,⟨(R u36 Z1825 36),Z6976,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z305 7),(R Z4652 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1108,(R Z5850 u124 124),Z1108,Z1108⟩,⟨(R u119 (R u71 Z2023 71) 119),Z7607,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u76 Z573 76),(R (R Z5203 u26 26) u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1344 28),Z6314,(R u28 Z1344 28),(R u28 Z1344 28)⟩,Z2235,Z3491⟩,⟨⟨(R u71 Z739 71),(R (R Z5374 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1598 127),(R Z6695 u52 52),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R Z2479 u64 64),Z3778⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4272 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z981 28),(R Z5623 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1902,Z7174,Z1902,Z1902⟩,(R u127 (R u119 Z2869 119) 127)⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R (R Z4947 u26 26) u90 90),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u7 Z1146 7),Z5994,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2081 u72 72) u100 100),Z7707,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,(R u127 (R u119 Z3254 119) 127)⟩,⟨⟨Z599,(R Z5298 u114 114),Z599,Z599⟩,⟨Z1393,Z6414,Z1393,Z1393⟩,(R u36 Z2256 36),Z3559⟩,⟨⟨Z787,(R (R Z5392 u26 26) u90 90),Z787,Z787⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6813,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R u121 Z2544 121),Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4302 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1020 u92 92),(R Z5732 u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7270 u52 52),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R Z2930 u128 128)⟩,⟨⟨(R u65 Z418 65),(R (R Z5074 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1203,Z6057,Z1203,Z1203⟩,⟨(R u121 Z2126 121),(R Z7828 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3353⟩,⟨⟨Z652,(R (R (R Z5325 u26 26) u90 90) u124 124),Z652,Z652⟩,⟨Z1487,Z6514,Z1487,Z1487⟩,(R (R Z2345 u110 110) u125 125),Z3615⟩,⟨⟨(R u65 Z840 65),(R (R Z5412 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1715 36),Z6865,(R u36 Z1715 36),(R u36 Z1715 36)⟩,(R u119 Z2640 119),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4128 u26 26) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z5496 u114 114),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1803,(R Z6899 u52 52),Z1803,Z1803⟩,(R (R Z2741 u54 54) u55 55)⟩,⟨⟨Z270,Z4444,Z270,Z270⟩,⟨Z1076,(R Z5802 u114 114),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z7518,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2965⟩,⟨⟨(R Z514 u12 12),(R Z5176 u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1235,Z6202,Z1235,Z1235⟩,Z2202,Z3445⟩,⟨⟨(R u7 Z707 7),(R (R Z5349 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1582,(R Z6646 u52 52),Z1582,Z1582⟩,(R u127 Z2443 127),Z3735⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4254 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,(R Z5574 u114 114),Z958,Z958⟩,⟨(R u36 Z1833 36),(R Z6990 u52 52),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u127 (R u119 Z2853 119) 127)⟩,⟨⟨(R u7 Z315 7),(R Z4724 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1121,Z5895,Z1121,Z1121⟩,⟨(R u36 Z2041 36),Z7615,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z579 76),(R Z5216 u114 114),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1358,Z6334,Z1358,Z1358⟩,Z2239,Z3501⟩,⟨⟨(R u71 Z746 71),(R (R Z5378 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u28 Z1612 28),Z6725,(R u28 Z1612 28),(R u28 Z1612 28)⟩,Z2489,Z3784⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4280 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z997,(R Z5630 u124 124),Z997,Z997⟩,⟨Z1911,(R Z7213 u52 52),Z1911,Z1911⟩,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4953,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z6009,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u57 Z2089 57),Z7772,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z628,(R Z5310 u124 124),Z628,Z628⟩,⟨(R u28 Z1412 28),Z6434,(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R u76 Z2275 76),Z3585⟩,⟨⟨Z794,(R (R (R Z5397 u26 26) u90 90) u114 114),Z794,Z794⟩,⟨(R u1 Z1672 1),Z6831,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2551 121),Z3835⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4308 u26 26) u90 90) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1032,Z5743,Z1032,Z1032⟩,⟨Z1953,Z7303,Z1953,Z1953⟩,(R u57 Z2942 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z5079 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1207,Z6074,Z1207,Z1207⟩,Z2151,Z3373⟩,⟨⟨Z663,(R (R Z5331 u26 26) u90 90),Z663,Z663⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6527 u52 52),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2402,Z3653⟩,⟨⟨(R u65 Z849 65),Z5423,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1726 36),(R Z6876 u52 52),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u119 Z2646 119),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4154,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R Z5515 u114 114),Z926,Z926⟩,⟨(R Z1814 u100 100),Z6911,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u119 Z2758 119)⟩,⟨⟨Z292,Z4560,Z292,Z292⟩,⟨Z1081,(R Z5809 u124 124),Z1081,Z1081⟩,⟨(R u71 Z2010 71),(R Z7559 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z519,(R (R Z5194 u26 26) u90 90),Z519,Z519⟩,⟨(R u121 Z1274 121),(R Z6226 u52 52),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2213,Z3454⟩,⟨⟨(R u7 Z716 7),(R (R Z5365 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1586 127),Z6673,(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2454,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4260 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,Z5600,Z969,Z969⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z7029 u52 52),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,(R u127 (R u119 Z2859 119) 127)⟩,⟨⟨(R u71 Z325 71),(R (R Z4937 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1127 u94 94),Z5954,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2054,Z7639,Z2054,Z2054⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u76 Z587 76),(R Z5245 u124 124),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1384,Z6350,Z1384,Z1384⟩,Z2243,Z3519⟩,⟨⟨Z754,(R (R Z5383 u26 26) u90 90),Z754,Z754⟩,⟨Z1620,Z6757,Z1620,Z1620⟩,(R (R Z2504 u110 110) u128 128),Z3801⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4288 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1003,Z5643,Z1003,Z1003⟩,⟨Z1921,Z7234,Z1921,Z1921⟩,(R u119 Z2907 119)⟩,⟨⟨(R u7 Z343 7),(R Z5010 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R Z6022 u52 52),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2102 57),Z7799,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3325⟩,⟨⟨Z635,(R (R Z5317 u26 26) u90 90),Z635,Z635⟩,⟨Z1447,Z6466,Z1447,Z1447⟩,Z2310,Z3593⟩,⟨⟨(R u76 Z803 76),(R (R (R Z5401 u26 26) u90 90) u124 124),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1695 65),Z6852,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2582 u52 52) u54 54),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4336,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,Z5754,Z1051,Z1051⟩,⟨Z1962,(R Z7375 u52 52),Z1962,Z1962⟩,(R u57 Z2948 57)⟩,⟨⟨Z440,(R (R Z5083 u26 26) u90 90),Z440,Z440⟩,⟨Z1213,(R Z6094 u52 52),Z1213,Z1213⟩,(R Z2162 u46 46),Z3385⟩,⟨⟨(R Z677 u46 46),(R (R Z5335 u26 26) u90 90),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u62 Z1510 62),Z6586,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2429,Z3675⟩,⟨⟨(R u65 Z856 65),(R Z5441 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1732,Z6886,Z1732,Z1732⟩,(R u119 Z2657 119),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4180,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,(R Z5540 u124 124),Z942,Z942⟩,⟨(R u36 Z1819 36),Z6941,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u126 Z2800 126)⟩,⟨⟨(R Z296 u72 72),Z4596,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1100 u54 54),(R Z5833 u124 124),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u71 Z2018 71),Z7598,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u76 Z529 76),(R (R Z5199 u26 26) u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u121 Z1280 121),Z6266,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2224,Z3469⟩,⟨⟨(R u7 Z723 7),(R (R Z5369 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1592 127),(R Z6682 u52 52),(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2472,Z3762⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4264 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z973,(R Z5611 u114 114),Z973,Z973⟩,⟨Z1897,(R Z7093 u52 52),Z1897,Z1897⟩,(R u119 Z2864 119)⟩,⟨⟨(R u71 Z329 71),(R (R Z4942 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5974,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2070,(R Z7680 u52 52),Z2070,Z2070⟩,(R u62 Z3190 62)⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5279 u114 114),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1389 u92 92),Z6382,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2248,Z3545⟩,⟨⟨(R Z779 u12 12),(R (R Z5387 u26 26) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1653 u92 92) u94 94),Z6798,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R u57 Z2509 57),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4294 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1012,(R Z5715 u124 124),Z1012,Z1012⟩,⟨Z1928,(R Z7263 u52 52),Z1928,Z1928⟩,(R u119 Z2914 119)⟩,⟨⟨(R u1 Z392 1),(R Z5049 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1193,Z6034,Z1193,Z1193⟩,⟨(R u121 Z2119 121),(R Z7813 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3337⟩,⟨⟨Z647,(R (R (R Z5321 u26 26) u90 90) u114 114),Z647,Z647⟩,⟨Z1470,Z6498,Z1470,Z1470⟩,Z2334,Z3609⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z5406 u26 26) u90 90) u114 114) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z6858,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2634 u52 52) u55 55),Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4356,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1058,(R Z5768 u114 114),Z1058,Z1058⟩,⟨(R Z1972 u110 110),(R Z7409 u52 52),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u76 Z470 76),Z5102,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1221,Z6142,Z1221,Z1221⟩,Z2186,Z3417⟩,⟨⟨Z683,(R (R Z5341 u26 26) u90 90),Z683,Z683⟩,⟨Z1553,Z6614,Z1553,Z1553⟩,(R u127 Z2433 127),Z3708⟩,⟨⟨Z877,Z5468,Z877,Z877⟩,⟨(R Z1760 u100 100),Z6890,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2699,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4084,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z911 u90 90),(R Z5479 u124 124),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1765,Z6896,Z1765,Z1765⟩,(R (R (R Z2718 u100 100) u114 114) u124 124)⟩,⟨⟨Z267,(R Z4416 u124 124),Z267,Z267⟩,⟨Z1073,(R Z5794 u124 124),Z1073,Z1073⟩,⟨(R u7 Z1981 7),Z7505,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2962 121)⟩,⟨⟨Z484,Z5111,Z484,Z484⟩,⟨(R Z1232 u72 72),Z6182,(R Z1232 u72 72),(R Z1232 u72 72)⟩,Z2196,Z3428⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5346 u26 26) u90 90) u114 114),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1578 u63 63),Z6634,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u127 Z2439 127),Z3719⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4240,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z950,(R Z5564 u124 124),Z950,Z950⟩,⟨(R u36 Z1827 36),Z6978,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z306 7),(R Z4682 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,(R Z5854 u114 114),Z1114,Z1114⟩,⟨Z2030,Z7608,Z2030,Z2030⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u76 Z574 76),(R (R Z5204 u26 26) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1346 28),Z6318,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2236,Z3495⟩,⟨⟨(R u71 Z740 71),(R (R Z5375 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1600,(R Z6702 u52 52),Z1600,Z1600⟩,(R (R Z2480 u46 46) u64 64),Z3780⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4274 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z982,(R Z5626 u114 114),Z982,Z982⟩,⟨Z1903,Z7175,Z1903,Z1903⟩,(R u119 Z2874 119)⟩,⟨⟨(R u7 Z335 7),(R (R Z4948 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),Z5998,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2082 u72 72) u100 100),Z7708,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,(R u127 (R u119 Z3255 119) 127)⟩,⟨⟨Z609,(R (R Z5301 u114 114) u124 124),Z609,Z609⟩,⟨(R u28 Z1399 28),Z6418,(R u28 Z1399 28),(R u28 Z1399 28)⟩,(R u36 Z2259 36),Z3575⟩,⟨⟨Z788,(R (R Z5393 u26 26) u90 90),Z788,Z788⟩,⟨Z1659,Z6814,Z1659,Z1659⟩,(R u121 Z2547 121),Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4305 u26 26) u90 90) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1021 u92 92),(R Z5736 u124 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7273,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z5075 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1204,Z6058,Z1204,Z1204⟩,⟨(R u121 Z2128 121),(R Z7844 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3355⟩,⟨⟨Z653,(R (R Z5327 u26 26) u90 90),Z653,Z653⟩,⟨(R (R Z1495 u94 94) u125 125),Z6518,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2346 u110 110) u125 125),Z3620⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5413 u26 26) u90 90) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1720,(R Z6867 u52 52),Z1720,Z1720⟩,Z2643,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4130,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5501 u124 124),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1805,Z6901,Z1805,Z1805⟩,(R Z2744 u54 54)⟩,⟨⟨Z272,Z4516,Z272,Z272⟩,⟨Z1077,(R Z5803 u114 114),Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z7520 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R Z515 u12 12),(R (R Z5181 u114 114) u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u57 Z1248 57),Z6206,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2207,Z3446⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5350 u26 26) u90 90) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1583 127),(R Z6647 u52 52),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u127 Z2444 127),Z3737⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4255 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z964,(R (R Z5575 u114 114) u124 124),Z964,Z964⟩,⟨(R u36 Z1836 36),Z7012,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u119 Z2854 119)⟩,⟨⟨(R u7 Z316 7),(R (R Z4905 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1123 u94 94),Z5935,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u36 Z2042 36),Z7623,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z581 76),(R Z5220 u124 124),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1367,Z6335,Z1367,Z1367⟩,Z2240,Z3503⟩,⟨⟨(R u71 Z748 71),(R (R Z5379 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,Z6726,Z1614,Z1614⟩,Z2498,Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4282 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,(R Z5632 u114 114),Z999,Z999⟩,⟨Z1914,Z7220,Z1914,Z1914⟩,(R (R (R Z2903 u52 52) u55 55) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4955,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),Z6010,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),Z7787,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3317⟩,⟨⟨Z629,(R (R Z5313 u26 26) u90 90),Z629,Z629⟩,⟨(R u28 (R (R Z1415 u12 12) u26 26) 28),(R Z6442 u52 52),(R u28 (R (R Z1415 u12 12) u26 26) 28),(R u28 (R (R Z1415 u12 12) u26 26) 28)⟩,(R u76 Z2281 76),Z3586⟩,⟨⟨(R u76 Z796 76),(R (R Z5398 u26 26) u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1689 65),Z6834,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2556 u114 114),Z3837⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4328,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1044,(R Z5745 u124 124),Z1044,Z1044⟩,⟨Z1954,Z7328,Z1954,Z1954⟩,(R u57 Z2943 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z5080 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1209,Z6081,Z1209,Z1209⟩,(R Z2157 u46 46),Z3375⟩,⟨⟨Z664,(R (R Z5332 u26 26) u90 90),Z664,Z664⟩,⟨(R Z1499 u125 125),Z6570,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2423,Z3658⟩,⟨⟨(R u65 Z851 65),Z5427,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1727 36),(R Z6879 u52 52),(R u36 Z1727 36),(R u36 Z1727 36)⟩,Z2649,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4164,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R Z5519 u124 124),Z938,Z938⟩,⟨(R Z1815 u100 100),Z6912,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u119 Z2761 119)⟩,⟨⟨Z293,Z4564,Z293,Z293⟩,⟨Z1082,Z5819,Z1082,Z1082⟩,⟨(R u71 Z2012 71),(R Z7562 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3018⟩,⟨⟨(R u76 Z522 76),(R (R Z5195 u26 26) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1276 121),Z6234,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2216,Z3455⟩,⟨⟨(R u7 Z719 7),(R (R Z5366 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1588 127),Z6674,(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2459,Z3757⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4261 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z970,Z5601,Z970,Z970⟩,⟨Z1871,(R Z7032 u52 52),Z1871,Z1871⟩,(R u127 (R u119 Z2860 119) 127)⟩,⟨⟨(R u71 Z326 71),(R (R Z4938 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1128 u94 94),Z5958,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2058,(R Z7641 u52 52),Z2058,Z2058⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u76 Z590 76),Z5258,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1385,Z6358,Z1385,Z1385⟩,(R u36 Z2244 36),Z3521⟩,⟨⟨Z758,(R (R (R Z5384 u26 26) u90 90) u114 114),Z758,Z758⟩,⟨(R u28 Z1623 28),Z6759,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R Z2505 u128 128),Z3803⟩⟩,⟨⟨⟨Z87,(R (R (R Z4290 u26 26) u90 90) u114 114),Z87,Z87⟩,⟨Z1006,(R Z5648 u124 124),Z1006,Z1006⟩,⟨Z1923,(R Z7246 u52 52),Z1923,Z1923⟩,(R u119 Z2908 119)⟩,⟨⟨(R u7 Z344 7),(R Z5036 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z6029,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u121 Z2112 121),(R Z7801 u52 52),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3326⟩,⟨⟨Z641,(R (R Z5318 u26 26) u90 90),Z641,Z641⟩,⟨Z1449,Z6474,Z1449,Z1449⟩,(R Z2316 u46 46),Z3594⟩,⟨⟨(R Z808 u72 72),(R (R (R Z5403 u26 26) u90 90) u114 114),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R u65 Z1698 65),(R Z6854 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2585 u54 54),Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4340,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,(R Z5755 u114 114),Z1053,Z1053⟩,⟨Z1963,Z7379,Z1963,Z1963⟩,(R u121 Z2949 121)⟩,⟨⟨Z458,(R (R Z5084 u26 26) u90 90),Z458,Z458⟩,⟨Z1215,(R Z6095 u52 52),Z1215,Z1215⟩,Z2171,Z3386⟩,⟨⟨(R Z678 u46 46),(R (R Z5336 u26 26) u90 90),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u62 Z1515 62),(R Z6594 u52 52),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u127 Z2430 127),Z3677⟩,⟨⟨Z859,(R Z5458 u114 114),Z859,Z859⟩,⟨Z1743,Z6887,Z1743,Z1743⟩,(R u119 Z2658 119),(R (R Z3910 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4192 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,Z5543,Z943,Z943⟩,⟨(R u36 Z1820 36),Z6955,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u126 Z2806 126)⟩,⟨⟨(R Z297 u72 72),Z4624,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1102 u54 54),(R Z5838 u114 114),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z7601,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,(R u57 Z3032 57)⟩,⟨⟨Z535,(R (R Z5200 u26 26) u90 90),Z535,Z535⟩,⟨(R Z1282 u90 90),(R Z6286 u52 52),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2225,Z3471⟩,⟨⟨(R u7 Z725 7),(R (R Z5370 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1594 127),(R Z6683 u52 52),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R (R Z2475 u46 46) u64 64),Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4269 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z975 28),(R Z5615 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1898,(R Z7105 u52 52),Z1898,Z1898⟩,(R u127 (R u119 Z2865 119) 127)⟩,⟨⟨(R u71 Z330 71),(R (R Z4943 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),Z5978,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2078 u72 72) u100 100),(R Z7683 u52 52),(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5283 u124 124),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1390 u92 92),Z6386,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u36 Z2250 36),Z3546⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5388 u26 26) u90 90) u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z6804 u52 52),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R u57 Z2512 57),Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4296 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1015,(R Z5719 u114 114),Z1015,Z1015⟩,⟨Z1931,Z7265,Z1931,Z1931⟩,Z2916⟩,⟨⟨(R u1 Z395 1),(R (R Z5057 u26 26) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1195,Z6038,Z1195,Z1195⟩,⟨(R u121 Z2121 121),(R Z7815 u52 52),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3341⟩,⟨⟨Z649,(R (R Z5322 u26 26) u90 90),Z649,Z649⟩,⟨Z1472,Z6502,Z1472,Z1472⟩,Z2336,Z3610⟩,⟨⟨(R u1 Z819 1),(R (R Z5408 u26 26) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1704 65),Z6859,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2635 u52 52) u55 55),Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4358,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1060,(R Z5772 u124 124),Z1060,Z1060⟩,⟨(R Z1974 u110 110),(R Z7421 u52 52),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2955 121)⟩,⟨⟨Z473,Z5104,Z473,Z473⟩,⟨Z1223,Z6150,Z1223,Z1223⟩,(R Z2187 u110 110),Z3422⟩,⟨⟨Z689,(R (R Z5342 u26 26) u90 90),Z689,Z689⟩,⟨Z1554,Z6618,Z1554,Z1554⟩,Z2434,Z3710⟩,⟨⟨Z883,Z5469,Z883,Z883⟩,⟨(R (R Z1761 u100 100) u114 114),Z6892,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R Z4058 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4096,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z912 u90 90) u114 114),(R Z5488 u114 114),(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨(R u36 Z1773 36),Z6897,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2719⟩,⟨⟨Z268,Z4432,Z268,Z268⟩,⟨Z1074,(R Z5796 u114 114),Z1074,Z1074⟩,⟨(R u7 Z1984 7),Z7508,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z491 u90 90),(R Z5155 u124 124),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1233 u72 72),Z6190,(R Z1233 u72 72),(R Z1233 u72 72)⟩,Z2198,Z3430⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5347 u26 26) u90 90),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1580,Z6638,Z1580,Z1580⟩,Z2440,Z3722⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4248 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,(R Z5566 u114 114),Z952,Z952⟩,⟨(R u36 Z1829 36),(R Z6980 u52 52),(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R Z2821 u114 114)⟩,⟨⟨(R u7 Z309 7),(R Z4684 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1115,(R (R Z5855 u114 114) u124 124),Z1115,Z1115⟩,⟨(R u36 Z2035 36),(R Z7610 u52 52),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u76 Z576 76),(R (R Z5205 u26 26) u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1347 28),Z6322,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2237,Z3498⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5376 u26 26) u90 90) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,Z6713,Z1606,Z1606⟩,Z2485,Z3782⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4276 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z984 28),Z5627,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1905,Z7190,Z1905,Z1905⟩,Z2878⟩,⟨⟨(R u7 Z336 7),(R (R Z4949 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),Z6002,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z7723,Z2083,Z2083⟩,(R u127 Z3256 127)⟩,⟨⟨Z618,(R Z5305 u124 124),Z618,Z618⟩,⟨(R u28 Z1401 28),Z6422,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2269,Z3581⟩,⟨⟨(R u76 Z790 76),(R (R Z5394 u26 26) u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u1 Z1663 1),(R Z6816 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2548 121),Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4306 u26 26) u90 90) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1022 u92 92),(R Z5738 u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7278,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z5077 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1205,Z6059,Z1205,Z1205⟩,⟨Z2131,(R Z7846 u52 52),Z2131,Z2131⟩,Z3357⟩,⟨⟨Z654,(R (R Z5329 u26 26) u90 90),Z654,Z654⟩,⟨(R (R Z1496 u94 94) u125 125),Z6522,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2347 u125 125),Z3647⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5415 u26 26) u90 90) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1723 36),Z6869,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u119 Z2644 119),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4148,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z916 u90 90) u114 114),Z5510,(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1808,Z6905,Z1808,Z1808⟩,(R u119 Z2748 119)⟩,⟨⟨Z290,(R Z4548 u124 124),Z290,Z290⟩,⟨Z1078,(R Z5804 u114 114),Z1078,Z1078⟩,⟨(R u7 Z1995 7),(R Z7537 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R Z517 u12 12),(R Z5188 u124 124),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u57 Z1251 57),Z6214,(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2210,Z3447⟩,⟨⟨(R u7 Z713 7),(R (R Z5363 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1584,Z6654,Z1584,Z1584⟩,(R u127 Z2446 127),Z3739⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4256 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z966,(R Z5582 u124 124),Z966,Z966⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z7014 u52 52),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,(R u119 Z2855 119)⟩,⟨⟨(R u7 Z317 7),Z4907,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1124 u94 94),Z5939,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2044,(R Z7628 u52 52),Z2044,Z2044⟩,(R u28 Z3081 28)⟩,⟨⟨(R u76 Z583 76),(R Z5233 u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1379,Z6338,Z1379,Z1379⟩,Z2241,Z3505⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5380 u26 26) u90 90) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u28 Z1617 28),Z6727,(R u28 Z1617 28),(R u28 Z1617 28)⟩,(R (R Z2501 u110 110) u128 128),Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4284 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1000,(R Z5639 u114 114),Z1000,Z1000⟩,⟨Z1919,Z7223,Z1919,Z1919⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4980,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),Z6014,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2099 57),(R Z7792 u52 52),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3319⟩,⟨⟨Z631,(R (R Z5314 u26 26) u90 90),Z631,Z631⟩,⟨(R u28 (R (R Z1417 u12 12) u26 26) 28),Z6450,(R u28 (R (R Z1417 u12 12) u26 26) 28),(R u28 (R (R Z1417 u12 12) u26 26) 28)⟩,(R (R Z2289 u100 100) u124 124),Z3589⟩,⟨⟨(R u76 Z797 76),(R (R Z5399 u26 26) u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1692 65),Z6835,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2570,Z3839⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z4332,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1046,(R Z5748 u124 124),Z1046,Z1046⟩,⟨Z1956,Z7339,Z1956,Z1956⟩,(R u57 Z2945 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z5081 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1210,Z6082,Z1210,Z1210⟩,(R Z2159 u46 46),Z3382⟩,⟨⟨(R Z675 u46 46),(R (R Z5333 u26 26) u90 90),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1504 62),Z6574,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R Z2426 u63 63),Z3670⟩,⟨⟨(R u65 Z853 65),Z5434,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1728 36),Z6884,(R u36 Z1728 36),(R u36 Z1728 36)⟩,(R u119 Z2652 119),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4168 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,Z5532,Z940,Z940⟩,⟨(R Z1816 u100 100),Z6920,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2764⟩,⟨⟨(R Z294 u72 72),Z4576,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1087,(R Z5824 u114 114),Z1087,Z1087⟩,⟨(R u119 (R u71 Z2013 71) 119),Z7571,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u76 Z525 76),(R (R Z5197 u26 26) u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1277 121),Z6245,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2220,Z3456⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5367 u26 26) u90 90) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1589 127),Z6675,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2461,Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4262 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z971,Z5603,Z971,Z971⟩,⟨Z1879,Z7041,Z1879,Z1879⟩,(R u127 (R u119 Z2862 119) 127)⟩,⟨⟨(R u71 Z327 71),(R (R Z4939 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,Z5962,Z1129,Z1129⟩,⟨Z2059,Z7662,Z2059,Z2059⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5266 u124 124),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1386,Z6370,Z1386,Z1386⟩,Z2245,Z3524⟩,⟨⟨Z773,(R (R Z5385 u26 26) u90 90),Z773,Z773⟩,⟨(R Z1630 u64 64),(R Z6762 u52 52),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R (R Z2506 u110 110) u128 128),Z3805⟩⟩,⟨⟨⟨Z88,(R (R (R Z4291 u26 26) u90 90) u114 114),Z88,Z88⟩,⟨Z1008,(R Z5650 u124 124),Z1008,Z1008⟩,⟨Z1924,Z7261,Z1924,Z1924⟩,(R u119 Z2910 119)⟩,⟨⟨Z387,(R Z5040 u124 124),Z387,Z387⟩,⟨(R u119 (R u71 Z1175 71) 119),Z6030,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u121 Z2115 121),Z7808,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3331⟩,⟨⟨Z644,(R (R Z5319 u26 26) u90 90),Z644,Z644⟩,⟨Z1461,Z6478,Z1461,Z1461⟩,(R Z2318 u46 46),Z3596⟩,⟨⟨Z811,(R (R (R Z5404 u26 26) u90 90) u114 114),Z811,Z811⟩,⟨(R u65 Z1700 65),Z6856,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2586 u52 52) u54 54),Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4344,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,(R Z5759 u124 124),Z1054,Z1054⟩,⟨Z1969,Z7384,Z1969,Z1969⟩,(R u121 Z2951 121)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5085 u26 26) u90 90),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1217,Z6126,Z1217,Z1217⟩,(R Z2183 u110 110),Z3388⟩,⟨⟨Z679,(R (R Z5337 u26 26) u90 90),Z679,Z679⟩,⟨(R u62 Z1516 62),Z6602,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2431,Z3689⟩,⟨⟨Z864,Z5459,Z864,Z864⟩,⟨Z1756,Z6888,Z1756,Z1756⟩,Z2659,(R (R Z3911 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4216,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z945,(R Z5553 u114 114),Z945,Z945⟩,⟨(R u36 Z1822 36),(R Z6957 u52 52),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u126 Z2807 126)⟩,⟨⟨Z298,(R Z4626 u114 114),Z298,Z298⟩,⟨Z1103,(R (R Z5841 u114 114) u124 124),Z1103,Z1103⟩,⟨(R u71 Z2021 71),(R Z7603 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3033 57)⟩,⟨⟨Z538,(R (R Z5201 u26 26) u90 90),Z538,Z538⟩,⟨Z1341,Z6294,Z1341,Z1341⟩,Z2233,Z3472⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5371 u26 26) u90 90) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1595 127),Z6690,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R (R Z2477 u46 46) u64 64),Z3775⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4270 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z976,Z5618,Z976,Z976⟩,⟨Z1899,(R Z7165 u52 52),Z1899,Z1899⟩,(R u127 (R u119 Z2866 119) 127)⟩,⟨⟨(R u71 Z331 71),(R (R Z4945 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z5982,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2079 u72 72) u100 100),Z7701,(R (R Z2079 u72 72) u100 100),(R (R Z2079 u72 72) u100 100)⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5290 u124 124),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R Z1391 u92 92),(R Z6394 u52 52),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u36 Z2253 36),Z3547⟩,⟨⟨(R Z783 u12 12),(R (R Z5390 u26 26) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6810,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R u57 Z2515 57),Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4298 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1017 u92 92),(R Z5723 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1937,Z7266,Z1937,Z1937⟩,Z2920⟩,⟨⟨(R u1 Z398 1),Z5064,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1197,Z6042,Z1197,Z1197⟩,⟨(R u121 Z2123 121),Z7823,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3351⟩,⟨⟨Z650,(R (R Z5323 u26 26) u90 90),Z650,Z650⟩,⟨Z1484,Z6506,Z1484,Z1484⟩,(R (R Z2342 u110 110) u125 125),Z3611⟩,⟨⟨(R u1 Z823 1),(R (R Z5409 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,(R Z6861 u52 52),Z1706,Z1706⟩,(R Z2637 u52 52),Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4360,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1067,(R (R Z5777 u114 114) u124 124),Z1067,Z1067⟩,⟨(R Z1975 u110 110),Z7440,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u76 Z477 76),Z5105,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1226,Z6154,Z1226,Z1226⟩,(R Z2188 u110 110),Z3424⟩,⟨⟨(R Z699 u94 94),(R (R Z5343 u26 26) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1564,(R Z6622 u52 52),Z1564,Z1564⟩,(R u127 Z2435 127),Z3712⟩,⟨⟨(R Z885 u26 26),Z5474,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6893,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R (R Z2714 u114 114) u124 124),(R (R Z4060 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30781 ok30781)
