import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s12669 : Store4 := (node (node (node (node (node (lf 548869) (lf 118761216090248) (lf 2105581) (lf 1116987273641558060)) (node (lf 14027071633) (lf 53332287348821) (lf 3506557) (lf 1008923977697722454)) (node (lf 12953329809) (lf 123709890961569) (lf 123158725189728) (lf 138002669191248)) (node (lf 12282388643) (lf 7584211047) (lf 136351656640552) (lf 12282388643))) (node (node (lf 1597603) (lf 14966989007) (lf 3227913) (lf 13423263850)) (node (lf 1220755) (lf 16711950553) (lf 116557292929064) (lf 1117009263874179148)) (node (lf 125905692565637) (lf 1876069) (lf 1117010364661170262) (lf 828759097586614280)) (node (lf 9076626847213796245654) (lf 141303419363505) (lf 126457259802664) (lf 9076626847213796245654))) (node (node (lf 1122313) (lf 1008921229322158224) (lf 3211601) (lf 16644636792)) (node (lf 10134659209) (lf 6510321749) (lf 94567328989228) (lf 981902373625217110)) (node (lf 2751766537) (lf 130857387704486) (lf 109961632088092) (lf 101166882144304)) (node (lf 140750441873584) (lf 2023603) (lf 1117012562409111592) (lf 140750441873584))) (node (node (lf 1187975) (lf 102762974726248130400632900) (lf 3391851) (lf 123158187999308)) (node (lf 972878684649324680) (lf 1008928926708973774) (lf 16107266160) (lf 1130522262853320712)) (node (lf 16040468655) (lf 13355938164705535475786) (lf 1008892084881031196) (lf 1071957877390688292)) (node (lf 117111478853765) (lf 16577781975) (lf 12886310956) (lf 117111478853765)))) (node (node (node (lf 1204357) (lf 1486237360156401730) (lf 25636552814) (lf 1573046)) (node (lf 10403094675) (lf 123709622509781) (lf 3506559) (lf 1117015866312949856)) (node (lf 11208532131) (lf 8302034753247350751392) (lf 963886877550231636) (lf 1130517869235929162)) (node (lf 12349489316) (lf 131957436235982) (lf 16107044904) (lf 12349489316))) (node (node (lf 4630585349) (lf 1071978771065200842) (lf 3309863) (lf 1080981570527821910)) (node (lf 1286293) (lf 1558296054712647754) (lf 119856096297000) (lf 1080990361923141708)) (node (lf 127005875298467) (lf 129757741858980) (lf 1026943869403299936) (lf 1071939184082403340)) (node (lf 1515703) (lf 1153054011731837136) (lf 116553870311464) (lf 1515703))) (node (node (lf 13490004101) (lf 6107619411) (lf 3391829) (lf 131956697071716)) (node (lf 12416376969) (lf 6241820701) (lf 116560447463508) (lf 9150666042126304673878)) (node (lf 94569476931722) (lf 7584145509) (lf 1116978477548240924) (lf 118759605059672)) (node (lf 5033730115) (lf 1859795) (lf 1035953265466703912) (lf 5033730115))) (node (node (lf 1695883) (lf 117112149942421) (lf 3482023) (lf 1035953271506518116)) (node (lf 85772310036618) (lf 122610177982670) (lf 116561118584916) (lf 138000119021610)) (node (lf 62125695672361) (lf 7315742797) (lf 8412670146501176623132) (lf 936849888703545382)) (node (lf 1026937276495052932) (lf 1693419988264583256) (lf 1116998272247857196) (lf 1026937276495052932)))) (node (node (node (lf 1204359) (lf 119860593516682) (lf 17248952545) (lf 16644489336)) (node (lf 12013723795) (lf 14564384969) (lf 954848891969896476) (lf 1080990367828803686)) (node (lf 11476983971) (lf 9445746396616225063072) (lf 116557561544788) (lf 972865489569775624)) (node (lf 12349374612) (lf 1080995317645164718) (lf 126456722931752) (lf 12349374612))) (node (node (lf 13221568645) (lf 184725470322764) (lf 3162439) (lf 14228652116)) (node (lf 1745045) (lf 9224371956933029609626) (lf 126453166161960) (lf 8855401042256591503444)) (node (lf 1035927981061849222) (lf 1892455) (lf 1117015862219309152) (lf 828753600833699860)) (node (lf 16711622839) (lf 1153054011731607728) (lf 1008922871206674472) (lf 16711622839))) (node (node (lf 1400971) (lf 14295916691) (lf 3473755) (lf 136354877866086)) (node (lf 12416360585) (lf 14832853149) (lf 1638535) (lf 9150621013826612281444)) (node (lf 97318390292621) (lf 7584145449) (lf 1080969474155085852) (lf 101166211137574)) (node (lf 15235326147) (lf 991349) (lf 1080990361923141672) (lf 15235326147))) (node (node (lf 927837190414745734) (lf 1761367) (lf 3424633) (lf 116561655005260)) (node (lf 88521223397517) (lf 193520556802128) (lf 123158188351584) (lf 138004682424430)) (node (lf 864788446912544912) (lf 7315693613) (lf 8412724189696705167388) (lf 8781559997477323096102)) (node (lf 179227241136194) (lf 136905708208312) (lf 954857684640301100) (lf 179227241136194)))) (node (node (node (lf 1335435) (lf 44535388921869) (lf 3187075) (lf 116561655808084)) (node (lf 7748434236364146507923) (lf 14564368585) (lf 12886007848) (lf 1117024662405972080)) (node (lf 11611185315) (lf 15369789635) (lf 1008923973335646294) (lf 8781388844198808289288)) (node (lf 100617327796375) (lf 7584210993) (lf 116561655005224) (lf 100617327796375))) (node (node (lf 13221798021) (lf 132506252353737) (lf 3195211) (lf 16107700336)) (node (lf 14429905047) (lf 6510321755) (lf 136348770959400) (lf 9150593983432754987092)) (node (lf 26940786663433) (lf 7449927719) (lf 1080990363735162982) (lf 114359947935824)) (node (lf 16711688377) (lf 811091) (lf 1008923970718318632) (lf 16711688377))) (node (node (lf 702640716170477700) (lf 14698569923) (lf 3440993) (lf 125357748912228)) (node (lf 14564139145) (lf 1008927827197329564) (lf 14630871130) (lf 1117024657037197418)) (node (lf 1062944631225090188) (lf 8120999977) (lf 981894680399265820) (lf 6494001601647080685604)) (node (lf 117111478853827) (lf 8121147479) (lf 1117024657037197352) (lf 117111478853827))) (node (node (lf 10805715081) (lf 1108004270019068054) (lf 3391869) (lf 981901280421822548)) (node (lf 990879889489035404) (lf 123710025179297) (lf 126456723234918) (lf 138000119054378)) (node (lf 1080969475564863632) (lf 15906676909) (lf 1116987273641295912) (lf 130856783380590)) (node (lf 119311039013001) (lf 1711431637323710524) (lf 1026915279751970860) (lf 119311039013001))))) (node (node (node (node (lf 548899) (lf 972891882211803272) (lf 2105565) (lf 954857686116761644)) (node (lf 14027202705) (lf 66526426882133) (lf 3359103) (lf 1080981571735781462)) (node (lf 15101075617) (lf 123709890896033) (lf 116557561364556) (lf 16846143642)) (node (lf 12282388627) (lf 7449960551) (lf 1638440) (lf 12282388627))) (node (node (lf 7158066364012550996100) (lf 16040730831) (lf 3326217) (lf 136352865108088)) (node (lf 14295408787) (lf 16711885001) (lf 116557561364520) (lf 1117012562409111628)) (node (lf 15369281669) (lf 125909316706469) (lf 1026940571136852058) (lf 8781442887394336833544)) (node (lf 1107986675685179542) (lf 132507191877809) (lf 13422641192) (lf 1107986675685179542))) (node (node (lf 17716813828) (lf 1080987069898670224) (lf 3244369) (lf 16643981388)) (node (lf 14563860629) (lf 6510321741) (lf 1491083) (lf 9150566962934502342742)) (node (lf 3288670217) (lf 135255434215590) (lf 85767007567900) (lf 122057603072048)) (node (lf 140750441873568) (lf 2056419) (lf 1035951066443415592) (lf 140750441873568))) (node (node (lf 1433745) (lf 102762974726248130400632852) (lf 3457387) (lf 12885770316)) (node (lf 972878685320429704) (lf 123160269373654) (lf 16644137080) (lf 137999045197836)) (node (lf 11745452199) (lf 13355938164705535475754) (lf 1026906483658948636) (lf 828759099599880230)) (node (lf 125907571875973) (lf 16577781943) (lf 136350985551916) (lf 125907571875973)))) (node (node (node (lf 1335429) (lf 1486246156249423938) (lf 17249018097) (lf 15033876576)) (node (lf 12013707411) (lf 123709622509769) (lf 85770966990876) (lf 1035953272043389028)) (node (lf 11476967587) (lf 9445746397716005191840) (lf 963886877818667092) (lf 1130534362313244752)) (node (lf 12349489300) (lf 131957436235950) (lf 16643981352) (lf 12349489300))) (node (node (lf 9463472261) (lf 1712209) (lf 3440941) (lf 1117010367546851414)) (node (lf 14295474325) (lf 122610245001371) (lf 123154362794024) (lf 131948912394316)) (node (lf 127005875364007) (lf 125909249589412) (lf 1035951068658057312) (lf 6494001588452941152268)) (node (lf 16711622839) (lf 1153054011731837104) (lf 123151745384488) (lf 16711622839))) (node (node (lf 900799099506311300) (lf 14430150867) (lf 3424597) (lf 136354743648356)) (node (lf 14564139159) (lf 6241755165) (lf 119858982379610) (lf 8855473106447699329120)) (node (lf 95668988559498) (lf 8121016421) (lf 109963377868828) (lf 14899675286)) (node (lf 614467) (lf 1859763) (lf 1080989262411497512) (lf 614467))) (node (node (lf 1433735) (lf 990910679573217428) (lf 3252619) (lf 1080989267780304996)) (node (lf 119857237680266) (lf 1843297) (lf 117660630212694) (lf 16845832342)) (node (lf 132504104607919) (lf 7315742765) (lf 9150539909450900865052) (lf 972878685722574886)) (node (lf 21878194242) (lf 140754200477912) (lf 109962706124844) (lf 21878194242)))) (node (node (node (lf 1335431) (lf 119860392116362) (lf 17248952513) (lf 117660630564950)) (node (lf 14161207443) (lf 16711885015) (lf 954848892238331932) (lf 1117019164847833190)) (node (lf 12013854883) (lf 1859683) (lf 1080980468130512980) (lf 6125057697579801018376)) (node (lf 101717107957927) (lf 131407076245678) (lf 131954281152552) (lf 101717107957927))) (node (node (lf 13221601413) (lf 184725470445649) (lf 3227975) (lf 15033958496)) (node (lf 10537312389) (lf 9224362949183415074970) (lf 131950455947304) (lf 9150548947436481200212)) (node (lf 1035927981531652230) (lf 909415) (lf 1035953267949748324) (lf 10738679958)) (node (lf 1581241) (lf 1153054011597390000) (lf 1035944469373550632) (lf 1581241))) (node (node (lf 1663115) (lf 14698602707) (lf 3490139) (lf 16643981418)) (node (lf 14563844233) (lf 15101305045) (lf 1138764) (lf 9150666049822886068324)) (node (lf 97318390243469) (lf 8121016361) (lf 1116998271174115356) (lf 936845490254381104)) (node (lf 15235375299) (lf 958565) (lf 1117019159478976552) (lf 15235375299))) (node (node (lf 9731940489) (lf 1540295949653041234) (lf 3449251) (lf 126457259802700)) (node (lf 121506840682651) (lf 1585320401323098192) (lf 125357211574372) (lf 16845635738)) (node (lf 1080969475564880044) (lf 7315497005) (lf 9150593952646429409308) (lf 972878686393663536)) (node (lf 119311039013061) (lf 140754200232120) (lf 963864884029259820) (lf 119311039013061)))) (node (node (node (lf 1597579) (lf 100344827939107644646129676) (lf 3318163) (lf 117661167435862)) (node (lf 1220629) (lf 16711885013) (lf 12886040616) (lf 1008922871206674508)) (node (lf 125905692565667) (lf 15369789603) (lf 1008923973604081750) (lf 6494001586253917896712)) (node (lf 828762948696850582) (lf 7583965233) (lf 117661166649384) (lf 828762948696850582))) (node (node (lf 1122439) (lf 123709085524113) (lf 3457357) (lf 16644571256)) (node (lf 118209782145171) (lf 6241869909) (lf 11543863340) (lf 9150611997831264501844)) (node (lf 3288670247) (lf 135805726941351) (lf 1117019160754192486) (lf 118757994446936)) (node (lf 4094009373) (lf 2056439) (lf 1035945568885194792) (lf 4094009373))) (node (node (lf 774698310208405636) (lf 14698569875) (lf 3490145) (lf 126457260540006)) (node (lf 828750302433935496) (lf 123710025195735) (lf 15301959780) (lf 137998776729608)) (node (lf 1062946280693858444) (lf 8121098281) (lf 1035937875927810076) (lf 828753601907441700)) (node (lf 125907571876035) (lf 16712130791) (lf 105565331488812) (lf 125907571876035))) (node (node (lf 11879456905) (lf 1108007568621101206) (lf 3416479) (lf 1008922878186094676)) (node (lf 12953329821) (lf 141302345490641) (lf 131954281373808) (lf 138000521707568)) (node (lf 1499315) (lf 1957999) (lf 1490984) (lf 1499315)) (node (lf 118761216090308) (lf 2105595) (lf 1035922479140929580) (lf 118761216090308))))) (node (node (node (node (lf 1106053) (lf 1663051) (lf 1941725) (lf 1080958476085968940)) (node (lf 1204243) (lf 66526963769431) (lf 3383707) (lf 1117010368754810966)) (node (lf 1008911880453062800) (lf 141302345441489) (lf 123154362794060) (lf 138004682457198)) (node (lf 12416606373) (lf 132507192058063) (lf 15301640232) (lf 12416606373))) (node (node (lf 872488965) (lf 14966972619) (lf 3195157) (lf 1080980471016194132)) (node (lf 10537312403) (lf 9150593986187843240136) (lf 117656804573224) (lf 1026943867054456908)) (node (lf 1026915284114751620) (lf 130307497435301) (lf 1035947770391609434) (lf 972878683709308936)) (node (lf 1107986125593821334) (lf 132507057660081) (lf 131954818023464) (lf 1107986125593821334))) (node (node (lf 145138219294724) (lf 5839167571) (lf 3342673) (lf 136353669906516)) (node (lf 10805764233) (lf 6510321693) (lf 12886392967) (lf 8855446079352376918102)) (node (lf 1400875) (lf 135255904018598) (lf 954848888546983964) (lf 1071953478404653104)) (node (lf 1153027619828400288) (lf 2056403) (lf 1080987063388209192) (lf 1153027619828400288))) (node (node (lf 1695889) (lf 102762974726246480931749908) (lf 3506539) (lf 1008922877649223764)) (node (lf 972878685320413320) (lf 123160269373646) (lf 13423345799) (lf 16845586582)) (node (lf 16040452263) (lf 1941613) (lf 1116978477548535836) (lf 882806693175001126)) (node (lf 125908377182341) (lf 16577650871) (lf 105564659859500) (lf 125908377182341)))) (node (node (node (lf 1597573) (lf 120410416439491) (lf 17249018081) (lf 15302312036)) (node (lf 14161191059) (lf 15101272279) (lf 10470121500) (lf 1080989268317175908)) (node (lf 12013838499) (lf 9445746397716005126304) (lf 1008922873824018516) (lf 6124949611188743929864)) (node (lf 101167016476820) (lf 1080995317645164718) (lf 13423345704) (lf 101167016476820))) (node (node (lf 10000343173) (lf 62128917192781) (lf 3457325) (lf 1117015865104990304)) (node (lf 1220741) (lf 9224371956933029675210) (lf 125353386082344) (lf 136347495776332)) (node (lf 819750800901554310) (lf 1062975421309026468) (lf 1080987064931844192) (lf 828753600296828940)) (node (lf 12953526455) (lf 1085498367919390896) (lf 136347495530536) (lf 12953526455))) (node (node (lf 1155211) (lf 14698586323) (lf 3490133) (lf 15435907174)) (node (lf 10805747849) (lf 15101305051) (lf 136351656763512) (lf 9150666047623862812768)) (node (lf 90673421238059478307602444) (lf 6913040425) (lf 12886179868) (lf 130854232965230)) (node (lf 13624713411) (lf 1728691) (lf 1117018059967332392) (lf 13624713411))) (node (node (lf 1695879) (lf 972894631594852500) (lf 3375481) (lf 1080990367291932774)) (node (lf 981870491076804746) (lf 1585320401323098192) (lf 119859653468250) (lf 138002266505290)) (node (lf 132504104607917) (lf 7584194637) (lf 8043744272225569259548) (lf 122058140074022)) (node (lf 21878325314) (lf 140754200477880) (lf 1035937877001551916) (lf 21878325314)))) (node (node (node (lf 1597575) (lf 981897982089117834) (lf 17248821441) (lf 123158188703840)) (node (lf 12013756563) (lf 123709622493385) (lf 94567060045864) (lf 131954818023530)) (node (lf 15235080355) (lf 7181492323) (lf 1117009264881107028) (lf 6493992579054663139336)) (node (lf 101717107859607) (lf 1974385) (lf 136352327729192) (lf 101717107859607))) (node (node (lf 11074183301) (lf 123709085573321) (lf 3293511) (lf 15436611686)) (node (lf 12282159251) (lf 9224371956382669815962) (lf 131950724382760) (lf 9150566961834990714964)) (node (lf 22542605918217) (lf 7449927719) (lf 1080989264223535204) (lf 96767761891376)) (node (lf 16711688377) (lf 974947) (lf 1080980466318344232) (lf 16711688377))) (node (node (lf 1155085) (lf 14430134467) (lf 3318163) (lf 136355548954736)) (node (lf 14564139157) (lf 15101304989) (lf 14228217940) (lf 1117019159479009382)) (node (lf 1062946280693907620) (lf 8121098341) (lf 109961632383004) (lf 1071953479075741744)) (node (lf 1017928978064244931) (lf 958549) (lf 131948912394280) (lf 1017928978064244931))) (node (node (lf 10805715085) (lf 1108007568621101266) (lf 3187075) (lf 136352864600140)) (node (lf 720662262378037388) (lf 123710025212113) (lf 125357211607140) (lf 137999716401188)) (node (lf 1080961229026328720) (lf 16175177957) (lf 109962705862696) (lf 122060287705176)) (node (lf 114912455598217) (lf 2056411) (lf 981879282807177260) (lf 114912455598217)))) (node (node (node (lf 1335443) (lf 100344827939109294114897932) (lf 3178761) (lf 125357748830308)) (node (lf 1243039678052057092) (lf 136904298930377) (lf 13422878760) (lf 1026937269984591948)) (node (lf 15369281699) (lf 15504007363) (lf 1080981567642140758) (lf 828753600028393480)) (node (lf 1107986675685277862) (lf 13577312605488510795824) (lf 119860189937704) (lf 1107986675685277862))) (node (node (lf 1237127) (lf 132505178546321) (lf 3490125) (lf 15302459492)) (node (lf 963870385950048390) (lf 6241869901) (lf 94567060308012) (lf 8855473099850629562452)) (node (lf 2751782921) (lf 135255904018658) (lf 136348770959466) (lf 130852622352494)) (node (lf 106115288670369) (lf 2023651) (lf 1080981565829988392) (lf 106115288670369))) (node (node (lf 774704907278172292) (lf 8043744303020015894674) (lf 3514795) (lf 131954818678896)) (node (lf 972865490509791368) (lf 123710025162959) (lf 15436177510) (lf 137999045165064)) (node (lf 11879702699) (lf 1621361844068073572) (lf 1117002669220626460) (lf 8781397866791225835556)) (node (lf 125908377182403) (lf 16712130775) (lf 109963377999916) (lf 125908377182403))) (node (node (lf 14026940553) (lf 1108007568553951382) (lf 3441021) (lf 1080980472224153684)) (node (lf 15100813469) (lf 123710025113761) (lf 136352327852152) (lf 16845832346)) (node (lf 1466531) (lf 62129856929895) (lf 12886392872) (lf 1466531)) (node (lf 114362699776136) (lf 2056429) (lf 94565114150956) (lf 114362699776136))))) (node (node (node (node (lf 1138821) (lf 58829979623499) (lf 140754267504860) (lf 1116987273641803820)) (node (lf 10134659219) (lf 66526963769429) (lf 3408255) (lf 1117012567778066522)) (node (lf 2617548835) (lf 9445746397716005191888) (lf 9329000524) (lf 1130517867088445482)) (node (lf 12013838485) (lf 132507192058031) (lf 15435874344) (lf 12013838485))) (node (node (lf 1409359877) (lf 16040845519) (lf 3162407) (lf 1117009268035223636)) (node (lf 14295408787) (lf 1794139) (lf 117657073008680) (lf 1117015860944044108)) (node (lf 1324114368224616482) (lf 129757741859012) (lf 1080983766665396314) (lf 122058139828232)) (node (lf 12953526455) (lf 141303419117745) (lf 136352864600104) (lf 12953526455))) (node (node (lf 17717067785) (lf 6107603027) (lf 3375445) (lf 136354475212896)) (node (lf 14563942551) (lf 6241820749) (lf 13423263879) (lf 8855473100950141190230)) (node (lf 95669055742090) (lf 1108016365720846502) (lf 1008892084880736284) (lf 111063023665226)) (node (lf 565315) (lf 2056371) (lf 1117015860944044072) (lf 565315))) (node (node (lf 1433739) (lf 102762974726248130400518164) (lf 3408241) (lf 1117009268706312276)) (node (lf 120407060603027) (lf 123160269340878) (lf 12886040652) (lf 16845635734)) (node (lf 1450033) (lf 7584194667) (lf 8265096193911231774748) (lf 909828290939273254)) (node (lf 954873085387358340) (lf 2039929) (lf 1080969475228827692) (lf 954873085387358340)))) (node (node (node (lf 1138823) (lf 113263322349706) (lf 17249018049) (lf 16107618416)) (node (lf 10403111059) (lf 136903762043081) (lf 85771235721244) (lf 1117018065336205412)) (node (lf 15235063971) (lf 9445746397715736690848) (lf 1008922874092453972) (lf 6493884492663606050824)) (node (lf 11946721428) (lf 131957436039342) (lf 125357211287592) (lf 11946721428))) (node (node (lf 11074084997) (lf 184724396580940) (lf 3350935) (lf 1638592)) (node (lf 14295408773) (lf 9224371956933029675162) (lf 125353654517800) (lf 1117024657037197388)) (node (lf 1035923583015338118) (lf 129757741613220) (lf 1117015861950873696) (lf 87970997764116)) (node (lf 136902151184567) (lf 9445818464107209818288) (lf 963886874261880872) (lf 136902151184567))) (node (node (lf 1269899) (lf 14295916739) (lf 3359063) (lf 131956831289446)) (node (lf 14563942549) (lf 14832853205) (lf 1573003) (lf 8855473108646722584676)) (node (lf 97318390292645) (lf 8121098343) (lf 136349911810076) (lf 101166211088422)) (node (lf 14161584323) (lf 1126035161941164210) (lf 126450951569448) (lf 14161584323))) (node (node (lf 1695919) (lf 990909030104334484) (lf 3408249) (lf 1117024661869101168)) (node (lf 119857170497674) (lf 193520556802136) (lf 123158188318816) (lf 16846143638)) (node (lf 132504104607889) (lf 7584194605) (lf 9150566931048665137180) (lf 1071957877524906022)) (node (lf 21878325334) (lf 1153058410315055288) (lf 1117002670294368300) (lf 21878325334)))) (node (node (node (lf 1204363) (lf 44535388921925) (lf 1157561459784024256) (lf 125357211959396)) (node (lf 14161240211) (lf 15101272277) (lf 1138728) (lf 136352864600170)) (node (lf 1351717) (lf 15504023779) (lf 1117009265149542484) (lf 828752500516749320)) (node (lf 135802102669479) (lf 7584211025) (lf 13422395432) (lf 135802102669479))) (node (node (lf 13221666949) (lf 132505178595529) (lf 3162443) (lf 1572970)) (node (lf 14429642899) (lf 1810525) (lf 136348502523944) (lf 8855446078252865290324)) (node (lf 2751782949) (lf 843815) (lf 126453166194790) (lf 107762878169156)) (node (lf 2039993) (lf 974931) (lf 1117009263874179112) (lf 2039993))) (node (node (lf 42334217805837) (lf 14430134419) (lf 3408225) (lf 117661167517782)) (node (lf 12416458889) (lf 14832803997) (lf 14362435670) (lf 9150666050922397696102)) (node (lf 1062946280693907596) (lf 7584129065) (lf 954873082634993692) (lf 1071971071261786192)) (node (lf 1613893) (lf 991351) (lf 136347495776296) (lf 1613893))) (node (node (lf 11879456909) (lf 999917878962176150) (lf 3219847) (lf 963886881912307796)) (node (lf 990878240020267148) (lf 123710025212065) (lf 126456723202150) (lf 137999850618918)) (node (lf 1080969475564880016) (lf 16175177901) (lf 94563100622888) (lf 1071975470918910040)) (node (lf 119310502109321) (lf 761917) (lf 1008900880974053420) (lf 119310502109321)))) (node (node (node (lf 1597587) (lf 14027448523) (lf 3211529) (lf 126457260458086)) (node (lf 10537312403) (lf 15101272265) (lf 9060319272) (lf 116555346772044)) (node (lf 15369347237) (lf 15504007331) (lf 1117010364392734806) (lf 8781397851398063046664)) (node (lf 1107986675685277846) (lf 132507192107185) (lf 125357748158504) (lf 1107986675685277846))) (node (node (lf 1368199) (lf 132506252353681) (lf 3178833) (lf 16107765872)) (node (lf 10805764245) (lf 6241869853) (lf 94567328743468) (lf 9150666041026793046100)) (node (lf 3288670245) (lf 1108016365720846502) (lf 1117024658312331376) (lf 101166211055654)) (node (lf 106115221553312) (lf 2023635) (lf 1117010363385823272) (lf 106115221553312))) (node (node (lf 1187979) (lf 48933972254741) (lf 3228009) (lf 116561118134348)) (node (lf 972878685320429716) (lf 122610245099727) (lf 1138794) (lf 138001058430984)) (node (lf 11879702695) (lf 61030076604459) (lf 954848888547278876) (lf 8781442902787499622436)) (node (lf 125908377215173) (lf 16712130743) (lf 100067101474860) (lf 125908377215173))) (node (node (lf 11879587985) (lf 1777753) (lf 3473789) (lf 1117009269243183188)) (node (lf 123708011454621) (lf 123709890961617) (lf 119860190339162) (lf 138002266538058)) (node (lf 1466515) (lf 7584211051) (lf 13423263784) (lf 1466515)) (node (lf 118760746287240) (lf 2056413) (lf 1080958476085723180) (lf 118760746287240))))))
set_option maxRecDepth 524288 in
private def p12669 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x79a02dc07700b505ce0bc806302e5116608181c287ef0fdc140845889030a843bf447f881e06d41f9447d88160fb223dc2530425022604480e888f30f043c4447787ea101a23ac375076511c60e681e6865b0f2c196446b87220aca234c2cf049a09aa231c11f031d117e0d9819088bb0f940cf445b882208e4188445587920ca41938039039e079a125c24b04d5114e0bd818c889b0f9405c819e81ff105407f81c288971e0c1f444458896098a21ec3d707d110ee18d8319004510e60b683b2886f11c41f441ed844208fc038403380660162014c02903da1bbc021408f811e03a2187c29f06130c3c2018308812b025407444358ef61dfc082443184a60b3416d81ee885f04940be818a812f03a43cf809703dd10a60d181e6884301bc121441782f606221ffc41303850fe60b08170805700ac02c43a7874e0e9420341d18072079a0d1c1d1039e0f3a0cdc19b0782068a08cc0ad0231099e1ea826684cb0f54132426387aa098a130c3d504c109461288550856311ec15843bb88d6117a1d7c475086d0e8e22e845a872b1174229439188ba11321afc45d08790d1e234846285f311a421d42b5885e1112159c48107f10ac623c83f8855f11fc1fc42ad88fa0fe2114c03f0f510176026805c80b7013402d412d807e04b2107c053041d04c601f8130825f00fc0974133807e04ca0a5c0510295084e1fa82ae84230fd415841f187ea0aca0f7c3f5055902f601e80bc80b3013402c404b8076012a074c04f01d103b602780ec83d70fd415a414f87b61e320a3c02f0721000600086e08273105c203410785ca0b9c12982b280230044083879b0dd5041e008813901ae041a09cc0110f361b9a083c79b020d049e00f81e88217000436f410780021b6a077c0b5013103ae0848124804b00ec017804a80231b9400086dd01921bf2001c083044201c2000c3f50002014c1088438800300440758001029e1ecc3cd82128003004400080030f3610e4012814701dd000e1dd83c3068e0fd41fd83fd0e0a1bdc19c84390de6120c1d78002808f08e41d9401188ee00443cd802587ea0eec1e284390dce0ba417282f904f1004623b800107ea1bfc00883a30872120c37940118396000437d86f7027210e41fa82e904e207ac2188475083a011a000c1ef07ea0004083814f02be004401287b2820f00041fa802500020fd421c82e904e20b940f783bb078a041c3cd828d04f1041e38286f70dfe1ecc19c81cb021607c437a8435020e04d422a8429024d00461ff83f500210006000843901df01bc03480eb07ea088438582250e021c24077835f003a052c383400183de00040a3c06f00d20fd4077801d02961e6c0758147044a084e37886ed06be1ba20a3c06907ea03bc00f822b042608a2000c0eb0e0a00040a7814680031c1407586f7067200040a3c421044a1c0a000c10b028e1bd43718135000107be1ca816107fe0fd423b81ef0e02004602787a101de004404487a300e107be23b87ad03de10e23d1c07700fe03e2377c7a308390e56111839488ef089c21cc6ef0f361c0a20dc0530f6d0e8e1fd83fd083507be1fa82e905ca09c417581ee872b05841d142fb88ee10e20f7c165071e0e4c1ca833103dd0856029821483df07bc17d82328c9f17441c185d48007000c32747bf807e057c0384487866607b220dc16508351186230847b090e1022385c221044e1c2a108c22504211ef611082e88f77072c0f547ad87860eec0b087ac828f05740a347b980ca05da3dbc21f04211ed619081248f6703ac2108704808b011422147b18352067a3d7c02900851eb61a18392829305841c9410b821605220a3c04d02a2051a3d5c1610751053e02887aa829301440a781488df300fc37c47ab8222058c0a547a982be04b23ccc27d018e09d231bc0bf03850e8e1d1838e81d7137c31b81b307ea0fec37e80eb03851be60af879888e706cc0c440eb81f603aa238c47308e1112623d84488c9b02a40c544278366070a210c6f906be1bfa20dc3b3071d10661118070808b11ac210402580a60842001c37f0c9900060128001008a049c20e8003083210c40f64001884e10a420c841b083a10d40008044886711ac219479b809e1e6a3d3c053043e01c2000c00103d91e96066818a8f4711d421847a187ea1e7e02780ea884b11dc212479b87ea1e6a3cec04f0f37023c0774799821204b23cbc1ab07d91ade01886b68f2b013c0774793822604541e74791817206823c7c17b03151e3620583ea8f1702e413c410d821a008a22cc2ef07aa091422c844b04c51e260db818a8f0f06cc058818a87d30f441f4429387ba0a4c20781b507dd112e239844a890b01fc0b8444f890a113a3c2c16f02d601c23c1c47108e611623c0c009003e079a34ec5a90d420d6434e477f881a0fca087c06900da008a086c10d021e0f3a171c3dd05c51df61d483b302c2089c038477b881e0fca362c3db07e110fe0e781d1030e0f3a14ec29d07e50e4601d807b00950bee2188475087d04660508119004509ee0b0839084ef09ec1df827685eb0bec17a84068d6f00ec03e81f50095120e17e822105c910b6091811d004508ee1fc842d08d211fa11ac235047601c2236c46d090a120a358c3c9077e0d0c19e81650259179e2f386b705061b122f3c285050e1ac2128c1bb0bcd093e12782510045) (ReplayFast.packedGroup 6 0x1fc2052c123014912260bd84888cb70d4c32d447b85b611ea331c37306d6198a353c3e10e111a8635386b905861a82353c2c1058e1a9a1dbc3f503020eda110c22105cd197e16082c30cbd1fd6109862e8f8b017c03381708d8701840358170876f094c1db406580de0192120c45104811ad601c832687f311441fc42d186ea0ca2032c06502e1084e07d8413084d07be0088406821f039c40f87f48197067406581a481cf05ec1db40dd85a2039a05bc0b701b9039e12d80e7021e1f140f8410f85a207bc109820f01ce043a359c6b30d861ad2412c3530bd909061d982410755029621688190149208e1f18181079d208608f87c2814b02940c5481f87ca1c2240ec32907960c6418d818f10370294011481982fa05fc011440d87a210320c0c1811031090611182409033060c011481782ca04ba1f4c3d707d11ea63d4818f02fa008a40ac1e706320ca2409c3e504ae060c1e7479187ca1e42408c0a9032103f607e83088117022c04683ce90130f6c1a1476390121d8c09e8720901f1f342d2869106a61a620f7c2d103dd203625583530a55202e24c835309ed202609d81430e391bee1e882830df5201e1ac83550b4920161ac859288b70a7c22d480380ca0ba2400c80105760af435048018d6a0b1c35146b3848e092435947ff88261e140e247fd87c20f3c3e5c31d0f950c7e18f80228f1b0a8c3c647fb88161e5e1ef879687730a3c1f8436187720d823fcc16507611fde054818e8feb095421642e1844e0b823f9c1b30c991fc612a83ce8fdf02cc091818e88ff0a8c23f47ed83620fc23f5c1e306551f8e08483428f8b089410746c5862e1f8a34fc16502591a2618b832a8d0b0dd43e1468186ea0cba301c68106e60da430146818d3e0dac2f8467b81721f12005c00b0042079a241c317090519de33d86850cee19fa33dc67b0d120a0c3404363862a0df41b146ab80de01940ba41cd839a083a15cc207057117f62fe836906d60d9c2ff46078c0e0da41b586008c0f181c1b986ac8c0b0a8c36241d383a60c9a2fec5fd0d560dcc30245fd86da0dbc2fe47e982be0eaa18fc3e3063e0f3a3f3c3750f5915ce3f38565058615ca3f3c2cb058a1a9a352c29904d515c62b882c3058a158a2a3c2cb0a8d15c635282cb0ae11b0e12286c28f57091c1a3456b84720c3a1f9c2a307e511ae3d583b2829305241d9434787aa11aa157c2af068e15aa34dc7c306820eb43e786f88ad70c541c183608acf08e41d4456180ae0acc1af821a8abf15842b5855f0586159a2b5c2c505961a6a2b0c2c705820b242b042f38ad60b2c350426785e6099a3f2c21f041d1f8e1f0833c82bb07ec0188200829705740a547d781721f5a13ac3c9077a09d21c8c3170fc109961c882648fc30f6c19e4677850a19da384c257079d1b9e0d6819a8d0b0a1c1408684881b0f5c37342f985960be2082c07f02090ae61bf82b8808f104402343a387ba0e8a0dcc1b90e110a76206829c8fbf02a41ca47dd845a0bb23edc295060d1f66084812c8faf0a4413b41bd82be04ca082c1bd02091f5608481308fa70f340d047d185a609aa041c08300fe0c223e7c3e3062e0cf23e6c7cd069e0d6c2d047cd8b4e0d4434940738d1e0d6c2cf402b80e600aa3e5c31f004508260e4821704111f26205838b836e0fb21c4c38900de0e2a284c15f025d11b6204850d050a1422204c28705061462078c0f100b10bce224845705e50fa6204846d07d1098622482608f8f00f40704305860a0bfc20347c587ca06923e1c31706510d161e483bd04f10d061a283bd06811ece1f087b28f83072c104474b86ea0c9a0d7c3df035e1c2a0e3c24504c100a60e3802885cb06dc3e082e5007a1d2a172c06d007a0b9c17283dd04a609e23e0c1b70546131c01f803d03350cb61bc811f065a06223dbc379065d1ece01f8461862e0d0a07cc2d101f11146032806307250ec63c9812c875b0eb420083b087730d1c22843b787ca0f3a1cac1a90f1d0ae61b382b907720edc230836085730d9c1ca82b885f306ec17c47ad862e0c9a238c329064e00e423842f986e6015c15782f904391ea60bf80a7031d0ae615c82a88f47076c0f18022824f0024093479b852e11a23c1c53b06a212e23bcc3db0e17103c1f644df8de6138424b86ed09bd1c26207829b07dd137e1ab84da85c706cc207870907da01a403383dd07b60e8c17184dd09be0e4c1c187788e1306cc20784588e0f104c0e0470586520f2c0c446e38366103c371470387b60fb2380c01902590e8e0348053009e0efc17381ea85df0e8c17745038596140a37fc4150366116237ec3cb024a062237dc2c70dcd1bde1ba8406859f0dcc16744c1897e0da426046ed809a01441bc86ec8deb0d6c24b46f3809a01440b686f085130f8413c424b85a60a2412546e7886e0ab2283c06900a6013c37382e704210b3e1b58506849b014c02782cf049a07c2378c37702ad1bb608f81588dd70f2c0c744b586b20d5425a46e9828e0712373c053009e1b9612981f08dc703ec0e146e180ce017c0ba4445888a0ab2235c46b04c11b7e0b18111025d08a636e810904520f8c0bd818b017e067a36ec15f0db7042409743a387460aca07bc2d101ed154601c802289130c74241c3e3079d0ed60328063071d0e561ca848908a20d1c1bf8361076a10220bcc2890516)) (q (ReplayFast.packedGroup 6 0x2a4072439f87420e7c20344898376178a18fc17b09120c7a253c11f0f51128e40c8011079d0136026871f02821d7224dc2a307be0fc221cc41306ee10e224bc819031d124e375832a891f0c5c3f5448d897e14620c6c17b035202b40c644178352105a23ec31d067911ee0bd867a88bb05ec28c81a70382070c114819c87db0b242ac43dd880207021c6c16d0381089601f822486cf06ec1b9856086c70d9c1b1425d80c604b2112c10906c108560c28360837b14640de420b844a0aac10a41a3880a0eca049c03f03320f3c0d18093049e09720e4c1c904150d860d1855085e3089c1c742cf873608ca159c63b04cb18c41438614849b060422e4231842e08c209bc24d027a04dc38b424d8eb6050438e405f80be1c3c09d870c80bf04f40a1872a809b04dc09e871880330b041628544801f0064258800f003212c438a4019827e050409b871a801f04ec3894007899e017c37984bb00be001c26187df092602c423e848f0032013400783d1049a0dac26e848d0fce134c0eb82070ac1093602f86f3000e130c3ef8493016211f4247809b0032013400783d10a2214dc12387e7059e0acc0eb82648033003c1a98496800f003c26d83590936001c00c84b480bf138437a800e809b013412683dd009a0934254804d049a003c1ac83530a4613fc4188524809b0d8402686ed0719013602f806707da0134247817105e1013605487df009a132a178c3ed059e003c178804f09da13a4273847b01ee13aa229c1a908a50bc61f682f10806141c27642f187da13c41b0847d059e003c178822b0766101426c83d100a6013c37284af05dd0bc61e882b108ae0bc21f6c4c30fbe123c249809b059e003c3ef84d5089a0fb426b4361801e0d8437a84fa86c30d8437685fd001e130c24987df01361134253848f07da144c1ad84a287db0f441228283088a0b241f6448f891e1232253c00f0a3a0d6c25344b58986137c25c40f787b21bea026c04d009e03da257c4af05060a1c28d44af8a160a1428744938a52130a1c6c00f0de60e32247c1bb099e137c25d447d88fa0b24281447d89260fb6163848e87bb003c293835b09510e8e14a87d0859f0b3c260438d89ea0d6424d4361801e0d84257835b0a690d8625a800e8553081c1b4836105510b8e0db83b8832f0fd4166840682ef0f041e5833c80a3013402886f0801f0e3427182e3001e065c1ef806700be0134028847d035605dc2f983ec832f065c00783df05c601a4033805f000e00640b8817b08fa06ac0c48501024a04bc1c787ce860b0c141d9419785c6126a007c1b7001e01a402f8067032e0b8c27c83ed07ba0e8c174849b027a1db227cc06700be102c0bb8501093512c609e814302821d621c6c4c30a7e12c426185390a6606bc0348067071a0064033812f09f20ccc19b871e896312c426187cf0a7614fe3fd84e28a7701a4033838e8a731e0c29f43a380a6013c1df83a303e30b340f8453387be017c003804b05461fb225cc1250a3112c626185f5097214cc29d87fb0a720d5c25844b98986136c1a68349097206bc1ef847d09f517d627184c307b601a4033805f009a001c0288019035e06ac1f6840108160e3c0bb87e102ae1bf22f9c40102ad01de1b482cb056101660ac807700b10cfe3df833e8a3f1bbc3dd446d88da147a2f8c23d076511de23b81bd0755044e08981888bd705f40c445df82e6174e1bc88208ba30de419445cd903e008a2e5c3e50f15020618380810615172619b83330ee115de2e485770b9a17641a485d28b93177c2e885cb069e17222e8c34b06aa17422efc35306b20d6c36745778aee1b4c1a886d08aef0d341ab86d6832f1c040384133826604bc0cb879281db0a9c076452f852e0c2a0b1c21f039904460888163025914b607584bf82f6069c01a818a897b05843dc827a88ef059409943b987ba0ee21f9c819004602840c5408d811a177a147c40b07e50236296860103560f7c23e85ff082e15dc04683510bf502361f18577051e17cc04685ff08fa18041ac85f90bd61f9c1ba81d703be17c428682b705820aec2fb85f5082211da23ec1ab08f902361f1817b097a12fc1ad83570c0217e42f581ab023a0fb420083fb0f5a120c3c7808d0f450a3e1f1852d0c0206ac1f8828f0bd514b62bb835306b617ec29685fe889b05ec226452d83520f8c0bd84bd097e0d642fc85eb0fce1a140ed842d016a067a295c0b1053209b2294c1a70f1d14660d38416889b06a4226450d850614b421e450180821d8a277c2e509f912ae01f803d0dcd124616082c509210b5e16187dc81570b5c05586a488ff077c3a54409895613bc204852f08fe1402204c409101914161bb841302da0eaa204c52b0a020d6441985290a1a1ecc18b874b081214640eb8505087a0b1c296c46f0892071a295c52d0a560d5c294452b8a56202441a852e90130c5c01f8808906b0d6c296452b8a5a0d44295483386b60d64296852910630dd40ef87ac8a2b09c42368515050214ba23dc2cd08f5046e1bc811a905f00bc086482d85220802357c03703cd1ab605e817f031510660408418829305241d4436d8d5e1b641b686ac8d5f0d9c1b486ae905702ec0d0481f8302207a414c3bf07820262413c31903ba0c9a40ac815065d1fc61f282788e130f2c1de819e82370c6c08d832883ab09540ea46b987ca) (q (ReplayFast.packedGroup 6 0x45c0a684370855001607581b301e600fc24583d1002a001400984ad06aa12cc0b68495024a06ec1b8845f0136111200ac03f093a03ac0d9803f002a12dc09e8409045603cc055801909420a1c01e8291094a0f6422582ec807b00f401d81ff01c2075c04d8266827b05dc0364015807601b400a829f0401005601d806d040203ac0d9806d052200fc252806d027a075c13f8409007e03ac0798299003212840a7844908ae005424f819905ae12ca0ccc41308e9005600a800503d104f6036803b03f9049e1e681f280db127401fc03f01d612ac263403f824e0a440bb806d05ce03ac0d9803f00761db409e8726824f03ac0d980ab02ee06c40cc8127099a05dc07581b3015606c40cc812708120a1c26441b181d606cc01f803b0ed604f439241998a2a11b2093c0eb007e00f40d684bb024d05de0bb81b301d505de14f80e281e703ac01e803b01f603ca0abc2a101c703ac01e803b0206038a0a7c515038d049e01e82910fe102ae14c80b1015503ce05480da81d7126409384f7007e03cc075803b0ec61b0c2e9835909e504b619c8760824f0cc440580f282230b4c3ed40f389ca13f4075829d09dd03c6058879a81d706a426240df8b4e1a4c1a6868e81930f2c1e083c7079a0d0c3fc8176812702c40d9878f0156130c04940ab80761f1a049c0b108be1e1c1e6826d007206cc0bf83c10372024c055802303ba032403940d9807210ba064c039071a049205cc787079a02c405c826f080a0f2c1938787079a02e429583c10372034c32040b9836602c43c784c30f0e0f040dc845f02fe0f1c1e68093007203240ec8641036602c422f80930f1e1e1c1e683c7078205fc2618039017203240ec811f01a7160c1ac863c817302c422f803903661e3c2618787078205fc1e383cd012602e406481d903ba18f2064c02301ba00f4268829901c102e6058845f012600e43da40ab83c20fcc0ec80f0812705f43c3408b811609a408640918636042419440738122201c039868c81231a6403983570b4d00ae084802f005609740258063024e1b6a037c1990172027c049404187ca09e41a283c5079a0102028c3d307aa1aea020c6b90b9900ae084802f007600ac06080c90396062c048817b025a130c1f9816508fa02f2015c1090056010428487d5102e06c403780cd01a21d340df80510e8101be02083950fa901461cc866d059e19ba020c0d30082035c06681770315010602080a901121cca020c10900de014401d80ab0df200bc096806701e2034c015804101be12fc39a872f0e7a1cdc1cc825f0c49034e0b2833b039a1f62055c10901a60364075402b821200ac0fc80d301b202ac075c18b072a1a7c0bb40ab8212142440b83ac8057042412c80510df204b40b2802a80a30f8c0e6402b80de09643f3823302ee02ac01780eb0a0a0ddc084814f0472010401d805101e603c408881570056193415984be84b301bc084802f0a121f5436f81a90fbe1c24015874b0de203aa119c06f03f507360bd87b083971f540608394813f0fd404f40f1849e14aa04fc3cf04b609640114099850e16d2037c00703ee1adc01781090076134c04c85090faa04bc40b83ad036201bc2bb8011039a0c8c0ed832503be1e8c40981810512035c066819f09aa20a407884db0e920eb4179809f05d61e7c15382330886110421982fb0e8e072c3e0848704321ca2144c1090076001c04c87d503621adc40b8509075a15dc3d184d301420a22167c3530b250a260fb84ce82730a0c14385b881330264093c3e309a60e540c387b081e70f8c084833d063a0e8204cc007005e042401d812d02ca02643e587e1024d02660798109025a05942698098824f0424096816502ee03cc05586f9021203f435b812d02ca0eb424d84d681fb06cc0df40ab81ae1e9204cc17700761ac40fb80a10132049c05584690f3d03ce26981f7021200ec358812d02ca01bc37c80070f461364079873b01ae1d22079c39103be0c8435b83ad03ee0a2419884dd01e60bac07e8745073604e207ec2eb072e03f409cc2cf08860eec1ae82830c4903f639a80d70e8103ce1d682e705e60e6c3a1409f813e01d441482e901fa0bcc24d80f301f604e226ec289075a18a426dc39b072e1d1226cc0a109a9134e08480c109a5135626a86b702120e5409687d502ca05dc0c580d70e71135e33588050cdd135608484d381921e3c0c5812d0faa05940bb44cf8352037a18ac2bd062a0df415442c38586151a179c5e70d9a1b2414086be84bb0974025412185960b1c2ab40f985e60b24163856481eb03d407c879c80f30de4090811b0f45009603c80248997156c1a985408243048419344c18b1a0d6432c412188760484197424d80ce093225fc71101921cea24dc49b0ea60e643ab449b87360e5c3aa41f3878209e2057c1f30689028e05180af004501d600e80748393085c0e441e1853207820d8c1b1093511f61f0847c81bb00ec417407580120372019c075006503c603a80f0821b00d408644bb877e1f4a25cc23706ea0e1434d416f882605bc1ba85f0896b0f6c1c884610f8605943ec41e1815e078413642f1862e118419e816505e112c61ea8444855b06ec15644a9844e05221c6c41307190e061c086d707061b621c0c37f07021b521d0c1a907e602b43c7423b8376015c165823b0299043e0bd810e81cb) (ReplayFast.packedGroup 6 0x23c20b805706b60d4c35e81a907ae0d4c1ad80c3023e01dc3b180ab02e61b1c29482450136098c223844f04e502ae091811d02f6001c1f281a10176096c1fe826880af030c20b8021000a01dc0038057000a105c3ef81a90186047c047802100ee02ac0cd8327072a0d9420080bf03860894074834f0b21032e06585d481d3171412a85b481970d3c2e740ab87960ef406581fe811f001420b802100ee030c0038057000a023c01081fd00ed029e097815f02a9023e0028021011e105a051c0a306b60d4c35e82c10d95023e084808e8147028c1a785c3058216ca051c5c5058216d2047c12f00c6108203bc3e70f9a16941a9869080cb04e412740058186001403281db000e064c20b40658186019418b832b07c60982032c06503fa0016010800508020f8c22e858d06b61972002c0c30f860c5c19383e7089a1f7c00240658186017c0108243076a1f3a02fc2230f9d015e0ed81928043030c003802100ae01e400f80aa80af030c1ba802100be03bc0098047082208e4235805708a205c202fc0c306ea099c010405d8516080202bc0c306ea008424685290a3204740508268804303bc0618375000e0084169882700ba015c08d80a303d1015e077841101860dd402b83a906f611ac1d980070042209c16980a7090a0c4413f83e880bb00240f2805d04b9015e07780c30fea08ac1ba8021104e0b4c003805700be075c19383c90636028c137405f87a2132c02f82f9104a15d202fc59706a619ca02ec827000e0c9c1e483c3077a043202bc375104e001c1f187e70d0a0c5c01c8343025201ac0e5403f856201dc1b5808c80430084061811f0042030c1ba8037865e0ca440a83cb006e118a010c0c3027a0c643a58021001a0dd423887f500ba03bc208818d04da007c01f845507a2019423a86b70dfe03a411281f1030a0d4c02f85ed0ce6015c2ad4065818604f418c874b03ae00841ba847101de10443fa818d04da00fc22a83d10352066c37f8065029208ac047822503e206141a985ed0ce60be42ad413d818604f40e386af0646114a0e3c0c301de063409e81c7000e096434041c786ea104418d826d077a0f2c0d2418d800e1f9c3428039031a007c0e78011038d063618b813c815f02bc1d640ef818606340774269800e0a120c6c375000e06a40c68123023a09a43a581db02d906360d48329031a09a2142c11902ee0c9a136c12f102e1fa2134c0070e1202d40bb42678f5a076c342800703250986015846083a310f4206846f04c2180a09ec3750e96074419440ef81de04f432d858c814f146429480a7012504f607780c3027a06b420986370a5104f60d68519023a04f40cd425f81720a920c2c5970b42168c0c2859c84bb001c197832903ca05da043c087031d096e0498319021d096605a8092832704740f6413d902e1b7409e41338636028a095c15f026503be1f380c30fea0dd43f38685089a001601c831707c6001c002882706860534094812b004601ac05187a101dd001601c831707c6001c00581e708aa0a9433b846100560004241843f000a064c070418586d2081c15740c381860614119c23306960d642c3423d850e16ca119c66906a6163a112c54d03761782092c021001a04920cec10308b5061611981ad08260e340d385190a5205d60e1852d017e066a01dc03b030a167a09ec41307ba0eaa061c2250466030c0d68007033a088c1c381750279067611980c30a0a0f8c0ce422587c6030c1198439033b05ec0d385190a5a06720e6c385067904462088110825701ac0c040c3846613040d4817b07c6001c0e6819d025608f4061802b0182114a061c1a9021602d40bd800703fa080411280c308a508f611b823d00e1095616083d105dd093e2d782850b6109360c580c3033d068e2cd82830b31020e208840505fe0ea2040c411010608fc0d18080821b0434137423b870a0d02119c23306b20d542c440418176010211ac373047501b6166806d062108ce324835b0b09076605a80e0815705ec1ca81a901560622090c25503b100fe01f8120842b08b417c41f98c4618741ac857e8243048433840ff836603fa01ec03d0aae0b2415f867881b306a406c418586a61a2a06cc0b10f1d01be0c280d8800b0014037408b800a022a020c0050081027e002809e821b001408640a3800a028a03cc00500f107ce002824c83db00141d041e9800a129a0f0c005092d077600287ca83b300143fe41cb800a128a0e3c005063d06e600287a6836300141b04199800a08520c0c005104505de002843a82eb001420c416d800a0fca0b3c0051039055e00283b6814b0014052410f800a043a0a7c005103105360028180827b00143ff4119800a1e8a079c00503d9000e002800281d700143c240e3800a1df2055c0050231024e002842c80e30014038406d800a08d2011c005004501ae002824e80c30f641418436807f0b241638554807b0aec1f6403b86b20d2c2d04015800a02cc40d40138822159a002c0eb000a06d4002815705ca001601f84b701d606cc002809301c6102401f84a1050e01b40758093036603cc0718409092200ec100822b0079001600a803f01d601ac030827f036603cc036817701560a44204849109421294245824507b2001400981750033047c1bc8704802703ac00a8167007e05b41ba8495093e1c140dd837300ae)))) (q (q (ReplayFast.packedGroup 6 0x18ea054c1310faa17aa03fc62700fe18aa03ec11d00f901fe140862c80cb01942e385bf050216da03ec17700fd01ce0b4823480b707ec0ff821f00b500b601685e880b701f4121405980b2055202bc29b04d6100c1f7402d8376154a006c4af0a2e14c41408520800306cc000800d005e012c01280ca801b00b4000c00d0fbe0002006c00101f606cc0df84c3000206cc0398057001a02a440880db00b603d2039c0010fe60f040d9870b03f1000637f81b302160002035c4890a9d0006035844d000101ae00082930166203c0d980c300d602cc00081f9062e023c01a8187023a047c370803a80d702cc0d98073032201ac0d98073018703240c540738166033c0d9807300d71f543b1806a80e706cc0008189079a0f0403987050802030c0e240cf8366000405080ad014e061c26183e103ba1f8c01d40c3819e02fc13c40b380020a4c209800101660f9422e40b38186104c0d981c30172000406982df0165034e069818b079a0f043cc40d3817e033c13b40c38366130c04640b385b21bdc0fc406b8b4e16841a785a480771a9c09080228003000405481b3007600040c8814701f606fa01dc0010dc600ec00080ff04bd00ee00081b301f60392000c0b90001000e19b83330edd000605981b3000200b40d984130185000605980010366062428c83cb05a20f043e480c90075000605980010366104c0c583c10f92109c08182a501a900060d980b30826028406c81010206033c05f84350cee00040e08229033601ac26180eb01a6000c01d83750dee024c22a80e305b208340f54003816606cc0cd84c3082607040b5806b074a06e400183a705b207ac22a81f881a7104c0d981c10336130c06940d983660ffc05940d58f1e0352059c07701661a542d1835b0d2d035635680e081670014059402d832200b4066804b019701ec07e40c3804a1ba2060c5ad040e1702059c6ff036601dc33b82a50d320dfc3bb8775044e0b9a055c3370edd01de20781b30ef61c2c1e080770315025612283f7096101ae04a806a813f047c04f40a5823e1bb4196818903b6078c0a740a382b2052c0ad409f8dda0de419483cb0fde059a01dc03b01bd01d600f807480a30f44028409785960d9a044c2bd0551015e052805680f306cc00c402182761dca002c02106b600142bd402180420014307405b82a6016a02fc6c500c20594111838e807f001c01f40218042017c003803f0042032c036c1b3071900fe03c811f010202840c74021804201b402f8007010200fc3f98635000a0d4c2be4081879605f40bf807f82321d2a036c03f0042084c119402180be00fc0108411047201fc23a8375002601b41fc407f819600fc010805f00db104411c819d0206101418784a900250086010805f018611fc0ef83c90a5500861f3806d000a0acc03682250abe0082036c05f018606cc1ba80070e0a048c08e80ab04d101ae044818a80af06240c880b3029d005600a814f031500fe01f80050c1100fe109803e808f03ec213403f807e017c023883100da0a540354047807e0adc023855f0822004437b4047807e0f9c02b8359008d01b62b88359058616ac1628542808f011c34e82cb0ad1011e16482c70ac500fe060822501aa030400280070146017c25c883106ea00fc1bd838701b201c4208804700fe008413f808100da0ba2010c021081900fe06a80c1000a028c02f84b90fce076c107868503ae20c41ba8013013e0b9c20180970422099401f40d9800a09941f4403f87a210340e8843d0c06091c122846f0d8200fc2b640d58182032a035c0b100d5032e002857d06b2185a060c1b30196001400380c10df2034e11d80ea819706cc38340c3800a15ec1ac860c81830014053406b88d208e408883a304960ba41df83c90399015e03582c900ad01861f0846080bf017c03040ab803e05b2030c0050afe0d4c30f405f8c5e02e4030805e814f03240c440a38d0a04743f38007062e0f840648011079e095c0d8409f87561be41a0406180c2174c0694099836605b2030c0050fea026431085dd06d6018204cc0d307c21a143f38039000a0324008842880c30f4430c85dd0c36152c16480610559023e0648472811b104c07581c080ef033c06a81c2807b1b7c05340218cc602341b485e4800b0364010803d00ee0014061841703521f7c14f811f089a027c1b2808f01320d6c1a986bd04a21b1c07b86a881330e2404c80a30eed027e01e80c3082e048c08e802100ee001c134801f03d9017e31f835b0b0500f606183e302f6001401081a9007a1004202818b0f9e11841788165071e017c18680cf060d00f60618417024604740d483e3000a00f414f826904c202840ec403d81860c5c19381d707c6105c08e817b000e048c04f87df0ba61134055835b007a16642ba85410b3a068c1b781bb0f5502ae0618021089a0c5c19381d707c6105c08e817b000e048c04f87df007a19f428686828147032c1bf864e813302641a785b3050616ea04cc5b5050616f2047c401035a1162035c5a90596151202bc2c70a8500160d4878f082e001401580c103350016010800500ee030c02b827f00d6077c0ff406b80d6023c1a7823d0b85023e04c85c480d70d6c1a986cb050e1af202bc021000a01dc061800700ae077c047811d024601ac295408f800e0cac24983190265015e00280210146) (q (ReplayFast.packedGroup 6 0x1f0a012c12300f9006e00d8633035e182a00dc0050c8d00460db805680170dd425a400786ea032c003829705420a34014837500160ef41938011000a200435981d704fe1fd401b802d0c0e009a008c0290001002e003829700520dd401a83270f02009401881e700360ca40058011033100961ba8035000e0a5c014832908aa0a34017802500220f3c0c380db06ea0c9c3c0817b017900d601480070786000414b8375062e104401b8305080e0fe404140318d6a0ca2003c0eb000a0dd4018832703ae1044003802506160b4c01482d5061208ac01b867f0aba19d42f783d505f100c601280290822001c1ba83bd06360fac18b827501d20c4c18480e104da001432886870d2e19d410385c906f60222017c029000e00941ba8411005e0ca434083c307960ef4018842905a614ba017c02906ea10440a3802f076608fc0254029800e00942b54027868e199a003c027000e0dd420888030f7a038a013c3750822001c01382dd02920dd400882f4804f0b741ba8411062e0f8401380f3070e00a41d5402787c21f9c18b868506ea104407183b300f6004402e80270496209c045402780720c5c0f384550016039c01d402586ea1044012830103dd00961ba8411004a0bf417b83b3075200441cf4025804e0092015c3bd0715009e1ba8411060607ba009c1350259003e007811d002604640ff402387be0fc40bd83df049900760548014802f003c009810b000e00d2007c013002e1a04168868506ea078c00e8023001e04dc06980bb0159003e011801d002e0b4418d86850d02004c013800f102e06540574027803a0b8c00280170d0a194416883c30792004c095802700ce01a429e839307060132013c0170d0a0b441e483c30256008c34081e3077a0f2c0bb80bb0349008e00b82d1077a0f2c1e4868103c60dd4011816f0826130c0138177046e038c043827c804f008c009801d002e0b4418d86850262003c261816b02de01c2011c013003a005c168831b0d0a04c400781370d02078c0ed802307961fdc148803f0f8a05dc0508105016d008e11c81790401007600282e30b15005e00282e30046005c00e8594802f0b8c0028023004e194400b85790b5a001c0eb81e303be076c2db83d5005600f42a485d9012e081421882150b8d00f6002807502ee055c2c0402b8b5a175c2ec85c1048e0c52013c2e3000a008c2eb85ad0bb2001c00983e10d8a1a2424787c3062e01840b281db07fa009c12985c100be0ae402e85c68047008c009805f1059009e0c083b08047008c17180268047004c0158389004500ae00b801302e61aac13d81bd0099008e0118143027e1c62011c72302821d7a00bc2e3000a004c08d87b70ba20de40eb81e303be0c5c328803d002e008c04f8058804701541b6814502a2003c2eb85d90b5a16dc1b182c708ca0d7c10d821d040a030411684310b8d005e1bc811b0145004e0038013002e008c0f181db01a20782011c013002e0344249401d86560f2c239401785c6001401180610ca2005400b83890039008e00980490522008c0fa802b0082029a015c0130092008c08980d50261008e19586890636008c098401780261a0416881e303ee0f2c1a28007010e05da009c02b00c2004c00b806700d20e4a00bc045002e00bc03e4013808a005c017807d008a0a441ba8013009e0ea435b874b0792172c261404f80d2014c02783fb0806041c3eb84c2808b00ac02d804503b6005c0494045808a00ac02dc47b098501161488017005e05dc1938401080a011404981d500b6106c16d8277018a0c2a022c29103f5010e0028650806706cc019401d866a02aa00bc01f002e0074017809905c602ca019c01f002e00740b6402980c6058419f4027800a0e0200ac0150e7e1d4407e876701ee1cc4062871d004e03ea00ac2710eda031c08180f50ed61cfc3a88015018a1c7407b8731004e09c402280430502107c2128029017a021404e40298e7e1d4400a80c7018a1c7407b8731004e010c20e83af0eda09c40148765016a00cc07e876704321d3c07687c0818f1db400a87510e7e0bac17e8769020201163a880fd0ece03dc3988027008a010c3b28423056a08bc10c803380661cb200ac7510e7e031c06f827101ee00540048109019d0056138873f021202f400e8017003e0052084c0f70f1d040e1108768805303f43b387af083a108c01483af056a0724104823106fa0a9c170876e81eb03d43a840fd81fa1d3a080c0c50e3903f63b682ab0416007c3ca40fb8a3e010a06fc73f018a1d42022c7af008a037a07bc73f017e1d4207ac0c70e7d0246048869e81b3036400286a10dc6157a077c1b50ef1036632f80d90cc1039608f85d0806f047c01b4025804a035e000862e804b08040028309019a009406b818b02060f043c6863a804b009406680d7032100ee00d80c90075015e05880e500ad03ae0db877e81d3000432b40e5879a1e22070c7e502c6074a06fc217045d00d63c78035023a008c08740d583c6076c06f811880470c641f2814d01aa008a06fc0bb01be07cc09740df87ca037a020c061025207ec0ae80410231037e0c1882a81b30b1c332406f830e01ba044c2490111035605d819e81a71c2419440cf817a0382065c411032d02b608a817700ce04ba050c0a1015a008a061c0c30ade0af42b240c385960afc35140b3800a) (ReplayFast.packedGroup 4 0x48c0b6400d806e018402f8007007e00dc059806100be0034028841301b201b402c82ef008e014a006c0070012015a003c0b300da001c059800100da0024294809b003e0164022804b001a013c0244009816600040048291005a003c00b84c2805b02cc0008291005a117c2398127017e0ffa016c0b300da00b42618001052200240928063079a0f1c1e0806f01ba080c05980670001018e059806d005a130c000806300cf08dc0464063816600040c5829107fe03340598201000101860d980b280bf1bfc059405d86ae001202dc34d0085016601d83690079015628c808e8053000c014404f85820252026c055009e03c40264005800a192a02bc00500fd015600280c280a70014035404f800a03e2026c0050ae5012e0028530809300142904045800a145a020c0050b8d00fe002862c807b0014329403b800a190a01cc0050bc500de0028654806b00143084033800a1912018c0050a9d00be002858a805700142df4025800a16da00fc11d03da002e00f80250249001e28c8529082605d2001c0770ff6001c015840b06ea002c23b83f9036e000c31a400788160dd41d587970016001c0db828f048100ae205802b01c9004600880b108f100260048032803b06dc00e402d82f614640d3852d0f2100a607785de804706ac011402784c2))) (q (ReplayFast.packedGroup 3 0x1c390400581ae000400286050c6900262408000800f05a431c40058c2e0d342be4001816602e405980070036105402380b30002001401c802f007600cc1ea803100e60d4408b80550085001e000803d06fe00cc1ea8009000a0164175800708ce0ac40058052800f001401c8001005e05a402c80070739002e3ef80348013013405980ff01b100160178001000a174c02e40058086002400283490001002603c80b2800f006c116803a800300dc02c806100be0024003819101360004012804100ca013c01540018166000428c84c30312020400280c900b5001e01b806100be02cc000806d000e130c005800d023a) (q (ReplayFast.packedGroup 2 0x2400183db0e0600a418b84010ec6024419e4003800200240038005000615f431a800b02e612f408f80130039002e2be800901521d8a004c001002218c400280030afa002430a80d7014a0ee400582a302e6184c054828100420052005c00107b61c0c2008026800f001400c8001000a000c2be81730bb6) (ReplayFast.packedGroup 0 0x206dc00080770002008c000857d000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12669 : (runProg 6 (evenMask 217) (s12669,get4 s12669 0) p12669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  intro h8 h15 h28 h31 h35 h36 h52 h63 h64 h76 h84 h90 h93 h94 h99 h102 h117 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u12 := (R u76 Z546 76)
  have u79 := (R u15 Z705 15)
  have u16 := (R u31 (R u15 (R u7 Z713 7) 15) 31)
  have u13 := (R u31 (R u15 (R u7 Z719 7) 15) 31)
  have u11 := (R u31 (R u15 (R u7 Z722 7) 15) 31)
  have u47 := (R u31 (R u15 (R u7 Z725 7) 15) 31)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u15 Z1563 15) 31) 63)
  have u29 := (R u63 (R u31 (R u15 Z1569 15) 31) 63)
  have u27 := (R u63 (R u31 (R u15 Z1572 15) 31) 63)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s12669 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z1869 u99 99) u116 116),(R u126 Z3201 126),(R Z5266 u102 102)⟩,⟨(R u71 Z369 71),Z2243,Z3878,(R Z5673 u36 36)⟩,⟨(R u76 Z801 76),Z2493,(R Z4486 u36 36),(R Z6276 u13 13)⟩,⟨(R u121 Z1276 121),(R u63 Z2830 63),(R (R Z5100 u27 27) u84 84),(R u121 Z1276 121)⟩⟩,⟨⟨(R u65 Z33 65),(R u71 Z2012 71),Z3353,(R (R (R Z5450 u27 27) u36 36) u117 117)⟩,⟨(R u90 (R u76 Z469 76) 90),(R u76 Z2287 76),(R Z4150 u84 84),(R Z5715 u102 102)⟩,⟨Z909,Z2560,Z4616,(R Z6829 u28 28)⟩,⟨Z1391,Z2913,(R (R Z5133 u36 36) u84 84),Z1391⟩⟩,⟨⟨Z141,(R Z2078 u102 102),Z3690,(R (R (R Z5530 u29 29) u36 36) u93 93)⟩,⟨(R u76 Z574 76),(R u62 Z2360 62),(R Z4240 u117 117),(R Z5792 u117 117)⟩,⟨(R u52 Z986 52),(R (R Z2662 u99 99) u116 116),(R (R Z4909 u36 36) u84 84),(R (R Z7238 u11 11) u28 28)⟩,⟨(R (R Z1654 u94 94) u95 95),(R u121 Z2957 121),(R Z5170 u84 84),(R (R Z1654 u94 94) u95 95)⟩⟩,⟨⟨(R u71 Z319 71),Z2157,Z3803,(R (R Z5601 u32 32) u102 102)⟩,⟨(R u76 Z596 76),(R Z2449 u79 79),(R (R Z4412 u29 29) u93 93),Z6016⟩,⟨(R u71 Z1165 71),(R Z2740 u61 61),(R Z5005 u102 102),(R Z7530 u28 28)⟩,⟨Z1753,(R u121 Z3058 121),(R (R (R Z5222 u29 29) u32 32) u93 93),Z1753⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1893 u5 5) u39 39),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R (R (R Z5418 u27 27) u29 29) u32 32) u93 93)⟩,⟨(R u65 Z418 65),Z2269,Z3885,(R Z5691 u36 36)⟩,⟨(R u65 Z840 65),Z2502,Z4554,Z6656⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z2872 u117 117) u127 127),(R (R (R Z5112 u29 29) u84 84) u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩⟩,⟨⟨(R u1 Z39 1),(R Z2024 u99 99),Z3505,(R Z5478 u27 27)⟩,⟨(R u90 (R u76 Z478 76) 90),(R (R Z2316 u47 47) u61 61),(R Z4160 u84 84),(R Z5744 u102 102)⟩,⟨Z958,(R (R Z2608 u116 116) u122 122),Z4650,(R Z6916 u11 11)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z2925 u116 116),(R (R Z5138 u84 84) u102 102),(R u90 (R u76 Z1423 76) 90)⟩⟩,⟨⟨(R u76 Z182 76),(R u57 Z2095 57),Z3708,(R (R Z5574 u29 29) u93 93)⟩,⟨(R u76 Z580 76),(R u62 Z2367 62),(R Z4330 u27 27),Z5814⟩,⟨(R (R Z1074 u93 93) u117 117),(R u52 Z2667 52),(R Z4919 u84 84),(R (R Z7253 u11 11) u28 28)⟩,⟨(R u1 Z1666 1),(R u121 Z2961 121),(R Z5178 u84 84),(R u1 Z1666 1)⟩⟩,⟨⟨(R u71 Z326 71),Z2171,Z3830,(R Z5638 u32 32)⟩,⟨(R (R Z646 u79 79) u93 93),(R (R Z2453 u79 79) u127 127),(R Z4432 u32 32),(R Z6188 u11 11)⟩,⟨Z1195,(R u62 Z2780 62),Z5015,(R Z7592 u28 28)⟩,⟨(R Z1763 u102 102),(R (R Z3094 u28 28) u64 64),(R Z5245 u32 32),(R Z1763 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1921 u102 102) u117 117),(R u126 Z3304 126),(R (R (R Z5429 u27 27) u29 29) u93 93)⟩,⟨(R u65 Z427 65),(R u76 Z2277 76),Z4082,(R Z5699 u36 36)⟩,⟨(R u65 Z849 65),Z2506,(R Z4576 u117 117),(R Z6789 u16 16)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z2876 u127 127),(R (R Z5122 u32 32) u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z2053 u8 8) u36 36) u39 39),Z3642,(R (R (R Z5511 u29 29) u32 32) u93 93)⟩,⟨(R u90 (R u76 Z482 76) 90),Z2345,(R Z4172 u84 84),Z5758⟩,⟨(R Z967 u84 84),Z2613,Z4668,(R Z7097 u28 28)⟩,⟨(R u76 Z1430 76),(R Z2929 u116 116),(R Z5150 u84 84),(R u76 Z1430 76)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u121 Z2119 121),Z3738,(R (R Z5579 u29 29) u93 93)⟩,⟨(R u76 Z586 76),(R u126 Z2384 126),(R (R (R Z4374 u29 29) u36 36) u93 93),Z5855⟩,⟨Z1105,(R u52 Z2673 52),(R Z4988 u32 32),(R (R Z7413 u16 16) u28 28)⟩,⟨(R u65 Z1695 65),(R u62 (R u57 Z2966 57) 62),(R Z5184 u84 84),(R u65 Z1695 65)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z2189,Z3860,(R (R Z5653 u36 36) u102 102)⟩,⟨Z680,(R (R (R Z2478 u16 16) u47 47) u64 64),(R Z4444 u32 32),(R Z6232 u11 11)⟩,⟨(R Z1229 u84 84),(R u62 Z2790 62),Z5036,Z7622⟩,⟨(R (R u35 (R Z1791 u3 3) 35) u39 39),(R (R Z3121 u116 116) u122 122),(R Z5258 u102 102),(R (R u35 (R Z1791 u3 3) 35) u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1928,Z3318,(R (R Z5444 u27 27) u36 36)⟩,⟨Z436,(R u76 Z2283 76),(R (R Z4138 u32 32) u84 84),(R Z5705 u36 36)⟩,⟨(R u90 Z895 90),(R u121 Z2541 121),Z4594,Z6805⟩,⟨Z1381,(R u52 Z2885 52),(R (R Z5128 u36 36) u84 84),Z1381⟩⟩,⟨⟨(R u65 Z71 65),Z2073,Z3663,(R (R (R Z5518 u29 29) u32 32) u93 93)⟩,⟨(R u76 Z529 76),(R u62 Z2351 62),(R Z4184 u84 84),Z5772⟩,⟨Z976,(R u35 Z2632 35),Z4700,(R (R Z7197 u11 11) u16 16)⟩,⟨(R u76 Z1439 76),(R u57 Z2945 57),(R Z5158 u84 84),(R u76 Z1439 76)⟩⟩,⟨⟨(R Z295 u102 102),(R u121 Z2126 121),Z3760,(R (R Z5592 u32 32) u36 36)⟩,⟨(R u76 Z592 76),(R Z2396 u102 102),(R (R Z4392 u29 29) u93 93),(R Z5869 u117 117)⟩,⟨(R Z1127 u94 94),(R u52 Z2681 52),(R Z4994 u36 36),Z7490⟩,⟨Z1740,(R u57 Z3021 57),(R Z5190 u84 84),Z1740⟩⟩,⟨⟨(R u71 Z365 71),(R Z2239 u99 99),Z3874,(R Z5664 u36 36)⟩,⟨(R Z704 u94 94),Z2487,(R Z4452 u32 32),(R Z6248 u13 13)⟩,⟨(R Z1234 u84 84),(R u126 Z2816 126),(R Z5071 u84 84),(R (R Z7767 u28 28) u47 47)⟩,⟨Z1862,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z5262 u102 102),Z1862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z1870 u116 116),(R u126 Z3202 126),(R Z5273 u117 117)⟩,⟨(R u71 Z370 71),Z2245,Z3880,(R Z5677 u36 36)⟩,⟨(R u76 Z803 76),Z2495,(R Z4516 u102 102),(R (R Z6284 u13 13) u47 47)⟩,⟨(R u121 Z1277 121),(R u63 Z2836 63),(R (R (R (R Z5103 u29 29) u36 36) u84 84) u93 93),(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z34 65),(R u71 Z2013 71),Z3359,(R (R Z5452 u27 27) u36 36)⟩,⟨(R u76 Z470 76),(R u76 Z2288 76),(R Z4152 u84 84),(R Z5730 u102 102)⟩,⟨(R u90 Z910 90),Z2596,Z4628,Z6838⟩,⟨(R Z1392 u95 95),Z2914,(R (R (R Z5134 u36 36) u84 84) u117 117),(R Z1392 u95 95)⟩⟩,⟨⟨(R (R (R (R Z163 u3 3) u8 8) u12 12) u36 36),(R Z2080 u102 102),Z3691,(R (R (R Z5540 u29 29) u93 93) u102 102)⟩,⟨(R u76 Z576 76),(R u62 Z2362 62),(R (R (R Z4316 u27 27) u29 29) u93 93),Z5794⟩,⟨(R u52 Z989 52),(R (R Z2663 u99 99) u116 116),(R (R Z4910 u84 84) u102 102),(R (R Z7245 u11 11) u47 47)⟩,⟨(R (R Z1655 u94 94) u95 95),(R u121 Z2958 121),(R Z5173 u84 84),(R (R Z1655 u94 94) u95 95)⟩⟩,⟨⟨(R u71 Z321 71),Z2159,Z3806,(R (R (R Z5604 u32 32) u102 102) u117 117)⟩,⟨(R u76 Z597 76),(R (R Z2450 u79 79) u127 127),(R (R Z4416 u29 29) u93 93),(R Z6040 u13 13)⟩,⟨(R u71 Z1167 71),(R Z2741 u61 61),(R Z5006 u102 102),(R Z7578 u28 28)⟩,⟨Z1754,(R u121 Z3059 121),(R (R Z5233 u29 29) u93 93),Z1754⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1894 u5 5) u39 39),(R u126 Z3301 126),(R (R (R Z5424 u27 27) u29 29) u93 93)⟩,⟨(R u65 Z421 65),Z2273,(R Z4050 u84 84),(R Z5693 u36 36)⟩,⟨(R u65 Z843 65),Z2503,Z4556,Z6688⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z2873 u117 117) u127 127),(R (R (R Z5113 u29 29) u84 84) u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z62 65),Z2030,Z3530,(R Z5479 u27 27)⟩,⟨(R u76 Z479 76),Z2336,(R Z4162 u84 84),(R (R Z5747 u102 102) u117 117)⟩,⟨Z961,(R (R Z2610 u116 116) u122 122),Z4654,Z6960⟩,⟨(R u90 Z1424 90),(R Z2926 u116 116),(R (R Z5141 u84 84) u102 102),(R u90 Z1424 90)⟩⟩,⟨⟨(R Z190 u84 84),(R u121 Z2112 121),Z3710,(R (R Z5575 u29 29) u93 93)⟩,⟨(R u76 Z582 76),(R u62 Z2368 62),(R Z4340 u27 27),Z5844⟩,⟨(R (R Z1075 u93 93) u117 117),(R u52 Z2668 52),(R (R Z4954 u27 27) u36 36),(R (R (R Z7254 u11 11) u28 28) u47 47)⟩,⟨(R u35 (R u1 Z1672 1) 35),(R u121 Z2962 121),(R Z5180 u84 84),(R u35 (R u1 Z1672 1) 35)⟩⟩,⟨⟨(R u71 Z328 71),(R Z2185 u122 122),Z3854,(R Z5640 u32 32)⟩,⟨(R (R Z649 u79 79) u93 93),Z2454,(R Z4436 u32 32),(R (R Z6196 u11 11) u28 28)⟩,⟨Z1217,(R u62 Z2781 62),Z5019,(R Z7593 u28 28)⟩,⟨(R (R (R u35 (R Z1787 u3 3) 35) u36 36) u39 39),(R (R Z3118 u116 116) u122 122),(R (R Z5247 u36 36) u102 102),(R (R (R u35 (R Z1787 u3 3) 35) u36 36) u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1922 u102 102) u117 117),(R u126 Z3305 126),(R (R Z5434 u27 27) u32 32)⟩,⟨(R u65 Z428 65),(R u76 Z2278 76),Z4084,(R Z5700 u36 36)⟩,⟨(R u65 Z851 65),Z2507,Z4580,Z6793⟩,⟨Z1369,(R (R Z2877 u117 117) u127 127),(R (R Z5124 u32 32) u84 84),Z1369⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z2055 u8 8) u36 36) u39 39),Z3645,(R (R (R Z5514 u29 29) u32 32) u93 93)⟩,⟨(R u90 Z483 90),Z2346,(R Z4178 u84 84),Z5759⟩,⟨(R Z968 u84 84),(R u52 (R u35 Z2619 35) 52),Z4676,(R (R (R Z7173 u11 11) u13 13) u16 16)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z2930 u116 116),(R Z5152 u84 84),(R u90 (R u76 Z1432 76) 90)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u121 Z2121 121),Z3739,(R (R (R Z5582 u29 29) u93 93) u117 117)⟩,⟨(R u76 Z587 76),(R u126 Z2386 126),(R (R (R Z4380 u29 29) u93 93) u102 102),Z5860⟩,⟨Z1114,(R u52 Z2675 52),(R Z4989 u32 32),(R Z7439 u16 16)⟩,⟨(R u65 Z1704 65),(R u62 (R u57 Z2970 57) 62),(R Z5185 u84 84),(R u65 Z1704 65)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z2212 u11 11) u47 47),Z3861,(R (R Z5658 u36 36) u102 102)⟩,⟨Z682,(R (R Z2480 u16 16) u64 64),(R Z4446 u32 32),(R (R Z6236 u13 13) u16 16)⟩,⟨(R Z1230 u84 84),(R u62 Z2792 62),Z5040,(R Z7693 u28 28)⟩,⟨Z1855,(R (R Z3123 u116 116) u122 122),(R Z5259 u102 102),Z1855⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1949,Z3326,(R (R Z5445 u27 27) u36 36)⟩,⟨Z440,(R u76 Z2284 76),(R (R Z4140 u32 32) u84 84),(R Z5710 u102 102)⟩,⟨Z897,(R u121 Z2542 121),Z4596,Z6807⟩,⟨(R Z1388 u95 95),(R u52 Z2897 52),(R (R Z5129 u36 36) u84 84),(R Z1388 u95 95)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z2074,Z3675,(R (R (R Z5519 u29 29) u32 32) u93 93)⟩,⟨Z535,(R u62 Z2354 62),(R (R Z4200 u29 29) u93 93),Z5777⟩,⟨(R u52 Z977 52),Z2657,Z4704,(R (R Z7198 u11 11) u16 16)⟩,⟨(R u62 Z1520 62),(R u121 Z2954 121),(R Z5160 u84 84),(R u62 Z1520 62)⟩⟩,⟨⟨(R Z296 u102 102),(R u121 Z2128 121),Z3762,(R (R Z5593 u32 32) u36 36)⟩,⟨(R u76 Z593 76),Z2428,(R (R Z4400 u29 29) u93 93),(R Z5964 u11 11)⟩,⟨(R Z1128 u94 94),(R u52 Z2684 52),(R Z4997 u36 36),(R Z7491 u28 28)⟩,⟨Z1741,(R u121 Z3046 121),(R (R Z5209 u27 27) u32 32),Z1741⟩⟩,⟨⟨(R u71 Z366 71),(R Z2240 u99 99),Z3875,(R Z5665 u36 36)⟩,⟨(R u76 Z796 76),Z2488,(R Z4460 u32 32),(R Z6252 u13 13)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2825,(R (R (R (R Z5088 u27 27) u29 29) u84 84) u93 93),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R Z1865 u99 99) u116 116),(R u126 Z3195 126),(R Z5263 u102 102),(R (R Z1865 u99 99) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1871,(R u126 Z3207 126),(R Z5307 u117 117)⟩,⟨Z387,Z2248,Z3881,(R Z5678 u36 36)⟩,⟨(R Z808 u79 79),Z2497,(R Z4526 u102 102),(R Z6292 u13 13)⟩,⟨(R u90 Z1316 90),Z2857,(R (R (R Z5109 u29 29) u84 84) u93 93),(R u90 Z1316 90)⟩⟩,⟨⟨(R u1 Z36 1),(R u71 Z2018 71),Z3413,(R Z5470 u27 27)⟩,⟨(R u90 Z472 90),Z2289,(R Z4154 u84 84),(R Z5732 u102 102)⟩,⟨(R Z913 u84 84),Z2605,Z4632,(R Z6844 u28 28)⟩,⟨(R Z1393 u95 95),Z2920,(R (R Z5135 u36 36) u84 84),(R Z1393 u95 95)⟩⟩,⟨⟨(R (R (R Z164 u3 3) u8 8) u36 36),(R u57 Z2086 57),Z3696,(R (R Z5549 u29 29) u93 93)⟩,⟨(R u76 Z577 76),(R u62 Z2364 62),(R (R Z4318 u27 27) u32 32),Z5799⟩,⟨Z1023,(R (R Z2664 u99 99) u116 116),(R Z4911 u84 84),(R Z7247 u11 11)⟩,⟨(R Z1658 u94 94),(R u121 Z2959 121),(R Z5175 u84 84),(R Z1658 u94 94)⟩⟩,⟨⟨(R u71 Z322 71),Z2161,Z3808,(R Z5610 u32 32)⟩,⟨(R u76 Z598 76),(R (R Z2451 u79 79) u127 127),(R (R Z4422 u32 32) u36 36),(R (R Z6172 u11 11) u13 13)⟩,⟨(R u71 Z1174 71),Z2772,(R Z5010 u102 102),(R Z7589 u28 28)⟩,⟨Z1758,(R u121 Z3060 121),(R (R Z5243 u32 32) u117 117),Z1758⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1908,(R u126 Z3302 126),(R (R (R Z5425 u27 27) u29 29) u93 93)⟩,⟨(R u65 Z422 65),(R u76 Z2275 76),(R (R Z4068 u29 29) u93 93),(R Z5695 u36 36)⟩,⟨(R u65 Z845 65),Z2504,Z4562,Z6718⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z2874 u117 117),(R (R (R Z5115 u32 32) u36 36) u84 84),(R (R u90 Z1338 90) u122 122)⟩⟩,⟨⟨(R u65 Z63 65),Z2044,Z3531,(R Z5492 u27 27)⟩,⟨(R u90 (R u76 Z480 76) 90),Z2342,(R Z4166 u84 84),(R (R Z5748 u102 102) u117 117)⟩,⟨(R Z964 u84 84),(R Z2611 u122 122),Z4662,(R Z6961 u28 28)⟩,⟨(R u76 Z1426 76),(R Z2927 u116 116),(R (R Z5146 u84 84) u102 102),(R u76 Z1426 76)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u121 Z2115 121),Z3713,(R (R (R Z5577 u29 29) u93 93) u117 117)⟩,⟨(R u76 Z583 76),(R u126 Z2377 126),(R Z4362 u27 27),Z5850⟩,⟨Z1102,(R u52 Z2670 52),(R (R (R Z4966 u29 29) u32 32) u93 93),(R (R Z7256 u11 11) u28 28)⟩,⟨(R u65 Z1692 65),(R u121 Z2963 121),(R Z5181 u84 84),(R u65 Z1692 65)⟩⟩,⟨⟨(R u71 Z329 71),(R Z2186 u122 122),Z3858,(R Z5644 u32 32)⟩,⟨(R Z650 u93 93),(R (R Z2475 u47 47) u64 64),(R Z4440 u32 32),(R Z6212 u11 11)⟩,⟨Z1223,(R u62 Z2786 62),Z5021,(R (R Z7594 u28 28) u47 47)⟩,⟨(R (R (R u35 (R Z1788 u3 3) 35) u36 36) u39 39),(R (R Z3119 u116 116) u122 122),(R Z5253 u36 36),(R (R (R u35 (R Z1788 u3 3) 35) u36 36) u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1923 u117 117),(R u126 Z3306 126),(R (R Z5436 u27 27) u32 32)⟩,⟨(R u65 Z430 65),Z2279,(R Z4122 u84 84),(R (R Z5702 u36 36) u117 117)⟩,⟨(R u65 Z853 65),(R u57 Z2518 57),Z4582,Z6795⟩,⟨Z1375,Z2878,(R (R Z5125 u32 32) u84 84),Z1375⟩⟩,⟨⟨(R u65 Z69 65),Z2061,Z3649,(R (R (R Z5516 u29 29) u32 32) u93 93)⟩,⟨(R u76 Z522 76),Z2347,(R Z4180 u84 84),Z5766⟩,⟨Z973,(R u52 Z2620 52),Z4684,(R (R Z7191 u11 11) u16 16)⟩,⟨(R u90 Z1433 90),(R u57 Z2939 57),(R Z5154 u84 84),(R u90 Z1433 90)⟩⟩,⟨⟨Z247,(R u121 Z2123 121),Z3756,(R (R Z5584 u29 29) u93 93)⟩,⟨(R u76 Z588 76),(R u126 Z2390 126),(R (R Z4384 u29 29) u93 93),(R Z5864 u117 117)⟩,⟨(R Z1124 u94 94),(R u52 Z2677 52),(R (R Z4991 u36 36) u102 102),(R Z7443 u16 16)⟩,⟨(R Z1706 u99 99),(R u62 (R u57 Z2971 57) 62),(R (R Z5187 u84 84) u117 117),(R Z1706 u99 99)⟩⟩,⟨⟨(R u71 Z362 71),(R Z2236 u99 99),Z3866,(R (R Z5661 u36 36) u102 102)⟩,⟨(R Z699 u94 94),Z2482,(R Z4448 u32 32),(R Z6240 u13 13)⟩,⟨(R Z1231 u84 84),(R u126 Z2809 126),(R (R Z5061 u36 36) u84 84),(R (R Z7763 u28 28) u47 47)⟩,⟨Z1857,(R u126 (R u121 Z3156 121) 126),(R Z5260 u102 102),Z1857⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1950,Z3351,(R (R Z5448 u27 27) u36 36)⟩,⟨(R (R Z464 u12 12) u26 26),Z2285,(R (R Z4142 u36 36) u84 84),(R Z5711 u102 102)⟩,⟨(R u90 Z899 90),(R u121 Z2547 121),Z4612,(R Z6808 u28 28)⟩,⟨(R Z1389 u95 95),(R Z2902 u64 64),(R (R Z5130 u36 36) u84 84),(R Z1389 u95 95)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z2075,Z3677,(R (R (R Z5526 u29 29) u36 36) u93 93)⟩,⟨(R Z545 u79 79),(R u62 Z2356 62),(R Z4210 u102 102),Z5780⟩,⟨(R u52 Z980 52),(R (R Z2660 u99 99) u116 116),(R Z4716 u117 117),(R (R Z7201 u11 11) u16 16)⟩,⟨Z1649,(R u121 Z2955 121),(R Z5162 u84 84),Z1649⟩⟩,⟨⟨(R Z298 u102 102),Z2131,Z3763,(R (R Z5595 u32 32) u36 36)⟩,⟨(R u76 Z594 76),Z2432,(R (R Z4404 u29 29) u93 93),(R Z5968 u13 13)⟩,⟨(R u71 Z1158 71),(R u52 (R Z2687 u36 36) 52),(R Z5000 u36 36),Z7500⟩,⟨Z1746,(R u121 Z3047 121),(R (R Z5210 u27 27) u36 36),Z1746⟩⟩,⟨⟨(R u71 Z367 71),(R Z2241 u99 99),Z3876,(R Z5669 u36 36)⟩,⟨(R u76 Z797 76),Z2489,(R Z4462 u32 32),(R (R Z6256 u13 13) u28 28)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2826,(R (R (R Z5089 u27 27) u32 32) u84 84),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z1867 u99 99) u116 116),(R u126 Z3197 126),(R (R Z5264 u102 102) u117 117),(R (R Z1867 u99 99) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1879,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z5308 u117 117)⟩,⟨(R u65 Z415 65),Z2254,Z3882,(R Z5685 u36 36)⟩,⟨(R u1 Z814 1),Z2501,(R (R Z4540 u102 102) u117 117),Z6476⟩,⟨(R u90 Z1322 90),Z2858,(R (R (R Z5110 u29 29) u84 84) u93 93),(R u90 Z1322 90)⟩⟩,⟨⟨(R u1 Z37 1),(R u71 Z2023 71),Z3498,(R Z5471 u27 27)⟩,⟨(R u90 Z476 90),Z2295,(R Z4156 u84 84),(R Z5736 u102 102)⟩,⟨(R (R Z940 u3 3) u23 23),(R (R Z2607 u116 116) u122 122),Z4640,(R (R Z6845 u28 28) u47 47)⟩,⟨(R u90 Z1421 90),Z2924,(R (R Z5136 u36 36) u84 84),(R u90 Z1421 90)⟩⟩,⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u36 36),(R u57 Z2089 57),Z3707,(R (R Z5570 u29 29) u93 93)⟩,⟨(R u76 Z579 76),(R u62 Z2365 62),(R (R Z4322 u27 27) u36 36),Z5808⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z2665 u99 99),(R Z4914 u84 84),(R (R Z7251 u11 11) u28 28)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R u121 Z2960 121),(R Z5176 u84 84),(R u35 (R u1 Z1663 1) 35)⟩⟩,⟨⟨(R u71 Z325 71),Z2162,Z3827,(R Z5615 u32 32)⟩,⟨Z632,(R (R Z2452 u79 79) u127 127),(R (R Z4428 u32 32) u102 102),(R (R Z6176 u11 11) u16 16)⟩,⟨Z1182,(R u62 Z2774 62),Z5014,(R Z7591 u28 28)⟩,⟨(R Z1760 u102 102),Z3071,(R Z5244 u32 32),(R Z1760 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1920 u102 102) u117 117),(R u126 Z3303 126),(R (R (R Z5428 u27 27) u29 29) u93 93)⟩,⟨(R u65 Z424 65),Z2276,(R Z4080 u102 102),(R Z5696 u36 36)⟩,⟨(R u65 Z847 65),Z2505,Z4564,Z6720⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z2875 u117 117) u127 127),(R (R Z5121 u32 32) u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z2052 u8 8) u36 36) u39 39),Z3613,(R (R (R (R Z5509 u29 29) u32 32) u36 36) u93 93)⟩,⟨(R u76 Z481 76),Z2344,(R Z4168 u84 84),(R Z5750 u102 102)⟩,⟨(R Z966 u84 84),(R (R Z2612 u116 116) u122 122),Z4666,(R (R Z7038 u11 11) u16 16)⟩,⟨Z1427,Z2928,(R Z5148 u84 84),Z1427⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u121 Z2117 121),Z3716,(R (R Z5578 u29 29) u93 93)⟩,⟨(R u76 Z585 76),(R u126 Z2380 126),(R (R (R Z4372 u29 29) u32 32) u93 93),Z5854⟩,⟨Z1103,(R u52 Z2671 52),(R (R Z4977 u29 29) u93 93),(R (R Z7322 u13 13) u28 28)⟩,⟨(R u65 Z1694 65),(R (R u121 Z2964 121) u122 122),(R (R Z5183 u84 84) u117 117),(R u65 Z1694 65)⟩⟩,⟨⟨(R u71 Z332 71),(R Z2187 u122 122),Z3859,(R Z5650 u32 32)⟩,⟨(R (R Z651 u79 79) u93 93),(R (R (R Z2477 u16 16) u47 47) u64 64),(R Z4442 u32 32),(R (R Z6224 u11 11) u47 47)⟩,⟨Z1228,(R u62 Z2787 62),Z5034,(R Z7596 u28 28)⟩,⟨(R (R (R u35 (R Z1790 u3 3) 35) u36 36) u39 39),(R Z3120 u122 122),(R Z5256 u36 36),(R (R (R u35 (R Z1790 u3 3) 35) u36 36) u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1925,(R Z3315 u127 127),(R (R Z5437 u27 27) u32 32)⟩,⟨(R u65 Z431 65),(R u76 Z2281 76),(R (R (R Z4136 u29 29) u84 84) u93 93),(R (R Z5703 u36 36) u117 117)⟩,⟨Z864,(R u121 Z2535 121),Z4584,(R Z6796 u28 28)⟩,⟨Z1376,(R u52 Z2884 52),(R (R (R Z5127 u36 36) u84 84) u102 102),Z1376⟩⟩,⟨⟨(R u65 Z70 65),Z2062,Z3661,(R (R (R (R Z5517 u29 29) u32 32) u93 93) u117 117)⟩,⟨(R u76 Z523 76),Z2348,(R Z4182 u84 84),Z5771⟩,⟨(R u52 Z974 52),(R u52 (R u35 Z2623 35) 52),(R Z4696 u117 117),(R (R Z7194 u11 11) u16 16)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R u57 Z2940 57),(R Z5155 u84 84),(R u90 (R u76 Z1436 76) 90)⟩⟩,⟨⟨Z267,(R u121 Z2125 121),Z3759,(R (R Z5589 u32 32) u36 36)⟩,⟨(R u76 Z589 76),(R u126 Z2393 126),(R (R Z4388 u29 29) u93 93),Z5866⟩,⟨(R Z1126 u94 94),(R u52 Z2679 52),(R Z4992 u36 36),(R Z7482 u16 16)⟩,⟨Z1712,(R u63 (R u57 Z3019 57) 63),(R (R Z5188 u84 84) u117 117),Z1712⟩⟩,⟨⟨(R u71 Z363 71),(R Z2237 u99 99),Z3868,(R Z5663 u36 36)⟩,⟨(R Z703 u94 94),Z2484,(R Z4450 u32 32),(R Z6244 u13 13)⟩,⟨(R Z1233 u84 84),(R u126 Z2813 126),(R (R Z5062 u84 84) u102 102),(R Z7765 u28 28)⟩,⟨Z1859,(R u62 Z3193 62),(R Z5261 u102 102),Z1859⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z2007 71),Z3352,(R (R Z5449 u27 27) u36 36)⟩,⟨(R u76 Z467 76),(R u76 Z2286 76),(R (R Z4146 u84 84) u102 102),(R (R Z5713 u102 102) u117 117)⟩,⟨(R u90 Z908 90),(R u121 Z2548 121),Z4614,Z6817⟩,⟨(R Z1390 u95 95),Z2908,(R (R Z5132 u36 36) u84 84),(R Z1390 u95 95)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z2076,Z3689,(R (R (R Z5529 u29 29) u36 36) u93 93)⟩,⟨(R u76 Z573 76),(R u62 Z2358 62),(R Z4212 u102 102),Z5786⟩,⟨(R u52 Z983 52),(R Z2661 u116 116),Z4724,(R (R Z7217 u11 11) u28 28)⟩,⟨(R (R Z1653 u94 94) u95 95),(R u121 Z2956 121),(R Z5163 u84 84),(R (R Z1653 u94 94) u95 95)⟩⟩,⟨⟨(R u71 Z318 71),Z2151,Z3795,(R (R Z5598 u32 32) u102 102)⟩,⟨(R u76 Z595 76),Z2438,(R (R (R Z4408 u29 29) u93 93) u117 117),(R Z5992 u28 28)⟩,⟨(R u71 Z1161 71),Z2735,(R Z5002 u102 102),Z7521⟩,⟨Z1752,(R u121 Z3048 121),(R (R Z5211 u27 27) u102 102),Z1752⟩⟩,⟨⟨(R u71 Z368 71),Z2242,Z3877,(R Z5670 u36 36)⟩,⟨Z800,Z2491,(R Z4484 u36 36),(R Z6272 u13 13)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u63 Z2827 63),(R (R (R Z5090 u27 27) u36 36) u84 84),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z1868 u99 99) u116 116),(R u126 Z3198 126),(R Z5265 u102 102),(R (R Z1868 u99 99) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12669 ok12669)
