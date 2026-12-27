import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s14961 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 175926223028256) (lf 129757540335786) (lf 123158187999296)) (node (lf 253975) (lf 59928820162573) (lf 141304358887615) (lf 855785094202769428)) (node (lf 125355399856260) (lf 188022797303830) (lf 3359063) (lf 936849888569327652)) (node (lf 1450033) (lf 15504023779) (lf 139652204838996) (lf 972891881070067792))) (node (node (lf 147337511141389) (lf 14161600707) (lf 16040911023) (lf 9150593979034708475980)) (node (lf 18143888236565) (lf 7449731147) (lf 1157564758855778496) (lf 972878684648833046)) (node (lf 860209) (lf 16644833497) (lf 3359091) (lf 8560081975002093977638)) (node (lf 2523156) (lf 130307497435301) (lf 8486421093999130017820) (lf 8560199085085080240196))) (node (node (lf 1695889) (lf 1026937276964839618) (lf 1108019663920054450) (lf 139653010145376)) (node (lf 12819095707) (lf 6510223437) (lf 3195157) (lf 747687700647411744)) (node (lf 97318390292645) (lf 6241820701) (lf 3383707) (lf 8560289140584953397286)) (node (lf 172627285327898) (lf 131407277777063) (lf 8412634126500250615852) (lf 172627285327898))) (node (node (lf 14161207443) (lf 663621) (lf 141303956185305) (lf 7305658327697637818380)) (node (lf 15235063971) (lf 1531272257522401300) (lf 3522869) (lf 1044943972181000224)) (node (lf 7449485359) (lf 1843297) (lf 1523770) (lf 972881985465417790)) (node (lf 8523341855) (lf 8121032807) (lf 8486367067296275890234) (lf 8523341855)))) (node (node (node (lf 1335443) (lf 141300197695665) (lf 7315693613) (lf 9371981922920320254016)) (node (lf 1269787) (lf 114912724033677) (lf 140203773386943) (lf 999900282278887444)) (node (lf 843815) (lf 8120901717) (lf 3490139) (lf 7674728330355460833316)) (node (lf 106114751783085) (lf 1892579) (lf 139653010145376) (lf 1044953873154637912))) (node (node (lf 112710479126669) (lf 1613893) (lf 140203773452463) (lf 8486511196778003169364)) (node (lf 86322065875085) (lf 14027448523) (lf 3178765) (lf 7674737329858134196246)) (node (lf 1342104577880973346) (lf 190221820592154) (lf 3375481) (lf 909828290939273254)) (node (lf 20804255782) (lf 9003074083391570215076) (lf 8412670146501176623132) (lf 8560262135479863541828))) (node (node (lf 113261375897744) (lf 1026937276964839556) (lf 17114800375) (lf 136354877866086)) (node (lf 14966841503) (lf 123159329751244) (lf 3211553) (lf 101166210138144)) (node (lf 130303739125925) (lf 8523620447) (lf 105563585773596) (lf 1044936280029069354)) (node (lf 102816351084699) (lf 131407143297191) (lf 116559775957036) (lf 102816351084699))) (node (node (lf 1220629) (lf 860241) (lf 9445854497302812360888) (lf 855785093665898508)) (node (lf 12013887651) (lf 119311307530389) (lf 3391803) (lf 7305658340891777351716)) (node (lf 7449468967) (lf 12986944727638820388896) (lf 126456722931776) (lf 891820490707484740)) (node (lf 140200686117039) (lf 860261) (lf 8412670162993851039802) (lf 140200686117039)))) (node (node (node (lf 10000375941) (lf 140750441922736) (lf 1941677) (lf 8265096220299510841420)) (node (lf 102815008792731) (lf 936861435992506508) (lf 1153061708313116862) (lf 8560226080294565445652)) (node (lf 15436406946) (lf 6510288981) (lf 3514795) (lf 7969930278730879074340)) (node (lf 97318457409680) (lf 1876069) (lf 2031736) (lf 8560172060188781084734))) (node (node (lf 112711552966797) (lf 55531042086981) (lf 2007267) (lf 9150611997831264501844)) (node (lf 10537304204) (lf 13893198023) (lf 3293453) (lf 828753601236353050)) (node (lf 12550774955) (lf 794717) (lf 3506553) (lf 1044936279760633894)) (node (lf 16644571321) (lf 61029942616103) (lf 123155772080156) (lf 8560226107782356140102))) (node (node (lf 1543675923) (lf 15436669122) (lf 2039929) (lf 134705745166440)) (node (lf 10625756967207516225564) (lf 123159329751184) (lf 3195179) (lf 108863999754272)) (node (lf 130303739076749) (lf 140202833862863) (lf 126454307012636) (lf 936849889374634032)) (node (lf 102816283967642) (lf 9076843046387410583718) (lf 9150611975841031946284) (lf 102816283967642))) (node (node (lf 117108525670533) (lf 13893214411) (lf 893021) (lf 828747003763834900)) (node (lf 368677) (lf 1098997070630109332) (lf 3506497) (lf 828755800930730020)) (node (lf 12819243183) (lf 141302345441489) (lf 125358016593996) (lf 999906881764573252)) (node (lf 864796144299262110) (lf 15638249700) (lf 9371954898024021098554) (lf 864796144299262110)))) (node (node (node (lf 13221666949) (lf 13624713411) (lf 1957999) (lf 9150539935839179931724)) (node (lf 102265185861787) (lf 5436465223) (lf 17249067201) (lf 828753600967917590)) (node (lf 401447) (lf 136904298930389) (lf 3285391) (lf 828755801064947750)) (node (lf 12550824099) (lf 128108474425509) (lf 9371810766343270563868) (lf 7969885260326791331908))) (node (node (lf 918828892453707908) (lf 125908377247941) (lf 2023603) (lf 125359358771296)) (node (lf 6375612447) (lf 16040714439) (lf 3260687) (lf 999900282681540634)) (node (lf 26941055131685) (lf 6510321749) (lf 3391869) (lf 7969876236634862157862)) (node (lf 1531963) (lf 128108608643271) (lf 7084387488397454164012) (lf 8560262142076933308496))) (node (node (lf 12013707411) (lf 581701) (lf 206716307046488) (lf 6125057699778824273932)) (node (lf 2886000675) (lf 116562394103954) (lf 3391797) (lf 936856480001851424)) (node (lf 1062946280693858444) (lf 139653010940062) (lf 123156845821996) (lf 7674728336952530599984)) (node (lf 4362592287) (lf 66527500755045) (lf 139649520484396) (lf 4362592287))) (node (node (lf 116558232961156) (lf 44535388921869) (lf 17181868268) (lf 8560027921910960783380)) (node (lf 125905692565637) (lf 6376071191) (lf 3342673) (lf 8560081973902582349860)) (node (lf 16040452267) (lf 140752589668560) (lf 125358553464916) (lf 999907981276201030)) (node (lf 1144019321196232862) (lf 16040681643) (lf 9372062984415078187066) (lf 1144019321196232862))))) (node (node (node (node (lf 1204357) (lf 175926222913568) (lf 130857051963562) (lf 9371954901322555981888)) (node (lf 10604437650) (lf 114912724082885) (lf 140204310388959) (lf 882806691967041556)) (node (lf 1026915284114751620) (lf 1777753) (lf 3359067) (lf 972878685588357156)) (node (lf 3288719405) (lf 1876195) (lf 125359358771296) (lf 999913478834339920))) (node (node (lf 147339658625037) (lf 15235342531) (lf 17114718415) (lf 125358016593996)) (node (lf 18143888236557) (lf 6375989319) (lf 3162371) (lf 7305793441184017317910)) (node (lf 1400875) (lf 136354476007636) (lf 3391859) (lf 855785095410728998)) (node (lf 20669825044) (lf 9003074085041039229124) (lf 112160655638556) (lf 7969930296323065118788))) (node (node (lf 1433759) (lf 954875284410613892) (lf 2040053) (lf 126459138850916)) (node (lf 14966579355) (lf 1513262256791076940) (lf 3227925) (lf 101166075904032)) (node (lf 97318390292621) (lf 6241755165) (lf 3408255) (lf 828759099868315690)) (node (lf 105015911276715) (lf 135805324288199) (lf 112161729380396) (lf 105015911276715))) (node (node (lf 12013756563) (lf 729157) (lf 141303956185273) (lf 8560036924712169029644)) (node (lf 11476983971) (lf 1531274456545656852) (lf 3359031) (lf 1044949469739221024)) (node (lf 3154468903) (lf 53332689952801) (lf 139650460008506) (lf 999903583229689918)) (node (lf 106115691405487) (lf 860263) (lf 9150449853951027707962) (lf 106115691405487)))) (node (node (node (lf 1597587) (lf 106115624272048) (lf 7315497005) (lf 136352327729216)) (node (lf 3959660571) (lf 130306155323533) (lf 1153061708850118878) (lf 7674728321559367811092)) (node (lf 127005338427555) (lf 794713) (lf 3318163) (lf 7969876235535350530084)) (node (lf 106114751766673) (lf 15504007331) (lf 1867876) (lf 1071984267011932264))) (node (node (lf 112711552868493) (lf 5704884293) (lf 1144045712428351662) (lf 123159530176596)) (node (lf 86321998758028) (lf 14027448519) (lf 3195149) (lf 7969930271034297679894)) (node (lf 11745468587) (lf 1558297154291318810) (lf 3408249) (lf 936849888703545382)) (node (lf 20804255766) (lf 9003074085041038983332) (lf 8486457122796149047324) (lf 8560289157077627813956))) (node (node (lf 11879456909) (lf 843847) (lf 16712130791) (lf 139653412798566)) (node (lf 53330676293661) (lf 1008921229322190992) (lf 3244321) (lf 891803990382395424)) (node (lf 97318390243469) (lf 8523620447) (lf 112160655638556) (lf 855785096081817648)) (node (lf 104466155454634) (lf 9076870068535266394310) (lf 8412724198492798189612) (lf 104466155454634))) (node (node (lf 5704491029) (lf 860249) (lf 9445854497302812229816) (lf 936849886958714892)) (node (lf 15235113123) (lf 117112149942421) (lf 3350935) (lf 7969741127546529169444)) (node (lf 7449600047) (lf 123710025179345) (lf 1572928) (lf 909834889216999492)) (node (lf 140200686117023) (lf 991337) (lf 116560715481146) (lf 140200686117023)))) (node (node (node (lf 11074117765) (lf 140750441873584) (lf 15906676941) (lf 8412670172889455689804)) (node (lf 102814874558611) (lf 1062963875027697804) (lf 1148553160883421374) (lf 6125057705276382412822)) (node (lf 15436464295) (lf 66526963769429) (lf 3391845) (lf 8560226089090658467876)) (node (lf 864788446912544912) (lf 13134568226422340206660) (lf 7084387479601361141788) (lf 7969930293024530235454))) (node (node (lf 774704907479523460) (lf 117111747289283) (lf 2007219) (lf 126458065109076)) (node (lf 2214846491) (lf 14966972619) (lf 3162383) (lf 855785094605422618)) (node (lf 11745452195) (lf 761941) (lf 3539321) (lf 1071957877524906022)) (node (lf 2031801) (lf 57731273252903) (lf 125354795368476) (lf 8560262136579375169606))) (node (node (lf 1812111379) (lf 15436726471) (lf 206716307046488) (lf 828743704692031500)) (node (lf 1297089473536073758) (lf 123159329734800) (lf 3309867) (lf 114361557975072)) (node (lf 1062946280693907620) (lf 140202833862815) (lf 1277980) (lf 972878686393663536)) (node (lf 1564735) (lf 9076870068535266164902) (lf 9371972904725949218860) (lf 1564735))) (node (node (lf 85771907383428) (lf 13758980291) (lf 25502253148) (lf 101165002129428)) (node (lf 827429) (lf 9002984002601856041108) (lf 3522881) (lf 828759099465662500)) (node (lf 16040468655) (lf 1153045214564909264) (lf 126457528238156) (lf 1044942878038360132)) (node (lf 1144019871287689390) (lf 16644907238) (lf 125356808634426) (lf 1144019871287689390)))) (node (node (node (lf 13221798021) (lf 14161584323) (lf 1648378493358686254) (lf 9371900864724097204300)) (node (lf 102265051635858) (lf 7449747535) (lf 17249018081) (lf 855785094336987158)) (node (lf 860199) (lf 136354476007636) (lf 3309935) (lf 828759099599880230)) (node (lf 12550824083) (lf 130307766132933) (lf 7822338307344378200092) (lf 8191246189211708604484))) (node (node (lf 148439304618014) (lf 117111747289221) (lf 1859795) (lf 126458870415456)) (node (lf 4228112411) (lf 16040845519) (lf 3293455) (lf 7674728324857902694426)) (node (lf 26941055131661) (lf 6510321741) (lf 3416479) (lf 7969885243834116915238)) (node (lf 34638576050203) (lf 128108608643239) (lf 9371783753541599313964) (lf 8560289163674697580624))) (node (node (lf 14161191059) (lf 663623) (lf 141303956299993) (lf 828752500785184780)) (node (lf 11208532131) (lf 1744981) (lf 3424565) (lf 1044942872669356064)) (node (lf 1433647) (lf 1144037465621381278) (lf 1409068) (lf 882809992917844030)) (node (lf 8523358271) (lf 7047274597) (lf 7527136375461634375738) (lf 8523358271))) (node (node (lf 954848892909928580) (lf 59928551710789) (lf 210015244632158) (lf 828753600833699860)) (node (lf 94569074278532) (lf 5973270551) (lf 3391829) (lf 855785095276511268)) (node (lf 12819226791) (lf 140752589619408) (lf 126458065109076) (lf 1044943977549987910)) (node (lf 1581121) (lf 130857723248842) (lf 9371864829330008408128) (lf 1581121))))) (node (node (node (node (lf 1335429) (lf 106115691389105) (lf 1941613) (lf 125357211287616)) (node (lf 1237138) (lf 112713566560397) (lf 140204310388927) (lf 891813891221798932)) (node (lf 125355869642884) (lf 6510288981) (lf 3391835) (lf 999900283352629284)) (node (lf 4362477615) (lf 15369789635) (lf 126458870415456) (lf 1044949475108126800))) (node (node (lf 147339658756109) (lf 14161633475) (lf 17114718383) (lf 126457528238156)) (node (lf 15944730714125) (lf 7449731143) (lf 3350935) (lf 7674728322658879438870)) (node (lf 1342097980676988962) (lf 6375956507) (lf 3539315) (lf 882806693175001126)) (node (lf 20669825044) (lf 9003074085041039229092) (lf 9150503880653881835548) (lf 8191291225207982391364))) (node (node (lf 1695903) (lf 1026932878448541828) (lf 2007269) (lf 136354743648356)) (node (lf 12819095703) (lf 123709085573325) (lf 3277083) (lf 972867685371379744)) (node (lf 130304007577771) (lf 1826911) (lf 3441023) (lf 972878685991010346)) (node (lf 105015911276699) (lf 135805324288167) (lf 8412670155297269645356) (lf 105015911276699))) (node (node (lf 14161240211) (lf 860229) (lf 136904835801273) (lf 828755799320117260)) (node (lf 12013854883) (lf 12544200349672429617172) (lf 3408183) (lf 6494001601647080685604)) (node (lf 4228243499) (lf 12986944728738600517712) (lf 116561118134336) (lf 1044939579503476798)) (node (lf 106115691405471) (lf 8121032805) (lf 112162668904506) (lf 106115691405471)))) (node (node (node (lf 1597603) (lf 1153027620231119024) (lf 1941733) (lf 139650862661696)) (node (lf 10404224882845128286226) (lf 130305886822541) (lf 1153061708850118846) (lf 7969876226739257507860)) (node (lf 11678310562) (lf 8120967257) (lf 3440993) (lf 8560172045895129923620)) (node (lf 864788446912544912) (lf 1859779) (lf 139653278580836) (lf 7674728344649111994430))) (node (node (lf 95118293049477) (lf 6778626117) (lf 3031138) (lf 9150593983432754987092)) (node (lf 10537353364) (lf 14966989007) (lf 3244301) (lf 8560226081394077073430)) (node (lf 102815948431523) (lf 190221686226970) (lf 3424633) (lf 972878685722574886)) (node (lf 1573049) (lf 1892455) (lf 116558702215196) (lf 7969930297422576746566))) (node (node (lf 14026940557) (lf 127007486173379) (lf 17114783975) (lf 139654620758136)) (node (lf 1297071879269629980) (lf 114912791199888) (lf 3277089) (lf 1044926379994693664)) (node (lf 130304007577765) (lf 1040479) (lf 116558702215196) (lf 882806693846089776)) (node (lf 104466155454618) (lf 9076870068535266394278) (lf 123156845821996) (lf 104466155454618))) (node (node (lf 1243039678521843730) (lf 12101532535098593296452) (lf 9187586568371679461560) (lf 1044936278015803404)) (node (lf 8338730055520019054755) (lf 119311307415701) (lf 3408193) (lf 8191102056431446442020)) (node (lf 11879702699) (lf 141302345490649) (lf 139650862661696) (lf 936856486981271620)) (node (lf 140200551866543) (lf 136904835916005) (lf 9371900854828492554298) (lf 140200551866543)))) (node (node (node (lf 13221601413) (lf 6644359235) (lf 15906676909) (lf 8486457149184428113996)) (node (lf 837756402579759250) (lf 1062962225558880396) (lf 17249067257) (lf 6493992586751244533782)) (node (lf 126455515504802) (lf 8120901717) (lf 3457381) (lf 8191327236412815376420)) (node (lf 105564995960976) (lf 13134568226422339960868) (lf 102265050841116) (lf 8560226103384309628990))) (node (node (lf 918820095555379332) (lf 125907840311491) (lf 2023651) (lf 136353669906516)) (node (lf 2214846487) (lf 16040714443) (lf 3211535) (lf 882806692369694746)) (node (lf 837765199746654370) (lf 761933) (lf 3187075) (lf 7305793449980110340134)) (node (lf 16644571321) (lf 61029808136231) (lf 126454307012636) (lf 8191291228506517274698))) (node (node (lf 10134659219) (lf 126457663250626) (lf 25233924200) (lf 828747003226963980)) (node (lf 1297089473536073756) (lf 14295916739) (lf 3326251) (lf 118759604551712)) (node (lf 1062946280693907596) (lf 139653010940110) (lf 139648446742556) (lf 1044936280431722544)) (node (lf 4362592315) (lf 9076870067985174806694) (lf 126455380754476) (lf 4362592315))) (node (node (lf 954848892909928580) (lf 113263389532354) (lf 2105581) (lf 6125057704176870785044)) (node (lf 6778363941) (lf 1098995421161226388) (lf 3547567) (lf 7305703376888051138596)) (node (lf 11745452199) (lf 123709958062288) (lf 1671244) (lf 936857586492899398)) (node (lf 1144019871287689374) (lf 16644907236) (lf 9371981919621785370682) (lf 1144019871287689374)))) (node (node (node (lf 882795696851353733) (lf 15235326147) (lf 17114718439) (lf 8412724216084984234060)) (node (lf 102265185853586) (lf 5302214727) (lf 17249018049) (lf 891813891356016662)) (node (lf 401445) (lf 15034163412) (lf 3342703) (lf 7305703377987562766374)) (node (lf 102266595197074) (lf 130307766132901) (lf 8265060165114212745244) (lf 8560181070686570725444))) (node (node (lf 1302673) (lf 125907840311429) (lf 1859763) (lf 9371981940512506298464)) (node (lf 6375596059) (lf 8781650092566125297862) (lf 3326223) (lf 8560172040397571784730)) (node (lf 24741897609229) (lf 6510321693) (lf 3441021) (lf 7969930279830390702118)) (node (lf 172627486793770) (lf 135805726957799) (lf 9371810775139363586092) (lf 172627486793770))) (node (node (lf 10403111059) (lf 729159) (lf 136905775456473) (lf 8560027917512914272268)) (node (lf 11476967587) (lf 1531274456747122756) (lf 3473717) (lf 936857579513495584)) (node (lf 3288719403) (lf 1144037465621381278) (lf 105565599039546) (lf 891817192172601406)) (node (lf 8523341883) (lf 7047274597) (lf 7822284280641524072506) (lf 8523341883))) (node (node (lf 116558702747780) (lf 42336231399437) (lf 210015244632126) (lf 7305658332095684329492)) (node (lf 125355869642914) (lf 6375923735) (lf 3490133) (lf 882806693040783396)) (node (lf 16040452263) (lf 1859683) (lf 1736788) (lf 1071965575314260038)) (node (lf 35738356162593) (lf 130857723248810) (lf 116561118134336) (lf 35738356162593))))) (node (node (node (node (lf 1597573) (lf 141300197744817) (lf 7315693645) (lf 126456722931776)) (node (lf 1294487) (lf 130306155323589) (lf 140204310257855) (lf 936849887495585812)) (node (lf 319523) (lf 729173) (lf 3440987) (lf 1044936279626416164)) (node (lf 4362477613) (lf 15369789603) (lf 1835104) (lf 999917876880851032))) (node (node (lf 95118293082253) (lf 15235375299) (lf 140203773452495) (lf 139651667968076)) (node (lf 18143888187405) (lf 7449862223) (lf 3514795) (lf 7969876227838769135638)) (node (lf 1342104577880981547) (lf 190221820592202) (lf 3252619) (lf 891813892429758502)) (node (lf 4228177943) (lf 9003056068993060733092) (lf 8265096193911231774748) (lf 8560226106682844512324))) (node (node (lf 1695919) (lf 1026937276495052932) (lf 2007253) (lf 139653278580836)) (node (lf 14966579351) (lf 123709085556881) (lf 3178785) (lf 1044925280483049504)) (node (lf 95119232770189) (lf 794719) (lf 3506559) (lf 999900283755282474)) (node (lf 105015911211163) (lf 128108608413863) (lf 8486457131592242069548) (lf 105015911211163))) (node (node (lf 7748434236364146507923) (lf 729169) (lf 9445854497302812360920) (lf 828759097855049740)) (node (lf 15235080355) (lf 119311307530437) (lf 3359035) (lf 828753601907441700)) (node (lf 7449468971) (lf 12986944728738600517664) (lf 125357211287616) (lf 1071961177267748926)) (node (lf 140200686117051) (lf 8121032805) (lf 9371864826031473524794) (lf 140200686117051)))) (node (node (node (lf 106663500726404) (lf 140750441922744) (lf 1941709) (lf 9372062987713613070400)) (node (lf 87421711769747) (lf 1062963875027697860) (lf 1153061708849987774) (lf 8560172037099036901396)) (node (lf 126455515504802) (lf 991321) (lf 3490145) (lf 8560181053094384680996)) (node (lf 105564995961004) (lf 1859747) (lf 1884262) (lf 7969876249829001691198))) (node (node (lf 112710479093893) (lf 6778691653) (lf 2023669) (lf 125358553464916)) (node (lf 10537353356) (lf 16040730831) (lf 3260685) (lf 101165404782618)) (node (lf 11611234467) (lf 190221820444698) (lf 3449251) (lf 999900283486847014)) (node (lf 16644571321) (lf 61029942616135) (lf 8412724189696705167388) (lf 8191291226307494019142))) (node (node (lf 14027202705) (lf 13826056386) (lf 139654621749478) (lf 134702523793446)) (node (lf 1297089471455674396) (lf 1008921229322190992) (lf 3162411) (lf 107764488110112)) (node (lf 130304007577741) (lf 8523604047) (lf 125354795368476) (lf 891813893100847152)) (node (lf 104466155389082) (lf 8781695141208057757862) (lf 125355869110316) (lf 104466155389082))) (node (node (lf 117108525670547) (lf 1663051) (lf 9445854496202495295672) (lf 828744804740546580)) (node (lf 1351717) (lf 1098997070630109380) (lf 3440961) (lf 8560036937906308562980)) (node (lf 11879702695) (lf 141302345490641) (lf 116561923440716) (lf 972885284000301124)) (node (lf 140200551866527) (lf 136355080093924) (lf 123157785346106) (lf 140200551866527)))) (node (node (node (lf 11074183301) (lf 13356277955) (lf 15906480301) (lf 116561923440716)) (node (lf 86871888846994) (lf 1062963875027648652) (lf 17249067233) (lf 6494001593950499291158)) (node (lf 319525) (lf 8120967257) (lf 3506533) (lf 8560289139485441769508)) (node (lf 105564995944592) (lf 128108474425541) (lf 9371783744745506291740) (lf 7674737355146901635140))) (node (node (lf 918828891648401540) (lf 125908377182403) (lf 2023635) (lf 139652204838996)) (node (lf 4228128799) (lf 14966972615) (lf 3244303) (lf 936849887898239002)) (node (lf 1417261) (lf 761885) (lf 3219847) (lf 7674728331454972461094)) (node (lf 16644571321) (lf 131407277777123) (lf 139648446742556) (lf 8560226109981379395658))) (node (node (lf 10403094675) (lf 5436399685) (lf 25233924184) (lf 101164465258508)) (node (lf 6644080675) (lf 14295916691) (lf 3375413) (lf 891820483057057824)) (node (lf 1062944631225090188) (lf 123160269275294) (lf 105564659515436) (lf 1071957878195994672)) (node (lf 69823350956091) (lf 1908841) (lf 136350985551916) (lf 69823350956091))) (node (node (lf 116558702747794) (lf 1679437) (lf 2007277) (lf 828752501322055700)) (node (lf 125905692565667) (lf 1098997070629994644) (lf 3408201) (lf 7969786163542802956324)) (node (lf 12819226795) (lf 140752589668568) (lf 123159530176596) (lf 972886383511928902)) (node (lf 1144019871287591070) (lf 16040960227) (lf 139650460008506) (lf 1144019871287591070)))) (node (node (node (lf 1155085) (lf 13624729795) (lf 16040911055) (lf 123158993305676)) (node (lf 1286173) (lf 6375989323) (lf 17248821441) (lf 936849887629803542)) (node (lf 860197) (lf 16644776148) (lf 3482023) (lf 7969786164642314584102)) (node (lf 2523172) (lf 128108474179749) (lf 8412634117704157593628) (lf 7674755369545411149892))) (node (node (lf 1433745) (lf 125908377182341) (lf 1728691) (lf 136354475212896)) (node (lf 10671579287) (lf 1712209) (lf 3178773) (lf 8560226083593100328986)) (node (lf 26941055082509) (lf 6241820749) (lf 3359103) (lf 8191327237512327004198)) (node (lf 172627486793754) (lf 131407277777095) (lf 7822338316140471222316) (lf 172627486793754))) (node (node (lf 12013723795) (lf 860231) (lf 136905775325369) (lf 828753600296828940)) (node (lf 12013838499) (lf 1531274456747122708) (lf 3506485) (lf 972886377069330464)) (node (lf 4228259887) (lf 139652943691934) (lf 123157785346106) (lf 936853188446388286)) (node (lf 8523341871) (lf 8121032807) (lf 8265006138411358617658) (lf 8523341871))) (node (node (lf 188435) (lf 44535388872717) (lf 210015244501054) (lf 8560036929110215540756)) (node (lf 1026915284114751620) (lf 188022797303878) (lf 3539285) (lf 891813892295540772)) (node (lf 16040583343) (lf 6913040483) (lf 136353669906516) (lf 936859785516154954)) (node (lf 175926223028272) (lf 130857723052202) (lf 9371900858127027437632) (lf 175926223028272))))))
set_option maxRecDepth 524288 in
private def p14961 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3a092c12509aa13ac20d48e9815e02c402b809c8a27153c0358578872714ac289839291cf113424548e588ea0842471c38302560ff2470c06f0161237e20b803102a923760ed820091b7005401c48d98e4a235e12c872691ab112c24e84688ccb13640d1413f827e1992338c19d0881194e1ab84908a2b19cc33880a30ca5142e0d084e10a66115a26ec51509b912ee28584ba91a707743e444db89b6067a468c52b09b2067a467c1a1119b138427f43b7876e1102465c4e10a661152464c16f118d03ae00a803681d303a40758440918f036c08744b3853e12ca462c1210e61230e00888c18096050c01b48bf8d0e098434148bd8572094a45dc16d032122e615582cc828305b40a088b781ba04d2297c52f065122d6201840f04e922ce13c80228d4f099c13086a69163005c03c48af8792043a456c40f07f922ae031809c9153006c007402b8316105c0158154810702fc02e8082843f0ac410f48a7838e1432452c14f032f012c01b418f832e00fc0c748a383ba228622b889f8f8e11fa44ec03101610926109885706f501f624e847880ef01f40018076843f087c12a42418482001c124489b809a00da44cc015050a0864121489789c2067a1b3c34906620d9a197c34d065d225611c82f486e7127c1b9489384720ea2448c13103a1223e1c183fa911b074c0e6488b870e003a444c3490655221e2958456910b111442644f989f20802441c30910f9220609883fc90232044229487f8262072a43ec81108ad21ee40d850703f314b422b417782ee071c0fc4855800603ea010c0cd10aa008243cc015006921de00b810090eb029c010487387120fea438c27d095121be20b829490db05c40c84851881a2142435c1911097011c1664223871e212a0ddc36b06ad05961118221088104a60b281bb025121a615582548a4f053c2934867809e0652432c00900e5218e207840090c3108c245485f87060e8a42ec04f0599216e06481f090b30794024485782e2032441e47df81921f7a42ac4ab09911f7e0bf87de90a70adc129485187061002401c2170fcf0adc127427f84fe008a3ecc00d0201150600682448a7b12cc401453b82fe10aa29cc36b05a114d606483568a4f0a2c01b4525881e11e228fc04d051200da28ec39f0a37085c12344b18822055210ec0210962049210dc21d04361102240c17f090207da28cc4950fb1144600b87e689eb005c07d44738a7611ca261c527098512ce29a84b2800314d400044f389ea13ca270c4f509c1143e288850e8a13144428444fd8a2213f228ac51f0a29128e2a084a289d713ac28e450b8a16146a266c519099911ce29c84728a4314f4239442d8a4a10b2251c521085900062518000811b02cc04647f188861fc2237c44308dd1f6e22187da874b11141d244678886119a178c44705e10e8e22283a2875711141d543a7888a0e9a1d4c44507510bde22382f685e7111c17942ef888e0bba17ac44705e911a6221846888db110c236446b888611aa3f0c21f0fc1213e24b8478909b104c23c408d80a60284046484b871a003a424c4a108f1211e24f87ca908b105c1474843855e0a4a420c1570096065241fc0db02fa0432268c0db020112e601e804106bd04a62688128807712e401d483d809e0ab402444a9895200922c9c1db0b2520ee0b98194907307f40664837878e094a41ac16d009120ce0208047032120c6156835e905f0dac1ad482d85760d7a415c041032920a601e8043032112ce259803a8a4714ec291842c904f005c0394825818e020a254c4a90075208e00981471043037407d44b5896a00ea40fc1b3041d207622881b290370cc41a383289033010c40c44e98a7613a240cc03d0329205e15584d3842e093a258c4d30a1612c227cc52d09dd129625284f8902b05bc086481388aa2046239852b0a7614e2407c0550109129e25384fc901b05bc3fe452f8a86141629d85048a5b14bc29644bb897600ea27dc53b09f5202e1a5847e901307740df4805855e01220fcc0c103f1134601d880509a1133e29a84ce8a6f031404344e78a82139a25ec04503f112ae29b84aa895312cc29a84a8894b00ec25284bc896f12dc01d480782f60432262c5190989201629b84b49007131c067418d807a0632400c4c9098314dc260410582e2012c0c840fd81fa001408247ff80ba02723fec0db02191fee10b825083eb001c00680fa83e707d402181f281cf03940738440894f129c29847f9888e11e23f1c52b09b314ec26c44e38a82138a29fc53f0a82135a26dc4730fc6136a3fbc4490919140e2a085028a03150428047f58a5e136a3f9c43108f114360bb813485a70d94296852f0a190b26164804105a51fc624a84688fdf076c0d447ed860e0b723f5c0030016090a3f4c1e703991f5610f87d488df126c23747e780e6002408047e5893211e21e1c3b9078611023f1c52f0a79038606f80e108811f86158824e8fbf0aec02447dd80b60b623edc44b08d91f66221844908d51f5e15682d08fab0ac413a436f86de11e23e8c49f08f10d6610c87d086ab0d6402283548fa70aac16847d185060aa413a47cf8556093a3e6c0e30269144e29d85128f97105c23c47c988aa11f43e3c5290f8b150429f406580ca025a3e1c30d061218aa3e0c2d505ae003a3dfc1d503790456071817502291ef61988347064d) (q (ReplayFast.packedGroup 6 0x11f20dcc41902fe073c044852e824f0e0c2088131080200c44a2827302ae03dc0078093015d03460cc8383082204c41fe8401056a09bc20c844504ea086411283a9074603bc1eb850908f2125c068814b02e6065405880af00d202240938303129e1162093c2ef121e0d14093861b0656141c3fa81a2824f151423d40d182620e0c20883fd0332100415a827504320e8c28483a908a206bc077813702aa009c06883d70606255a068c36106ea073c048804902b60c3c0dc87530e8a034409384cf098d0dd63ef82cd06e9034604f87610daa07f405b80d08a1310441c1813108020ff415a82750432066422883a30a1210741f9450988a2111442442f3884a01240f789b08333216422289af02620e0c208840107fa0ad4179826f083206644d981e3039e022403e8621065a14242a3864d069a11ea42cc1310706104420083fd056a0bcc4b7894504e6262a0ccc19902620e0c208840107fa0ad4179896f087e09bc222827504320e8c0f181cf012201240c4815501520bd4098841105e6078c0e783d708a614ac2828089135e265419641e383c621620ccc199088a26bc3e149b3884a079c02489b18122073a4d7c4110fa125be0e881cb0122078c02442f3804e062c0aa419986060e0c208813107fa100415a844508f20bcc21f819905e201c44b742f383a2072c10388df02aa09d405488ef05e526b618385808c370ccc30d49ab861215f2352c09106bd137626e819e8d471a9412d86a2930b00fc01e81f69303127c4c2452f869a14bc23d461986660cd430c42c783da26040e542c5858e0b1402449a9869a222a466c23305e9222e29585290a0a1f1444583288f8f1f1c405487b861a21ea171c8cd05c5269e199862a857712543fb82bb07b1269615983568a2f059412a43958a2e0e524d1c17d11d526861d1801b01f5194e02381790932194a4cfc06101092676226848c932700144c9499b835a1fc24ccc009001a0b62332c6650a850d76020835c874f0e041d3499586662652169c2d308ad265e002800d0485265619883350c21264e00480788c5b262c0e5457f8c5a0c44186857e8c5b0c1c187862c93231a8439681a70ec1263e15982b507f126360e6898b8332066c0074989870e03b24c3c1e7041d26160f3881e93070134168498182f212324bfc475091920060368801019d11b61f6846c92fb0f441e6897b8572093a4bcc0e101f5169e078819e87f312542d343ab87f212641d548d191a211524bbc0110065188619a83310c4125761608364919f0464395461d887a072a2d7c5af06760cf42cf45af8c3a0d0c2d7488d8036005c17a488b88fe0224446461b866a186a291c523110d0eae0f3893685cb233c172423d87560e9411e888a8b4f112424540f581ea067a113c225044d1676035895c86730ce42ce859b0676169a2cec33d0686184219cc33f06720d042ce49758302054a4b9c7e308a524de49b848e92e3112c1ea496f8f820bbc178821900de003a4b6c3170b0525ae02281f692d312541ec43d387a60eaa4b3c00b000e01e24b2c443093611e24b1c1db08f9258624c848a92bf11341c083d48a2f13f428b4941889a0f522a2c9410a8914fe0d0853f08f9257622b895b8a5613ec16f495981de08a41d4495791a211621fcc1e707f125561f6838112a512961f684a492a7112c1e5495189ae067a2aac06b0aa9253e332852a8a9301ac2a4494d803604024a5c00702012526217847882b3062c0ac43f989320fe203ec44300f9251e11787ec852f006c14b44f989f2115a4a2c23d128703e41d449418a5a115249fc8d108ad069646681a487f30fe424843d98892123a094c05700f502ee05d812887270f641c948f3857e23ca491c411124522261988888927b0394088493b8186025a471c41111c522be0be88ae9273076c23f4527809a149a447c40d111d1fde24a87f68f9b05d43e649378872072a49ac1e7091924ce0b78112926300240018100925f036c088492d870610341d248b5916a0ff2495c497091d24a62c589278aea08c42be490f809e0dd2479c25b0f391ece48787b289530a6c254438b8882086c1c5800e8deb0efc4794149873e006c07f83f50292118423c46e98dd2046437a4925881e0e3413983fa818b03140fb49238262054a490c01500650e4e1bf839308a9247e19982dc8f8f1f1c22b4021814e0082278c2d90881080e10183690a1e13c248ec28305991e763ce826104ca1ec23cec79704d21e7237ac1170de9246e0538022923310ec17a491785160b32252c381074508261048478858712941614915894e1162489c37108f11da612e82630ed1242648484549223244412e825b0f0124463bb82670ee9243e12e825b04be1ee226ec4dd0729227e44f8454921b0ccc16f46d98dae096c36c490b822e1c02484c52b09b206823d9c90904ce09a43d949098f5a09ac3d8490787020e921e9c3f507e60e041d443cf87a610d41e7490584b21db2481c41700620a5a3f8c4490fe1240612d82610ed11c7620a84788d270bec34946e98dd2047438e48ff83ce084247ec119022e1bca47dc38107a123e608c874e91ef10ec21f80ec91eb018c02c80ac85e7001c00687c105e523ce15c8254918f0f1c46348f1883e0e241e548ef850a23b610c827491d7039c0864227844e1102275c059000a01ca26ac2190032) (ReplayFast.packedGroup 6 0x18ac4f2830908ae0d3421c855f0666222a07ac4d901e908c6118833f05b9279622686408abb1044098840080670134019432b8656076c0ee855c93c7030405549e188560ad420048bb8096050c45d49df881e21ca454c0db11512476154891c8faf0dac3eb49dd87060ea237ac2170de9276e20887e4900b013c40241bb855a06ea4ecc047021d20160b98804908f011401e80430322219c1688847121d275e1e3810e93ab088417a482f855e122441748af82ca1f3a454c21b115117d60588096824b059c09245e182960da21dbc3bd076d177e01380b08b7b096412d87a28a2b029428a45bb8bc207542fa45b983b6178223ec47d0b7207742de447d83b607542dd432b865615b21adc35b08f916060ee85de8aab15542c043c9857222bc1e4800d04a9274e00c807a84070cf410146ef8dde1c1c08b87308ddf046c08f86e68dcb074406081ca8d83047c08d86c0812b018c04a45ff8dca1bba2f6c5ed03aa17fa4e8c005001a091a30ac34106861852345c26904ca1a2a1e5c439087a0f2a3cec3d704be1e72372c11b0242047c37249b585da091a4a7c44d071226d211ec413047921a61f380f3129e115210fc21f10d20a4a4e7c00d001606721d1c413074526de1c089b6923308e448c8618939b0f9c4d849cb856a09d24a1c415047e250a4e4c1311246271e0ab89c5809600d21c3c38701ee186229dc2b50a75270e13883fa8fb3006c3ec8246938303cc07885ca937f0a2443c49bd869a0d1c2c449bb88220e241fe49b9871210741fe497583aa1efc0ff812312e926de0ba83d4936b10741e54541800a15024d9c17b11d526c607988d08e4310541d246f9889a10741e646ef8dde046408b86f88ddf1bbc08e8720935b057401d485787f2215c3fb447b869211ea400c051016a20024d0c013113524ee00c82ee8cab07740de46098262073c0e580631275029630480a50ca9182605386548bc318240ee85e08d5f0aac129465789360c6423346558cae028432a40a5814a1aba1eec3dd132b0f841f3864287bb19141ee864893230fa4322498d837201ca43bc0e110ed261e18783eb0fc7114c3f185a692df11441fa4957893e08424a2c245001601ca42ec377055a2172487c03d008a0b32472c00311c923f620287d0818f031c04341038036003c11b810291cb002c12240a38146008a449c41112c9220624d837a82eb038c0ba810c90df0a9c14d83648e8710343a1485982fa044a253c4a708ad040e00d810290ab11d425247c7861a1f1a424c2b304e920ee207807c865b0cdc239419983320cb23fac98d00ba003a3aac3b507621dea3a3c1cd086614923a2c0e702211d0e1c183fc89ef13ec27b46f18712199236ac2590f4d1ae633281310c39199620888808c9b12644c3463f806221ba310c49f06f1186e20b89448c33104c449417f892a05fa307c18b031201221ecc3350a4101d600c87eb00e905fe224848b02fe0f62214c44d08521232300c06b034117e600c8242858f12340bc82c7039e018c04b45e383d607a402445dd892e07a4246817311c9056601381588ac70b5c04e4547816202bc02b88b0857b0d5415e447d88fa183a2a2c1170e4514be09c81fe8a3f08dc16a82f4827f1d0c09f86f082db05b40b983fc86eb0e0c1d283750a13006c1d1418d8086063206fc43d01be2682283c0c10139140e0048854844b089413a40bb870602ea267c75302321cb2047c08f015911f60ea85f886b7076c1ad4311862223f437343758706100441083a486d3005428f4311823a0c4205dc0bb07f90cbe19d832e86b707742f1432f85820da2196c75502321cc2037c7c1001e01bc178432b83aa158a188c8fd0e350b3e00c8078853307742ee41b980b2016c22041a3835a11a20ccc12102361c6a093c1090fdd02ee208838301760e9407b83a30036100410c82b504ea23bc007889d00ae02ba05dc411034606642088445073e02ec252884881770e0c2088401056a10ac0cc83830822100415a8419007e010c0b9817d02fe104446f82cf07061004068827506b6002c112809d0706104420088df0faa0e7c1eb80d1088a049c23c846108c60bbc0dc831106961d8c3bc87830e5e1ae43a3829901b202ea188c6010c3e18ac2f7822b03ae1d6a0dcc6410c6e189c1608310824f03bc468864d0c7e0d24093819e8333104406881a303720662179c049004e23a20dcc03111be05cc0ca803d11d1068e0ab8153004e20ea0ccc0d1082225941c18401056a03dc0cc88ed0745066615a8383088a09d40058225033a11041de844e824f135c27087c50a6611ec22a864c81a306e42228383082204c41fe8401056a049c13a821907520344137819905e6009c0d1431184560c443d141a381de11e405780b1092a022403486210346135c281832c833306e40cc84450706104409883fd08020ad40938275044a08641d183a9083211e425084a508c2118c497853b05de073c4ca8089010614bc4d68990837311141c1841102620ff420082b5024e09d410c83a901de0344137896508f2125c0dc814b016202bc03480890346135c281832f0c9906e609380d108220e0c098840107fa0ad413a821907521114112896508f2125c077841902aa009c0dc82f500d202a40d181cf09ae074c3e2847d0c9906e630c864d083206e40248091039e02b40e980690cca))) (q (ReplayFast.packedGroup 6 0x1aa2156c2ad06ed1dce027886a870f0e1c13482610ee52416519878891ef241c4808904919b08e4164483f88261fe23f6c2c90b791e263c2825b0ef5185642988bd07f117b62f6876e8bf70fb446a44bd808e12f22f6c2590eed0e561178395128d159638081170e550e1e3c2832784ca1db2045c08b0b65026648c8239070e03e404c42998676204a0ecc471053106ae22883f28103076404081aa824b0d1c1934107820e04922a4c5490ac916ee08c874a8aa7154c2be433786820cda2d5c7c1025a23da2d0c49f06f50e161c28a2e8b370b54466432786620c9a15ec9410579148e29183fc8347126c0d1418187da20fa09dc181027508f6002823c8a9710444e44375881a0dd205dc41101750cfe2bf878885d7110410d82eb0bf1065e23a81528297052c0cb406180c2021219bc33f0a950a6619b8298866b16ac30a85a085330cd42cd41d78bd617b40eb82988903030424045b9887e10e447587ec886716e42dd43cb88660f2a2cfc333066a184a1a1c59f068616a22d5c6150b55179e2fd81d50bcd167e1a0833f0b3d17de04980ac8b6f16dc2fb4a3384d2097c3ba4a3186f60da40584a2f846a0e8a516c74310a2108c13a48fb870223ec10b897c8c5308e41d1458586120c341f0862881971544065858481bf10f406f83a48b430cfc2d043138b060c4c2bc4a1b801a001c07f43438686184a1aec03d06b9280e10b897a82ab054c5018154927724ec17842d386620d241694a15861215e2503c1b30f1123c601880ae849309244ea4881883e108402442b1883e23c41588872907b2854439483582aa038450141ed940e0d4c0f3888109320844027883d106a286c0f64925883a2492425c03f10952496492824f129d28ae00a88a494530244307486d90da083a513c1b301ad289617882f705aa091400a80b0944706cc10942f386a20d4c0f482f2944306cc39f48419082054a50fc9cf13d5287640780830159243e060890f06f20a2c0574a1b8872280250bc9d5142e0d4c41e4a198446199250bc49706f528563f083d4921f243c1bc495183fe048c0c088de8947105c03e437f81e60dfc25189509427048c1fe4a11882e00c40ab4a0f87ea236e4a786f90faa27b2430c437044a220c43047ab8712107420147a1809a0b3235ec7ab0f420c9435e461d826218742ae40398072236c00882f4936f107444787430fc226da506c41d0de1239e20e88e69347104423c499d871210741fe847511cd1cfe24f82128e0b1c5408b873e8d871b0c38283630e011b360d9864c8d8f096436e4697822e1a5a32bc657063210dc17846c18d821b1c08b86cc8f7f10543fc452f83aa14bc3df47b1892e2672253c309094e0d043d842cf85da0b3a4c8c44b08d523ce20e89408f630c2416e46d591e61b543d843cb887a10e421f83d113460f2a3dac0c70a6e25a232dc65105430fac4c8429b85360a9c15087b4827304e432d4a0b8882220e15982248c1b17640c3860c8baf061c2eb40998f820bd2033c09900cd16961ab835f092e12322cdc59b0b4a0ccc4414a0990ce011c4fe4a07892e0dda502c55d056a1992501c0130201168e300862e8b3318e41a58646896310441c7812f07f90cf609884b0865f0cbc2d1833d0c3d025606081c50129165e01e804505a1164e2c985990b2d28060f381ca8f170d0c2b747558f161d54398455380d6154a4ffc18f0ea1134600d84d093fb013c16848ff893223fa3f6c439087a0f3227bc409080e170a136c3070fda13dc13649fb87e6217a4b9c973034127e620e887293ef21444e5874280f7002c003807a8b63179420385f28a3b006c28e45938b2616660ea81dd0b310cbe19d83430b61028640480a1065d16562f5806b0b2919162c3856b0196154a092c2a7024916762d9862f0b3a19124f9c41d116914fe0ee853e80c7018c04d49ed871227ca417c0c9105d194e0218652918b0464462455f8862157a4eac49f06ed1be61c486f8937f125c4f6485f881a217a3ffc0bf0ffd0b1e02689be829303740a441ed83da0b1a329c1e90ca51e6610b89d485271f8440b82928f2f005410c82850489081e10384788b7b1e5c12e85bc8f2f1e6413182670f2d1e664fb8798920f24043ba455f886a10f42af436582f6044a193c365064e0afc137828e8407032c101483f8896255447d883f120d018602a806105e1092624f824901ad211620b87f88e3b1f8442244f9888a1c720dfc1d5037e028427c49f784c21eb22dbc08b0b6d27d615782d093e71074439840308221f322bbc30b060e15da123c2ed048d26d600c89b482cb273c0b2407980320bb43f5807893bb0e6c1f8495d863211ba182c40d13b908c61828230905b0cec4ae44898912032441649f1816a033a4f7c3c110b127b62268351084e122a123c01912ce091a09dc01f027604fa4f5c165049d216e0bd885a847b00240068997047a091a4f4c55100d615ea4f2c0af002202b24d2c41100f923be02b80968ddb004401a455f82ca0942291c40102ae0ad447744bf882204c40ab430182361bb215dc1e7057501ce005800700e5085606189a481af127c107407f882e0b32000c55f05b6279404f830f08ae14ac29484d90a020d34291830105fe01fc10a819f0342035c0368001097d279e03481a0911706ac17c847e8abf2794315855f03ba0c241a688a08abf) (q (ReplayFast.packedGroup 6 0xbb42fb400188a2018c05d809b125a0fcc1c186a90f56113c47984550a56136428285a7000215640914001925a114418283f30706113c47982c9047e08dc20684450f7e019c29184a10f8201bc007812b02b20bb447a808f009202b422083b7057a0224000826f1112180a091c5cd0b860b0416985d88137103422287d1013502ee0b6806308a202ec3e1845100c605b405d841507060c14291812b01a224b43548123035e0b241f983d5089e0c440f981950a8a0d742538907022e1b0a091c7ab00c605b420a8383060a148c06884530a5613ec27481230452086c0e08655037a02240e9828112e6126403480ab02860842140c91f0c6d086e48f85ea8177105422287d1017505b6228816d060a08a43d587c308a61f8c29584fb123e17220b6c40d088a1f44140409b925a0c141f9823f046e0e0c354840d0136086c0c7816d032a216c01388e1001d02ee0d78383125a1aa4182840d088a0a04068884f07e61fac4cb819d062202ec45d80b105d613541de8872850324b435488b483b3077440541d780d6256c22940a180d60b8c300409b937e23b44fc4063860a075c11480630f56111422a852b0a6213a427d850f01360ce40ec896b0f8624242ca89db05ba185c2d68637014218aa04dc7ab08aa14ac2748451125a0fcc18281d70fd6265c206838300c6111424f81d912d6067429185a50246242404d8594843706cc18841d78f561154295828103b2105422883d3047e271c0eb830d04350a0614087ab08b214ac0ec806303ae0d2c197847286971eac22c852b08e213a420a845107a608fc4e38123046e0c5c31386550bca262c4d44317882a11143f2421b89d2086a140c7ab08b214c4287852b09d2076420a806308a20f4c11f89c703ae111410d87e5137a20b210dc123125a04c41f985ef0caa1b6432041d984360c5c0eb87ab08aa14ac26c81d88437075c10d832f10f9086e3d58453080a14c4287852b09b20a040eb8063088a114410d8833060a24b41f988ed13f208244c84281861e24b435486eb0f560c0c22c852b0a621364287821b8606075c228892d07e607642d385c3105a1b641a585d883b3169c2e641d780c6127c27c87ab1196169c2ad41b18e0604743a9409b8caa16dc0e0406388a20c14496895f00c602f435481af047208a42068383013607cc0eb8544817b1aa43d483f2813704c42914063861e018a033c12f0962214420f827480c717c4182895f12d611440f98137045224b41c187ab088a018c4cb87eb033a026c1d4821b078a0ef40d7888f03ae076410c8359109222643b186690e461d7c3598767102202f414081690951018e182823713ee0c144af85f112d6018c0f9845103620cac3b0406388a2257c097838312860c1411b81b105da003c3e085f112d607cc49686a907e6019c03183110a8a271428a406785da08dc22283b7111e09d440d804500cd17c6182895f0be225ae2a58015097d17c60d585f10f510f56206838307a9257e49686a908a222d60d7818f0621220e07888d08c67092c31941ab835624b242dc12f0175113e1df87d5111d086e227821a907b0c5448f47cd89ee204a3d5c3d7125915162a286fa8603047c18043a9881a0e0c1d440ed888203b43e043ab933a220c3d54215842a0eaa305c3891079175e2eb860a8f630f5c37c89948f530e0c206844d083a20f23cac425084601220a5c01302951e461a88435090e255c45d88a5000e22d21eac44d083a17c44fc87d507a910a624c81e9085117c620e8175137617c236cc41d0db21aa44af46d98f520fd22acc30d0ab1194e32988b683e3125c20e89bb11ce1ec409581f08d8f17c437c45a5889a10441c488e7141627e21d4c21b075114361158570892710041fd8425116d07c61a981f0826b04d42868043008e10942d28492813b141c04e80c309210ffe1fe83ff071a09d230fc42307f513c631c84070c3d086e10d84f08907120c42483fa8be30e2420e844d0f9a26741fe885b12fd0d6e226835a8b27103c42745818662269a253c5f103b616021e6c6d904c21b1a11ac235001d0d6e1c488ad0f9a0f320fbc1cb0dca07da0ebc59303ae129c1ad477d8f2209843ca455f8abe1df240dc087008a23b22edc1dd03b6176a3c6c26504d21e3231ec04712d5180e40d86408be317c40ea86028b7f0d1c31e440993c2101c20485be938f271c0a949e18b8a102c30945158a2a164a2b4c575080e162a065c0cb0ad1218e139886293930e34201499186aa26f43c344f789ee173c20586228c7b0d3431e49478ab610242c5432387ea0a841914941845a08bc2df4611845a08bc308485d84e6214219fc83313f90c8e191833e8e73250439c47b990ba0dea03ac2ed00e91e4e0b788ea8f1f1e4c130878e8e3f1ee4135871e921f04242a847b98e3e098c13387a68d57032448746a78d4e1aaa38fc71f04c209943dc42b9857225821d9c3b30b0d1df63f089468d5305d44f787428d471aa435143b3858215d21d8c49d13210ebe1d783b107661df21d7c727075e1cca4a3c8bd0805250613382630e6d241e393825b0e5521ae4f083fc8f531f841df888e82f305e409a47a384460ff238fc7a904d21e8a37bc815100e0842375c6eb022e046437b46eb8e3e0474375479d8dfe096c38047398e72098439e473b8e72096439d46d58f3a1b52354c26104b2) (ReplayFast.packedGroup 6 0xa941ac8727102e193c1778437087e22ba1acc523054b0bb402787d311b10a7640b872684d70f0c12841bb80aa0b3c46c87e10106052639483250d61013e0a48041009e134c392404f809e0576130872a8293241c027c64f009e013438d865f0d9206ec399811d0dce0a9413588c5099e151c39388d90a0e0524255871906b20574394829d0969151e0dd8733009e1c6c21088c484d7098c135825d0e4a1cc437a8726854b02e4152853f8e5e1cb4131825d0e4a200c39342a5817202dc397882f0e4506ee29f872d054a1cbc01e81ba854b1b2405c804d0cbe0a9c027871b02c20a9439288d906221f3c3f0872910e204dc0fa453f854a14ee1318724838f071c38c42a5902e1c9c152852384ba1cb2152c8170e4e0a94027871b02c2013432f86c90a4612d425583110a0f006c462839f0a0e286c09b802510ea09dc33d82ed096d148e36480b3016a145635880830d31141e12289b504ee246c33d44f18886125429242d983ea140c16c44e788ca15dc37544d588960c7a25fc44b08cd09ce33c81170cfd09c61388843111d08d60188383097e0e0c30d889d11e2015c1398a11060a04bc11a4273873e09cc07b44bf8c52151c39041bd913a01a40d084d709b2139c276895103790cde2228336896f0e7c12043e587ca1baa252c3f50cb51286002886488db259c058441581e603c42e84345888a12644264299889611b2015c3830c3604c4332855d10ba18b44c5853b00560a620c0c44b068905f60c0841503ea0e041f6844b12fa1ff4023817d049e25520c0c44b07da0e042528181042e12844be44a9883a1232250c7fd008e134a1a1c3430c0903e6079858a81ef03e407b800e88ff1c8c08d876488ef0a7425b4473873224c2238c49d0421114e1f68720889f03c42e243d384ca0f4a017c02f020110f650f824e86df26840a8836e88430efc45e441f80ee19ca205c1c5115510064cc80e087f70fec200855687cb0f94374811d02321a4a200c1870ab50fee0c3856a87cb1ba417d86970d290f863c6877c867327ac457833887ab107430543d384be1b5a1dec18f10ce013c1de43d1808e20aa180c3010e2e045c3a043bd808e01fa1dbc3e307d2190a1d5c1710fed0ea61b288590fed0e4e34282590d050e462698776871b214c45e848a86bb0abc1fc435b937a1e0a1a5c72705461cba1a2c3ed08d10d0e0c385ce86730adc1bc412d825a262219bc40d0fa10cbe0398798864711d4109427384e618fa019c01300650a563f0829305290ac61588924852f1b14388870b0e2a0d8c308402f805e0a5a014c40f0932083c3f98028861b093c3e782b70c410aee056856305e9076622881d88053079c0f588e900520aec2f142eb88a20baa179c3ef0ca10bae1c881b306450af615e8189142d0b8e006894a85a7272c20042bd93aa255c47f82f280d703f403542bb881e1e544e142b5937205d437c42ad883a0d6a0f1c8ef05e900ae098887f140a00ac0f1429982621bc421081f685032734000858a84eb1f14271888a83e328340f841ed866e1e2c2a641dd85e224ec4a282ee83830e34431418b857607b20b6c49f1461056623a86aa82470e244f9408b92820e4a035c00100d6062c0458123038205640f381eb02da1e520ecc49914450566000806b0316022c0918159038105b601380af0162015c2834159893210440ac85e302da0acc3f983fa82db104424c894912c1048e091806b08a210740e081b302d9070603581a988a2126440f4123800201ac0c5808b08a2048c0f381b3141e05b6000845102d9048e24c8123091a12444148833085e0d5c4c088e90f22213a0b6c3ef02d9062e24c845107ba1ec4226841d071205d424683ab07fa11dc4d9408b80d6062c0e089b1000216bc4098001035213c42d8808b10f507064e6800103161154295823f09b20ad20d4c49903ce04c430489368317273400088830b9d041e22886cc80d707641f380010382076411b806b020e0ab40c5410788a200040e081d9020e01ac0c5c6390be607743e341078a96001c1ee838905c501ae0ec81c100021144083823707ce01aa083c41107ae26bc510842f08620f7414c82b108021f5413a83d1001a2052035c1c103b200040c5823f026e0f842f982b50c5e16cc26b81dd00d61f1427184e708fe06f40d481070a7d062e0e081d907ae000422889230312062c1ee83890aba0a043f083ca83b327340ec80010c8d07664e680010c460bac19d82d3057a1154294800103b2204a175c2bd000218e2169c2d303820ab62088923097e056401682ad03c6281421e82230126224215ec1c1047e2734000859f05790b4e00082d3139a16bc15e42e38aba281413a42d3838208fc169855310d10b4e0008343057b15a440942b58b4616ca156c1310c3a073c35c82b514510a660a180af02ee289a140c41102621994372888110d508fe22389ae83b31f1427881d90b6107061f581c0846f0f9c3234227942a21f210dc3e50b9d070600081c11362115429584d90436169c2e0421b88aa14ac26c821b08160a644e0819e8437172c19d87cc8383000422881c101e606cc1fa87068383070400088830ba50706228830f0366035c39f81d311420d143b9862082db0d9437741238366083205dc9cf044d026e07886f2811f0ab41bd406f89321fe2033c383089e23ca031c06f001e)))) (q (q (ReplayFast.packedGroup 6 0x127417b816d09f2289201ac83b093a00d42d0808f013a1e84058409d806a127404785a113aa20ec22187d10f7201d41088057091201bc47f809c806b20ec01a849d01d6112c23383d702b7090403b856903da056c183868d124e14320adc56f02b615e20f6c1ed0a2603cc1ca815b0add00d601a88530d5e0dca01ac83b006a0cd44f485730af608ac18382e4806b01dc41d8277057e00d40f6821b04960f8c114899704da0444084854d0cfa198405386ca843720ec084821b1096044a01ac83b009a0b1c01a80050222042410d4277907612742de8997022208f412584b70f721ba205fc0bf023e046c32c4271882e2592137c8b10f96140a135c115127a0d940e54257873e0fc2121c2c9076603e438482630e2108f63d987fb0e3d08b649888b084470a1c164421b8e76098c12e873484330944129800d13b1083610683b10b1d083624e83b1021200441b289330419081e197824e83af0efc3f383f8838f047437f417382e60eaa0e0c38505c5064e04981c10a4a088c207862d09020ff20bec17d032506ee493851282870f4c0a141b7816e20e20d2c40d04e1064e1c08452831b03042054183886a120a033c0670df102861a080a082d70fb41d3416786ca00420aec69104c21a3a0adc22d080e0fa407984dc829316d41ed85b2828f069417041438dc2096436d412d8f2a2862094c6190001046615b82b8822f160c2b8833b09b503de4ea85a106a6226c47440eb87da12fa069c449063d033e12589e8819314241d240bf8cba045c33140b383ca0842054c3af0ea9028e1a081d681370e245094075815e279402ac04d00a901be064835e80c71034222884e80bb1034037405b82120042029c1190ead013e208861e804b03f401285cf036e013a012c05313620092029c02501fa086c0d783e7009f063c1a1809a804b063c2eb80fd082a06dc37940238bfe139c188401f822611344754019893224d200ac47510da0c8a008c6c90146008c029872b06c6007c32f805b0e4a013c03a827710f2027c00a803700321ca4008867b042e009412282db015a0174400869880bb1ffc02e898b00c603dc09640758046014c395836300321ca414f80b90586016c39280a314061ccc0b080750e35028e029890680eb056c029801f0cbe016c3928015009e193c0b581670e461c644608143051a081c0c9405b80a6057202ac28b00fe226a029c0530e4a0064027826511b21cc41558253077e277c16640538046014c34c82fd0539014e02980190e52008c14f80b900aa1ac405f87ff00b60d1c29e405b809e056c02482af0e6605ac0b381c70e45015600c8729064a008a029c0110cf6027c05382c70cbd008e29f872f0046241c397804f0fad007e008867b014e007a011c04f0022014c40182b7049e088402a82f50045015602a804f00a60d6202ac2b7049e013c00880530b3601d2029c2b70a7100663f088d9002219ec00c865f00aa007c05386c880330054027828501d6086400c82430f2e1efc029872b05520dc416540538fc2096c393401984de1cb43948019009e247429d872c803f004433d8053003e141c395401f803e1cac008867b00b61ca445984ad120e09a4261821710061cc4036872f0dea0b6c011851d04a20c6c37383f907da03cc2cc405b8fc2241a00fc72b002219ec00f872504fe12b426182570e4e016c3f0806d05220b6c01183b280eb008c18e405b802219ec029c05100a6145202ac283055209aa011c72b004609a439840238046085c12782b7008e013c28e83110c420652012c27704f2090c00a865e80470574392401180461c9400882630e59008e01187270022148a011c023102e1caa011c0110a0d0066133872a8023008c02a80110e4a006417682170a3617e420982948023016c11e80550cbe008c1b082610e560dac15586c90e5e02e403a8729064a1ac401280d303f6004447780c10e4607f40c6871a804b09f405c804f0c9e132426384ab096600940ad81830092211c38d40758fc2008a02dc0750e560044011826104d21c9439882ed00b6274a03ac04f047a008c3278371055601fc23c4055809e08f4008864f12ee1bb420b805512261caa02ac04f00221bb44bb8023057e0154176871c80ab004403b4023920e235c392801105da006411e836b0e5e01d4094828302910046008872502ba004439280230cbe08f4027864f04c6236439682ab059a0a2c48940118046197c36480a90d6202cc008809f047a015440b872706c2193c06784cd01461b9c08e825d0e361cb4293891281470da4144864f0bc2051c1b7871b0e320d2c4d64055920e085c011865f0d9202a435880b3047a0d8404f872b019e1334008805504d2099c398872d05da0db42fc851d00b623c4051800e804708f400f80230e4a06ec3958055120e099c23a82170e5a0bb414985f88377008c392823d0c9e06ec39682ed12260a1c20682408377205c12e872680ab0de44018906804708f402a86990452027c1b0804f04c21cac36489f1099212ac01188d904ee22e202ac2630e5a015441281bb0e5d09ae02782cc847b08f415285770e5908f6152831c80b7016c02c82170c9e09aa051c4af04ee013c373823d0146047437a865f0e361ccc144889903220a6c0ad803a854b0a9439584b50a0f099c39644b5854a1cac17682610e490d661d9872a854b) (q (ReplayFast.packedGroup 6 0x103c2288091089a0fd41584091939a191c040c3eb0102076c22a87c9113e14cc27981ff02c20a9c46e80b90976106a040c3ad08a20f7422a852909c6049a033c067088a110c2524067888606ca031c1db0342135c26f84d904ea13f427682df04020d0427285430fde020449c896302d20d3c29e4061835a2572016c0770dfa06ec33b4027863a008a012c02500c6009c01681dd035500b60d580ef0249009e04589b7004b018c0128581139a0c4c083402580c2009c0148451004a00b40148451017a0092016c40d0706111442f892d0192037c1ba850310421e8c0e88423032623b2013c09f0052114409b841101a204c45068027067a055c46483ef132a06bc3a4866d0022058c06c821c804f009c016811701260244096406180c6040406980f5046a0004030810d01de019c49f81258b0a234207ac06305d600a430280f5110e034c03180f5082204940fc84ee824b0bac274893f01de25d42f940f580c60bac18940d388a200a401280630f86034c0ee87aa81a7116429984f30a5613a401480d30bfa03d446840d388b214ac27d891f04520c1404584450706034a080c08b084a049409581010e8604cc09a41018052109409281010257011c20884b10256238c1ff8903129a2842092c047007e0b44031c063024a125c4d1802903e213e422881b505e5049624b802903e213e44ca406380c6049419989cd00c6251c1134125939a18ba083c4510b39022e21781070b2604e40458309020e125c21789a3024a04e4045833308ae14b427b8520824b04e409281dd0001049609c83090117112431a808b089a0fac0a588d081eb172429785ea81171124226808b0c920dfc318408b820e125c2178125061e115c296808b0c2604ec1ec408b861e115c2958125020e125c226842f1346102407a808b0b8d04ee4d18408824b273450a8029139a17f422b893f0a1614ac29984e909e604942f4813b089d04960df81d50a5e16a40de85c4820f04e4083812508ae14a4280862b089a0d1c31982fe824b041c09c858105d6049421a813f08ae14ac2068140827f115c29584fb0a0a0b7431c887d0c4609ec3de412582720bac0838581081e04fc22b852b0a6213ec282850f05ba08a40928638827f1604083813908ae14ac27d82dd045204fa0a0c4d909f60b744ac819e827f112422689fa827710d421c887f090a199209cc4490b21041e224857e8177056c36a406b919e1d42027c13f027604e43334021816a0082014c029062e01ac0278029088a12640008107081a0e0c24988610176038409a8a2c81a7140c20082d90ce1013e014806b000207d4014806b000210e421b804f111a034c516802900d6000424c88b701ba05e40f4840d0305034e4108a00809f00a40358001009e11440d980d30c9a050451640d38932082c24380d306ed01ae1a28028809f013c014844d0356194c3a184850351013e014840d087211443f48215034e0dd2014c499005207ac40e820e805306dc228804f036600a2027c04f00d5060e0c18490809f12640e7804113461e54217843109160acc02741cf8c1e07620dbc9cd039e12640f28845142a073c0f28499108a27340db845107ba16cc051862e83cb27340e781e5142a08fc4b641e585020776077893e839f27344c385ce836f25bc0db8411056906de0db81e712de0ab446d41b78932113425441a78d520fcc22683d48347114450340c5818a1fd20afc3ed0896068a05bc0b702be06dc266803a833708ec3e0418b910a0fc20b6c0c1018625a20adc46511ed054e402885682a30c64011413d8a32008c0d6413b827e04ec09e86f2829703bc0d540b383ca024405980ad015e1d1c46181ce80af0a3405780b100ae0b3a097c077088e263208bc8910262066c0e781ef02590406228802481ef20d40a940eb821218ea030c00d08220e3c0978060813b183c191408f911a0402030c2d307f900d63a7875d03fa1b42011c061093a112c2338023078e20ec01a82c901d6023c12085bc8047018441d849d011e03ac2258443004603f404e81510296208c2008154813b1274030844b08ce0f5c41d808f01d6056c07b80b080471274030883b006a0b24075808f048208342bb8023040a02740428116813b023c01a80611076127416480eb048215dc2258467001602741aa87050b3203cc14b40f7841a023c24e806101d608b4407883b006a0b24120857701ee008c10281178f1e1a9c0d3873881ef023c24e806101d600d441d82c9048205b2030c49d107600d4047857705920ecc2c7810904961cf403087ac811f023c08b80f7006a20ec121416d80c216f2047c035022e1274177883b05aa023a08bc18b10761274075816d07ae00d43fc8229080a03e408b418b82da12744ee87f8822f137408b416d907600d424e846708960b2411e40f7893a03dc0b682ef07420e7c4a4846682db03dc24e843708ce0e743fc40f7934a03f204ec1d70b79023e07582510fd9018610c844b078e119a01ac49d06ee00d411f849d006a0dec047883b059a00fc030809d040e1ee407b80eb02260f9428188270cae095c17b40f7893a00d41bd808f10760b34030809d040e1ee40ee80fd044a0f9425c83a9031627b204ec83b093a1684047809d0f4202ba04ec035013a01c441d849d0f7205b415e88ff01ed05b64ea80c31062168204ec0351076) (ReplayFast.packedGroup 6 0x219c4e888f680f71bec08e874a80d3004405c8199141203ba00ec3550f0500560a8801500460b24251833f093a1194109401580460074173806908ca054424e844b041e084c03e80df002a053400888450766242a00ec0690046119424e844b11ee1f84109820f02e200741748139020201ec03980950fce016203dc0af038a030402481190979007624e802308ca112c03488f7078e0ee403d821305ea01f409c843f029a051400e80ec80f700543fc40698046119424e803d008201a417688f708421f841278207001a1fe4107809d027202bc45389c880d3008c23283ed093a01a402084d3022e03ea034c04111ee1e64127405980d2098403d400f846608ec251841707da112c015896508c6118406e82f10102003c02c8931020202ac1888a091221020600480810076028c50884ea81bb105c015846108c6125425189650476112c21f82d70336038c06e85ab03e60cac2a240dd8336037401f804709a6049206ec0dd06aa0b5c21f808503ee07cc195869b0ec20be43b140e381ce038c08588408263055406d819682571f84012828e824b0b444884025804a0b22077c25f025502363ad82590eb9022e35f87bb064a1eda037c76d04b21dd2034c1310efd00de350825d0d39004e12c8684800b00140998552800b01a400980bd093e02c41bc804d13aa023409c828b006e268400280d508ca1dcc37b85fe802701a4058849f002601040258211011600b4037408b893e01a405880130096288a009c06901160354058849f027204ec3ef80bd0162127c102846508be023400985ff06ca037c0bd80ef087604944a9401381fa004c2098036811701a405680c3017a04cc24f821110660644046808b06bd04f6389825b0e1d022e04585dc8277092401181b28273084c015804b029e005209ac1350dba097c371413584b609a4370413382a20352098c783064a1ada030c0890bfd000600088cd076d00061eb800102a20182000c3e3000104ae12d8784820f0c7c26a846880331074226801881ff1b4423286de81f703f407c879c81af03f413980f9023619d2047c03b011d0006000864881ab00042c840c98baa061c30340bb8bb6179a03ac02301aa035c39f815900ea05c416240ab87760f14014407b8ee21dac19286b480eb126c1bc8319005a126c03d83870daa117c42987e7056e259c00680070266048c03a855500de0f840ed85490422026c208810680f7119418c80ab0176214c3f383ed00f622fc171851301e61bf413087008157117418c802d093602ec3f382b7024a273c03ac9670d4a02b2016c13d00ea04ac05d802d0192224c3f3800d000e0884055844901f617fc1e480df0fed02ae09e80c90fce001c0068853005a224c23283ed078e03fc188402d82e603241a983510092012c095813d00ea0c6444980bb10a61f9c006800b000e259c09a80ab005a041e09880fb02d500b609e8319019204ac03a80bb10a6041c449846507da03f407c802c825704f4083831902560902098c0fd00ee04cc28980f907d21c4c130870c819301d424d837880eb032409e831912ce1f7403b836b07f20abc224892b12ca01d40c683f700510326098813d08920dac09c892b02fe04ec14580c88277278c1624131827a04e409880b0827304f418c8553034204f418c830309be13f4486857c826b05b42fa41338d160572098c36b009a0d74166412d87e20e3436a412b881a2592033c06712f104a6033826e81ef019c07b412780ce059200fc067003d049603383388247019c21e411780ce268a076c06701d9041e03385928203019c1e140f580ce1e4a077c0670b7103a6033852481cf019c45440e180ce21da06fc06713650366033874481a7019c0dc40d180ce145a064c0671225028e033838a8137019c104409180ce039a044c06711d5020603380e88077019c070402b80ce11e2014c0670881000618781dd0001009614a82ab1305000601280290f560e0c09483050452020422a85310a1e14a43e2852b0a0a136401580010f8618ac01d8908800300041c18129060a0cdc2fe89630832223c14289e70161009601487ab070604a418282290102009431b4081862a245441e402b80521eac1c1812908aa14ac4d584fb070604a418282290056247c2d6402b8f5613641c18129004a000420980a30c6e06ac04885eb0b4e00ac2e440298102034401489cd142a15e44a3833310f900a618789cd005202242c6408d80ce1f42044c067019223f44e684570a560cb42a780c9139a115c295852d0a1601a41ec85710b360cb427482db143a02b40448809061a1584033850b00d202b404480b1005207ec3e8809b01aa0a2c35180d3079900ee1a488a306620d24405847b06ce07840ef886f00761314046832881ab019c02b87d081a7142c028806d0982132443d80d481a302f4064c9cd08a225b415083f50642068a05ec067135d02e608d877a8123115429584e911a6024432a409b893e27542d080b31061024e03387ca8123106404d408181022734302408181020eb422883ef01220094049845101020f7c48480690b360eb4128824b035e1dea049c28101de02041ef88d08103020405c8237012502e60338093132a0f5c226841d129e02e423a840f0822239c24682810d8e0adc50d8123038627aa05cc09307ae0ad44ca4093939a190c46880ef0502))) (q (ReplayFast.packedGroup 6 0x352045c45d01a9022622d80d480fb112c06a4075800a07ca038c005032901be002856680db00142b6406b87da0352033c005031d018623480d480af11ac06a405188c20352025c31901a901260028644804f00144cd80d480470e7c3ec401d803a1e04011825d0ee9008e011801d0f02098c3fd876c8047035400e87810fb60a64013826304ba1db43ba8217078e004448587d90036003c122401d809200740114049863a0076024806111ee0354002804900c21dd418c86d3003a027c12580ca803b012c02480610eea019c05680d50632012403087750da6019c02582db00d61a1c00e846101061a7c01580b900a202d402b879700da1d443bf84c308ee132c0c280cc80d71b4c343866b014e02c4033c24b0aa1007606a83190039012606a8319009200763f8801c80930354002806705ce112c18c804b06060fb4013808f0e02242c08e80f300221d442b3858310320f440b782030092177c2a7406781aa0c6400e87f111ee035424a844b0842075c245848d049a14d200ec9bd0039012e033878500960bb4193404b81aa019c4b3804b089611a424d831c80970944025406781aa0014025846100761db4033899300de094c023804113ae0654035406f81aa0fb401380931251019e06a804b08ba0ba403083ed078e03842b2406181aa0c64429861506b5012e3ba80ef11ee00ee167824701aa11741cb80d2804f00141fd89fe80470354002849b00461d440c78093004d008e00283fb119e012c090811d008e1e14380803b0045012e4678121023a1e14380803b096e20dc47b403b84e20352013c0d5093613e412080268047231c25b806e80430354181814308ca03fc12c86ce803f00140d6401586161622009c0050aa6028a002c0d5002a001401d80bd0046004c23283030ab6068407884e1028e10b4114822b045e0df42ba83a30b15005606a883b0aea00542be8587003e162c0798231112e13fa00fc0d5093a0082009c01f002a154c01d801f002a01dc025805d0d0a004c12580a10aa101763fd86af117d012e06a85fb0b16035401d8015003e154c03b85fb01e608bc33b87d90d0500ee00a857c803f035400a8023003e02f418e401f81aa005400f803b0482127410987731066083c08288f708da093a01dc0d5093a083c109801f020a008c01d8079016100ee06a85fb01aa12741098833003e1dcc057402792521db200fc0d5002a007c0134021881a00aa00fc0d500ea259200cc25b0d09005606a80150032007c0be83e90b15005606a802300ba006400f817d002a127442288e5010a117c173808f00fa1194073813705da05440fd803b011217fc0a783b30d8202fc13980210d5900ee06a802300ba006400f817d002a117c173808f08ca062403085fe803f035400f8019002a008c02e846508be054401cc2e70076134c4018047137a00e4044830080770f2c1c48028803f035400c801500460174232845f05ce054424e8429003e00ec02583cf084e17fc102882906ae123a025c0d50046017422f80150232134a01dc01b00cd006606a89a501aa0174011801508ca117c17380d9003217fc01cc5030076040a00cc05d009601c404d840d01aa0054011805d08ca1fec09a845f05ce036400c803905da03f4045404b81aa0174011801508ca117c173823901fa012c143809b01d9012e06a80230032005417382ed00ba117c23287fb047203f402580d9026a022e07c80d7017e029c0a4813c8097248402580ec80bb035400a80dd00f901663fd8904802b035402e80150046119400c815101220d5404588f70fc2094c12880450016025c02c408b81aa017400a8151093a022c1f8409181aa008c02e801508ca054424e861507e223dc045c83f0591017600c80e70daa1f8410382b7008a01740f1808a80e303540a882c880bb03540a88019008a0b54032805d0fce1b5202ec0d501161f844c789bd01bd006606a802302a2127406080e300e2117c00c80450166165c09186d48033035402e80e70032038c0a8809106aa26f43dd409181aa054424e80c101c6039c02e82610f4e03a41d9405d81ce0304132826900b9018606a849d01221bda02ec11b023e048439b8709101a1d6200cc0d5004601c422f80e30182054424e805d0032054c164847111fe024c15d81e901fa0ba4030401981aa0174011807108be038c060849d025a1b5408c80190245022e04580fb04d209943cf83250d7503ee13482650f49022e35e8261011503b606c85fe80e3035424e80e900e102be12988f680e3035407380c101c61274234843705ea01c44a488d50fe2083c10988a5015e05dc2af88f681cf035424e815101d20b22071c0d502a2127400a80e303160b22071c0d5004612742328015018223dc129821310661efc1f840df81be098412d879a81bf1e9412c87ae8183035403e840d01aa127407480d501c6008c06f845f01820bb417388e50a820e240568029079606743f0821712f6072420140e381aa008c06f845f05ce030406c80e301ce0e842ff40e781aa008c06f845f05ce030406c80e3011e17fa071c0d500460bb402b40df81aa037606088d50ff6054411189048183035400a89dc80af02c402b8a2a81732214164851f0736094447b40a38c8a107a04ec0d508960fb40c088fb10a902563fd86af0eb609843af40818a8a01ec1e3816f102a) (q (ReplayFast.packedGroup 6 0xc0008005133e017c045802901c211cc1884003800a021402f8001133e0034044802907120014042800b000600240438043000202f400680c5011214dc022805f021e10ac0688006801b0014042805f001600240438045008614dc05e808300c201f4087842b04aa0734003c0a9017211fa002c005001e001c0008005001a0c740098015082e00c43fc8011052a01440344011801a00140038001063a004c00a841702ea004450880db005d00560338018802305d40008005000e003418e801301b2237c00c400d800a0034164801d002a004406e8365126624bc135807b01760302006c0ed000a000400680e904d601443778069033207040718254801b001c002800100ea005c08a8933022624bc08888df007e011c03d800d05a2095405c80b311ee0f8c027828d0f12014401540178002005c0498031046a105c02886ef00d20b8c10f4017802201d403385bb021202e200ac0150212189200ac2c101d5001e00a8001000e001400d803f0082044c129802105da009c47b80d90622066400b8399011604ba010c007002a006c01f811300220104129803d000a003c487806907e2246411c8099112a0e4c47b803300ca029200dc015000a001c00d80dd022a0d94499892f022201ec07281cb0169006e00d800f0b360944016806907e208e404c88f700660694168401b800201cc176802304a223dc01080d905a20abc0124015800e001403e8015013a006c000809d00fa003c01680fd011e105c21d82e70256028c4fa88f6805b000418886ef00ce0144049401b80020104013800f0b36093c034802d05ce023c18880d9003500b60208001001e166c12780490041009e000807305da144412788f701b20c42011c00109420bb4086803f008e081c16888f6802b05d4002800f002a0f041dd88ac8037034c00e4015800e0014007801302ea01f40308475002a0364098801981fa03e407786f2802b01f40308475000e00140078013002a04ac47b401580fa018423a8007004e05d4002800105ce00e407a80f680270e040358628801f0b241d9801c800f004c002c00106c20244016804b000a01dc00380d7020e003c00a867701e601bc2bc80630b190056171802307261a0c3e782610039003e000804b000a154a003c007005a003c12980cd0129003e000804b000a003c4f48007019e1d740848166801f0004025800500ee001c340802d019a094c00740078002012c0028077005a001c02e802d0002012c002800700ee003e3378685003200741b582fd0d11001e2aa81db017d0016000804b012200140508007001e041c00d826b01ce0662007c0a10002012c048839b01d20902003c007003a23dc007802d01220de405682b701860d7a003c0a10002027c025802d06d6039c0038015011a033401a80a700fe264c27a8807062100d601680cd014202c40268916800f1f3c155800712ce0154058401583a600040168021002a1d3c3bc8035016e0d3c036401584b21d343b882a3016d00160168005002a02d4016807500021d6c12c82650eba1d943e7808b024d0056000836b005a01d440b80b50d361d8c17e875c800b00b403a80010096007400a801b004600dc07d80b5000900de3fd802d00ea096c05a875c803700040258091020e016200ac01d0002012c0488901002a041c4298378802b000400e89010122022c09387e706f1003e000804b0122259c007890104a2093c03e8107078e011c020807107720204188400f8002012c4c9809100f2091c01d812901ae04443774001801e014c357800100ce0054063803702060bec007800100ce014c35780ef0e9d0056000806700a6005400d824b0191006e12e8752802b003c02986af0ef20d3400a400f8002006c03e805700ce003a012c0250195000602980010122025c04d800080a701f402b809100b6038c06c801d04ce035200ac01500a60404048809b00ae01f404b8066802b014c00a80af003a039c05040af81be03fa00ac0af0029037e057807d00ae024400a405380a6016e03e8057001f02440074053815e192c029809b001d014e02d8053008e044400680df04aa092c3a740df925e045405780f1032e025e27c83f080a7044c02d40258022014c1da88f8801f003c000c001003703fc00e400182021abc16485770ed208e400083f104ba1dea007c10100fa037c04b805708ea099c00e80250ed2003c12e81c70e9d003e171801b048a003c07e4101820201f406f805708ea0414085801d004a045c2f6400f801e1f6208bc4cf09a206c2085c09704b6133c1e38776820b038c06c801d01ab096c1c880d48207133c49781b0820302bc08083550f0d040605785bf0202092c3bb41018432016a07fc0d504b61fec133877681ab099c130876e81770b0405d40d38092099c12d80fe8103034c4584005800a0202034c00500d1003e00780d481ff03fc06a402d805a0352064c005019102ee00280ba818b001406240cb800a032a07dc0d5000a057a078c0050c1903be00283fa81db13c406a40e7800a0ef2071c00507a10386002881881bf0a6406a40dd8752035206cc0051411035e0c080d4819b001431e40c1800a129a05fc0050a9102f63da80d48173001421940b5800a0caa059c00508f902be28c80d4814f00144c240a392e20352050c96501a9026e23780d4812f1f6c06a40918936) (ReplayFast.packedGroup 0 0x7c002899f010e0214021800900be000c00080ab021d00060028087010a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14961 : (runProg 6 (evenMask 217) (s14961,get4 s14961 0) p14961).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h56 h64 h76 h80 h84 h90 h91 h94 h100 h107 h109 h110 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u67 := (R (R (R (R Z4038 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u69 := (R (R (R (R Z4040 u12 12) u56 56) u76 76) u120 120)
  have u20 := (R (R (R (R (R Z4765 u12 12) u56 56) u76 76) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z4796 u12 12) u56 56) u76 76) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z4810 u12 12) u56 56) u76 76) u91 91) u120 120)
  have u36 := (R (R (R (R (R Z4846 u12 12) u56 56) u76 76) u100 100) u120 120)
  have u43 := (R (R (R (R (R Z4873 u12 12) u56 56) u76 76) u107 107) u120 120)
  have u45 := (R (R (R (R (R Z4880 u12 12) u56 56) u76 76) u109 109) u120 120)
  have u2 := (R u36 (R u20 (R u4 Z157 4) 20) 36)
  have u8 := (R u36 (R u20 (R u4 Z160 4) 20) 36)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u41 := (R u57 (R u45 (R u43 Z2095 43) 45) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u61 := (R u62 (R u57 (R u45 Z3130 45) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s14961 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R u117 Z2770 117) u125 125),(R (R Z5635 u56 56) u120 120)⟩,⟨(R u43 (R u27 Z512 27) 43),Z1940,Z3246,(R Z7128 u28 28)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R u43 (R Z2212 u41 41) 43) u59 59),Z3716,(R Z7526 u28 28)⟩,⟨Z1182,(R u121 Z2535 121),(R (R Z4867 u12 12) u76 76),(R Z7759 u28 28)⟩⟩,⟨⟨(R (R (R Z268 u2 2) u5 5) u8 8),(R u65 Z1700 65),(R u117 Z2864 117),Z5736⟩,⟨Z653,(R u7 Z1993 7),(R Z3315 u120 120),(R Z7253 u28 28)⟩,⟨(R u20 (R u4 Z989 4) 20),(R (R (R Z2293 u76 76) u100 100) u107 107),Z3833,Z7586⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2605,Z5007,Z7806⟩⟩,⟨⟨(R u71 Z322 71),(R Z1759 u100 100),(R (R u121 Z2964 121) u125 125),(R (R Z5851 u56 56) u120 120)⟩,⟨(R u71 Z745 71),(R u36 Z2041 36),Z3413,(R Z7398 u80 80)⟩,⟨Z1103,(R u62 Z2367 62),Z3881,Z7630⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z2646,Z5262,(R (R (R Z1472 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R u36 (R u4 Z1831 4) 36),Z3114,Z6964⟩,⟨(R u65 Z847 65),(R (R Z2160 u41 41) u58 58),Z3570,(R Z7472 u80 80)⟩,⟨(R u7 Z1139 7),Z2454,(R (R (R (R Z4823 u12 12) u56 56) u76 76) u120 120),(R Z7737 u28 28)⟩,⟨(R u27 Z1572 27),(R u20 Z2675 20),Z5516,(R u27 Z1572 27)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1650,(R u62 Z2790 62),Z5646⟩,⟨Z599,Z1963,Z3257,(R Z7134 u28 28)⟩,⟨(R u27 (R u20 Z926 20) 27),(R u43 Z2245 43),Z3739,Z7541⟩,⟨Z1210,(R u121 (R u117 Z2544 117) 121),(R (R Z4888 u12 12) u76 76),(R Z7764 u28 28)⟩⟩,⟨⟨Z288,Z1712,Z2869,Z5769⟩,⟨Z683,(R u71 Z2007 71),Z3372,Z7273⟩,⟨(R (R Z1049 u5 5) u53 53),(R (R u45 (R Z2318 u41 41) 45) u61 61),Z3858,(R Z7591 u28 28)⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z2611,Z5015,Z7813⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z1764 u100 100),(R u121 Z3045 121),(R (R Z5866 u56 56) u120 120)⟩,⟨(R u71 Z751 71),(R (R Z2077 u100 100) u120 120),Z3470,(R (R Z7413 u28 28) u80 80)⟩,⟨Z1109,(R u45 Z2404 45),(R (R Z4738 u12 12) u76 76),(R Z7650 u28 28)⟩,⟨Z1490,Z2658,(R (R Z5274 u56 56) u120 120),Z1490⟩⟩,⟨⟨Z440,(R u36 (R u4 Z1837 4) 36),Z3119,(R Z6992 u28 28)⟩,⟨(R u65 Z854 65),Z2166,Z3591,Z7494⟩,⟨(R u7 Z1148 7),(R Z2480 u64 64),(R (R Z4833 u12 12) u76 76),(R Z7741 u28 28)⟩,⟨Z1588,(R u36 (R u20 Z2682 20) 36),Z5545,Z1588⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z1656 u80 80) u94 94),(R u126 (R u117 Z2807 117) 126),Z5710⟩,⟨Z628,(R Z1972 u110 110),(R Z3261 u125 125),Z7165⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R u36 Z2253 36),Z3763,Z7557⟩,⟨(R (R Z1231 u84 84) u120 120),Z2560,(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120),Z7774⟩⟩,⟨⟨Z293,Z1729,(R u121 Z2951 121),Z5777⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R u71 Z2016 71),Z3378,(R Z7322 u28 28)⟩,⟨(R u117 Z1058 117),(R u62 (R u45 Z2351 45) 62),Z3863,(R Z7595 u28 28)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z2620,(R (R Z5039 u56 56) u120 120),Z7825⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z1815 u67 67) u100 100) u107 107),Z3071,(R Z6562 u28 28)⟩,⟨(R Z782 u8 8),(R (R Z2081 u100 100) u120 120),Z3519,(R (R Z7446 u28 28) u80 80)⟩,⟨Z1121,Z2435,(R (R Z4746 u12 12) u76 76),(R Z7692 u28 28)⟩,⟨(R (R Z1498 u94 94) u125 125),Z2663,Z5301,(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨Z484,(R u117 Z1900 117),(R u62 Z3191 62),(R Z7058 u28 28)⟩,⟨(R u26 (R u20 Z875 20) 26),(R Z2185 u110 110),Z3618,(R Z7502 u28 28)⟩,⟨(R u71 Z1163 71),Z2497,(R (R Z4853 u12 12) u76 76),(R Z7745 u28 28)⟩,⟨(R Z1600 u91 91),(R (R (R Z2715 u84 84) u100 100) u120 120),Z5571,(R Z1600 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u65 Z1692 65),Z2825,Z5715⟩,⟨(R (R Z649 u69 69) u109 109),(R u7 Z1984 7),(R u126 Z3294 126),(R Z7217 u28 28)⟩,⟨(R u20 (R u4 Z976 4) 20),Z2280,Z3823,(R Z7568 u28 28)⟩,⟨(R u121 Z1279 121),Z2590,Z4990,Z7799⟩⟩,⟨⟨(R Z298 u69 69),Z1755,(R u121 Z2957 121),(R (R Z5840 u56 56) u120 120)⟩,⟨(R u7 Z714 7),(R u71 Z2022 71),Z3386,(R Z7359 u28 28)⟩,⟨Z1077,(R u62 Z2360 62),Z3874,Z7608⟩,⟨Z1447,Z2642,Z5222,Z7844⟩⟩,⟨⟨(R u65 Z421 65),(R u36 (R u4 Z1822 4) 36),(R (R (R Z3097 u28 28) u58 58) u64 64),Z6946⟩,⟨(R u1 Z823 1),(R (R Z2131 u107 107) u109 109),Z3564,(R Z7463 u80 80)⟩,⟨(R Z1128 u94 94),(R (R Z2450 u107 107) u109 109),(R (R Z4777 u12 12) u76 76),Z7707⟩,⟨(R u27 Z1559 27),Z2668,(R (R Z5311 u56 56) u120 120),(R u27 Z1559 27)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z1928,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7093⟩,⟨Z909,(R u43 Z2196 43),Z3696,Z7520⟩,⟨(R u71 Z1171 71),(R (R Z2504 u80 80) u110 110),(R (R Z4862 u12 12) u76 76),(R Z7751 u28 28)⟩,⟨(R Z1605 u91 91),(R u117 Z2761 117),Z5586,(R Z1605 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R u117 Z2771 117) u125 125),Z5637⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z1951,Z3254,(R Z7129 u28 28)⟩,⟨(R Z915 u90 90),Z2242,Z3733,(R Z7527 u28 28)⟩,⟨(R u20 Z1183 20),(R u121 (R u117 Z2538 117) 121),(R (R Z4883 u12 12) u76 76),(R Z7760 u28 28)⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u8 8),(R u65 Z1701 65),(R u117 Z2865 117),(R (R Z5740 u56 56) u120 120)⟩,⟨Z654,(R u7 Z1995 7),Z3317,Z7265⟩,⟨Z1023,(R (R Z2294 u76 76) u100 100),Z3835,(R Z7588 u28 28)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2607,(R (R Z5009 u56 56) u120 120),Z7808⟩⟩,⟨⟨(R u71 Z330 71),(R Z1760 u100 100),(R u126 (R u121 Z2992 121) 126),(R (R Z5854 u56 56) u120 120)⟩,⟨(R u71 Z746 71),(R (R Z2054 u8 8) u56 56),Z3415,(R (R Z7401 u28 28) u80 80)⟩,⟨Z1105,(R u62 Z2368 62),Z3882,(R Z7633 u28 28)⟩,⟨Z1484,Z2647,(R (R Z5265 u56 56) u120 120),Z1484⟩⟩,⟨⟨(R u65 Z430 65),(R u36 (R u4 Z1833 4) 36),Z3115,Z6969⟩,⟨(R u65 Z849 65),(R (R Z2161 u41 41) u58 58),Z3572,(R Z7481 u80 80)⟩,⟨(R u7 Z1141 7),Z2463,(R (R Z4825 u12 12) u76 76),(R Z7738 u28 28)⟩,⟨Z1581,(R u36 (R u20 Z2676 20) 36),Z5519,Z1581⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1653 u80 80) u94 94),(R u62 Z2792 62),(R (R Z5650 u56 56) u120 120)⟩,⟨(R u45 Z609 45),Z1966,(R Z3258 u125 125),Z7147⟩,⟨Z956,(R u43 (R u36 Z2247 36) 43),Z3756,Z7542⟩,⟨Z1222,(R u121 Z2548 121),(R (R (R (R Z4891 u12 12) u56 56) u76 76) u120 120),(R Z7768 u28 28)⟩⟩,⟨⟨Z289,(R u36 Z1723 36),(R Z2876 u120 120),(R (R Z5771 u56 56) u120 120)⟩,⟨(R (R Z700 u80 80) u110 110),(R u71 Z2010 71),Z3373,Z7283⟩,⟨(R u117 Z1053 117),(R (R u45 Z2319 45) u61 61),Z3859,(R Z7592 u28 28)⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z2612,Z5016,Z7815⟩⟩,⟨⟨(R u71 Z363 71),(R u43 (R u36 Z1773 36) 43),(R u121 Z3046 121),(R (R Z5867 u56 56) u120 120)⟩,⟨Z774,(R Z2078 u100 100),Z3471,(R Z7416 u80 80)⟩,⟨Z1114,(R u43 Z2407 43),(R (R Z4740 u12 12) u76 76),(R Z7688 u28 28)⟩,⟨(R (R Z1495 u94 94) u125 125),Z2660,Z5292,(R (R Z1495 u94 94) u125 125)⟩⟩,⟨⟨(R u26 Z459 26),(R u36 (R u4 Z1838 4) 36),Z3120,(R Z6996 u28 28)⟩,⟨(R u65 Z856 65),Z2171,Z3613,Z7497⟩,⟨(R u7 Z1149 7),Z2485,(R (R (R (R Z4835 u12 12) u56 56) u76 76) u120 120),(R Z7742 u28 28)⟩,⟨Z1589,(R u36 (R u20 Z2686 20) 36),(R (R Z5548 u56 56) u120 120),Z1589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1658 u80 80) u94 94),(R u126 Z2815 126),Z5711⟩,⟨Z631,(R Z1974 u110 110),(R Z3263 u125 125),Z7202⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z2254,Z3776,Z7559⟩,⟨(R Z1232 u120 120),(R Z2581 u58 58),Z4966,Z7787⟩⟩,⟨⟨(R Z294 u69 69),Z1743,(R u121 Z2953 121),(R (R Z5780 u56 56) u120 120)⟩,⟨(R u7 Z707 7),(R u71 Z2018 71),Z3382,(R Z7353 u28 28)⟩,⟨(R u117 Z1062 117),(R u62 (R u45 Z2354 45) 62),Z3864,(R Z7596 u28 28)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z2623,(R (R Z5044 u56 56) u120 120),Z7828⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z3092 u58 58) u59 59) u64 64),(R Z6891 u28 28)⟩,⟨(R (R Z783 u8 8) u12 12),(R (R Z2082 u100 100) u120 120),Z3524,(R (R Z7448 u28 28) u80 80)⟩,⟨(R Z1124 u94 94),Z2437,(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120),(R Z7693 u28 28)⟩,⟨Z1553,Z2664,Z5302,Z1553⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R u117 Z1903 117),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z7072 u28 28) u80 80)⟩,⟨(R u26 (R u20 Z879 20) 26),Z2186,Z3619,(R Z7512 u28 28)⟩,⟨(R u71 Z1165 71),(R Z2501 u110 110),(R (R Z4854 u12 12) u76 76),(R Z7746 u28 28)⟩,⟨(R Z1601 u91 91),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z5574 u56 56) u120 120),(R Z1601 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u65 Z1694 65),(R (R Z2848 u53 53) u56 56),Z5716⟩,⟨(R (R Z650 u69 69) u109 109),(R u7 Z1987 7),(R u126 Z3302 126),(R Z7248 u28 28)⟩,⟨(R u20 (R u4 Z980 4) 20),(R (R Z2289 u100 100) u107 107),Z3824,(R Z7578 u28 28)⟩,⟨(R u121 Z1280 121),Z2598,Z5002,Z7800⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8),Z1756,(R u121 Z2961 121),(R (R Z5844 u56 56) u120 120)⟩,⟨(R u7 Z719 7),(R u71 Z2023 71),Z3388,Z7372⟩,⟨Z1079,(R u62 Z2362 62),Z3875,Z7614⟩,⟨Z1461,Z2643,Z5234,Z7846⟩⟩,⟨⟨(R u65 Z422 65),(R u36 (R u4 Z1825 4) 36),Z3103,(R Z6949 u28 28)⟩,⟨(R u65 Z840 65),Z2136,Z3566,(R Z7466 u80 80)⟩,⟨Z1129,(R Z2451 u109 109),(R (R (R (R Z4781 u12 12) u56 56) u76 76) u120 120),(R Z7733 u28 28)⟩,⟨(R u27 Z1560 27),(R u36 Z2669 36),Z5510,(R u27 Z1560 27)⟩⟩,⟨⟨(R Z491 u90 90),Z1930,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z7097 u28 28)⟩,⟨(R (R Z911 u84 84) u90 90),(R u43 Z2198 43),Z3708,(R Z7522 u28 28)⟩,⟨(R u71 Z1172 71),(R (R Z2506 u80 80) u110 110),(R (R Z4863 u12 12) u76 76),(R Z7752 u28 28)⟩,⟨Z1606,(R (R u117 Z2766 117) u125 125),Z5607,Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1637,Z2772,(R (R Z5640 u56 56) u120 120)⟩,⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),Z1957,Z3255,(R Z7130 u28 28)⟩,⟨(R (R Z916 u84 84) u90 90),(R u43 Z2243 43),Z3735,(R Z7528 u28 28)⟩,⟨(R u20 Z1187 20),(R u121 Z2541 121),(R (R Z4884 u12 12) u76 76),(R Z7761 u28 28)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u8 8),(R u65 Z1703 65),(R u117 Z2866 117),(R (R Z5744 u56 56) u120 120)⟩,⟨Z657,(R u7 Z1996 7),Z3328,Z7267⟩,⟨(R (R Z1046 u5 5) u53 53),(R u45 Z2310 45),Z3841,(R Z7589 u28 28)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2608,Z5010,Z7809⟩⟩,⟨⟨(R u71 Z331 71),(R Z1761 u100 100),(R u126 (R u121 Z2996 121) 126),(R (R Z5860 u56 56) u120 120)⟩,⟨(R u71 Z748 71),Z2058,Z3446,(R Z7407 u80 80)⟩,⟨Z1106,Z2401,Z3883,(R Z7648 u28 28)⟩,⟨Z1485,Z2648,Z5271,Z1485⟩⟩,⟨⟨(R u65 Z431 65),(R u36 (R u4 Z1834 4) 36),Z3117,(R Z6972 u28 28)⟩,⟨(R u65 Z851 65),(R Z2162 u58 58),Z3574,Z7490⟩,⟨(R u7 Z1143 7),(R Z2475 u64 64),(R (R Z4828 u12 12) u76 76),(R Z7739 u28 28)⟩,⟨Z1582,(R u36 Z2680 36),(R (R Z5539 u56 56) u120 120),Z1582⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1654 u94 94),(R u126 (R u117 Z2803 117) 126),(R (R Z5651 u56 56) u120 120)⟩,⟨(R Z620 u5 5),Z1969,(R Z3259 u125 125),Z7148⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R u43 Z2248 43),Z3760,Z7544⟩,⟨(R Z1229 u84 84),(R u121 (R u117 Z2550 117) 121),(R (R Z4893 u12 12) u76 76),Z7771⟩⟩,⟨⟨Z290,(R u36 Z1724 36),(R (R (R (R u57 (R (R Z2948 u25 25) u41 41) 57) u58 58) u59 59) u61 61),Z5772⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R u71 Z2012 71),Z3375,Z7285⟩,⟨Z1054,(R (R u45 (R Z2320 u41 41) 45) u61 61),Z3860,(R Z7593 u28 28)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z2613,(R (R Z5018 u56 56) u120 120),Z7823⟩⟩,⟨⟨(R u71 Z364 71),Z1803,(R u121 Z3055 121),(R (R Z5872 u56 56) u120 120)⟩,⟨(R (R Z779 u8 8) u12 12),(R (R Z2079 u100 100) u120 120),Z3472,(R Z7421 u80 80)⟩,⟨Z1115,(R u45 (R u43 Z2413 43) 45),(R (R Z4741 u12 12) u76 76),(R Z7689 u28 28)⟩,⟨(R (R Z1496 u94 94) u125 125),Z2661,(R (R Z5295 u56 56) u120 120),(R (R Z1496 u94 94) u125 125)⟩⟩,⟨⟨(R (R Z462 u2 2) u12 12),(R u36 Z1839 36),Z3121,(R Z6999 u28 28)⟩,⟨Z859,Z2177,Z3615,Z7498⟩,⟨(R u71 Z1158 71),Z2486,(R (R Z4837 u12 12) u76 76),(R Z7743 u28 28)⟩,⟨Z1594,Z2694,Z5550,Z1594⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u1 Z1675 1),(R u126 Z2816 126),Z5712⟩,⟨(R Z646 u69 69),(R Z1975 u110 110),(R u126 Z3291 126),Z7204⟩,⟨(R (R Z969 u67 67) u91 91),(R u36 Z2256 36),Z3780,Z7561⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z2586 u58 58),(R (R Z4976 u56 56) u120 120),Z7789⟩⟩,⟨⟨(R Z295 u69 69),Z1744,(R u121 Z2955 121),(R (R Z5786 u56 56) u120 120)⟩,⟨(R u7 Z710 7),(R u71 Z2019 71),Z3384,(R Z7354 u28 28)⟩,⟨(R Z1070 u69 69),(R u62 (R u45 Z2356 45) 62),Z3866,Z7605⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z2632,(R (R Z5048 u56 56) u120 120),Z7834⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1817 u67 67) u107 107),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R Z6922 u28 28)⟩,⟨(R (R Z784 u8 8) u12 12),(R u121 Z2117 121),Z3525,(R (R Z7449 u28 28) u80 80)⟩,⟨(R Z1126 u94 94),(R (R Z2448 u107 107) u109 109),(R (R Z4750 u12 12) u76 76),(R Z7695 u28 28)⟩,⟨(R u27 Z1554 27),Z2665,(R (R Z5304 u56 56) u120 120),(R u27 Z1554 27)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z1919 u69 69) u109 109),(R u126 Z3201 126),Z7082⟩,⟨(R u26 Z882 26),(R Z2187 u110 110),Z3620,Z7515⟩,⟨(R u71 Z1167 71),(R (R Z2502 u80 80) u110 110),(R (R (R (R Z4856 u12 12) u56 56) u76 76) u120 120),(R Z7749 u28 28)⟩,⟨(R Z1602 u91 91),(R (R (R Z2718 u84 84) u100 100) u120 120),Z5580,(R Z1602 u91 91)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R u65 Z1695 65),(R u117 Z2862 117),Z5732⟩,⟨(R (R Z651 u69 69) u109 109),(R u7 Z1990 7),(R u126 Z3303 126),(R Z7250 u28 28)⟩,⟨(R u20 (R u4 Z982 4) 20),(R (R (R Z2290 u76 76) u100 100) u107 107),Z3825,Z7581⟩,⟨(R (R Z1282 u90 90) u91 91),Z2599,Z5005,Z7801⟩⟩,⟨⟨(R u71 Z320 71),Z1757,(R u121 Z2962 121),Z5846⟩,⟨(R u7 Z720 7),Z2024,Z3390,Z7375⟩,⟨Z1082,(R u62 Z2364 62),Z3876,Z7623⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z2644,Z5246,(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R u36 (R u4 Z1827 4) 36),Z3105,Z6957⟩,⟨(R u65 Z843 65),(R (R Z2157 u41 41) u58 58),Z3568,(R Z7469 u80 80)⟩,⟨(R u7 Z1132 7),(R Z2452 u107 107),(R (R Z4813 u12 12) u76 76),(R Z7734 u28 28)⟩,⟨(R u27 Z1566 27),(R u20 Z2670 20),Z5511,(R u27 Z1566 27)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z1931,(R (R (R Z3233 u59 59) u61 61) u64 64),Z7100⟩,⟨(R (R Z912 u84 84) u90 90),(R u43 Z2207 43),Z3713,(R Z7523 u28 28)⟩,⟨(R u71 Z1174 71),Z2507,(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120),(R Z7753 u28 28)⟩,⟨Z1614,(R (R u117 Z2767 117) u125 125),(R (R Z5614 u56 56) u120 120),Z1614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1641,(R u62 Z2789 62),(R (R Z5644 u56 56) u120 120)⟩,⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),Z1962,Z3256,(R Z7132 u28 28)⟩,⟨(R u27 (R u20 Z919 20) 27),(R u43 (R u36 Z2244 36) 43),Z3737,(R Z7529 u28 28)⟩,⟨(R u20 Z1193 20),(R u121 Z2542 121),(R (R (R (R Z4886 u12 12) u56 56) u76 76) u120 120),(R Z7763 u28 28)⟩⟩,⟨⟨Z287,(R u65 Z1704 65),Z2868,(R (R Z5751 u56 56) u120 120)⟩,⟨Z663,(R u7 Z1997 7),Z3337,Z7268⟩,⟨(R (R Z1047 u5 5) u53 53),(R (R u45 (R Z2316 u41 41) 45) u61 61),Z3854,(R Z7590 u28 28)⟩,⟨(R u27 Z1358 27),Z2610,Z5014,Z7810⟩⟩,⟨⟨(R u71 Z332 71),(R Z1762 u100 100),(R u126 (R u121 Z2997 121) 126),(R (R Z5861 u56 56) u120 120)⟩,⟨(R u71 Z749 71),Z2071,Z3469,(R Z7409 u80 80)⟩,⟨Z1108,(R u45 (R u43 Z2402 43) 45),Z3885,(R Z7649 u28 28)⟩,⟨Z1487,Z2649,Z5272,Z1487⟩⟩,⟨⟨Z436,(R u36 (R u4 Z1836 4) 36),Z3118,(R Z6982 u28 28)⟩,⟨(R u65 Z853 65),Z2164,Z3589,(R Z7491 u28 28)⟩,⟨(R u7 Z1145 7),(R Z2477 u64 64),(R (R Z4832 u12 12) u76 76),(R Z7740 u28 28)⟩,⟨Z1583,(R u20 Z2681 20),Z5541,Z1583⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z1655 u80 80) u94 94),(R u126 (R u117 Z2806 117) 126),Z5652⟩,⟨Z626,(R Z1971 u110 110),(R Z3260 u125 125),Z7150⟩,⟨(R (R Z966 u67 67) u84 84),(R u43 (R u36 Z2250 36) 43),Z3762,Z7550⟩,⟨(R (R Z1230 u84 84) u120 120),(R u121 (R u117 Z2551 117) 121),(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120),Z7772⟩⟩,⟨⟨Z291,(R u36 Z1726 36),(R u121 Z2949 121),(R (R Z5776 u56 56) u120 120)⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R u71 Z2013 71),Z3376,(R (R Z7297 u28 28) u80 80)⟩,⟨(R u117 Z1056 117),(R (R u45 (R Z2321 u41 41) 45) u61 61),Z3861,(R Z7594 u28 28)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z2619,Z5036,Z7824⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R Z3069 u91 91) u107 107),(R Z6410 u28 28)⟩,⟨(R (R Z780 u8 8) u12 12),(R Z2080 u120 120),Z3517,(R (R Z7445 u28 28) u80 80)⟩,⟨Z1118,(R u43 Z2418 43),(R (R Z4745 u12 12) u76 76),(R Z7690 u28 28)⟩,⟨(R (R Z1497 u94 94) u125 125),Z2662,(R (R Z5300 u56 56) u120 120),(R (R Z1497 u94 94) u125 125)⟩⟩,⟨⟨Z473,Z1871,Z3123,(R Z7043 u28 28)⟩,⟨Z864,(R Z2183 u110 110),Z3616,Z7499⟩,⟨(R u71 Z1161 71),Z2488,(R (R Z4849 u12 12) u76 76),(R Z7744 u28 28)⟩,⟨Z1595,(R (R Z2714 u84 84) u120 120),(R (R Z5569 u56 56) u120 120),Z1595⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u65 Z1689 65),(R u126 Z2818 126),(R (R Z5714 u56 56) u120 120)⟩,⟨(R (R Z647 u69 69) u109 109),(R Z1976 u110 110),(R u126 Z3293 126),Z7216⟩,⟨(R u20 (R u4 Z973 4) 20),(R u36 Z2259 36),Z3782,Z7564⟩,⟨(R (R Z1234 u84 84) u120 120),Z2589,Z4978,Z7798⟩⟩,⟨⟨(R Z296 u69 69),Z1746,(R u121 Z2956 121),(R (R Z5787 u56 56) u120 120)⟩,⟨(R u7 Z713 7),(R u71 Z2021 71),Z3385,(R Z7357 u28 28)⟩,⟨Z1076,(R u62 (R u45 Z2358 45) 62),Z3868,Z7607⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z2640,(R (R Z5055 u56 56) u120 120),Z7835⟩⟩,⟨⟨(R u65 Z418 65),(R u36 Z1819 36),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R Z6936 u28 28) u80 80)⟩,⟨(R u1 Z821 1),(R u121 Z2119 121),Z3563,(R Z7461 u80 80)⟩,⟨(R Z1127 u94 94),(R (R Z2449 u107 107) u109 109),(R (R Z4771 u12 12) u76 76),(R Z7696 u28 28)⟩,⟨Z1557,Z2666,(R (R Z5310 u56 56) u120 120),Z1557⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z1924,(R u126 Z3204 126),(R Z7085 u28 28)⟩,⟨Z897,(R Z2188 u110 110),Z3653,Z7518⟩,⟨(R u71 Z1169 71),(R (R Z2503 u80 80) u110 110),(R (R Z4861 u12 12) u76 76),(R Z7750 u28 28)⟩,⟨(R Z1604 u91 91),(R u117 Z2746 117),(R (R Z5585 u56 56) u120 120),(R Z1604 u91 91)⟩⟩⟩,⟨⟨⟨Z247,(R u65 Z1698 65),(R u117 Z2863 117),(R (R Z5735 u56 56) u120 120)⟩,⟨Z652,(R u7 Z1992 7),(R u126 Z3306 126),(R Z7252 u28 28)⟩,⟨(R u20 (R u4 Z986 4) 20),(R (R (R Z2292 u76 76) u100 100) u107 107),Z3830,Z7584⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2602,Z5006,Z7803⟩⟩,⟨⟨(R u71 Z321 71),Z1758,(R u121 Z2963 121),(R (R Z5850 u56 56) u120 120)⟩,⟨(R u71 Z742 71),Z2030,Z3412,Z7390⟩,⟨Z1088,(R u62 Z2365 62),Z3880,Z7627⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z2645,Z5258,(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R u36 (R u4 Z1828 4) 36),Z3107,(R Z6961 u28 28)⟩,⟨(R u65 Z845 65),(R (R Z2159 u41 41) u58 58),Z3569,(R Z7470 u80 80)⟩,⟨(R u7 Z1137 7),(R (R Z2453 u107 107) u109 109),(R (R Z4819 u12 12) u76 76),(R Z7736 u28 28)⟩,⟨(R u27 Z1571 27),(R u36 Z2674 36),Z5514,(R u27 Z1571 27)⟩⟩,⟨⟨(R u43 (R u27 Z509 27) 43),Z1937,(R (R (R Z3234 u59 59) u61 61) u64 64),Z7105⟩,⟨(R Z913 u84 84),(R (R u43 (R Z2210 u41 41) 43) u59 59),Z3715,(R Z7524 u28 28)⟩,⟨(R u71 Z1175 71),(R u57 Z2509 57),(R (R Z4866 u12 12) u76 76),(R Z7754 u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R u117 Z2769 117) u125 125),Z5616,(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14961 ok14961)
