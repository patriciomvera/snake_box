import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s31318 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473785) (lf 155653) (lf 155653)) (node (lf 12416508041) (lf 8855401020266358947884) (lf 12416508041) (lf 12416508041)) (node (lf 8043708269824413548682) (lf 8486484176279750525014) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856716849) (lf 675614715594063880) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1207006484530167821) (lf 15436177510) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16174686383) (lf 112162400469046) (lf 16174686383) (lf 16174686383)) (node (lf 48933972254741) (lf 1103464381473275916) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437688) (lf 7010483400919983849484) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143619768341) (lf 8855247886883911794712) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711622839) (lf 102263037968442) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 137999044771866) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408153) (lf 82469278236694) (lf 3408153) (lf 3408153))) (node (node (lf 990895282651873420) (lf 10469851164) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 117111747322053) (lf 16643981418) (lf 117111747322053) (lf 117111747322053)) (node (lf 1603338648727093284) (lf 138000521297968) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3440973) (lf 1071957873766481976) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1204363) (lf 963853892201398296) (lf 1204363) (lf 1204363)) (node (lf 1342130966965346338) (lf 94566456573996) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 130305886871693) (lf 1035947769519194202) (lf 130305886871693) (lf 130305886871693)) (node (lf 1666396739890462770) (lf 7453232278088559411208) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433739) (lf 1117004867103031372) (lf 1433739) (lf 1433739)) (node (lf 12550856883) (lf 9150503894947532996662) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 137998105182220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523735103) (lf 7453367388276404027404) (lf 8523735103) (lf 8523735103))) (node (node (lf 31338296188937) (lf 10201415704) (lf 31338296188937) (lf 31338296188937)) (node (lf 105015911211163) (lf 119860458373196) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 1130534359092019232) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227943) (lf 6789149506826970382372) (lf 3227943) (lf 3227943))) (node (node (lf 2885984291) (lf 8486511165991677591580) (lf 2885984291) (lf 2885984291)) (node (lf 56630687948871) (lf 963880279876485192) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805726941351) (lf 138001460625470) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408215) (lf 107757508804676) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630683653) (lf 1035922481624170540) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511147) (lf 136351522422836) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989319) (lf 1117019159479009382) (lf 6375989319) (lf 6375989319)) (node (lf 9224480056518695862450) (lf 882780299661443080) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812127763) (lf 119856096591962) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930791) (lf 1080963974583681078) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526963769431) (lf 138002265882644) (lf 66526963769431) (lf 66526963769431)) (node (lf 3318163) (lf 1071944679626637332) (lf 3318163) (lf 3318163))) (node (node (lf 50029725442067) (lf 9150548914451132366872) (lf 50029725442067) (lf 50029725442067)) (node (lf 174826577150006) (lf 14228111444) (lf 174826577150006) (lf 174826577150006)) (node (lf 122610177982670) (lf 1130500274633703462) (lf 122610177982670) (lf 122610177982670)) (node (lf 3359031) (lf 7010591501604692099110) (lf 3359031) (lf 3359031))) (node (node (lf 10773348927598900822020) (lf 100067101294636) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259986953) (lf 8412724216084984234060) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630363545429098570) (lf 16845176902) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3342687) (lf 999910174259544138) (lf 3342687) (lf 3342687)))) (node (node (node (lf 145140366901257) (lf 1080963975456096310) (lf 145140366901257) (lf 145140366901257)) (node (lf 16040468655) (lf 1008905281033994292) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 1130496974085505032) (lf 6107603027) (lf 6107603027)) (node (lf 16712130775) (lf 747674506507747340) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 131950724497520) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 918836585679126586) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103971162662587912732344344) (lf 134700241387542) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326221) (lf 111056043720724) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 8855247889082935050268) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 125359358771296) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 1130507971483648042) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 1071947978161979430) (lf 3195205) (lf 3195205))) (node (node (lf 56628540137507) (lf 11543593004) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490487432) (lf 9150548947436481200212) (lf 13490487432) (lf 13490487432)) (node (lf 61030076833871) (lf 16442523736) (lf 61030076833871) (lf 61030076833871)) (lf 3441003)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 12416589961) (lf 8855419034664868462636) (lf 12416589961) (lf 12416589961)) (node (lf 981897982089117834) (lf 1008923971389489238) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7583965233) (lf 7010456377123196321800) (lf 7583965233) (lf 7583965233))) (node (node (lf 112710479093893) (lf 16644137080) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686353) (lf 123157516910646) (lf 16174686353) (lf 16174686353)) (node (lf 1531270608053633044) (lf 1130493675819008012) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056429) (lf 738667310608580620) (lf 2056429) (lf 2056429))) (node (node (lf 18143619768329) (lf 9150404799263056248856) (lf 18143619768329) (lf 18143619768329)) (node (lf 136901614280857) (lf 116561655005256) (lf 136901614280857) (lf 136901614280857)) (node (lf 9224371956382669815962) (lf 1130534358689366042) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277083) (lf 7010483408616565243930) (lf 3277083) (lf 3277083))) (node (node (lf 1297089471455658008) (lf 9150485866255372320796) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 125907571875973) (lf 16644030584) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099008066820260004) (lf 138001057890360) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178833) (lf 1071957873766760504) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597587) (lf 1116976279800709144) (lf 1597587) (lf 1597587)) (node (lf 783720904639398026) (lf 819754095341912116) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1062962225558880396) (lf 8486529217773582450784) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007251) (lf 792708305905909768) (lf 2007251) (lf 2007251))) (node (node (lf 1695919) (lf 1008923973335646294) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 8486466144289054965814) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068439) (lf 1130534357749841932) (lf 135804653068439) (lf 135804653068439)) (node (lf 1040497) (lf 909804096448970764) (lf 1040497) (lf 1040497))) (node (node (lf 84628054252196339615170568) (lf 7822320290746845429784) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9224227824150619963546) (lf 13691076684) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 105785658228184424664186958) (lf 1130504672546062372) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3457325) (lf 8191237164420267802660) (lf 3457325) (lf 3457325))) (node (node (lf 12013838499) (lf 1026906485403975708) (lf 12013838499) (lf 12013838499)) (node (lf 12027736550504854519879) (lf 8855473093253559795784) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 135255434215590) (lf 1130534361105285182) (lf 135255434215590) (lf 135255434215590)) (node (lf 3227993) (lf 107759119499332) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221568645) (lf 954862086109429812) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 8265060178308352278580) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 136347898544234) (lf 16040714443) (lf 16040714443)) (node (lf 2007221) (lf 74772696842248) (lf 2007221) (lf 2007221))) (node (node (lf 12013756563) (lf 123154363039840) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 117660227125306) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882073) (lf 138003608223764) (lf 66526426882073) (lf 66526426882073)) (node (lf 3514795) (lf 90165859352596) (lf 3514795) (lf 3514795))) (node (node (lf 1270064574820999186) (lf 8855446045267516456984) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 105015844192430) (lf 126458199326806) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510338129) (lf 1130511269750145062) (lf 6510338129) (lf 6510338129)) (node (lf 3277113) (lf 828753596270444582) (lf 3277113) (lf 3277113))) (node (node (lf 125905692565667) (lf 102266124582956) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745221) (lf 8486529206778466173004) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175177957) (lf 1130525565817438282) (lf 16175177957) (lf 16175177957)) (node (lf 3424613) (lf 1071978764487688286) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13490069641) (lf 1035930178205564986) (lf 13490069641) (lf 13490069641)) (node (lf 12819226791) (lf 1116991671688314932) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 1130507969201946632) (lf 14430150867) (lf 14430150867)) (node (lf 16577650871) (lf 855760899175251980) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777044238889312274) (lf 85772107743256) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 9076653868811560468630) (lf 963872583295090746) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905947) (lf 1130534358420930582) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260687) (lf 6979977236) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 9150404801462079504412) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412161093) (lf 136354475212896) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023779) (lf 138000118448170) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 828755796904312874) (lf 3211591) (lf 3211591))) (node (node (lf 1324114369164140578) (lf 7822320301741961707564) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 58829979623499) (lf 8855446078252865290324) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503584177088541540430) (lf 1130534363252768862) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 3162479)))) (node (node (node (node (lf 1138821) (lf 774702708119928856) (lf 1138821) (lf 1138821)) (node (lf 101166211170440) (lf 1008900882987483180) (lf 101166211170440) (lf 101166211170440)) (node (lf 42336231399437) (lf 1035945570495938646) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507124990128) (lf 720650711867850760) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7527046280383705464964) (lf 1008916276754251848) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 131953610063926) (lf 3959857203) (lf 3959857203)) (node (lf 134154714497220) (lf 1130500272888872972) (lf 134154714497220) (lf 134154714497220)) (node (lf 2007261) (lf 7453250294686092181516) (lf 2007261) (lf 2007261))) (node (node (lf 48929945346057) (lf 109961363914776) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576050203) (lf 125357748158536) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853149) (lf 1130500274231050272) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 8191102050933888303130) (lf 3178785) (lf 3178785))) (node (node (lf 123705863938193) (lf 9150503880653881835548) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377182341) (lf 918844282260521032) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 138001058037816) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 882809987549134910) (lf 3342673) (lf 3342673)))) (node (node (node (lf 872488965) (lf 10470121500) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1035951068054077536) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 7231979435594699227144) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 1117010364661170262) (lf 11879456909) (lf 11879456909)) (node (lf 1387137825643986964) (lf 8412724203990356328502) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135254360342678) (lf 137999715434516) (lf 135254360342678) (lf 135254360342678)) (node (lf 925793) (lf 828744798566531092) (lf 925793) (lf 925793))) (node (node (lf 101715631349897) (lf 7896161310237346398232) (lf 101715631349897) (lf 101715631349897)) (node (lf 12685107373) (lf 117661971955796) (lf 12685107373) (lf 12685107373)) (node (lf 123710025195735) (lf 137999715794980) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309873) (lf 909817290588504100) (lf 3309873) (lf 3309873))) (node (node (lf 15235080355) (lf 85770363551772) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964805) (lf 8486457149184428113996) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755045) (lf 138001863475268) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391835) (lf 111057654333510) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122439) (lf 98965107064884) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486564) (lf 954862085505450036) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553901350691461298487368) (lf 137997836255240) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8121147447) (lf 74772696924168) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004497941) (lf 126453166194790) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957911) (lf 12483117114) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 1130493676490096662) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 101162049536020) (lf 3227913) (lf 3227913))) (node (node (lf 120407060603027) (lf 83571340296216) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015844192430) (lf 14362329174) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510223393) (lf 137999850012710) (lf 6510223393) (lf 6510223393)) (node (lf 3473723) (lf 8781478932684030279718) (lf 3473723) (lf 3473723))) (node (node (lf 15369347237) (lf 109962706092076) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852041) (lf 9150621000632472748108) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676909) (lf 16442392656) (lf 15906676909) (lf 15906676909)) (lf 3359079))) (node (node (node (lf 1269899) (lf 13422878792) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 1116991672091082804) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 134699301863432) (lf 14698602707) (lf 14698602707)) (node (lf 8121032793) (lf 76971182817292) (lf 8121032793) (lf 8121032793))) (node (node (lf 118209782161559) (lf 6641602569237720039448) (lf 118209782161559) (lf 118209782161559)) (node (lf 66524279136281) (lf 8855419042361449857082) (lf 66524279136281) (lf 66524279136281)) (node (lf 1558295504352788506) (lf 1130496975293464602) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195157) (lf 6789149499130388987926) (lf 3195157) (lf 3195157))) (node (node (lf 88521223397517) (lf 109961632350236) (lf 88521223397517) (lf 88521223397517)) (node (lf 97926090784102505085681668) (lf 131956697071716) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 138000118644778) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 8781532978078582079530) (lf 3342663) (lf 3342663))) (node (node (lf 15503581351) (lf 9150503889449974857772) (lf 15503581351) (lf 15503581351)) (node (lf 12175256455500821782594) (lf 9150611997831264501844) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 131957436235950) (lf 675614712372822024) (lf 131957436235950) (lf 131957436235950)) (lf 3359091)))) (node (node (node (node (lf 1138823) (lf 900803497418096664) (lf 1138823) (lf 1138823)) (node (lf 58827831877675) (lf 8855473077860397006892) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495237412451287052) (lf 1117010363788755030) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974899) (lf 6272640657369000624136) (lf 974899) (lf 974899))) (node (node (lf 1187979) (lf 981896878281670732) (lf 1187979) (lf 1187979)) (node (lf 12282405043) (lf 8043699250522946633782) (lf 12282405043) (lf 12282405043)) (node (lf 52232775721031) (lf 134699570216972) (lf 52232775721031) (lf 52232775721031)) (node (lf 1810621) (lf 828739304229896204) (lf 1810621) (lf 1810621))) (node (node (lf 48930482233365) (lf 119856968712216) (lf 48930482233365) (lf 48930482233365)) (node (lf 1414164371814563866) (lf 136352864600136) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832804045) (lf 1130514567882424352) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 84668301492250) (lf 3178789) (lf 3178789))) (node (node (lf 123156108116112) (lf 9150539909450900865052) (lf 123156108116112) (lf 123156108116112)) (node (lf 8412670170696942895236) (lf 9150539933640156676168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808136231) (lf 1130511271360757822) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 909831584239665214) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1409392645) (lf 1116978478823964700) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 125356405981236) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 1117018059967381604) (lf 7449747535) (lf 7449747535)) (node (lf 2056371) (lf 855758701897170952) (lf 2056371) (lf 2056371))) (node (node (lf 792721505079361672) (lf 119856096428122) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1098979476296319140) (lf 8855473083357955145782) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48934106603593) (lf 138000520839188) (lf 48934106603593) (lf 48934106603593)) (node (lf 3219847) (lf 1071941381091704852) (lf 3219847) (lf 3219847))) (node (node (lf 101165338640520) (lf 954846692342661144) (lf 101165338640520) (lf 101165338640520)) (node (lf 12684992669) (lf 126458065109076) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926708973774) (lf 134701181108260) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3424565) (lf 7453250308979743342630) (lf 3424565) (lf 3424565))) (node (node (lf 1351717) (lf 98967589650476) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 8265105227498765598796) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642341) (lf 16844980294) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162463) (lf 122052099637318) (lf 3162463) (lf 3162463)))) (node (node (node (lf 40133852209157) (lf 1026920779927552054) (lf 40133852209157) (lf 40133852209157)) (node (lf 8707709976289488437388) (lf 981883683269722164) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396716473473078771784) (lf 1130491476527284232) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7986798679) (lf 675616911396077580) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801122309) (lf 126453166358630) (lf 46732801122309) (lf 46732801122309)) (node (lf 100617327796375) (lf 8043681238323460374586) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287234073) (lf 1130504671606538262) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178765) (lf 107757508788244) (lf 3178765) (lf 3178765))) (node (node (lf 981870491076804746) (lf 94568469331996) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5033746499) (lf 14630600794) (lf 5033746499) (lf 5033746499)) (node (lf 123709958095008) (lf 137999850209318) (lf 123709958095008) (lf 123709958095008)) (node (lf 3309887) (lf 1071947978161831974) (lf 3309887) (lf 3309887))) (node (node (lf 125905692565637) (lf 119858310889516) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646788) (lf 1117004866230616140) (lf 1646788) (lf 1646788)) (node (lf 62129856929895) (lf 16845176912) (lf 62129856929895) (lf 62129856929895)) (lf 3178857))) (node (node (node (lf 42334217805837) (lf 14362435670) (lf 42334217805837) (lf 42334217805837)) (node (lf 167133284016172) (lf 8486340043499488362550) (lf 167133284016172) (lf 167133284016172)) (node (lf 14698569875) (lf 137997836943368) (lf 14698569875) (lf 14698569875)) (node (lf 13872496543862660726840) (lf 1071933684510261260) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7896026202252887867526) (lf 7895981166252251250712) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639157) (lf 1035930175990972474) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066955) (lf 1130511268944838682) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 828744800714293270) (lf 3227927) (lf 3227927))) (node (node (lf 846764701413228684) (lf 119857237147676) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 117111478853827) (lf 131956831289446) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731139018789) (lf 138000521019440) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195211) (lf 855785090176237624) (lf 3195211) (lf 3195211))) (node (node (lf 12416508069) (lf 9150539918246993887276) (lf 12416508069) (lf 12416508069)) (node (lf 113813212455107) (lf 116556689129556) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856913489) (lf 74773770174472) (lf 62129856913489) (lf 62129856913489)) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 286725) (lf 286725)) (node (lf 12416589989) (lf 9150548925446248644652) (lf 12416589989) (lf 12416589989)) (node (lf 927853687049044106) (lf 8855419057754612645974) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584161873) (lf 7453160220494521352200) (lf 7584161873) (lf 7584161873))) (node (node (lf 9887797121271134789636) (lf 1138794) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11879686289) (lf 116560447045686) (lf 11879686289) (lf 11879686289)) (node (lf 1531272257522516036) (lf 1130485979237498892) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712106168) (lf 7010501415318493364236) (lf 16712106168) (lf 16712106168))) (node (node (lf 13745439023113) (lf 9150395792063801491480) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297241) (lf 1080966173606936634) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956933029675162) (lf 1130525562596212762) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162395) (lf 999881586957221910) (lf 3162395) (lf 3162395))) (node (node (lf 990895282853224588) (lf 131951865233436) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 125907840344261) (lf 1032298) (lf 125907840344261) (lf 125907840344261)) (node (lf 125909316706469) (lf 1130534360165761072) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457357) (lf 909828286778523704) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335435) (lf 1008889888475185176) (lf 1335435) (lf 1335435)) (node (lf 102816082665643) (lf 1080958477025542188) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886822541) (lf 1080983764853407834) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023669) (lf 8781397851398063046664) (lf 2023669) (lf 2023669))) (node (node (lf 1695883) (lf 1008922873824018516) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 918834387998048310) (lf 12282388643) (lf 12282388643)) (node (lf 103367511405016791359471638) (lf 1103503963892465676) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523604031) (lf 882782498684698636) (lf 8523604031) (lf 8523604031))) (node (node (lf 48930482233353) (lf 131951596797976) (lf 48930482233353) (lf 48930482233353)) (node (lf 102816351084699) (lf 123158993305676) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701915) (lf 1130494776941264932) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 828752498369429540) (lf 3260711) (lf 3260711))) (node (node (lf 2886000675) (lf 9150593952646429409308) (lf 2886000675) (lf 2886000675)) (node (lf 12027664488512367419458) (lf 9150566955237920948296) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 135255904018658) (lf 138001460691006) (lf 135255904018658) (lf 135255904018658)) (node (lf 3424599) (lf 107758045675588) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630814725) (lf 94567328989228) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292621) (lf 12080627764) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 9150666050922397696102) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 882780300735184904) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 1080987065200279648) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930775) (lf 109963645616186) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348761) (lf 16442327060) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326211) (lf 855774093314916372) (lf 3326211) (lf 3326211))) (node (node (lf 50031738724379) (lf 963853891597418520) (lf 50031738724379) (lf 50031738724379)) (node (lf 174830805049402) (lf 119861129461846) (lf 174830805049402) (lf 174830805049402)) (node (lf 1843297) (lf 1103483074916057126) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 7231952430489609371686) (lf 3408183) (lf 3408183))) (node (node (lf 11611185315) (lf 7896026213243641315372) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852101) (lf 1008918473831350348) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630363545429098538) (lf 138004682096710) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3514795) (lf 8781650089261079969866) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10268778629) (lf 12483387450) (lf 10268778629) (lf 10268778629)) (node (lf 11745452199) (lf 1026919678201331764) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 1130500272620437512) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 765688905285664780) (lf 16712130743) (lf 16712130743))) (node (node (lf 47832447000599) (lf 136348502573176) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 918836587021303866) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103972048137830297584074776) (lf 137998776270870) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3162383) (lf 111056580591636) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 9150395794262824747036) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 126458870415456) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 1130511270018580522) (lf 7181475939) (lf 7181475939)) (node (lf 3227973) (lf 8781650069469870669862) (lf 3227973) (lf 3227973))) (node (node (lf 161631833481250) (lf 131952938975276) (lf 161631833481250) (lf 161631833481250)) (node (lf 1663051) (lf 963886876946251860) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 16845176920) (lf 69826438324303) (lf 69826438324303)) (lf 3457387)))) (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 828759099600830600) (lf 9150566939844758159404) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1679437) (lf 9150593984532266614870) (lf 1679437) (lf 1679437)) (node (lf 132507192107185) (lf 693629114103578632) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 112711552966797) (lf 1138814) (lf 112711552966797) (lf 112711552966797)) (node (lf 1080961229026328720) (lf 125356540198966) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531272257522401300) (lf 1103473177566429196) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056413) (lf 8191093036038052151308) (lf 2056413) (lf 2056413))) (node (node (lf 31338296188951) (lf 102264782405656) (lf 31338296188951) (lf 31338296188951)) (node (lf 16711622809) (lf 117661166649416) (lf 16711622809) (lf 16711622809)) (node (lf 15101305051) (lf 1130493677161185312) (lf 15101305051) (lf 15101305051)) (node (lf 3440925) (lf 720660608680460314) (lf 3440925) (lf 3440925))) (node (node (lf 158336117121052) (lf 900805695837372444) (lf 158336117121052) (lf 158336117121052)) (node (lf 125908377247941) (lf 7822338331533634011208) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099004218327990436) (lf 1130514569493037112) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211601) (lf 882809985267433534) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597603) (lf 810733703893778460) (lf 1597603) (lf 1597603)) (node (lf 837765199746654346) (lf 102266661453876) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1062970472097464460) (lf 1026943867457142880) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007219) (lf 7010591485112017682440) (lf 2007219) (lf 2007219))) (node (node (lf 927837190414745734) (lf 1026938372113596502) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 31339638464533) (lf 963870384271835190) (lf 31339638464533) (lf 31339638464533)) (node (lf 135254830145746) (lf 137998775795732) (lf 135254830145746) (lf 135254830145746)) (node (lf 1040481) (lf 76972793987084) (lf 1040481) (lf 1040481))) (node (node (lf 88520954929289) (lf 7896107267041817853976) (lf 88520954929289) (lf 88520954929289)) (node (lf 9224218816401005428890) (lf 131955086458956) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12913153249393756520526) (lf 1130507971080994852) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3178801) (lf 882795693897973796) (lf 3178801) (lf 3178801))) (node (node (lf 15235063971) (lf 1035913683316555804) (lf 15235063971) (lf 15235063971)) (node (lf 12027736550504854511682) (lf 9150620998433449492552) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 135255904018598) (lf 138001863196740) (lf 135255904018598) (lf 135255904018598)) (node (lf 3277145) (lf 107759119564868) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11074117765) (lf 954862086377865268) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 918833288486420532) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 1103458883646619656) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 999873890375745544) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161240211) (lf 125353654567012) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 119859250413626) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287332425) (lf 134706147213332) (lf 53332287332425) (lf 53332287332425)) (node (lf 3383707) (lf 999889283538255892) (lf 3383707) (lf 3383707))) (node (node (lf 1270064576834273307) (lf 8855473066865280729112) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819316918) (lf 14362165334) (lf 12819316918) (lf 12819316918)) (node (lf 53332689952801) (lf 137999849930790) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 828753596807315494) (lf 3359035) (lf 3359035))) (node (node (lf 125906229436579) (lf 7527109346167288709164) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166948361) (lf 1026932872340865100) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177933) (lf 134703731245130) (lf 16175177933) (lf 16175177933)) (lf 3457381))) (node (node (node (lf 13490135177) (lf 102263910383674) (lf 13490135177) (lf 13490135177)) (node (lf 16040452263) (lf 98964503085108) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 134699301781512) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 882782497342128140) (lf 2039929) (lf 2039929))) (node (node (lf 1252047979033067543) (lf 8855139800492854706200) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1515577) (lf 8265123232001670463546) (lf 1515577) (lf 1515577)) (node (lf 52232909840411) (lf 1130491477735243802) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 122052099637268) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305635340) (lf 819740902544556060) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55530505183301) (lf 15033417824) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789635) (lf 138000118513706) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 7453340383171314171946) (lf 3227975) (lf 3227975))) (node (node (lf 12282290339) (lf 9150485875051465343020) (lf 12282290339) (lf 12282290339)) (node (lf 58829174300739) (lf 9150593983432754987092) (lf 58829174300739) (lf 58829174300739)) (node (lf 132507192058063) (lf 138004682096744) (lf 132507192058063) (lf 132507192058063)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 810731505138958360) (lf 1204357) (lf 1204357)) (node (lf 101166882275464) (lf 9150611975841031946284) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535388872717) (lf 117656200757334) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175186096) (lf 720650713075810312) (lf 16175186096) (lf 16175186096))) (node (node (lf 7527046286980976582794) (lf 1117002667811340360) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959873587) (lf 136351656640566) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269653364932) (lf 1130504670935449612) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007229) (lf 765688908372852748) (lf 2007229) (lf 2007229))) (node (node (lf 48932092846103) (lf 112160387203096) (lf 48932092846103) (lf 48932092846103)) (node (lf 32439015923739) (lf 126457259802696) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305045) (lf 1130504672277626912) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 8781397861293667696666) (lf 3211553) (lf 3211553))) (node (node (lf 123705863905425) (lf 918820094346887196) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670172896167502018) (lf 9150503904843137646664) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029942616135) (lf 1130525564609478712) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375445) (lf 104458973921342) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409359877) (lf 954848891969896476) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 117659824472116) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 9150666047623862812768) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 855758700689211400) (lf 2023603) (lf 2023603))) (node (node (lf 10805715081) (lf 1026940571136852058) (lf 10805715081) (lf 10805715081)) (node (lf 1387139475112755220) (lf 9150611981338590085174) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 135254830145686) (lf 137999849668628) (lf 135254830145686) (lf 135254830145686)) (node (lf 3162371) (lf 82469277843476) (lf 3162371) (lf 3162371))) (node (node (lf 828750302635278472) (lf 8265096191712208519192) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685107357) (lf 119860995244116) (lf 12685107357) (lf 12685107357)) (node (lf 123710025195727) (lf 134701180977188) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326257) (lf 90165859713060) (lf 3326257) (lf 3326257))) (node (node (lf 12013887651) (lf 1080949680932519964) (lf 12013887651) (lf 12013887651)) (node (lf 57729259987013) (lf 9150539935839179931724) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498697) (lf 1130534361507938372) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440987) (lf 1071967769371164742) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1237127) (lf 1116991672963498036) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 9150548929844295155764) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396644407632502292552) (lf 1103464381204840456) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8523800679) (lf 74773770665992) (lf 8523800679) (lf 8523800679))) (node (node (lf 46731190542357) (lf 1080990363735162982) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091751) (lf 131953878499386) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972287513) (lf 1130494776001740822) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260681) (lf 882809985133166612) (lf 3260681) (lf 3260681))) (node (node (lf 120409073885339) (lf 9150666008041444212760) (lf 120409073885339) (lf 120409073885339)) (node (lf 1597507) (lf 123159932829786) (lf 1597507) (lf 1597507)) (node (lf 123710025212065) (lf 137999850078246) (lf 123710025212065) (lf 123710025212065)) (node (lf 3506491) (lf 8191210143922015158310) (lf 3506491) (lf 3506491))) (node (node (lf 12148056197) (lf 112161729380396) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874249) (lf 1035940072937799756) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906480301) (lf 16845045840) (lf 15906480301) (lf 15906480301)) (lf 3408231))) (node (node (node (lf 1400971) (lf 13422911560) (lf 1400971) (lf 1400971)) (node (lf 20401496108) (lf 102266795671606) (lf 20401496108) (lf 20401496108)) (node (lf 14430134467) (lf 137997836746760) (lf 14430134467) (lf 14430134467)) (node (lf 8121032761) (lf 76971719688204) (lf 8121032761) (lf 8121032761))) (node (node (lf 118209782145171) (lf 6715389545532692463640) (lf 118209782145171) (lf 118209782145171)) (node (lf 66524279119897) (lf 981886981804605498) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610379350219) (lf 1130500273828397082) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227925) (lf 8781397859094644441110) (lf 3227925) (lf 3227925))) (node (node (lf 103914654638235) (lf 112160655638556) (lf 103914654638235) (lf 103914654638235)) (node (lf 97926681079912863791333380) (lf 136354743648356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1035953273856082082) (lf 1130534359763107882) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457353) (lf 909820588183830570) (lf 3457353) (lf 3457353))) (node (node (lf 15503646887) (lf 918828890439909420) (lf 15503646887) (lf 15503646887)) (node (lf 12175328513094859710530) (lf 1026937271729553492) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 131957436039342) (lf 720650709317615624) (lf 131957436039342) (lf 131957436039342)) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 918817896196046872) (lf 1204359) (lf 1204359)) (node (lf 1342104577746755618) (lf 1035922480751755308) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 121509793849541) (lf 9150612001129799385178) (lf 121509793849541) (lf 121509793849541)) (node (lf 811091) (lf 6789149491433807593480) (lf 811091) (lf 811091))) (node (node (lf 1187975) (lf 1026932874555457612) (lf 1187975) (lf 1187975)) (node (lf 12550840499) (lf 8265060179407863906358) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 137998105100300) (lf 48934106488855) (lf 48934106488855)) (node (lf 1126034063100707004) (lf 7231979437793722482700) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 31337759285257) (lf 123155503644696) (lf 31337759285257) (lf 31337759285257)) (node (lf 1414162721943142426) (lf 13422805064) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832803997) (lf 134700912541728) (lf 14832803997) (lf 14832803997)) (node (lf 3227941) (lf 909811793030365210) (lf 3227941) (lf 3227941))) (node (node (lf 123156108083344) (lf 954848891365916700) (lf 123156108083344) (lf 123156108083344)) (node (lf 8412670172895966150788) (lf 954873080621727816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798918) (lf 138001460543550) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490133) (lf 104459510874174) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483134469) (lf 819749699509993516) (lf 2483134469) (lf 2483134469)) (node (lf 1351104630041640972) (lf 126455917625396) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 125352782151780) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 8781505937789120135176) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 1080983766665396314) (lf 1204243) (lf 1204243)) (node (lf 1098981675319574692) (lf 1035927978309894198) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 66526426882133) (lf 138001057775636) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227907) (lf 828750296124751892) (lf 3227907) (lf 3227907))) (node (node (lf 828750302635278472) (lf 8265105198911463276568) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 851282596235411612) (lf 14227947604) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 123160269373654) (lf 137999715991588) (lf 123160269373654) (lf 123160269373654)) (node (lf 3473717) (lf 8191120071929467584550) (lf 3473717) (lf 3473717))) (node (node (lf 55528894341157) (lf 7822230229749414133804) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453641) (lf 963882478899740748) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500738633) (lf 16845045830) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211615) (lf 6980042822) (lf 3211615) (lf 3211615)))) (node (node (node (lf 145137145552900) (lf 1035927978913873974) (lf 145137145552900) (lf 145137145552900)) (node (lf 11879702699) (lf 8412724202890844700724) (lf 11879702699) (lf 11879702699)) (node (lf 12396716473473078755400) (lf 1130493675550572552) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7986798647) (lf 693631310173995020) (lf 7986798647) (lf 7986798647))) (node (node (lf 83417800140907063963435012) (lf 131950724382826) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015642742935) (lf 9150485882748046737466) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 1130507970141470742) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195149) (lf 999906875724562452) (lf 3195149) (lf 3195149))) (node (node (lf 981886983818403978) (lf 7822194192156302082076) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 13624713411) (lf 131956025983066) (lf 13624713411) (lf 13624713411)) (node (lf 15101313184) (lf 1130534359494672422) (lf 15101313184) (lf 15101313184)) (node (lf 3350935) (lf 909818391173873702) (lf 3350935) (lf 3350935))) (node (node (lf 125906229436549) (lf 123156845821996) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490487432) (lf 8265105231896812109908) (lf 13490487432) (lf 13490487432)) (node (lf 69826572574827) (lf 138004682096720) (lf 69826572574827) (lf 69826572574827)) (lf 3309929))) (node (node (node (lf 1206988891270258692) (lf 14630871130) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 20402012209) (lf 837769593363054646) (lf 20402012209) (lf 20402012209)) (node (lf 1744981) (lf 1130534357481406472) (lf 1744981) (lf 1744981)) (node (lf 16712122612) (lf 6272586616372495335436) (lf 16712122612) (lf 16712122612))) (node (node (lf 963870386017198214) (lf 9150359763266782461976) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101717107974297) (lf 8855473085556978401338) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245066907) (lf 137999044624410) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 828744801788035094) (lf 3277079) (lf 3277079))) (node (node (lf 990879889489084556) (lf 123155772080156) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907571876035) (lf 136354877866086) (lf 125907571876035) (lf 125907571876035)) (node (lf 1603338648727339076) (lf 1130514568956166192) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3342667) (lf 8191210153817619808312) (lf 3342667) (lf 3342667))) (node (node (lf 11208532105) (lf 954857687458938924) (lf 11208532105) (lf 11208532105)) (node (lf 120410416455883) (lf 9150666041026793046100) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856913457) (lf 5903633718300100444168) (lf 62129856913457) (lf 62129856913457)) (lf 3375481))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 548869) (lf 548869)) (node (lf 11879620745) (lf 963864886713696300) (lf 11879620745) (lf 11879620745)) (node (lf 981897982156300426) (lf 981902374967394390) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7584161841) (lf 675614716802023432) (lf 7584161841) (lf 7584161841))) (node (node (lf 112710479126669) (lf 16107266160) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686381) (lf 117659958689846) (lf 16174686381) (lf 16174686381)) (node (lf 1531272257522515988) (lf 1130488178260787212) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056411) (lf 7231862344203410636812) (lf 2056411) (lf 2056411))) (node (node (lf 31337759301653) (lf 810731504266543128) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416622745) (lf 1116994970625966138) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029609626) (lf 134700510019610) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195163) (lf 999881586957287446) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 136349911810076) (lf 1318945) (lf 1318945)) (node (lf 125908377215173) (lf 136355548954736) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307497435301) (lf 1130507972423172152) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490125) (lf 101162049732664) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597579) (lf 1026904287253135384) (lf 1597579) (lf 1597579)) (node (lf 102815948431523) (lf 1116987274044571692) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062970472097464516) (lf 119855224012890) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056437) (lf 7010528434717234380808) (lf 2056437) (lf 2056437))) (node (node (lf 1433735) (lf 1117009264881107028) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 9150539923744552026166) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215052822) (lf 1130525561656688652) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826438225983) (lf 8781532961585907662860) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48932092911641) (lf 136349643374616) (lf 48932092911641) (lf 48932092911641)) (node (lf 9224227824150620029098) (lf 125358016593996) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701911) (lf 1130496975964553252) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309863) (lf 882795691616272420) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 1008892086894460956) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106405347394) (lf 9150593976835685220424) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1108016365720846502) (lf 1130525565012131902) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490135) (lf 107759119417412) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9463472261) (lf 1116987274916986924) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 9150485879449511854132) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 1080990362862747750) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 909801896486158344) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 1117015861950873696) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 112162668904506) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882121) (lf 16844980244) (lf 66526426882121) (lf 66526426882121)) (node (lf 3350935) (lf 90164651393044) (lf 3350935) (lf 3350935))) (node (node (lf 50031738707987) (lf 8855419023669752184856) (lf 50031738707987) (lf 50031738707987)) (node (lf 1432213954964701238) (lf 123159664394326) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 53332690018385) (lf 1130504672680280102) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424567) (lf 828753595599355942) (lf 3424567) (lf 3424567))) (node (node (lf 12148056227) (lf 9150404810258172526636) (lf 12148056227) (lf 12148056227)) (node (lf 57729796874309) (lf 9150593979034708475980) (lf 57729796874309) (lf 57729796874309)) (node (lf 1630361895557480490) (lf 138002265931850) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3375461) (lf 1071967769371410506) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13490004101) (lf 918836587893719098) (lf 13490004101) (lf 13490004101)) (node (lf 12819226795) (lf 1026919679543509044) (lf 12819226795) (lf 12819226795)) (node (lf 5839151171) (lf 1130504670667014152) (lf 5839151171) (lf 5839151171)) (node (lf 16577781975) (lf 792710503452540940) (lf 16577781975) (lf 16577781975))) (node (node (lf 1252030384833749010) (lf 136348771008632) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 9076626847213796245654) (lf 8412670162993851039802) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103972048137830297449857048) (lf 1130525562327777302) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3211535) (lf 111057654333460) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 810733703289798684) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 15033253984) (lf 1613893) (lf 1613893)) (node (lf 6778806339) (lf 138000118366250) (lf 6778806339) (lf 6778806339)) (node (lf 3342661) (lf 7010555475006696325162) (lf 3342661) (lf 3342661))) (node (node (lf 161635054706722) (lf 136350985551916) (lf 161635054706722) (lf 161635054706722)) (node (lf 50033081294923) (lf 9150566961834990714964) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438291535) (lf 138004682096728) (lf 69826438291535) (lf 69826438291535)) (lf 3506539)))) (node (node (node (node (lf 1161964990027153412) (lf 3383707) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 101166882275492) (lf 981879285223211052) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388921925) (lf 9150611998930776129622) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175186156) (lf 693629115311538184) (lf 16175186156) (lf 16175186156))) (node (node (lf 6346382602072256233604) (lf 954873081225707592) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 126456051843126) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 1130494775330652172) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056381) (lf 6789149493632830849036) (lf 2056381) (lf 2056381))) (node (node (lf 48930482233367) (lf 9150422813661565763608) (lf 48930482233367) (lf 48930482233367)) (node (lf 1116994424628740248) (lf 119860189937736) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 14832853205) (lf 1130494776672829472) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 6789149501329412243482) (lf 3490077) (lf 3490077))) (node (node (lf 158336117121048) (lf 8265060165114212745244) (lf 158336117121048) (lf 158336117121048)) (node (lf 117111747289221) (lf 8043699260418551283784) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074083391570215076) (lf 134702523088952) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244369) (lf 882809985938522174) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7158066364012550996100) (lf 810733704162213916) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837764100167843978) (lf 109963242962996) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854107422429315212) (lf 9150612004428334268512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056439) (lf 828737104132898824) (lf 2056439) (lf 2056439))) (node (node (lf 9731940489) (lf 1035945571368353878) (lf 9731940489) (lf 9731940489)) (node (lf 1387139475112869924) (lf 8486484158687564480566) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122060220809366) (lf 137999044263956) (lf 122060220809366) (lf 122060220809366)) (node (lf 991345) (lf 693636807732150292) (lf 991345) (lf 991345))) (node (node (lf 101715631349911) (lf 8265042148516679974936) (lf 101715631349911) (lf 101715631349911)) (node (lf 9224227823600260169882) (lf 136353133035596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12913288357932669026382) (lf 137999715713060) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3211569) (lf 8781532974780047196196) (lf 3211569) (lf 3211569))) (node (node (lf 11476983971) (lf 8855473069064303984668) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 1117002666804592712) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846502) (lf 138001863278660) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342681) (lf 111056043720774) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13221601413) (lf 963869285364187188) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 8855392017465150701620) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783569098) (lf 1130480481410842632) (lf 130856783569098) (lf 130856783569098)) (node (lf 8121147495) (lf 74773770584072) (lf 8121147495) (lf 8121147495))) (node (node (lf 945853788618670227) (lf 1117018061242564708) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 93696104730989123407855638) (lf 123157785346106) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769429) (lf 138004682096660) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 828753594659684372) (lf 3178761) (lf 3178761))) (node (node (lf 1270064576834265106) (lf 9150620972045170425880) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12819316910) (lf 131955757547606) (lf 12819316910) (lf 12819316910)) (node (lf 6510288977) (lf 1130514568285077542) (lf 6510288977) (lf 6510288977)) (node (lf 3391803) (lf 8191183122324250886182) (lf 3391803) (lf 3391803))) (node (node (lf 12148121765) (lf 7896044227642150830124) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 9150611993433217990732) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177901) (lf 138002266128458) (lf 16175177901) (lf 16175177901)) (lf 3506533))) (node (node (node (lf 7379382255801213173892) (lf 1116994971498381370) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040583343) (lf 9150666023434607001652) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 137997836664840) (lf 14295916739) (lf 14295916739)) (node (lf 8121147481) (lf 76970511728652) (lf 8121147481) (lf 8121147481))) (node (node (lf 1252047979033059346) (lf 9150287705672744402968) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 31339772813337) (lf 8486484160886587736122) (lf 31339772813337) (lf 31339772813337)) (node (lf 1558297154224275530) (lf 1130493676758532122) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326223) (lf 6789122477532624715798) (lf 3326223) (lf 3326223))) (node (node (lf 1279038238836817932) (lf 102265050841116) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042054213) (lf 126459138850916) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 1130525563669954602) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 855777393594843178) (lf 3260743) (lf 3260743))) (node (node (lf 15503515811) (lf 8043699245025388494892) (lf 15503515811) (lf 15503515811)) (node (lf 58829979639883) (lf 1008922873220038740) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192058031) (lf 630578715964833800) (lf 132507192058031) (lf 132507192058031)) (lf 3309935)))) (node (node (node (node (lf 1335429) (lf 819738704125280280) (lf 1335429) (lf 1335429)) (node (lf 101166882259080) (lf 1026915281496997932) (lf 101166882259080) (lf 101166882259080)) (node (lf 1495239061920104516) (lf 9150666042126304673878) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175169712) (lf 738665110377365512) (lf 16175169712) (lf 16175169712))) (node (node (lf 7527046286980775231620) (lf 1117002668079775816) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959840803) (lf 12214845494) (lf 3959840803) (lf 3959840803)) (node (lf 134155184283844) (lf 1103486371706159116) (lf 134155184283844) (lf 134155184283844)) (node (lf 1941725) (lf 765688909446594572) (lf 1941725) (lf 1941725))) (node (node (lf 18143619751945) (lf 116558433779736) (lf 18143619751945) (lf 18143619751945)) (node (lf 1414164371814629418) (lf 13422641224) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305037) (lf 1130507970812559392) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 828746999737548826) (lf 3244321) (lf 3244321))) (node (node (lf 88521156264080) (lf 8265096193911231774748) (lf 88521156264080) (lf 88521156264080)) (node (lf 7822338331541218279556) (lf 7896161336625625464904) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029942616103) (lf 134702523285560) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391829) (lf 999903577189695550) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483101701) (lf 954848892238331932) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 119858847760436) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 8855473108646722584676) (lf 5436465223) (lf 5436465223)) (node (lf 2056419) (lf 7453340364479616499720) (lf 2056419) (lf 2056419))) (node (node (lf 11879456905) (lf 1035947770123173978) (lf 11879456905) (lf 11879456905)) (node (lf 9002857885867424759972) (lf 1026920779055136822) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 138000118136852) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3187075) (lf 855768595756695572) (lf 3187075) (lf 3187075))) (node (node (lf 87971199107208) (lf 8855392002071987912728) (lf 87971199107208) (lf 87971199107208)) (node (lf 12685058221) (lf 123159530176596) (lf 12685058221) (lf 12685058221)) (node (lf 123710025162959) (lf 1103503965503078436) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375413) (lf 6789167522324991524902) (lf 3375413) (lf 3375413))) (node (node (lf 15235113123) (lf 1116978477951549468) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 954875279644983372) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642343) (lf 138002265882694) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473755) (lf 5906235462) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1368199) (lf 12214951990) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 8486484157588052852788) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396716465226540220488) (lf 1130485978969063432) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8523800663) (lf 999873890375893000) (lf 8523800663) (lf 8523800663))) (node (node (lf 46732801155093) (lf 1117019160485757030) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091735) (lf 136351925076026) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865689) (lf 1130496975025029142) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293449) (lf 909831583300042772) (lf 3293449) (lf 3293449))) (node (node (lf 120409073868947) (lf 1116976278928293912) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 125358956118106) (lf 4765294659) (lf 4765294659)) (node (lf 15101313244) (lf 1130525563401519142) (lf 15101313244) (lf 15101313244)) (node (lf 3162431) (lf 909818389160575014) (lf 3162431) (lf 3162431))) (node (node (lf 15369412773) (lf 116559775957036) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745161) (lf 1117004865827848268) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080994217999302828) (lf 138003608223824) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3457383))) (node (node (node (lf 1663115) (lf 14228217940) (lf 1663115) (lf 1663115)) (node (lf 167133284016172) (lf 7896044233139708969014) (lf 167133284016172) (lf 167133284016172)) (node (lf 14430134419) (lf 1130525561388253192) (lf 14430134419) (lf 14430134419)) (node (lf 8120901689) (lf 999876089398591500) (lf 8120901689) (lf 8120901689))) (node (node (lf 819738705199775878) (lf 94568200896536) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1405154423445291032) (lf 1008908579568877626) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 121510733439179) (lf 1130504671874973722) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326229) (lf 7453250300183650320406) (lf 3326229) (lf 3326229))) (node (node (lf 103914654638221) (lf 116558702215196) (lf 103914654638221) (lf 103914654638221)) (node (lf 97926681115943860034904068) (lf 15301853284) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1876069) (lf 1130504673351368752) (lf 1876069) (lf 1876069)) (node (lf 3490121) (lf 1071950177185087530) (lf 3490121) (lf 3490121))) (node (node (lf 8486322024707295297670) (lf 7896161321232462676012) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328519692063703115) (lf 9150621005030519259220) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 131407076245678) (lf 828737101985120264) (lf 131407076245678) (lf 131407076245678)) (lf 3424627)))) (node (node (node (node (lf 1335431) (lf 954846692946640920) (lf 1335431) (lf 1335431)) (node (lf 1342130966025822242) (lf 1080958476085968940) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 112713566560397) (lf 1035947768177016922) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 7010510420318724866056) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 1035940073810214988) (lf 1433745) (lf 1433745)) (node (lf 12148170915) (lf 8486421108292781178934) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 1130514566540247052) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800671) (lf 7453340366678639755276) (lf 8523800671) (lf 8523800671))) (node (node (lf 48929945329673) (lf 125354526933016) (lf 48929945329673) (lf 48929945329673)) (node (lf 105016045559963) (lf 116561923440716) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832738461) (lf 1103503965234642976) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 6789149504627947126816) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 963856090620674076) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167501956) (lf 8265105225299742343240) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214755541699262988326) (lf 1130514569895690302) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539285) (lf 104460584615998) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630618117) (lf 11543863340) (lf 4630618117) (lf 4630618117)) (node (lf 1351106279510409228) (lf 12080463924) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 1117018060370149476) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 882780298453483528) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 1117012563684425818) (lf 1543675923) (lf 1543675923)) (node (lf 1098981675520925860) (lf 1080963973644107830) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 48934106603545) (lf 138001460477972) (lf 48934106603545) (lf 48934106603545)) (node (lf 3252619) (lf 855771894291628052) (lf 3252619) (lf 3252619))) (node (node (lf 101165808427144) (lf 8486466127796380549144) (lf 101165808427144) (lf 101165808427144)) (node (lf 1564735) (lf 131955623329876) (lf 1564735) (lf 1564735)) (node (lf 123160269373646) (lf 1130534359360454692) (lf 123160269373646) (lf 123160269373646)) (node (lf 3506485) (lf 8781415882289246978086) (lf 3506485) (lf 3506485))) (node (node (lf 10773132750418740527108) (lf 8264952087519248678956) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333745223) (lf 9150566957436944203852) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196226605860044872) (lf 138003608223814) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3277151) (lf 122052770775110) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1188989885655097348) (lf 1035927979182309430) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 11879702695) (lf 8486511179185817124916) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1103473177297993736) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 720652908340871180) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980732527781374738436) (lf 136348770959466) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135801968320663) (lf 8043699252721969889338) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426767385) (lf 137998776188950) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244301) (lf 107759119400980) (lf 3244301) (lf 3244301))) (node (node (lf 8043618171440365453450) (lf 774704906270769180) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161584323) (lf 136354072559706) (lf 14161584323) (lf 14161584323)) (node (lf 15101296800) (lf 1130500274902138922) (lf 15101296800) (lf 15101296800)) (node (lf 3547567) (lf 8781559997477323096102) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113556504708) (lf 125355869110316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490487432) (lf 8412679184486756958292) (lf 13490487432) (lf 13490487432)) (node (lf 69826572574823) (lf 134705073340504) (lf 69826572574823) (lf 69826572574823)) (lf 3359083))) (node (node (node (lf 1207006483456303108) (lf 15033491552) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 11879702701) (lf 837769594705231926) (lf 11879702701) (lf 11879702701)) (node (lf 48933972369429) (lf 134699569807372) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905708437688) (lf 7010456379322219577356) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 963870385950048390) (lf 774702707247513624) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136901614297269) (lf 1035930177333149754) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245001371) (lf 1130514567479771162) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 855766398478565398) (lf 3293463) (lf 3293463))) (node (node (lf 990895282853224602) (lf 125354795368476) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 117111747289283) (lf 15436071014) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727339044) (lf 138000521101360) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3375437) (lf 882806687940509752) (lf 3375437) (lf 3375437))) (node (node (lf 12416589991) (lf 8486466138791496826924) (lf 12416589991) (lf 12416589991)) (node (lf 120410282221763) (lf 1080980467258097748) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584211025) (lf 6789077433839769534472) (lf 7584211025) (lf 7584211025)) (lf 3408249))))) (node (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 12416491657) (lf 8486484153190006341676) (lf 12416491657) (lf 12416491657)) (node (lf 981896882577490058) (lf 8486511197877514797142) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129454063665) (lf 8191029983444245594120) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112711552868493) (lf 16644104312) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030833297) (lf 119858981978166) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544182333624451366932) (lf 1130491476795719692) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056379) (lf 738667309400621068) (lf 2056379) (lf 2056379))) (node (node (lf 48929945346069) (lf 100065759117336) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622837) (lf 112163608428616) (lf 16711622837) (lf 16711622837)) (node (lf 9224362949183415074970) (lf 137999044902938) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244315) (lf 1071939182069088278) (lf 3244315) (lf 3244315))) (node (node (lf 158331889221656) (lf 10470015004) (lf 158331889221656) (lf 158331889221656)) (node (lf 117111478853765) (lf 16107159664) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099008066820260036) (lf 134702523007032) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3539277) (lf 101162049798200) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1335443) (lf 1080947482781679640) (lf 1335443) (lf 1335443)) (node (lf 6862972516324592599178) (lf 100067638165556) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 990904631520952460) (lf 1080983765792981082) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007267) (lf 765686708141637640) (lf 2007267) (lf 2007267))) (node (node (lf 1695879) (lf 1117009265149542484) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 8043744286519220420662) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631447) (lf 134699570495500) (lf 122609976631447) (lf 122609976631447)) (node (lf 1040505) (lf 76972793839628) (lf 1040505) (lf 1040505))) (node (node (lf 48932092846089) (lf 10201579544) (lf 48932092846089) (lf 48932092846089)) (node (lf 9224227824150620029082) (lf 126457528238156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451415) (lf 1130500274499485732) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 882795692287361060) (lf 3195179) (lf 3195179))) (node (node (lf 11476967587) (lf 9150611967044938924060) (lf 11476967587) (lf 11476967587)) (node (lf 12027736550504451858498) (lf 9150611991234194735176) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 130857387704486) (lf 138001460822078) (lf 130857387704486) (lf 130857387704486)) (node (lf 3178841) (lf 107758045757508) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11074084997) (lf 918833289358835764) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059277) (lf 900818889976905780) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972619) (lf 1117019159881777254) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 74772159971336) (lf 2007253) (lf 2007253))) (node (node (lf 14161207443) (lf 1117015862219309152) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508503) (lf 116560715481146) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106505241) (lf 134705073340436) (lf 48934106505241) (lf 48934106505241)) (node (lf 3449251) (lf 90165322481684) (lf 3449251) (lf 3449251))) (node (node (lf 1270046982634954770) (lf 9150566928849641881624) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 105015911309487) (lf 125358687682646) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690018337) (lf 1130507971215212582) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178809) (lf 7453313359374526644262) (lf 3178809) (lf 3178809))) (node (node (lf 15369281699) (lf 819749698637578284) (lf 15369281699) (lf 15369281699)) (node (lf 44535120437257) (lf 1008918475173527628) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355938164155175485482) (lf 138002265997386) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3391845) (lf 6980042832) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10268844169) (lf 981886982677020730) (lf 10268844169) (lf 10268844169)) (node (lf 16040452267) (lf 1035926877456089140) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 1103486371437723656) (lf 5839151123) (lf 5839151123)) (node (lf 16577781943) (lf 828739301008375820) (lf 16577781943) (lf 16577781943))) (node (node (lf 1252047977019793426) (lf 6346382606463792283672) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 9076653869361651826838) (lf 8043744288718243676218) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 137998776467478) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 5906235412) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 100066027552796) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530236715075) (lf 131956428636256) (lf 55530236715075) (lf 55530236715075)) (node (lf 7181492323) (lf 1130514568553513002) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 828755795830571050) (lf 3162439) (lf 3162439))) (node (node (lf 161635054829607) (lf 11543756844) (lf 161635054829607) (lf 161635054829607)) (node (lf 50032947060803) (lf 981901275455766612) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503584177088541573198) (lf 138003608305758) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3539307)))) (node (node (node (node (lf 1106053) (lf 702645114081869848) (lf 1106053) (lf 1106053)) (node (lf 96768164659336) (lf 9150593961442522431532) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388921869) (lf 9150621006130030886998) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507124990128) (lf 6789122469836043321352) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7526974222789667537028) (lf 963880280480464968) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3691421747) (lf 12214681654) (lf 3691421747) (lf 3691421747)) (node (lf 134155184283858) (lf 1130496974353940492) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007277) (lf 765688907164893196) (lf 2007277) (lf 2007277))) (node (node (lf 31337759301641) (lf 837753102030815256) (lf 31337759301641) (lf 31337759301641)) (node (lf 1531963) (lf 123158724870216) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 1130496975696117792) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 747682205236772890) (lf 3522845) (lf 3522845))) (node (node (lf 123705863938201) (lf 8486421093999130017820) (lf 123705863938201) (lf 123705863938201)) (node (lf 125907840311429) (lf 8486421118188385828936) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099008066820014244) (lf 138001057972280) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3260753) (lf 882809986475393086) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1089541) (lf 819740903148535836) (lf 1089541) (lf 1089541)) (node (lf 837765199679471754) (lf 112162266251316) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062970472097415308) (lf 1026943868799320160) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023651) (lf 828737105206640648) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 1080981567642140758) (lf 10805715085) (lf 10805715085)) (node (lf 1387139475112869908) (lf 8855419040162426601526) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1108007568553951382) (lf 137999446966292) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 991329) (lf 720658405899026452) (lf 991329) (lf 991329))) (node (node (lf 101715094462601) (lf 900803496814116888) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685107381) (lf 13691240524) (lf 12685107381) (lf 12685107381)) (node (lf 12913288357932668993614) (lf 1130514568150859812) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3244337) (lf 90165859631140) (lf 3244337) (lf 3244337))) (node (node (lf 12013854883) (lf 1035913684658733084) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453701) (lf 1117002667207360584) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454243941) (lf 1130525565414785092) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359067) (lf 999910174259494982) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 1026919680147488820) (lf 13221798021) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 9150539922645040398388) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192781) (lf 134699301371912) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147479) (lf 1071931485487415304) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801122323) (lf 125353654730852) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104703966975552176150) (lf 126456320278586) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287332377) (lf 1130488178931875862) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211529) (lf 101160975794196) (lf 3211529) (lf 3211529))) (node (node (lf 102814874558611) (lf 1116976278525526040) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819284142) (lf 136353804124246) (lf 12819284142) (lf 12819284142)) (node (lf 53332287299617) (lf 134701315129382) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440955) (lf 828753597881057318) (lf 3440955) (lf 3440955))) (node (node (lf 11611185285) (lf 8043618180232095678508) (lf 11611185285) (lf 11611185285)) (node (lf 57730333810761) (lf 1026932873683042380) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676941) (lf 1130534361910591562) (lf 15906676941) (lf 15906676941)) (lf 3539301))) (node (node (node (lf 1155211) (lf 102263910547514) (lf 1155211) (lf 1155211)) (node (lf 8781505959783715651750) (lf 1080962875072053300) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 1130514566271811592) (lf 14295916691) (lf 14295916691)) (node (lf 8121147449) (lf 909804095509004300) (lf 8121147449) (lf 8121147449))) (node (node (lf 100615582834835) (lf 702645113209454616) (lf 100615582834835) (lf 100615582834835)) (node (lf 66524279136309) (lf 981886980462428218) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558297154224275482) (lf 1130494776270176282) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178773) (lf 720658409657204758) (lf 3178773) (lf 3178773))) (node (node (lf 1279039888305586188) (lf 7527109337371195686940) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55531042086981) (lf 15301689444) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 134701583761450) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 8781505956480817807402) (lf 3293511) (lf 3293511))) (node (node (lf 12282355879) (lf 8265060173910305767468) (lf 12282355879) (lf 12282355879)) (node (lf 58829979607107) (lf 8486529211176512684116) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957436235982) (lf 630578719320277000) (lf 131957436235982) (lf 131957436235982)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 10201686040) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1035922479409578028) (lf 1400875) (lf 1400875)) (node (lf 1495239061920104460) (lf 1080981566769725526) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974931) (lf 738665111585325064) (lf 974931) (lf 974931))) (node (node (lf 2211918) (lf 963882479772155980) (lf 2211918) (lf 2211918)) (node (lf 3959840787) (lf 7896125297933001785398) (lf 3959840787) (lf 3959840787)) (node (lf 1761367) (lf 1130507969470382092) (lf 1761367) (lf 1761367)) (node (lf 1941693) (lf 828739303156154380) (lf 1941693) (lf 1941693))) (node (node (lf 31338296188949) (lf 117657945423896) (lf 31338296188949) (lf 31338296188949)) (node (lf 1414164371814629402) (lf 131954818023496) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101304989) (lf 137999447277600) (lf 15101304989) (lf 15101304989)) (node (lf 3277089) (lf 7453340374375221149722) (lf 3277089) (lf 3277089))) (node (node (lf 1008894837687255184) (lf 8855392004271011168284) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8412634141899923931268) (lf 8265096218100487585864) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 1130534360702631992) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424597) (lf 104460584534078) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630585349) (lf 1026906486276390940) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 123157382692916) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 9150621013826612281444) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 855758701360300040) (lf 2056403) (lf 2056403))) (node (node (lf 11879587985) (lf 1035947770391609434) (lf 11879587985) (lf 11879587985)) (node (lf 1098981675520925874) (lf 1035927976967716918) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 53332287348821) (lf 134701985955860) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195139) (lf 84668301131796) (lf 3195139) (lf 3195139))) (node (node (lf 101165808427158) (lf 9150539907251877609496) (lf 101165808427158) (lf 101165808427158)) (node (lf 12685058205) (lf 125358553464916) (lf 12685058205) (lf 12685058205)) (node (lf 122610245099727) (lf 1130525563267301412) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391797) (lf 765703200816054310) (lf 3391797) (lf 3391797))) (node (node (lf 8338730055520019054755) (lf 6715425585324827770924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852103) (lf 8043744298613848326220) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500755017) (lf 16442327110) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490139) (lf 6979977286) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122313) (lf 918834388870463542) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 9150566944242804670516) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396716473473078771788) (lf 1130488177992351752) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 8523800631) (lf 74773770731528) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801187861) (lf 1117019160754192486) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 12483280954) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 1130500273559961622) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 909834881834975252) (lf 3326217) (lf 3326217))) (node (node (lf 837755303000948874) (lf 6641602571436743295004) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 5033730115) (lf 126458467762266) (lf 5033730115) (lf 5033730115)) (node (lf 123709958095008) (lf 134701315325990) (lf 123709958095008) (lf 123709958095008)) (node (lf 3277119) (lf 999890383050162214) (lf 3277119) (lf 3277119))) (node (node (lf 15369281669) (lf 117659287601196) (lf 15369281669) (lf 15369281669)) (node (lf 99135754527523827993837576) (lf 112158642618444) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1957999) (lf 16442523728) (lf 1957999) (lf 1957999)) (lf 3539303))) (node (node (node (lf 1155085) (lf 14362402902) (lf 1155085) (lf 1155085)) (node (lf 167133284016172) (lf 8043618185729653817398) (lf 167133284016172) (lf 167133284016172)) (node (lf 14698569923) (lf 134699302060040) (lf 14698569923) (lf 14698569923)) (node (lf 66527500640313) (lf 76972793430028) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 963853893275631750) (lf 7822194189957278826520) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1405189058262908952) (lf 9150611983537613340730) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 121510733373595) (lf 1130507970409906202) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162391) (lf 7010591492808599076886) (lf 3162391) (lf 3162391))) (node (node (lf 121506840682637) (lf 117658213859356) (lf 121506840682637) (lf 121506840682637)) (node (lf 112713432342723) (lf 15435907174) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731139264581) (lf 1130507971886301232) (lf 57731139264581) (lf 57731139264581)) (node (lf 3162443) (lf 855780692129726512) (lf 3162443) (lf 3162443))) (node (node (lf 11879637157) (lf 8412670155297269645356) (lf 11879637157) (lf 11879637157)) (node (lf 12175328519692063694914) (lf 1117009263874359380) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1974385) (lf 74772696432648) (lf 1974385) (lf 1974385)) (lf 3506547)))) (node (node (node (node (lf 1597575) (lf 954846693215076376) (lf 1597575) (lf 1597575)) (node (lf 1342130966965354539) (lf 1116987273641803820) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 121509793849485) (lf 8855473103149164445786) (lf 121509793849485) (lf 121509793849485)) (node (lf 679987) (lf 747672309632122888) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 1080976070084001868) (lf 1695889) (lf 1695889)) (node (lf 12148170899) (lf 918834386655871030) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 134699570298892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523735135) (lf 855760900920426508) (lf 8523735135) (lf 8523735135))) (node (node (lf 48932092846101) (lf 126454038577176) (lf 48932092846101) (lf 48932092846101)) (node (lf 103916399648923) (lf 117661435084876) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 1130525562998865952) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 999887084515426336) (lf 3211559) (lf 3211559))) (node (node (lf 2617548835) (lf 9150566931048665137180) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 9150548940839411433544) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526567) (lf 134702925742142) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359063) (lf 999903577189843006) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483200005) (lf 963864887586111532) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 131953475846196) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1080990361923174502) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 882780299124572168) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 119855828156506) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 100064014712886) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 16844898324) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293443) (lf 87966836064276) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 8855401009271242670104) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 136353669906516) (lf 69823216705591) (lf 69823216705591)) (node (lf 123160269340878) (lf 1130496976098770982) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522869) (lf 6789194543922755797030) (lf 3522869) (lf 3522869))) (node (node (lf 10773348923200854310916) (lf 810742499382820908) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964745) (lf 981896877409255500) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 16442523718) (lf 61030076604459) (lf 61030076604459)) (node (lf 3318163) (lf 1071978764487606342) (lf 3318163) (lf 3318163)))) (node (node (node (lf 145140366778372) (lf 100064887128118) (lf 145140366778372) (lf 145140366778372)) (node (lf 12819243183) (lf 9150593965840568942644) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 1130494775062216712) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 738667307118788620) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980840614172431630340) (lf 9329164394) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 8486421110491804434490) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103972048137830297584173128) (lf 1130514567211335702) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3293453) (lf 6979895316) (lf 3293453) (lf 3293453))) (node (node (lf 981886983751221386) (lf 98966515908636) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15235326147) (lf 14630764634) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 1130504672948715562) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 999890383050309670) (lf 3178821) (lf 3178821))) (node (node (lf 1368103) (lf 126455380754476) (lf 1368103) (lf 1368103)) (node (lf 1646728) (lf 8855401042256591503444) (lf 1646728) (lf 1646728)) (node (lf 69826438324327) (lf 138003608223832) (lf 69826438324327) (lf 69826438324327)) (lf 3391851))) (node (node (node (lf 1207006484530044932) (lf 15301959780) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 132503030849709) (lf 109963377180726) (lf 132503030849709) (lf 132503030849709)) (node (lf 46734814781461) (lf 137998104690700) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905708437688) (lf 693631314334793740) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1253401) (lf 98966247473176) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 1080966172667363386) (lf 12416639129) (lf 12416639129)) (node (lf 120410684874907) (lf 137999044706330) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 8191210135125922136086) (lf 3326231) (lf 3326231))) (node (node (lf 8117414157133615939724) (lf 126454307012636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125908377182403) (lf 16107044970) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 1130525564072607792) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391821) (lf 101162049650744) (lf 3391821) (lf 3391821))) (node (node (lf 11879637129) (lf 963864885371519020) (lf 11879637129) (lf 11879637129)) (node (lf 981897982156300482) (lf 1117009264277127252) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7584210993) (lf 7010438362724686807048) (lf 7584210993) (lf 7584210993)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p31318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42663439099069542760f285951b0142663a38125213235f284dc4431af142666a084e9062635740d182bf03c61c8435e86e70872025a81dc0712075288e30085fb1bb1286650c8a1d0bbe288a84bc10f012e1b8c37386b50d7a1b3437c909580b600040725093887209e2848c8090e59423e8448096a10b421404b508d8ff21be2845cb8716fe177c5bc50898df2421e3fc86e6a10b1ba4841cff901c909e604b86010dd609e4398c6c10e61420600283a4a0ff16fc66f474784d2410217ac2ab020a0bd4072874720fb201c37b507b806a042483cc05b20ef025c819d0330d991c263f58708a0cb1a1c0d6822ea0ab09941a64fff9ffe09ca092d05520ca0494346868904e241d6128907384ca4102838c687012e1b9c35e834b0e420afc0f1506d8216365a4ffc9ff0e3941ae8178ddaa0cb412415f9065024a41ac63d82451ae61a1c1a682691ab6333481e80330e3a1ad4366906d00b6365c08182d519d141be0b8904aa0db1b3466680330236016a835c6870696419409282491b0607ec6ad82451ae6068c11882bf03c61c7435a8deb0e5609dc3038ddaa0d3201c38e506790121c12832c12520a613a634686890d0e095412c807304ca09d60d3822e824b0c4c6b98275024a414c6c18235195202bc1898d73024a414c6c18275046a32a403782331a7a012c04681711a12058427450639b9e415e2198dda89d309d41898d7320a6360c11a8ca900de08cc69e804b0122102c82b8fe51b9e13ac6f48ddb09d2125c6f28dc308660d641db83a30ece1ad43c4845520c3181c6f544e98d0e1a1427485409fcb102c342841d1b8636cc6ed843506aa0ebc82e8de9088e14f42a08543092e3f9282fc8070ecd417621a80970dc61b9c35a86bd0f121dac22985210745415e66680bf1b86376c21a9056a0b71c1482cc8090dc9415e0a486b98e0a1ae43728096a0a71a1c827c25f06993f463888188824b3484092904f02c2412c50f8d08824b3f446908d97024a3792827c3131ae6412482782db1ab6068c15f90531a414156820825f1b05414e0f181870e3a201c3885051a0661c42827cfd120921a1c31c862d05ca4136134834ca0971a1c342807102b54126343834aa08f1ad4366805a9fa33f44820c68706993f46343834b013a02841898d7304ea097c6c182331a7a08d4654804b011a09a46ad81a3057e0b54674820718f6410469081711fa141060f1871d0d6a1b3482081092087000402d5041821203947fac1e30df61fac3914fd19a120304666820718f6040c0198a0b81ca016c37b89ff900e1b32389c71313e3202437842758d0a276413a89e68feb20343f843138d0e01cc820427586261a1c1a5834d057e0b6c12f82651ab6360c6b981a303c61c7435a872b0d5209d2189c6870d0a33a41898de9069a02a413285411ae6125c3fa80bb0182282a4e6c0751fe90c4e67486870d0a149c18984eb1a1201c40af9043017635cc3fac68706960d3415f826901da356c363c6fd0346078c34ec6c10e490c4e293851f13e2277434386850c6e18b46e78075208612d46b989cd13fe158c2e087e10d8e1fd41898d0902be00a420484e981520d32189c4e906261a747e847df90161f7a822c725012e1b04375503b8d0e1a1481d50438d0e4106132822aa07f1a1c16a834aa07b068c0f149f18d0e27c41a5503b8186057a81cc273206f025c81ac72b2067201c371502f84e61cac35a86e3012e10d46e14a1f82c633324fec4411b8527c631686251bca27f44f8867b1bd627ac1e78dda941740c468449f18d121a1431a862d0c4a161c33d838306f6287c505884513e2101c1f48dce93fb37944fe82d5205d40c63438685140301c40af49fda062379434486390c6e18d4316862519d20b942c48deb0b4a12c44fe849b1b8527f634489fd0b6a28041018610a0633794169902f9b2e19dc6f550238d0e200e136834c891b191c1c08519091906c6811874a835f06bc0d886408d931b24401502d81e20b9239bc80b0e6d40a63249028a05719641cf849ea0530a6415b50278c8611a4247430986660c223a0c80d0e810c26321829b06120ada812c64708d2146c2475023901a1cd2810c64705360ada80fc4610909407607182cca0371fd431047978ffe1e5a3d7c6430cf91b2e36587af09d940663db87c30ea5405e3c99015901a1eba809c6430cf51e7e406879e8e731ffc39c5011804e00a42b9500f8a3a02140c8817ea01b197426180e30941402e1318228a01312e4803c45f0905401600980290729400e1938ffd00e6069c1328228a003144c0cb4e479c8e39441dc8e489c8f3fec72983bd1c8d3ffe38e88070e550cae343833106553ff6343832a8eab201c3aa4ffb879e0edc7264ff98fd61bea7fbc32f05360ad20d5c0a3014e00b20d4c1a9035619027fac44708113fce059812b03293fc6306861504c2112c0554fef8a2a10aa340c65f0d013fb621984569fd702cc09581968f73201c3dc4fe98a2a10ba7f3c9e706622b5a341c6430d053f961d184531fc71d9c259c8070f1112b6259863109593f8663784eb18e9076e32481d50b1d072e0ed81cb00593f7e2e986370c523f7628e83390d353f6e28e869a9fb306b41134fd78ffa1f1e40587c69fab145434d4fd387d213c27e8c5630c413f3e236846f00593f360d6826303e93f2e290846309d9) (ReplayFast.packedGroup 6 0x10c4055840904c244166ce843f1b51298e038868714c51bc66c28d2b055a081c63491032076336c65e80bd0206441486f40dba0760afc8248cdb0c4a18b46a382cb05d6443469581fb18d219f4881810f00b61b3c4048cbd0de202f406d82ef1701443631c868d0c4a0bac0dc82b5057e412465e82ab1479442e15f83190d0e33dc88083508633444418c4a63845a28a601390308633298c19e86390c5a0c64514903b221528a6118868719e244340398297833a08b214ac6390c5a0a5c19e8a6306360a541498291221a40ec8898a2903f20ba45474a29a0761a3431286390c5a0b8c15b8a28a2271a343128639147a2a3c17c82b4a21b08c4342868719e201cc116822b005606b40548267081233bc6848cfd03c610fc8224a698dd6025a531c33d221a44445318a6903f2080c6778d0719e640f438e88070e5609ec3038cfe94d333d4312862d0cfa341c5c086771a01299e2d88b8094c71a3431286390c6a18b43448ced222a0ad454782e103e619f468385892226298c53385b114d1445631286350d12162454782f9147a444e0dd8b6ea21b4434888c33f1705443619e910ca21f40ec31c862d2215443681d86390c5a0c64885c2e3151d0c665c18a8f06021a9c5c04297862e0c6414b82930522441e8839041046233dc634903b19b6442464b80ad219205c465e8d15020240ec66d8cbd01ca1bdc37d88070fd61bbc39180db207a00fc6a381fb1a55442611b82351a5608146bb5107a08233dc81d8cdb197a040c881805b220b1b3c40486f101b701c43428687197a036c0b0815aa20700cc65e5041a0824406136825f041543fe0848103195e41bc63f50fd99e216fc67e4fe19fc2315a87dc689089643e630a85f2a1ef18d431690f18b5217d2872c359001943862208d4a99d702b48644c87990e33ac63f8163190933ae0b481651959321e6578ceb02ce321a658ccb102023342852c0b30329420e84186e90e46025c2f281e8986b30d48708c8ea0e301cc1328687045e06748385099a07a079c2cc8d64a10f025c83ad087207941ce3fc87209a77335465a8c611887040c0724c35847208d46924a198e2a252e3fc86d08d7b16fc6a646b5812e422407643138d0a252a105c747024a1a1c342820b0d6a0c4c6a68cd300ea352c221834b057e41040548409005240c467780c1012e1b9c35e86f901da252e24b849d0a823552189c20b0e8e4294878820b024a42643a386890c6a18b4189860f0b4a081c86b894b144631142f19036942f20343a5494ba1ae41cc4a585fb218e08646b8494ba1ca252c6218c6119aa040c65a4313a1e21ad484c8747024a1a3434486350c5a183c2d283131a7641cc2fd859504a234946218a16862718d431286890b12083c346831320e6094450c85fb0bb235c41198a16943301d450c8233047235946478d710b3202b40228c35012215e420e8d6286271a3434490d9062641d450b50f58222371a189c23104660c4c6b350f3877e371a878c7470c5a18d409285ad0d12183c87350ef8b3243b682281e6a1d72e04874c6a71705439e5bb908b0bba2e0a872c68705fe0d2a871c19f03c942468488276a1c308cc6444abd957e2af42ee8ab6a1bf00cc02d50dd8bf6422a86ccd4d1ab316646da420b841643646ac50db90121b6a6acc7471ab2049286cc20b024a435e2cc85951b8142ce677859919f535666a585931ab11ad6092843f213217fe85986b50e5617fc13d47f58c421fd43e250d580960232869c1a32152434610e871f214f20243935087a10e1c82621c687214e30fa50dc5db1841082e621820a942f285c50d85db1431433e37188070db143360268090a1970efc6b5420b8d0e415410550c980de011404650c78d0e2bf42ed8af8935b1a1c3428c1f15f6050c4d650c580a61a343458ba900da04ac0be4ba98d1a1a2c0228180841704946b2820b0e8e18b431a85ad21321a243088d690c022ea4274c3b71ad5082e3a3862d0c6a16b409290990d12082c27483131886184485bcd690c02422a840c031048a017c0f286cd00161ad43b383a498871d1c09290b72131082e1d687472132049462190b704151b1621f84431b691b063b880970d8a1bb2122c71d0e4a1ad436086cd0ede4202105c7470416430c092420b80de1a1c132822b06a2091416a820aa18735946308443215f025c37186e70d6a1af4366876b2103420402f4c4380de1d1c31686350b5a049484c8689015a01ac85b8611215e310a860c097074a1b9c81fc7f90ed5310e03786870c5a189433d8c43207e083485e8265217f091411550bd9ae235ac33b8d5ea15f0eb402986870c6e18b43008db91ad2110c13290af045e12ac01380f6a1731c943df876ea16f18b431a85ad0d12184485b90a90e3a1c8435a86bd0e561b9c85c86011b7242ee2218096a1731a1c61f8afb043209da85bc6871aa210e43008c3f15f6086481bd03704ed42d635a90b38dc6025a858c4470a8142be02986871ad235446dc826506a202ac15f844703ce371439283590d821dbc1d250ad83ca42ae0ce822ea153068c0f250a784322bea852c6870c7218b4172834aa13b0d6424e83aaa133426403787471a82427409250a38d7a42863738096a13f009c117509da1361a1c04b86e70d7a1c8484f82bf06a209946ae81a32139427e34381e3207a06746ae8265045d)) (q (ReplayFast.packedGroup 6 0x1dac8c5918f8be617d42fb85911b6a463621b83bb08b214841d4518b89d6371421b80970dce1fe43b586e510121c9c38286e3100e1e2436680530146027c6da83bb2286086c8c28147017600240009189874601748c3c49701fe03da8c2c1610d161a241189185011a024c0268424a30b371421b868b0d121a1c2158c9d00f22b8c2918452a30713ac872917922e745cc6b250e59b8a10dc8b88db490070514401918304da43946d251838d0e43941a68da4a30317dc13d517f803e02aa8bac34d1b39200e8ba8685100601d422484050812102c1a9917f04da368482e8d9aa2ff1a2440180750d0a1124202868b22fb10241ad842f003e02ac8bdc0b120c9200e8ba84eb0d0e200c6ce50e58d0e0c446b6807304ce45e41178dc9033a069c69b80351baa10cc04b86e510121adc8728dbca2eb13ac18891751aca36d48bcc68700e6099c117802b0d0a112420451778b2241128bac31122e7110427586850d0e45c403a8449080a1024205802b06a641746b48267045d41761dd905ca2e31a1c6b38dc500e6099c11783bb034e34bc8b2c097006a45928b7cde9093a33a28b6c6370c5a12d43428d6119aa35b46b9849d0d4a3012574c68715d145ae188814ca2970c44343914aa2d333942758cde8d771fe435d51538812454c1ad8d98a2cf025c8b2c6e3100e1b3402f5163881610128b0c3bb020601728afc40b08a5457608180e6a2b704240735159805e017a8abc0db21fa34221fbc5bf07ed455604b91538dc6201c3669151806e0ed402f46ed8dda025a8a7c54b096545364a5878ca29716fc3508b00a2930c44004800b029a0fbc1104ae9893a1a945745147878242ba8a2c49d0d69418e3629062a287000c02f51418622272289fccf1227b068c8225035812e40d413d513b8776116289cc31115d544de142822aa12b166484a43438d4a0c441a15045a08a079289ac7bf0e4a0792899c433012d44c61d6805ea25f16546d347f390161fcc31046df80f61b7c392512d83460c44118821aa2571a143438a8716be0cfc565512986220d02893c94b0e5d449624b85430a75448e01a805aa24316442fa511f9ae6434c69e511d806632ca88dcd610586357a88ccd9d0586362a84ac3b50749282e84a87bf0e4a078c00380031415425636a86fd212927f622289fca0a341440c65047a08e1b8a88bc43d012d44566bb82c919ad444e06083110592051c848908d0e0d4166006809720b21ada13ac6871a4e35740398274a22309842fa510fa21e3422869c1a721a5443e1888d728ec71fe43b147718eb61dc2886c06f0d0e090c115498b8d4e262a867d0cf012d416e188809720b6051a259c09708b212cc371510b84c21832883c0bf017a33bc81d8cd2a1cf35741888d76a1ab01cc3ca50d38d0e01cc11f822ca1a318d431685a8a15701ec02e909392961b72848c0c101c941ee188821aa0931a34344868704b2095c819c25b045d1e5634387948e9b202c3a64c138d4e304a604c7910eb61b8236fc7bf0dbd210e3548b828f6301bc058824921a91e560d68263045d1afe3df86be8e5b0eec378c097206601720aec013008a060c0ae46c98d921e6a18cc80b0f6109f667b903b19b50876405879482b70a4415740db81b609f482083192076210c3968d770de21a3434586850d0e057c0ad80270052060c83d821d181236a48248431087e10246ce4c099a2a336c345862d0c6e41942258da11b4a15646cd84b50a96127460450658d1243e210ecd771ac21bc434280a908123674832826b1a8e434c0d18591043a17bc39385f7212141966bb90651b5141ee342868714c608bc04580a904ce10146d48d9d20cb10fc824d065206d1cb637888431aee1a14343815f02b641bc0138161192e32f401c807b0db620243969049045e099c13b8da920cb18046d050498d1a1a2412a89e0908740ec3a586f10d1a18e4316868905d20b8c0f7906503f209444f04319a08233dc3a5831904fa036c15f81ef19de210c1338d0919e6424c67f4a678c022bfa421ccf10346434481e4319a08209f406d83190de2419442181f313c21a34312862d0d1209440fc81d10cfa341c5b78a6716ed210e67b874b8d0e412456846f18d1a1a24039806f04aa210a2f2c687207a078c8558cf086334104677827d19e633dc06d868715a22e0c1399039067e1cbc21887f90e42079c87b85e51a1109f606d9041058e0c6467b89e1209209f414286390c5a1d2c0f982e10de2341a3a5c5f121ce342218cc2c70c7218b481d831903fa0ba43a59049a2222a3a3a5c3191b4e1bc631a862504061a242c481fd0c5a27845b7828516fe16bc2d48b76863340ec18c828513c10c6631c862d05c60b1c31286350d122a3c5bf8b83067e336c6c282c51a8e07dc33e85891b4e2e042dc8b6e81b7036c163c68715a1036e82080da852b0a4415640db81b60c6414a8d77058e080c88a8d2a858f0c6406d910f19ed0a5606d831919ee40ec66d823114c6358414a874b101a1cd41198cbd017a441c14882ad05d6443a06dc319052a1d3c3ff87450e96203439a8231057e0a4c885903b2092336c5318d610de2351c83d8d85058e036a83dc1f903fa34ac1198d768de30afc824823114c6358481d8cdb058a36143788233046e35dc64b820918d202c481d8cdb00e21a14343815f20de006c0148d1520f6) (ReplayFast.packedGroup 6 0x1a146d9504d84ba1a1c8269095869a3682826c25d22fe025c37188070f121b9c3fc876b00ea1a141dd85fd0eaf116422a852108160e8c1a98406868b0c441a2825d13fa025c3ab86e30dce1a9440387f90f121dac82686890d0e18446be8a23160541363438b010d0a01d44fe86890c222c0c2ec86011af20eec6d9d18507520d4c290915f080d1d5e4fe80970dce1fe43b586e3100e1e2434486871b86360c6ed89af0c224184581434593fa025c37587bf0fda1a2434383450d4a2c043ab85d90c1a2c0a3abc5e90bee450a1a2c9fd012e1ba43f587570dce1fe43b586e3100e1e2436680551b86376c4d783bb068a0afc57e859103ea069469e8d99806a017a57ec3bb215d09be4018343135a42641378da900ea1a14054840906b60d4c4fe80970dc61b9c40387f90d9a1dac57e825f2316460c2cc91511a912bf64018da91b36351c84a8d9884df01d434280a908120d6c1a9821713fa0cf4188826f012e18b431a85ad0d0e36cc3528afd160217641408b029b671b9c3fc876b0c5a18d42d689fd1ab6370c6d9904d076a149c1d1518b8416366a84cc80313fa26b484c8da9012e1b9c3fc87210ed61b8c40387890686462c8d18097232a46628d1c687135e428a8c5d18b1b7146568ca917ea3331a1c1a68d46a32b1bac3df87ed0b3246528c5c6871aa236840d1859906a20afc0f4517f8d0e428e1a68d9aa133200c1a189ad0622428c84c515586b602c421750a38d4a1a1c580862d0c6a16b457e85d916061a2430650999ab618b431a85ad13fa025c37186e7100e1fe43c4876b1b8627f482689af1bb541768bf8408935f0eec4d7504d8d0e2bf47f2c5971bd526be03a86850a4e148c1d1845306a6102c20349ad8d0e3f944d690d5209a35824d6c8031fca36a41a1807513fa1a1482e89ad015209942048d9b1a8e0d6c2cc918b1b3126b682e88031fca36a41a1868500ea1a1c117802b080e102c11582310c5a18d42d689fd0d12025c37188070db21e248ce9199083a44340458611135e148c84c89ad08ae35442cc8db8a133176c2ee90c7028626aa6d4c1251b5141767f2880313fa35cc69f8d6120ba428c84c505d9aca0d0c03a868501521014204840b06a6417284cc7210d0e0d4415f90989fcb0d0c03a880313fa1a147f280a908120d6c8d190d51aca45546b151a3868601d43428fe50152102401586872346096c11688030c5a1a141a186350b5a01d4204835b080a27f404b86e3100e1b348d286a5135f1a2c3448687085e184404589af02862c0457e85d9160546966e191511b65468e1a180750d0a3f94054840906a610142058d6520bb41746b44fe590063f9486a919f1ac94686344860d2285467e86a8d6913fa025c37587bf0fda35cc35291952337164c6b851958bfa17a27f2c8030c5a1a141a186350b5a01d44fe86890d0e025c37188070db23f943529195045608bc118802b080e102c8cd814316022bf42ec8b030c2244348cc919d806201fa8cdc40b0462025c37188070db218b431a85ad0d1202048cc910d011618444d7c9b3136217644d751999942323464d83bb232f166485751958d4a200c4fe80970dd61efc3f68d651a7e16642f485fd1ad13f9603a86850d0e35cc115822f046200ac0d384071a7a102c7f2803500fe32a28b3c5931b99450e3438b010c6a18b458185d90b462bf2437cdcf0c6a18b434391668687200c27589fd10de025c37487eb0eae450c6b38343220236721a1c4eb0686373a8b3c5ad21b22bf28a1c9fd1b8a025c37188070e56373c12d8d7b15eb180413d486f89d6200c6e789fd2286459c6b380970dce1ba43fc87eb0e421d5c8ca805510de1d1c6ce486f9b8a373c344868706221a9443780ab15ea02dc3088d7b0c022c0a57acdc50d161a1c2ac8d190a962bd28cac6871a9a0d0c6ce8351057e40f28b3c68700e61e541178d4d033a43648225143900611326d7c5550335200e3429143100601d422484091b7a0d6c6d78037076a375421a9166a2fb165c6f350cd8876451a401d1431b92375421988030152098413582671afe35548be8d6c9007450c6ea88030bea16448a18dc9219a36f48c9c43306b246128c8c5f50b2210cc04b86e50dce20243fc87050e4e1dac8a48dbd230b0eec1d24803a28637244018dd4a19b372421986c09007450c6de83bb06b2027c0518433100646146b680970dc61b94373880710121fe43c487270ed60e942c885f10bee115420583e9081a103c10f8daf194a08c486651858d0e08bc0d391651a6d36c61e083b51b61460e22090a30ed61c841d283b5215235228b9c4410b2e451a8a1d14304d6098405480a109d61a148b99183080a1024205835306b646142c885ef0bee46446dc8dad088245528c8c43720ba025c6d586e3078e201c8c7c78908a946168c28db91b5a11048c5c3b5215d461621b905d227a352a8c1cdc51af6353421b917d8346025c82286e30b22201c2f7872b230145ce8a1826722e545ee0609144a2871a2c3428689228601d4224917d0809450e8c1917b09d6200c8b48dc5018210dc04b86e30dca1b9c40388090ff21b343c487050e4e1dac0a3918f1b8a028c04f8db50776450c8c2821aa28308d48a0517b80a6200c34586850d12460c8c580750892101420480ab06b645ec217518b89d6371421b80970dc61b9c40387f90f12))) (q (q (ReplayFast.packedGroup 6 0x182422d4141858e1a14137821f088e14f40a08689088610d46ed8dad04d6286487c4dad80ea1a14223840906b60d4c6a88dad034600dc1da805f0d9a201c359800d1fdb02fc6624db1878e114a50cc0750d0a10241ad801f080a1a2412e80ab01623fa2163c21f00ea1a14137844708120d6c29e840508160d4c2a08497012e1b8c40387890dce1fe43b582c70a8636e46dd83d108a50b1e6d883a2843f087c8d08db50282087c18883ed058d06360308a190319087e0a0821f1fda452c6da50f5a1ea039a7f6c21f012e1b8c403878904de459c6e191af1fda36d28d7c6850a7a150c135919b21f5379607381111bc9466e12e8db90be617dc22c83d31b813fb6342826f22ce14f42a18141012e1b9440487270dc6201c3c483111a96068c11083e91b8645dc2f785f71fda36e28b3c44b1b85087e0a0821f229637141dd80970dce1fe43b586e3100e1b348bf9167230945fe002805e9bc7150c22c4803a1b244f210fc26f0d12200c6f1821f1b9e112c89dc26b21f1087e0a080970dce1fe43b586e510121c9c382826f0d0a452410f80a904d645fc2a04de39006050404b86e70ff21c8437188070e5609bc6f18dcf1a9a35ec22590a9219716448c085ee9bc7050404b86e70ff21dac37288090e4e1c1437188070f120c4413786852292432c3ca8541092e0e8c1e083bf1bc5200e04b86e3100e1e2413786851006097410f8dcf089617cc29e85f71b8a150c89d421f8282025c37387f90ed61b9440487270e0a1b8c40387890d9a0c4413786850d0e45246b183bb04ee0e8c20583e9081e125c8ac886b043e1504118809f08960244654480384de18d4316919b1b9e112c401519b8282025c37387f90ed61b9440487270e0a1b8c4038789062209bc342914921961e546b1854104c245fe24b91ad0745432e34283bb04ee0e8c1f48497044215040d1844b1ab5358e34287950a82125c1d183ab077e16442fa8de48f2b112c6ed42778d0a0eec1d1912508a50506137814104ee1b148bc87951a93370c21c8db88f2b110c21a8dda8d8b359421a8d6884ef1a142238541092e01d4204835b06a6007c01586870d8a1e548bc822f04b6025c37186e7100e1fe4366876b234a352413b8d4a9a930e8c1d583b50b323522362c685088e14f42a1807508120d6c1a98405081635946b190cb076a1d9c403878908a635a20a0d1af0d8a46bc04b86e70ff21dac0a090d51ace34b46b250cb8d0a150424b90cb074534b686a8d692336464a0a0d1af04de46c40a0917f1a96025c8d980a504ef01cc37387f90e421b8c403872b0d9a1a1c6bc8277046208b4013819d034e078c69682bf0592448c66e80ff01e909de13b86011b7146ce0398687045608c437188070e5609cc6bc517f80e6025c37387f90e421dac37188070d9a1a1c6448d4d21b207940f3819d0016000c15f82c9045e0eac02d8cdf014a125c8bf4c89812e1b9c3fc876b0d0a0d6464491b50152150424b91b3074546d603986e3100e1b34343822f034e348c01a805f23670efc6a94c8986b201cc04b86e70ff21dac34286870b320eac24b8541068b02a4117819d2089050603980970d0e096c86989af045608bc118819d028236d437288090d6e1b8c40386d91a5a326c01a83448283025c37288090d6e1b8c40386d9191200d48c18d4d191a0d640a04c898dca202435b86e3100e1b646978c8906b200c40a0c14100f546c604b86e70ff21dac6b38d3f1aca16648c98d68a35f09bc8c58dcf20ae35cc04b86e30dce201c3fc86cd0ed6370c85fc359217e46b61df8de4a17f01cc34286870746017c24b8031006a15046548d3d015242fa8ccc6e70ff21c8437188070d9a35cc03987951ab61a1c88f825b033e448c11781e301fe007401382bf059203d4674518b8d0a112c29e85432332435413585f31aca469c2fb918b1ae21d9c1e088070f1211646b45199a34e46628d5cd6b19aa04448d4c2c91415469e8d08db5234710cc6dc51a1887610d46e251998896025c37387f90ed61c848c58d65215a099c89051958d12099c87c50ad8d0e352c6b2807304ce42b28c5c6850896150424b917106b20eac1d18591077e17d41338d6aa2bf112c878c6350c5a200e13090f08bff0b2435a426f900609bc2ff915f22a226b46d251838b3241128a8c31122a12c0e34486870c02184458185df15fd45468a88de91b7a110c04b86e3100e1b9c3fc876b0dca202439387891baa460c8c285931bcd460e03a868506a6002c2038221081646842ed8454a2ff03fc07d515f900609bc6f485ff1b7a110c03a8d6d0f2a35542cc9151215e36f28a8cdbd077637528a1cd551bd218d431686871b7a44362d6904d8b322be24d7c25b221917fe1378dc90bfe369440189ada0a6082a2ffc80304de37a42ff90d5229635b22ffc80304de37a421f80970dca20243938d550bfe35b42df8311034608822ffc26f100637a421f8097135a17fc6bf49ad80e61b9440486b70dc6201c36c826f0d0e096c886822b045e3294118819d00620d168ce807b07ce05060a0800c86871d1c6d0426f935a200c1a1826f068a36a44fe80970dc61b9c37588070ff21efc3c4876b0fda41343a38d771b3636842f3c9af0c021d5c2f3504d900627f44d6834304de0d148268da8a133414c6d0475780ea1a141dd8db30bb21d5a6d9c3bb00ea) (ReplayFast.packedGroup 6 0x5043428687089622fc503cd9b1aca36ac6de48bf812e0eec224844b04ee097486a81410dc61b9413788071012164436687890e0a17c48ac85f708aa116445f8da5236635b245fc40b089209bc2c885f10776027c05188bf135a3674207845b192d26b60a086850d0e339c188852515e522fe205844904de16442f8809f014643942078c8f08b70a14048426f8dce1fe43b586e510121c148c9918504de367213bc687209e09dc22d8da0916b36a46a386850c6a18b434385990b5a22d445b8c1d15da308405585db04b6307c6b0827f0432281a22dc27708b610c487887199b72110c6ed445b88b609dc38c90f1012e1b9c3fc876b117e42ec6dc48bf8d0a150424b8dc3235a428a38cc1410d0a18d4316844b0f2a36e46a885ad0b322d5a22dc2771aa2116c878809702821a1431a862d0d0e16b445f8dd30b3222d460e8aed18420c4435285db1ada46c460f445b84ee05043428687014602a44d680970dc6201c36c86cd0e3237546ed86a515e60c446b4845b21a608bc11580311a6206741189123037a01ec0688cc49ba7050434286871bd246646d5c3110d462bca4d6c277089237146a88db906b2025c37387f90ed61d9c1d283bf1ba51d9e2cb8dd884ef36ac13b8d47135a050434291370a8214f487884970a8636a46cd86850c6a18b41dd83f50b3216b43b38c21183a201c2ed878908b144de0a0844b088e366c6d48d9d0b320d648c9913b1b771da4404877884ef09dc6d5c431086a10e48788dc284ef26b413b86850a82125c87880970dce1fe43b583f50dca20243bc86e3100e1e24366853d0a86370c6dd83d108a6102c6d58db5225b01d42024dab828245fc20783f7193626bc6b243f58776428a13bc9ad0282112c22380970dc61b94373880710121fe43c487790ed60fd46a58d4d1ab60d6489c827687eb025c37288090ef21c9c37188070db2111c05480a302821a1c89b83bb22ce36d46d583f507e216fc002912ca26f025c37288090ef21c9c37188070d9a18b422586350b5a111c0538141226e36d46d5917f07e144de04b86e70ff21dac37288090e0a1b8c40386cd02821a1434391370622053457680bb001200040608599074601748c38ce8a26f025c8cb9198935b26b489b8d9aa36f10dc6de5137a26e26b40a090f1117d46d605b80aaa3670c44612c14d0002017a45fc6850c6a18b43438dbd1b8616b43528c2115e6309445f85d90622309c6b291b184b645d28d0c0970dc6201c366805f000641128bac68700e608ac143c287015545c60059044a26f26b489b8d9aa2770fdc1f88d61081e26bc64b5137935a050489d9136a293152429651378152028c0a086850c6a18b43438dbd1b8616b43528af3184a308418885d91aca44dc613513b886202a40518687089236d46a580970dc61b9440388090db21c1439387791b560fc40029149225b35944d7822b193608c403f4dab813e028c205840d081e36ac64d89af009a35948968090a2730fdc2078c8d9a7e26bc646510d8d4a308287cc68b0ab2050434286871bd234848cc854b2271428e1d183a906a60d6486390d91b9d42662cb8da69bcf325c4d78d6099cf1b9437388090ff21c143b5826f074526b61dd814100ae1a141ef8b0c87ff0ffc2cb8d55093a334a1ffcde7093a339a137c14100120d640a6831122e105061378747028109be1ff89ad028309bc0a08d9a8bfb025c84480e687ff05042fe90f104de366c344834384da43e2137c14104de0d0c1ff4afb8d1244ea1ffc26f15f605041ff820b1b4112ce1a98359218e37121ffc26f0bfa050487b826d1b4109be57d868504de17f429e85430a82125c0a0843507760ffc7f18da90e8e35dc30084b29fc709ac7f143ff877610d457d868504de17f429e85430a82125c0a090991b52025c64483fea1330eec21a8fe304da099c6b08d47034642541d1835306b2431c6ce50958ece1dbc40387bf0f121c9422c81e50bee16442f74afb82824264851868504de17f429e8a1902822bec2fe826f0d0a150424b83bb086a42527f1c4350be617d42fb85911fc5428e0a090a3213142ee22186850a82125c85d835306b2431c86c90f30751431e34290c380ea102285dc4430d0a150424b83a307560efc2cc8d52a14717f413786850a82125c29e8543028243c46d483bb21460ffc85d4fe387523f8c22c43ff88861a1437186e7100e1fe43c4876b08a60e8c1d4840b06a60ffc86c50a3877605042fe90f11b52110c342826f0a82125c84ac3590d820e8a2fec0a90d0e050485180a90d0e05042fe90949bc71aac22c4c898dce1fe43b586e3100e1e241dd868506b2464c1d18599092e350429d86011bc52bee8298d9c8bfb09bc22380a902821a1c8ba8431028209bc2258da9012e1b9c3fc876b0dc6201c3c483bb0d0a0d641d184970a76150c2fe845895c71a1c8638afa84f3322413c8d7a95c3015c69f859921852b7e345868900ee103c215868715c22b8c2ef8ade9a9300c41ac840f00fa1b7436d87f910121dac3c582768da3015412e80aa843f37146ed85bf043d116e65089af1ad10b1e6b989af1951087e31a862d0d0e44346a8414184de1a1410f84470a7a0b1c0a0845b143236e4304c689087244ec6e1445b80ea1a14137844708120d6c6d5853d0a8610142058d4921e235e46dc8037078e017c36887f90f1a)) (q (ReplayFast.packedGroup 6 0x309a169c6350c5a370c2d68c2284f309dc0928d7884df0494343826f04da0d4415f827905a60b6c6c4909719b909e6343826d06a20afc6a59071012e41d46b2426f824a09dc0a086850d0e09bc86a8afb0896281a137c1251b3609dc3448615024a09bc04b86e510121c1413c81410bde1d1c188814d000e45dc6a54747824a09bc13c85f304ce26b41e98d7084f302a404b86e30dce201c3fc872b0e4209e42c891810be109e66a590a9215909be13b8d78829718542f7412584ee050434286350c5a1a24137861102961d1c09285ad184609e46a085990687286c60e414b84de0d0c86a814104ee1a243088ae102960eec34280970dc61b9440388090f121de45778da91ac218041fb88bb08aa458c6ce4aef84de0d0c86a80970dca202438286e3100e1e24366814104ee1a243088ae102960eec579831115dd2bce3428d730c02309c22c86a50a8614f46b6434384ee09bc0a58141012e18b431a85ad0d1218441dd86850dc61b9c40387f90d9a1dac39083f5092e15041a18c2322de014c5794c238c0209e2579c4971ab645bc02f8061000603fc0f182bf01f50d0e31686350b5a1a146bb8d411b0635fc13ac6a50b323082137c14b04ee1a241a1827702962bec0a583bb04de025c37186e50dce201c40487f90d9a1c143b5872115de0c446a391a1207a017c0308591057e001407f85f50746029424b80e301f6336a137c27502960eec04b89ad22f2099c890826e935b025c37188070e5634fc86591a084eb09dc6ae917904ce462c6738d7e8297050413b827521aa052c3a386890c222b841dd8685012e1b8c37286e7100e20243fc86cd0f121c143b589ad15de0c446d486011bc6309a577c14118492b86342868721ce360c5778af30bb62bc24d6c6890c221a146b08d5d1ae618046138c230d4a177c6b69193088e359a0a5c0a90d0e0d340a544b39afe127466b414b8892112c04f80a901460eec0a084b3012e1b8c372826f100e20242c886cd0f121c142f891590bee116422a840b135a37246d2840f062232940a58161011d26b61dd8545135a368a259c449089609d486a83bb1ac212cc6b642798d0a309c61185df183d09d613b8d17041609dc68b8275042e025c31686350b5a1a2430883bb15c209e46aa8d471ab6111c1888c8921b22b8a570c217028209e46a388c11ab509e604b86e510121c1437188070d9a050409f91a100be16640008da9221e053213ac6890d1a09dc05480a30d0e0eec68b8ae1045608bc0d38259046200ac04b86e30dce201c3fc86cd0f121dac13a8d2d089a09e485f8dce9a5b0eec34284070816107422a860123492b865708d7284eb350413a8d83033e460a68bc68701520d3422583bb1a2e35548be91a09a2f11240548ce78776025c371826f100e16443c485f10bee28662a484588967025c6738377893235aa13bc27706ee12cc6dc84b3086210ec22086851baa371450c853c896710c43428435086646dc29e8a191b690dde25983771b712306342868706221a9457944b3a0a60ddc13b825d21aa050434288c10966025c37286e710121fe43bc876b1b42345c87290bb0a7a286469690f306b20fdc6b14d1784ee09741bb88c10966025c0a086850d0e345c1888af30d4a376a259c5f50b2212cc6ec83c1218123061bb88c1012e368437288090ef20ddc87c827721aa050469890bb088e1e541fb8dc4a1f3112c6ea48c186ee09dc86a81411181345e0a0868523322b663528b5e91831a143438da11b5635a245fc55d0a79219e258854086ef414c45f827706ee025c37188070f12219c4608d9b21aa050434286871b7a14f46e18a191aca0c4457785bf1b6923068d78dbc90cf0ddc04b86e3100e1e2443388c11b35219e45f827704ba435402a81410d0a1a1c8cd8d9b1aca152c1888d1710ce46d21bbc8bf04ee43540a0868507762b641bb80970dca20243bc90e51ac236a46d283f70a7a28646ce50e58dce1fe43b586e510121de4382827721aa050434290bb0a8214f424b8a19074634b4004916aa17705046f48d6d22a20fdc6e44377877609dc12e90d51fc60ddc6d24fe387761a142a0853d092e150c7f143778282015c34286871ada464418883771b912b6645f827721aa05043428ad9012e1b944048779118235846d483f71b3a01d48a948c1917e09dc12e90d500aa050409f86850d0e42ec05b80ab10ce2304352910ea1771ba43f587bd0a3e09dc86a81410d0a1a1c87c86a515e614b4188854b1a1d2b661dd88bf04ee097402a81410d161a1434485f30bee2b648a78d15016e02ac0378075192e10ac6ce8899881e226256cc27704ba22fc2fa85910be617dc86a805515b202dc055807504de025a56cc3bb0282015c3428687229e343c04b831104de0dde4338ad9080a10241bb83dc917f09dc12e8687069a22fa1fbc35907ed2bf6342868715e62bac2928ae6917f2bf46cd827721aa22fc57e81410d0a1a243438dc31aca0c445778af30bb618345784afd917e050404b8afd0dca20243bc90bb1b4a36a42238d9d06b244ea85dc277117e025c37288090e0a1b8c40386cd15fa0eec0a091b31a6343546b684471a5b1b9c3fc876b21aa46646968d6695fb22fc6988da915fa164c6d34d31812e1b94404870502821a143438d3106222bcc0a686a51ba702fc6664d31a33e09da45fc27721aa) (ReplayFast.packedGroup 6 0x12c22ffd063024a34246778cfd184e16641ac90d3075633b43b7819f22690fd61ff82d3024a1a141fa8075081200a41a9835b206233e468490b3076a110c86043f58c5a0ffc31a85ad05a6049406d86390c6e418c1fa8cc52076307417484b504b6116c2ff85bf21b2372466f86a5113117fe342868700e2057c05d903b19d245bc2ff43f587fe418c09282d301b61a1431c862d0d0e3394038903b02be307417480bb04b6116c57880970dce1fe43b586f907ea308424e907e99cb418c0928d0919de33f42cc8718983b1a3434586850d0e3072613c12522ad0b4e1698c270152029c1ff8cc520761a1434380a302be009c3b386350c5a168a662c12519fd309e1698c43184e36e2621c0a90146049406d86850d0e1e542238cff1b8a057c2df8027045e35a2613c62d07fe18d42d682d3024a18dc6ed8cff1aa237542cc903b0d4a338c25a8899893a304222dc62d0c6a16b46b68a0711310b4e05480a701460ffc34286350c5a1a1c22d8c2715ce40ec0af802705a5309e22d843101461a143438ae72076057c05d8d4b19ba32fc164810321093016218812501b6301404b86e70ff21be461085bf1a9a337c53b8cc0984333a46668a771ab530162188af380ae34fc66a82c9012e422469d4ae7824a33ea378c3bb08621c6466f8cc10066040c378445b8c5a0ffc22d903b0102029c34286870146057c013863501520b4e2d1876681031a1c05480a30d0a057c013822f017640ec31c862d05d2020422382d28eaf16fc66a42d38862049406d8757140e025c37387f90df20b4c2cc8ce9199a29de1648c428eaf18b431a85ad086202a405187191b9e353453b8cdf15ce3302040d03b0c7218b417486350b5a1a1c05480a30d0a057c013822f017600a48258161077610c409280db0c6e113425a840708162bc43ab916d012e1b8c40386d90f12115422985430a962bf410c808115e61764600cd2120de32a2579c685184214946004af18c5a18d42d68de91ada35546728cc90b322b9e0d182c90206420c55d47578776049406d80970dc61b9c40387f90f121dac22987570a4233a42ffc5ff1ab5281e6b985991a7d22666b98d3f19aa1a941648aba88b710c409280db1a12116c86a90fd088e340c04b86a50dc61b9c37488070ff21fac3c4876b0f7a1d5c8a4445b824a34241dd843101b61a1431a862d0b5a33bc2cc889921fa111c681845b2219226609289af2102321222dc1251a1233bc2cc8431089a340c04b86e30dce201c3fc87890ed636ca1ffc1250d1a1a2c342868704c20ffc67b8da100e2412c0af801b15e6049413e8cbd0206440c2188449089636746d28d9b06b22bc21ffc261024a1a3434586850d0e0ffc66283ff140e049444c82610be6116c87848998d161a14344807100de01d4642842b113233f222dc2890da10ffe50381250d0a18b43438637014610c42258ae707fe33fc87c903b02be116c6714ae78862025c37188070d9a309a1ffc1250896112421880a3140e1a1431686870c6e0ffc67e8dc92076057c66f845b896a02ec24e8c0515ce0cfc35a43ff87fe10c405380a304c21a14343845b2076057c01387670b221c6260fc49d22b91d9e31c862d03ea07f4171445b824a10c404f80a304c21d9c38c840b081a103c2c88cf9190a17c4026845a87ff049422584490862028c342868707fe353467e8c1f1b910ffe225843119ce40ec1ac83bb0e32025c37387f90ed60ffc1d14ce7824a10c467787191847165c6834a0784c20494346868b0d0a1a1c6118a07198b33fc60ec0712096057c00d8af395e602aa503cc23024a1a343458a07198a33ec0388c1d2095331661190f0940f098461185f30bee17d42c881250d0a10d41dd90f11fc6025c50386e30dce201c3fc87890ed6463422a8d031b92102c03884049847049422584490862028c13086850d0e025c37186e7100e1fe436686f9184e308c67f90f92076057c67180bb191312748ae8cc4984f049467d903b19ba32fc612c0330206016a611c1250d0a1a1c5038cfd1b9240ec0af8cdf0176127487a4c1fa076057c66f80bb0592451260ec6d115e702c405b818295e30eec24e8aef80ba0e8c570d05f0d99286e09286850d0e33dc6b08071143529de09286850d0e33f46b38a1ba13e057a503c12501b60fa43b3c3bb0e32025c2c886e30be2201c2fb918e8e331b048c946c59a8e36a434286350c5a16b46cd859918390d0e6ad8fe51b8509de170912a82833f946ad41258d8a0d0c0928db904ee05042188afb024a10ec2208dc51b5a37521a1c3430d8b050409287188d7b426c6c14343828209dc362820b886246520a0c2770282082c811814084df125c2a04141824a09bc04b86e510121c141a18da1024a05041888fed02990d0e86a8d6884df09bc0928db885a71af46ad426f824a09bc13b81410c5a18d42d686850d1235443088ddb0b320d0c60f426f824a36e413781251aa2068c3b3904484df09bc09286871ad201cc13389ac84df049413b8d7c824b09dc3448125086210d4304861504dd0a5e18882c914ed09be21a84391b8610c486885ee824b09dc137820b024909e61188296824b09e409282d31b36435413b868904de184409281410d0a1a1c6e18d650c020c4457842d38282049413782770d1218441698278935b08ac3bcc23120711d1e34286010d4a)))) (q (q (q (ReplayFast.packedGroup 6 0x82463440e98dd21fac3de84311ace33c46b28d691ada343c275854b06ee14aa040c08122021a1c1a68081824a1a1434380e9010233dc6bb80712076057c01480bb0296367420484071b3610c42248447081618246d4431388962bea169c43b1b35052e040812504fa33dc342868700e2057c65e810321be1b3440386f70dc602ec04b80e7086210f424b85411b490206074814b0102015486a82d30d0a01d4092862d0d121a1c31b83131b8635e467d903b02be00a420484070862111c20580971b7218446de84b50dc618043a386a5100e305c3c4852108ad0c4e34280750c5a1a1c31b83f50626412c0af8029017610242038431088e102c25a845b0966182604b86e30dce201c3fc87890df218246718c891ba918261dd85e78c021152259cce9199a376c01981030e59116e0b0812501b635fc66b84b3197235746c18d7d0d4a2ba40198103077608648558a0501163242189c1250d0a333c6848443012e1b8c37386eb100e1fe43df87890ed61fb418990c706a60d6c67c83b50746125c24e85411a050fd6092903b1a12110c04b86e30dce1bac40387f90f7e1b343c4876b0fda0c4c863802906a60d6c67c8037076a4622189c1251a12110c6798689088e33fc3088d030bce1d1a169c44915f50206092808119f6282c6a5408182960c4c34280750c7218b4343863705a640ec0af82e900521024040844719c635446ed8dd5096a0b24352849d15550b4e18981251a1233bc8598443227e0b4c863835b19f20ed48d042d3824a342422190b305a633ba189c125089245e4863802906b640c467c8cfb19de33c401b83b500be1b34403871d184642a20a5c14b07ea435461380e920760c4c22d8cdf198200cc0819047012e10c43048dc488b7052c1fa90d5184e40ec22d86fb012d116e09280db21aa1bc437188070d9a116c2df8c251969116e37188070d9a309466643f582960fd481d8a1b029603a41fa845b0d8e1bee21f90568d8f298c342868700e2057c05d903b012e1b9c3fc86f90ef2335c65c8a771a81116e342868700e2057c05d903b15e21b1a1fac1251a1233f421f80970dc6201c3668125195a437c08e8d008627052c18990d5184e40ec831845b07ea337c66080330206025c37188070d9a43cc02e43f58d0a40ec316863710ce025c37188070e221b3409280db20761bc4825816118860fd46a485bf21fe061c600445b984e1a14343807102be02ec81d9063024a036c22d80970dce1fe437c86f10df616fc8b78de48df732d460f8d6c8de31d5c674445b99be33046e48103080b12742fe43459af635742df8d828627052c1a286850d0e01c40af80bb004e18b481d8637080a219c0a5834500e240ec342868702be009c05d840520c6025c37387f90df20c4c0a580e9068a40ec342868700e2057c05d86390c5a0ba4831845b0de21de453146f1a22a335c25986b488b70d14038903b0d0a1a1c0af80270176101483186f108b6200c44c44058d0e02a41178c04868b418c0928d0919de166409291471a0d0b4e03986870689052e07482d315f60b4c2028ae700e240ec342868702be02ec53e8541092e052c6698cb31a9a040c07386fb0fd61ba4579809682970b4c074868902960b4c3428a7d0a82125c074840515ce01c481d868702be419413380bb0b2246ac85481a30e4a45dc3df86fd15e6337c16480ec95e718e431682e9024a036c1f6912a94fb1014573903b14fa44746698cb31aaa040c870907894fb10145738a0ba07633745058cbe880b0b4c0748afb05a6101481d90f704ce1bc450dcd4d19be3304505c2c90206282a378c35908761a14343807102be02ec81d80970dc61b94373880710121fe436686b70df21c843788a1b0627334c659831322b9286e342868700e2057c05d903b034600340198cab0e470b2481e46f1a07632d46128cd4880b0b4c074812519fa2bec1ac843b024a33bc87b826719e2068c2028d010d0a14f42a18541092e04941df83a3212a33fa202c12519de340c8b98d0685a710c4169903b080a337465f8033020641e2202c0e901520b4c81d84050b221bc46ec90cd1b89101634483ff8c2a17c21faccb519aa35a4019916085a704942258431015233f467f8d0319f61c641dd80970b221b8c2f888070bee1e2422c85451a0103a609280db0d0a1a1c1ff80e919ee09f46d4807102be440c0148cbd02060b4c2df8d9d0812366c218872d1b410b4e0748a1b04b63582074c3ff0d161a1434482d301d2435412e8c1d184e01d4202840922aa1b42074c2d3024a1a1434383f501d201d42048cfb0052057a074c3f507fe0b4c09280db0d0a18e4316868715ce01c481d815f183a0ba405d825b14fa150424b86c715e616fc6a68cdf1982068c164810301d21bec3f587231ab207a2579caf11acd1b1e6748d731ab60b243638c2094fb096c342868700e2057c05d903b024a036c44c8af11aca36f46a68cdf1982068c35282c9020629f407282190df6271c3f5827f0e462b042ec81e895e31a14343807102be02ec81d812501b610fc2df8af291331a14343807102be02ec81d8de9184227f484745ff8dd2025a1fac3ff05a60494342868707ea150424b85ff00ea1024015802906a640c46848cef2166110c1d5876f0f7e1c948198125215233c22ffc2d30d0a0fd42a0849707fe18b431b85ff2076) (ReplayFast.packedGroup 6 0xd0e188868b0d0a09d4163c44b117d0a5e3438ca51a3e37540b2840f12dd09d6345855901021a143438fe118ea31cc62c81418a962baa074c62d07ea18d42d681411a1233bc0408c5719fa33dc07489af0d1618e4344820905c233d421582c10685050607482170282379c8698d2b00760fd48828d9d0d0e01cc12d822f033a366c1ac827519b6030482c42759a8e0fd46d48d9b0b3218b431a85ad010231a407482171bce3674343807304b608bc013801d135e1a3434586390d12082417080f508563684095840f0302321c4c7414187ea03a431c86350c5a16b413a82e90282353466f8dcf21b20b2414b41418d121a2c4d7842b00e6434c12d8687045608c411781410c5a18d42d6819d042e0b1c1a1845b19a60b0c1048d4488b71a24345842b0592338c6418cdd081e2b7c2cc833f17a50d0e4d7821706861aec646845b1aa10d0e342834315591aee2cc8db91936116e2078a9f0bbe2a8a1a1cab707d22a72163cce91bb60b1c88f8dc301821aea0a0d063028109d631683f50c6a16b4831868701d201cc12d822f004e00741158231135e434c10b868d0d1618e434482750856050405a820901560b8407a80fd025614d40c08c8712ce1b141a18c8d1aa63544686854f131a103c2044343858236246898d8f1b2216642a789a084eb0fd434380e900e6096c11783430c5a18d42d680810d0a317c63d8c6d1fc209d463a43f58d0e03a4039825b045e26bc040868b0c7218b434486370856116c22583f51a0633ec67b8cfd18ae33bc67f8c850686103c1748ccf096a0b2424e8a9687eb03a422d844b0d121a2c4d7842b0d0e01cc12d822f042e0204342862d0c6e0fd46348d9d1b42379c6d28d9b0686103c2758cdb096a12745db445b8d0e01cc12d822f003a45d42f943f581d201cc12d8687045608c411789af21a6457c8d3814106860fd46a68cdf1b6a3724164917a87eb457c316863905d226bc343807304b608bc0ce822b0462434c22d80c107ea37546de8d37194a1aee1ac803b081e01fc00686bb0db9116e344868b08561a14343916919c6320c2078add177e0cfc54c4141810205046374343804e007431c862d0c6e082417084ab01f905060408c7318b6313401d840f024b433c03f40e9824a050431c862d01d20ba404086350b5a0d0c6348d9d1a8e366c6d48cdb0b3216fc22d8ab6868718b40a086350b5a04948ab863901d20ba434383110686353466f8dcf21b20b2453c4343824a05048ab86390c5a03a41748311068618b431a85ad0d0e1b1c6ad85bf15a11b1e34382c919ba33a4378904c8967452c6ad43438c5a18d42d6868714f629e42df8342889b067c0f142978d422aea0a0c6390c5a03a4174814119ee33bc66782c90c5a18dc8af8cfb096a340c24e86a31555050607481410c7218b417486850c6e457c25a8297089a36746a38d9b1b4a336c24e84eb154e116e16282091b09113631b862d22be12d43438311225645a42268d4d1b6a3724164849d14e9114666982c119b1113631b862d096a1a1c8b484eb1aaa36f41648a750936377a14bc6390c5a0ba404086850d0e317c62a8c691fc20a5a0a0c6390c5a0ba46b08d671a7e33541648cd50d0a18b431b915f1aca12d46b6849d09d62a9a074c12501d2455c226845b016a014c34586250c7218d431686890c6e16b40a0812b0966125c0cd8ff30a8605845d490c5040a0eb4104858907b20b8430680f5005202ec247839b081611441888d9d1a8e36a43638da088a3418c10f81470e0e1c143fc88090ed61e2c85184511b8217e46e1414188b602d43458685028236746cd88b509d622fc6d241418c5a18d42d680b500a61a1c18881411a9a36d46e7859915c621a4304c281015505063458685117e0c4434381410b7e2c043529142828318b431a85ad1b8637a42758140889b03a4092860908b612cc095809f089a14d40cd46c79b4e435c2df85f9187d1b166ad82c11b2d182609280e90c1236746e783110d4221ba304c62d01d218d4092845b0b5a10c404f86870c12351c6cd8da906b2166404b85bf0dce1b1457c87f902861dac4d583a5075a431210fc21f1b711826188914b0862348404b86e510121c1450f85e59ba6051a0a0c6850d0e0c44460814115d9116e04086350c5a1a1c62f8c6918de31ec18885bf0b5a413463640e9a1e203a4040862d0c6e112c22d85e518ad116e22580e9010218b431b860908b6179463a4609810218b431b85e518dd116e074845b0249179625584b289d316a42f844b38256014c31c862d01f60824170445b889602dc345845b025636ba22dc4eb01021a143438dab18d103a607490f0824b04946b38d73087e025c6b9843f0dce1fe43b58d6506b2281c6b484e9074904968788d6719e235840408c610c7218b42258d6d09d6082413b40e9889610c4040809701d2049422d8cf718ae33bc160820919e9116e21880970dce1fe4390844b08b6351c6cd90992151116e15f808122563f84104840909d635541608d92881335341608d8a824b10c404b86e70ff21c840518261024a179467741258862025c37387f90e42112c31c862d024a0b8481e8d471a9a35541fac4eb22550dde1bb821a824b10c404b86e70ff21c8437288090e0a112c040812506220ddc10481e318bd0dde00381a3029a35342758d54829743442f841258102)) (q (ReplayFast.packedGroup 6 0x3134215840f10ca2b7413acfe108961b420c5c0e921aa02040ff8c60828303a486a818b028236746b0827504ef36a42df8da921aa35846bb808118d21a3434481fb0c1e369c69582510bf608cc50e42759a2a1a2c3428da115f6112c2ac83f51b4905060c580e921aa1a2434381411ace0c4456b8ad10e8e0c4c13b8dce843f07ec1284141828203a40c5868d08ae435434481fb04a21bec35d868d0d1203a486a818b08ae07ec1288141058e09d410f914b20c21792163c6890c2235746b98d690c021a845c34275812e1b8c40386d904ea34446938c9102ca00ec11b807a84eb30d481b414181d2062c22b90d515f6112c22d82c70d16156486a83ff03f609d40a082332071115e86a86c7062613a20c5c0e901020a5c074808104f2062c07481ff21aa13a20c5c0e904ba062c22585f50b2217cc2fb868508ae37146da8dcd086a0ee404b86e30dce201c3fc87890ed6116489283a888af03a412e818b089617d42c881ff06850ffe21d91a2868702046398c6d18f210cc1ac83b92181062e074808103160a5e0ff8c6884f307fc637418b81d243540ff818a84eb1a143438dd51ad213ac1a141418d0a1a1c6928d371a160c44275814083170204630831104e905fe2ca904481d305fc67e80e919e6062c21d8cfa831740d467f86071a0d05fe074808102fe31a46ce8d471aee062c13c8da9220a36843009133052e1b8c3738d85100e1fe43c486f9096603fc0958cdb058a424214bc08118d2081c695819f225e411213ccd77052e1a14225853d0a863684219808118d202cc89986e3100e1e2413c84b3206e115c0c78231081e1a9214bcd471b4a10f414b8d850c5a13ac31286851b4619fc6d3867716b90a5e0408c69040e34ac0cf86891b4241142c8829704ce0ffa14bcd771a5635841198279206d062e0bf80e91b3a062c6d48d770c6a18b4344860f0b4a43746d3418b852e062a35ec2670be91a968648c96852f112c3458685117d09e63038da6831734546d284eb0d161a146d08559052d05fe074808102fe062c13c8c6f1af6373c6e284390c02025c37186e7100e1fe43c486f9096603fc095813119be102484844b3816601440ca819b1752150c352427981d205fc0c586890c2209e425986350c5a1694511908a8bcb1a1c6b49141194109e63438d831ab6376c21980970dc61b94373880710121fe43c487050e4e1c842f280730d7a1b14835827903c51af60408c7b016601440988195033637ac5d485430c0e1a9603683ad08b117960408c7b016635cc88781a3043608c411a8ca9219205842f245479572177c55e44b38d12184431a862d1a8235f42d28d810b2a17e43508c4486ef02043438c6118e60c442df8a66843f1a1c1a290e715a1062e074817f0d161a1410f8d7b06ee062c6e488bf08621af20c5cd191b9e1a1434389fd0d4a025c5af8ad70dc6050c40387110316151c6e343779b9e1a243438d6706222b4456b82778bb61844569421f81d205fc10f84b304ee1a2c3428377087e22fc35ec0730d0e02a44d643778d161a1445f80730d0e02a43ca822b046240ba13bc17f0d7a09dc6ad83771aa909de13b8377087e3754300903484ef37a44fe84eb012e09dc89586e7057e1fe4390820703c6067c69e46bd81021a1463d8fe115b231d2259c68b0d0a350435e8d8306ee35fc45f80730d0e02a41178d79033a460a1bbc68509d62b6210fc0e902fe18d4316868906ee18442d687570622087c89986e510121c9c3bc81a309651de634382210b7e41845694757a16e35ca37bc6ab130d13a6040868718f631842df831115a10dde6ae914b1b0505fe074817f04ce18d431686890c2a13a2163c68b0d0a34446bf84eb0ab20a5c6be417f81d205fc6a68d6703460c4416387570dee0c446e4837710121b946e286fd886e025a1bbc08118de02cc382872706ee08c486481610dfa33023abcd671af6327411a821b0e4e202437280971b8a10d46da42c79ace0c443458685058e1d1e342868715962b5c3458dc90a46155c566472d8d0a1a1c56546c781021a143438c611fc20d0e1888aca82ff03a40bf86f71a7e0c443a38d5482ff03a41a1817f0d8e1bde22586350c5a1a2430a85a90bdd1b1e36386f70622068c3a38dd508661cb23a3c68b0c5a18dc27584ab0aaa2bf2396c0b3012e1b9440487050e4e086c11890c902c2332437ec0bf028d1bde022806f0166014434686891aba35b46b4843d09d6025c13b86e30262081c403806d04a21e241d680911ae2102c30384548d8f1a3434586850d121a1c12a842b0d8e0c4437e86f71afa375411a84eb139d1bf6346868904aa1a143438c91194a13ac4e78c35040e09de31c862d04ed1bde3428687081e272c56e823509d635fa363c68d0d12095434286390c5a1a1c6ae8c8f1ada35a4275840f13da2b745df8c35067e081c1708a9882ff03a41a1868b0d0a05fc163845b0622068c36386e510121c9c10d82310d751b1e89991171ba91aee056868d0d1605f4864445b8d1615643428d0f1ada35a41fac4eb052f152c5a9417f8d1a1a2c3428689085605fc16386850d0e0fd4188829709d62b2a1fac68b0ab2323c6878d6d1ad2103c2a58b228687020462f8c7318c2318c21983110346025c37288090e0a1c9c10d8231046a08cc6268c5b00de012c1a180af18a2023405f8161028d) (ReplayFast.packedGroup 6 0x1a14343807102be009c0b086390c5a40ec17186350d12351c162814b1ac208bc1338da90c1e16946d385fb0a8e2b020a5d03d046a1b7a01fc09701d241bc09f86390c5a40ec09882e301b605043468689052e44ac1f683e902ba435412a817f029607ec61a89c1058634a465d8c93007e04920a5c0e920760504098809720de04fc31c862d05c6036c89583ed07d205740bf868b0d1235d4161814a82ff435466b8cab1906335401c823502490576074813f0c7218b481d813105c6036c04b906f0d161a240bf814b8856062a04bc0e90c7218b481d813105c6050413c80971b0a35dc0a58d4721aa07ec6b08d2b04660b4c81c414b827e09f406d86850d0e0b145438a7307da40e4118821914c6358204bc0e9028204c413c813f0c7218b481d82e301b644ac1f6814b21aa07ec1559031027e18e4316903b05c6036c05d8275012e344c685815d195d025e04b9039058612cc88d42759aea349c65c815d85860bd20a5c0e90c7218b481d813105c6050413c815d058d025e3439039012e29cc37382190ff232d437c814a82bb40ec09f80db04ea05fc89583ed02ba0144038868d0d16189434286390c6a1a24343904b02be009c05d8183056e02b40458a6303ba161c1c1806d01fe42141898cd4826303a40a08131010231bc1008d4d040e34bc0cf8d9d2076337c16481e30e3a201c39586390c5a0ba46bd813f01b61a1c5398273043208c45318d66826340ec34686250c7218b413c8201040e0ba41a1813105761894316867b06190d0e1638d471b4e34ac818819f027e036c05d8cbd007e0d1482281e507d60d0a1a2c5971b350b1e81d86390c5a0ba409f80db22560fb41f782ab00e21a14343815f01760b1c6868d0b195e0b240cf803f03c60d0e00686bf0e490b1e825816120760b1c04b90390dc608c44038a630e22061c0808cb1046632d2163cd411972349c88a819f1fea052a155d03b19ae334481c82310466298c66a427984f20a5e825816120de02046318c4d18a200e414b807b0db62024372913318e50a5e0408231046a298c6304279a076020462a8c5918a202f4080808120763154342904b02c2061c38a87170ff21fac37c86e901ce025c24b8431087a150463a414b817a04040724141828207fc0a080e90102052c637427780520e6a0a5c25d00aa40ec03886850d0e0d0c2c88767004e057a0a0c0e9207604fc03880810d1a189434286390c5a1a1c174814120de057c0138297029609f46348d47192e32f46b08209040a44246c282b71a56412416282aa829701c4342868702be009c14b80bb016e41bc09f80db2076052c0bf827702fe1a2c344842b04f20d146c58cdf020a3302155c2ab136d052e104814a852f1a1c81942798d161a2421583451b9e337c6e280e50872423a13bc6850d0e01c40af80bb003604fc06d903b0d161a2413080ab085610c4225818b19be37248a28db4831709e4895417f84ee11420a5d12b01021a2c3448c5f18de315416483e908562a020a0c0e9027e02040a0827d18d236746a38209040a36146958da7058a067c0c58a6304b60a140a58da9220a05fa0c5cd471ac240f439287bf0dd644cc6d0414181d201c4343818b028109d613a912a828303a40a08209058e0814074813f207618e431682e901b60a5c6c58d2f19be102466080bd05e90a5e37886fb07ea0a5c2df906d1a410576038868d0d161a14343815c868b44ac37883e9068a2a021fac6f10df60ffc2df8ccd017a0fd21ffcd3f1ae635c4164859521d90fd637886fb012e1b9c3fc86f901ca0d161648d3f0b7e356a163c0e902820984104820502960a1453180e9027e40ec31c862d05d2036c34383451ace10241634345a25640ec09f80db07da0a5c1898277210e09dc6598d451a46441c17a43138d0e334c66c82c1058f29cc10c89c0852f18d431286890b1218b433e8d3f19aa34946b882c9033e411454985b1151509d61f4827504ee2a0213cc3e9150109de16182c91a8909d66698cd905822a020a0c13f01b640ec03880810d0e317c6378c550592050463d85bf18c2062e12d8a29045d0506040868704c231cc21980970dce1fe4390814103d206740d1822f18c105060408c790b2e31b2074c0810d1a1a2407490d5028233dc62b8cf122ae09ac0c58cf303f643ec67682511a0608cc35189e683170504074808103fe315a0a0c0e921aa020434686850d1205046348d9d1ac2062c6bb81fb1a56094411989d909d6369418982768317020414b4141828203a486a868d0c4a18e43168689031609d41888279040207ec12882b507fe0b1c30a8313068a115c171914b07e9115e34486150c4a18b433e86350d0e04ac2d1845715aa28ac179890a88af365c6c78b0315c50d163438d81068a360c6be85f915fd0ffe3438d7b08ae34ba163c31107fe0b1c22d44b3846634a222dc6871a6e115e11989c887ff35fc163c4eb0e5909e613a8311031603a486a86850d0e09e41638aca87eb1a1c6cb8ce9058629ca1bbc05505ae03d2163c08106263f8213cc08118c631bc3448c7b0c220dda13ac0e921aa020434686250c7218b4630820103f619f46af8d25056a32d415590bd1481062e0748275031607fc0408c6f229631ea13ac0e9010209e40748141031607fc18880b701020b1c03782750e590b1e0408c73016e1a2c34286890d0e))) (q (q (ReplayFast.packedGroup 6 0x3c6c73f8e0d0072016c36690b508763c62571c06f00e23adc78581691cfd2b8603a807108e20ffa56fc03100ba2b76849919c959b2b3456cc6a711152b3601080fd159a03d455d8888959b01bc038817895833ad40b48e7c957b058c0b28e68957719843d741b5809a02420d9c1b3036a190255cc641036a3ff2060c0c10bf92ade1908156955b011c0364aab86da3eaa553c6a716f92a7e54c8a9d97121aa45c24a998d5a1a9c5c34a978a2e15523fbc4710fed29f62b1857e94f729cc05580711ff929e6207840d1cd529de73981111cb129d60578e708f8310d41dd87c107511b6603e843f0db11c76020871c94e701cc13280aa8aa7154c0bb81988a031404367421b809e00b20d0c1a1046e086a533c4430b260e92531c0c301f928a614c8a23866e0ada50fc66305fa1eba50ec0b10121286e2b0857c9417117c25b8484940f17943e24a058a2e155a4fec5130d3527b62898324939f198c3d749cb88e211424dbc63b07dd26be132834e935b14cc20149ab860e1a0a4d0c2b10c3a15fa1cec5c90c290e4e1c980170739263e1ad8394931b404c317848e92df1afc15648c18a1a11ac22b48bf85363ff245ac21d0f8e15ec30d8482913311ac192486f87160c92433c1d5057121963cb8482901b18ec24783ef009e0d741ca480b88d2115a404c2990571201e1c5834285c719a407882e290071e5c3a747ff8a221fda3fcc06b07c11fde0a984508fe3141c3c547ef8ada15ac016428784fe0a1a3f6c3310d351fae0c880aa8fd3035c0b6431b85220c6a3f1c1a704511f762b185c48fb71184278443f887e42d23eac50f07fd1f46026808e8f9744b4861835b1fd11f2686d87688f870e943e0cae100bd1efe28b81828f7b00dc1da83a515c201723dbcf171daa059c74e47ad808a023a3d5c0c302ad10b62e9842c8f530bfc07e40e5859203923d2c4710a1614c41fa47a3827a062a3cdc3cf0cee16f23cac795086e11047d647959f8210d47d74723a0e61c8a3c8c6970c191e1619b82b48f071454212415f85923fd40af477f849a0e523bdc5cb0c191de637587778f6613b23bacff10aa91dce05b819483c7067c89189ff03c51d1e3a381e88ed70a6415a4767886e42d23b2c05d212601f23acc34d069e0ccc3ac476180a602aa3aec5610afd1d6e018805a8eb30a847fe47578a9e114a3a4c35507451d1e85c83a88e8b0a4418a473f882601f2396c54f03111ca601583968e4f190c34d4725a16a3f42390d0b5231d1c7624080dc8e3727fc81e42539296017a127c2530d2e093a38bd0730f191c560ba808c8e1f09b41a7470d804e031415b81dc8d671acc2824705857e0c3c1a44703857e0d3a1afc17502ee1a6a126c35f06ba1902105c24d04151bf6300843908a90b9e07b866905c10b7e16f863305cd1bee33b82f68df3146c80046f38d0e400a378c3d11ff505fe321817e825b04b41bb46eb8ffe406a374c7ff0f451b9e3ff87448dcb1ffc3e446e390161dfa36fc7f90f511b6e3fc871a8d8f1fe437944e9900e13a2362c8070fd11b0e40387768d7f1d7439f46bb8eba1c3a35bc7c30f6d1ace3e187a48d4b1f0c3cd468b8f861e12344c7c30ee91a063e1870c8cff1fbc3f1467d8fde1f5233dc7ef0f0518b63f787728c4b1fbc3e54503901a140a310c80d0fb9179640687d08bc71d6c3e0458f8eb61eb22c6c75b0f21162e3ad87648b131efc3ed45878fd61eaa2a3c7eb0e9114263f587168a032024280450790121d82282c7f70c41140e3f88620801b1b0c00645018d6e0032274c6b3001912ce28d9026892b0cbc810449380e6402a248c6430d01100603a8400812b01bc04a409180de0242247c6450b110ae632482b88577192415d440380ea100a203c075080d07d602a81f4845f01cc117422780e6089a114c073045108ae039822a88b701cc7ec422d80e608b2193c687064d115e323848e88a31a1428144098d0a14121ffc6850a0d0fd6342850081f7014c07d40fd80a603f2036c05100d9023e037808e811b01bc046409380de024a07cc05301f103de02980f687df19142c343eb8c8a163a1a2c6450b150d0e322858c865b191c24a43298c8e1242192c64709250ade32482b6857b192415e42b58c920ad2189c68706590bd6343832885a71a1c192415980e205620abc07102ad0b1e342850885570f8c07442978cbe404a13ec6491fed09e602a8fcc810302046374275810231b2125c08118c9087e0408c688417092c34d40f580a604b407a418d8a9e0f440c6418b80a603d20bdc7ef0e5105e60bd869902f105fe330867a82bf0b24848415d900e1c0c0a4414ba0a21bf20a0c53d0a7e11c428341318f7e1d62074d053007d036e3ad877a812f201c381403f81021a3431c862d0d121a1c074813f2076050409882e301b600fc6378cdf223229cc04b90d51ace086410f89c0812f00fc0a08d7b0262353431c862d01d240ec1718cdf22322a543438a73027e036c04b8d6714c608c481c85e30416373a04bd03d04323ffa01fc0e9027e18e4316903b02620b8c06d814100e202043428687012e41bc825815f02c2009c00d803f04fa31a46bb8c97197a02cc01c814b21aa35842df82351b5201ec13582d30dba02ac0fa8d9b0ff2112c2c8876b213a36920a5c0e9012e41bc01f8c97209632f401c813f04fa05046bb81311b0a) (ReplayFast.packedGroup 6 0x153c68e4ab784ca2adc00d80aa9a1f1aac3588611170d343613385f29a170b2421b908494a7133425b8a529a131a6c3218d029a0f346c2a58ddc9a072904680c6a71485037e02080de99a3193c6684c9d80763272628c64718a133fe0c78a0499fb097c8da4cfb8b9618521fbc43b07ed33e601890aa99df14446774cdf8a1a337a1f8c43307e132a601c8ca8976f19845db4cf78b5e286a3fbc5110fed336614d8cd888b7098c22d4cf18b9a172c6728cf1013e024c0488ced002e101a678c5cd0b963394896840319da005c04a4ce599ca33c40484cf586b60c92679c2090c2533c600a8017045202a42014cef82a61022676c6970d2a33a60a984510c7e3ff2673c6950aa9339604e809f045200ac2014ce38896099c055423b837608ea66fc1531989337615082e095d703545754cdb8c62404a66cc32f05a5037e24080de8e2b02bc38a4cd78c7a16a23e1c23304e509163e1824499ab3e0c7c485bf1ed1334e1b78a7c99a312ec22f84a2999f144c22b4ccd8cb2193c32a8c46823f047c6f84cc9816e156a646cc8d1c8d325e51682f312211bc66468e530de2395a646cc97191913ee06584fa8f5b02b43d64cc588d611421f8c357081a0fc2660c18f0fd614d407b4493835a124a65fc043078a15e41b94cbd888e13f429e48c98a2e0ce446445f1834a07d22f7c5ef015217c265dc04d011932e66fb810f1d651fc61e18413007a10d41aa87f118de1da481f85070f1a0dc426784528fe30f0c209803d097a130c1b887f108a532d62cc81e499671b7436d81be996314641924caf88c2120a656c4fd02b132ae24e80e6995305a403e4ca58c760c92650c5970d8245c41d54c9d847201fa37fc79d0d7e0aca297c6ff0bc614ba649d0b50bfa1b348214c919922325c6494c9b83760acc57e8580992f0efc1e083bb1f8d324e6468c9180a2391c72680511c8e395c0288e47076e394a464c5cd0d350d261a48e328557007c00786470c8a0e62040c2ab0101231646286a71191323664683d107a63eea646cfb507aa3eda364c6c90cf131e62b4848e915318ec31784b08b57192463c45a78b5618bc2d3486f88d2146443748a3833e4112448cdbb07e1223e052834e911b06ec2c047c38016000c3e148778ace1aca410c5c907dd20662b0857a8f931f2403e48158d621152053c819102a208405380511caa0eec7dc482190ee21c240ccc8f10ee2064330882090ef01441ef48238cc60c0c3d747bd86aa1ef240ec96f1435205640a80a7814e404a40cc8191042223443b48199046208440c888d09962072410c821112222a426c888e9123130c26388909043208c40c84bf104122360298469096121de43b84d3099e224243bc8a309b22232053c0a70cc214fa40ac05519223d7c0298f0510ee323434180a50136323c0cd8f1f02120c0440a82c9069e3e7a648c0531e0621dc24d8c8d02221a0c647830100aa3d5c052881505920d3c7ca4c8f86161a0a646c05300a23954703849b1c9521de02984ad10ed32260858df0990f04046fe4c85990a048408481151d6132166428ebb021e3aba642c10302363bb2641cc831f7a16547df4c838b2e16647e44c7b8e6e0aba63cc3371fb531d606a815b0e7a1a9457546b38cb21acc81540058da61db41dd83a3000a0172122c24503c906de31d863f036d31ce198832698df0d541d883a284a7114c129878c98db0114056806c98d3027c04e85f498cb1074631c35b080113ee27d8a0098c30ccc7ed4c5f89d6053262dc3df072d316622483630805315e33f87b49067188439a480587c617022bbc7350d7e140c40285770cf120ae62b882b01aa20ca62bc0d301a2212262ac05301ee00840554c5188d231363348640988b11b41cb4c438cc60c043d74c3f86da2b8e2b1857a8c3319a425746178c2e18645714c3585f628a2613c36b0b7615ea612c56907dd308e34587cc931f123c1f7804f131d308633484aa8713148c276437b86f60e240164277802609da60fc04d012930762b1857d12df25bc3e7412580620492250c7930f3e128260bc0d315d530162fa861298033dec77f82c51ea52f4e1b28864976f028c03a80710c6214fc1634ac18a2a2b025d4c36f16071414580c6a509052bfe35285049583172c5604afd8c4a1cea57dc1d1049d2be614780d1055d2bce14782ae95e3144c4054ac180ea01bc215484b8ac615f241ac5630432170a416c3e909d9207e03a80710a1a2b02409c82d106a204c06b881e906b034c068884a905b203c41680d510692bb67568e5902ca3aba575c45f097a1212574c21907d23dac77a82c91e712b9e2b1821907d21712571c485159b0abc35f879c958311ac1ff46b78d6e00840c580fd11120c2c55d47518cfe1d423dbc6250af51ade43186b70ea6215235bc855159a20c405083490f6e2b34431802101fa026403a86b710f61e940cc806f00e22af655e8ac08d6f050c57185130d6d2b8e03780711cfa02640cc8f0902d23ad23dbc02101fa2b843db887a957b2af475e81671d011ede01080fd10162b3443180a10692215435bc021031603fc57186b70ea70cfc44546b79062050c149807500de01c43db83171d6a39f43a9803902d21adc78488751fe611842688e0909de017421e907695c720c4010818b01fe050c5718ff315cd2b065608f0895cf01d403780711d6e)) (q (ReplayFast.packedGroup 6 0x2e1c37f822318ce1c9c27b82f51ffa0a8413f834e98cf04945c3822321d61bfc6334c998d5e3462633c3310f6a340c63386451932328e06b8c9f8e42261264ccc9f165a32645b94c9f8d4e2cbc5ba8c9986de32646698c8d8f9a1f3c35f86a5191a0ac264cc1b9050a094213fc09d015209fc2018255002e023a64ac28503a20942648c5df1475323630f848890ef1a9424547e58c9e2d4211fccd318461062111c223024a190c633844484472e1c37f83310d0e3234321872718ce13d427b823f09fe085c1f183230e8a1f743f087e50f2e1a2c2a6897b052e035c1f182170e8a1f743f086e50e7208942b9822304f22a245918af319a60bac0dc82850419088e11182a110ed15ce1b185728a9b1aac4c38b2f01ae0dbc20ac48b0a9a1052646c7b50a16155211fc615047e123c62c860c991708543d6825899033ae476081651cf1319e28587ec98bb11e40aa8450896b035c25a4c53850a1852625c3d900920f7a37fc51102a61bfa600c4490be9020e041833118960cc46004c4b883e312a5c3c3310d0e143c5c34c4f96be3f2c5a84c4b850a095255bc26d0c211fb634387ec9127149c27648719922224a2e3cc9110e1020e04185c70a3a0ce40458c4b156e28040c04c4b8a3a0ce4600c687170f1a6c3218a6d8aaa1ed23edcb5f0d4e2d722e3ca6d0b5a29b42e3821707c606cc5c386a916be261c3ed8ad6970f2b4c5ad87db130529b653685c78b8e2e1a5fecbfd0d521a9c5fd4bfd97fa1ab45ff4b8786621a1c22285150e4e04922e3c331042e2e1c2e38bed8a2a15522e3c4ff0b8e1ed63da892b8d5e1a9c5b547b597121aac5b445c787c605fc427845f12562dac5a9852709da1ed433f82970b8e2d8a495c6ab130e2d7c06b892a970f1a1c19185151a112d9652086af1a2d2ade0138029045e02a486147db82861f6c80c831a94db29b43064a9d8d4a1f32536c44904ce29b2537c36306b60fba190c25b064129b6117802b2185297e31d862f0955294e1b283ee93471ff439b821d055e187c242492b9f96405c50548ef8ad22292462c6610955229632f85a290ef190c343864118e6198c1a748518e720aca424c0d701aa23ba06cc4cf01b1130626084d717290e262308388905f11d432046f1991a1bc2401c4610fb6405c24147218d4e261a120c527180106b6224861081071a142878083067206b434d81cf8c862a7a0d6c1cf0a1e06b20e7c07507fa0fec120808b06720544390822f105e096c0e7474596ea1aac5b041b1863606c414a4721803a069c14382588483143c0a981ad9fbe1142041c50f0106114431481ad048216b65a086a91679111659a86ab168106b60418721035a143c22884790c7618c4314845d13960fec1fe8685042e01d41f18849100609046868851088a20bc0d3834306ca0e0c2d682310d3622943548b1715a62d343a28b7909720a443518876914b2d4458d8b7d1fce0a4480485670cb22bfa2e3c5670bbe171a428c21704621a6c42886a915a62d345b882910caa158c432c6eb0fc21712428cb751fce2d442b182910b8a16943f08b7d0cb21baa358c6b10d561aa45b346b1970e1ac45b5484f96a21aac5a248038366090628786850d36090430a4323864628da3a2cad3162e1d144019008909b0db480448498106143c228850f0d0a18a434d82410c2a210e4218b7e905f08bc052802c89ff13fc5b2482b85d61eba390c50f0dff114431486850fd913fe3558b82896b1afc5794445871e07641a142ab87060f72041c0830a1e1552141c6eb0fc106ce51f86a91485021e15586a90d5a29c2041c083010e06cc1218a9d0d5a2d9a121c28519f506ce342850f09fe0fec12186430d3609040d9865f0d7a183a121cb670d522daa043c50f0d0a0cc434d822502aa0cc404180870a1e0fec1fe8075085e0a0c68a824300590a0e32188c4848f1bfc245412596821a9c59f4083824a091c1418082880b1a9c5ba43238d56290a0d9c6430d3606cc120822f0643099c30741ad835a098c11742ab94de1a9c53642838026055a123c09d045e009c0ab40838a1e0fec34280830c8a1a6c1208d1081cb132c26684b7173d036626584b71255020e1fd80870a1e10bc09283fd0d0a102c041824107f633ec687408380ea1a6c684808301ca036430a40e58d561ac45fe40838106036612d824681072adc1cc83ad0f5608c412c8615034e343411780a504c600b405d828301b2035406b82ab01061b7484680e50332341a072cd4f1b3e039467042ab992a327c6518c811a16322a141ccc71986332c65b84370c021c82123c22f003a02aa092c08709fe143c1fd83fd0d0a085c03a8231066205541918321044a1a6c0928d15048e00b20e7c1cf04b1091e2178243809e0a0c12c41258c460f8c029805505d212d402980510c86102c217836505560eb41218247024a20ac20280d70d5e2292202c05500a6014467c882f18ce31741648c52824b331c6618c4f086e0492123cc4b18fa32646518c810206110405e8404848719143218849109e294c428884d0ac6171422f88650fc1021e28783fb0486091c0438d1300ea1a14118869b0c86297c2228beb0d4e2fb2222c643118a268c05582671996331c65b84452071268e06b89a31a331a9c4d24a5f94be345e3538a609a2b088c0554d138486344630a8d0f9a1a343a683cd070a8a) (q (ReplayFast.packedGroup 6 0x2a5c64f499d86de22d240ec06b07bd06b60d6881d04461a1c87584ff12e70cc44b9912c92eb059c20c481d844620745378331218520764ee81ad13de035c111868707c6285435589750a2a207453649758e8a1ed44ed81bb133a0ac44ba828f0cc62a2250ac9dd035a27bc1118687142a0cc4861802b002e07744b98a54903b20742ac4a5581ae1d144f381bb1d963b1c2a48b6a942b2fb43da4a1180f205ba0d6c223010644b414281ac941f08a4169481d8a2a0cc439390c3103a1f2a4f7c2230d0e277404189ee9417034c48249ef9a060c8c4b9c33112e5277611189a5866244b24bdc417180125ce86187cb0a2a1564393881d802e1c521c4c9b914aa0e2452e431d93aa2cdc59c8a83037616c414782ef1039088e111831d10f925be175868290fb339c222454d842e1f7218ec2230b9617341f1887d0a9a26042e58695147a25bc4b9831d165125ce2e48c3b0d56339c615496f8b9a27822a6c2230b9a172c43e83e312de25cc4ee89ef03760dbc66989bf0f9a1a2c352854d0d56339c4bd454d8b96339c2a689a493e72b3424549ef8446172434a8a1093bb088c4ee86ab0b96339c59149dd8b962cba4dfc0d7191a29f24dac0d510ef21dc3e64973844625cc35585cd19ce276a4b9c5cd13cd25be1118ce7064521f634a8bf919d9214610186148a0b159c217c28f0cb6140a11fc2890c29088e111823f0a1e1554222438f851e0ab2155cafd0565088e11f850f04460aac1c7896e882f442c30a4415a22218521c7c3330a1e0fec0a9841708a218fc193826504521e1c00e8a72855708fc287855505550c7e150866705c90aae03a8687044608fc2878c5d082a0584155864507fa0f8c19187b509fe1a6c06b85050d5621f421784710cc2272c3d7831f05d619042b68569005a2d8c1c789b907d61f840dc8850885f1aac58787b5109e310c22f865509722a24242828f0f261e7428186bf085d14163da832301ae05fc5b587b5109e310c22f8a0b152a1e74352828f0cba1afc282842f8562157c0dc848e85570e0c2178ceb0555105611f850f082a23144b7c5550def1bdc4bd48c58d0e0ccc0a98bc28f0f02140c04415847e143c20a855509fd1056111823f0f0e143c462896f12e610540dd855501ae0f8c4ce82b1051e2a543558a88882b1554343830f082a1c9c4ee8fe6933b158c39d867f0b82175c306497590560aca4b9cc4314d925be2878a1092b32b3457548c581ae0f8c3538b750ac6279c0dd860d0bae17043f087390dca0acc339857c8c130a2430447e99922290a3c3c50f0aaa0c8a3beca610bbe2972190c419184615fa18ec36f00f21e1a11fc321082e08fc4ba8cb7047e28c418e877c8d47012c04a431d8642105c1118687024a11144ea8331163a2cdc285840300f206ec393802b002e0d8404a81dd08a23a2c18e86a31d051df611f82230642120c5188417176a2ffc4fd8bf300f206ec19884030056005c1b0809503ba23147458e8717c6126474444838cd6049211fc321082e08fc4c08cb704460c8420b823f12be1df44ac83e312e6120c4be856303760dbc1988cd308061f14015801706b618840ee8f290d3e1702241c973136a26a419881bb06de100c669802b002e0d841ad87cd03ba23147928f290d4a267422f849909051df620b87208aa30bbc27bc96f19a513d614782ef0559105e288833319d108fe65b8223047e28f406b83e321d2105c4f0807909fe2dbc285836f0f0d105e1118b8713a62f2c5eb850b0aa108fe65b823e882b28943558a0e855f31e42d381f70c2508fe3be80d70642088c1f18cc7082a105c35587e90d32142c27a84f705ea3ff419e828d0c6618f415089bf00f208fc6168ab10cae20ac157873b0e6a19fc3a089b9059630a40ef85a8937f1aac5e289bf153627bc2b186570e6a140c22f88c517711fa6111877d082e10541f18cc701ae285459285518376088c3438b2d06621c9c201802b002e0d840ee84511d960c743518ec2882f10541f1822306421df466380d70fd21a6428584f509ee3ff41468633054227cc03c823f185e2eec157873b0e7a19ec34084170aa205ba5ddc2eb187927ce5ec8bcf178e27cc39e86a5141623145dd47e9882a0f8c111877d198e035c3f48a1580f208fc508c5550e891fa65ec8bcf03760cc4201802b002e0d8446281dd17763b1476584991d9110561f1822306421df466380d713a61fa434c850b09ee3ff41468633082a277635589da882b289450a8a1106de20ac157873b0e7a19ec35284148fd3088c3be83e3198e274c06b87e913ba0dbc111868713ca0cc4393840306c20d6c2288edb063a1a8c76947e98446279a3c3c0d708321e043c387970d7612243f4845d027e1142663c6a719862cbc03c8b75047f06ec1b7823e99871a9c4f34c3d8f5e30f23bec77d196f29bc19884029373159c2ef85c08efb1df428583228efb088c34383e31a061c9c51c8563145e0dbc4dc807908321df431085c10bae1e42633c07908312fe6672833302a606025e1c4510c521a6a5e0c6a717f12e1e5e186ab17ad299635f82b093df27cc3558a9b14ca27ba4f9c9f3154629960dd8a5b851e0ac2525c449015526fe5e086ab179d26f64df86ab1379292652586ab14911bfe53286ab14b50c861118331080600ac190822886631124306427f8096023a111c3310d0e) (ReplayFast.packedGroup 6 0x1bcc69948c58a2e0ccc0a988c5064e3ff4807853314e50fee199815319e20c9c1a383fa97a7145c2ae42e985d2022462790130cc611842738517066615542ae851f135e150409f8171088e13bc2138bd30f65313e34383330112145c68385ac97af06e40dd8a51060e0ad25b5c09f0a810ba634383330112145c6838bd705d20d1c1fd8b6a97af022419985170d0e33c46838b6b96be2c763548b5a87f70ccc605808902a60994807801d01560fec2998cee95c305c42ae4a7b86da2e4a536cb1d16762a0c5988fd30ac629b2401c51b08ad1e1e62b8fd28aef200c15645718ca215da0f6c57103da16a229bc53719e10df67e7837d064914de199815308e21fdc288832704ca0ffc29b8347003a00ac201878714f51ce60a989ae84471b9439c82ad0c3a088a55cc1c503a60be45eb4aaf838a074c016456f8ade16a2044c0890f692a761b7887719a52a6e1b78cd3153a32ba544c1d3057515de14782ef0a062c0c2bb87fb055a15e433c4a6d8dd21eca52ac2890c25288e1828a22925b1f1c290884a8eef172c52a474587c61f7227fcc9714f912ce14782ed12b10bf654e8cd2811324b43a2817f09662abc17e808909fe2c8c5a983e918862d4c3bb84631689200e57e8a7c8eef158c1918b5316d62d1454485270eed12ce14d833319b90c2654e8a7c85fb1aac184851b14da02245af8b2f09fe0fa417e880b0d56279c52181bb09fe158c4278c4f0f66200c6218a9485fb2d7c25982fc94db0c2428d83330d0e29b2184c6ab155e111455c830916be2cbc52184ff13ce0dbc1f48563037615fc0bf8a9b0f891b2e36587c486132ae455786ab06660a6c1848d0a8a9315246694ab981122abe19986870a3a29b668386b08113022467a4a098cc234223bbc6e90eed053e1998027029d029e03a905c81131fdc28f80a702a614dc288868702821fdc29b83330c8611c40a98661157214445708089128b100c153c01717e50226288815306660ff404482a690071ba422e8a6c8dd72824557880312891ba6147865d0dd514860dc82ba85fb0c2414d8333165e2d445c1892707d2118c2908c4f056e1ecc17e86e9201a2a52685cb2f16be2e0c4938b41099e1532684c3070f5d341e2e5872699f3158c2e14cf58a22054c1998cf50c7e2e565ca826495731a1c55c826499eb14440a987ff164b2c941ff408981120602678c15319db0ccc4d74ce983763072672c5630ace2db2670cc570b81337618382b69997122454e8ae2998f16cc50d480385da178e0dd838e801b178c006454d87d20dbc65788030f3204fc33f854d1ff932de28d832d0576013c1268396992f40543e24c918c2a318610283dc98bb0dbc6578581953a16025cec36f0ef924b649687b4972b00545f9492d8d6224a62e4898d10a3214434144c38c66404a25fc4bf172a130c49444d989b22e7425e892c987b0e7c7dd4539889614e249dc447225924c60ea834488e711cc320476993e21da226cc4b909a624ea25fc4bf09b224c25ebc3330536302c0168bd7014a0d3c66c4c3b97e601340c04c318c661eba4d7cffd135e0c9a4acc0d512b130be1f489b8985b111c2014c2b86d24022614c6650b51308e2e48c7897f317241f54bf382fa0604057809097d711847e94b3583ae0faa1a1c56d038e0d0a26bcb3509ae2c225f0cc9716312e965e388fe964b111c29f44c1964a2da200cc07100322fca072cba501ca13045f04ba597d6308c5d24bd797f22f5a5f5cbdb17d613145cb4c23897613445ce4c0b80e2008c1324bc7978a2f1a5d2cba50972302a5f0cbe1097e2e62600c0f705bd2fe605282288a47148c2ef83e91f852fce19382f500e60a9a5ebc333054e00b40a7c14f04c90a9e15382a900592f3e038806f03012f2e328864f15092f1e54982ed12492f1617782f3120d2f0e12d822897770d6c2014bb98a360cb25c3c66703e615a42d24b6188ba0c92592c2ef15112b3632285cf14a9224e231889285d3198c150833305a60c9c249814f05d1226661d836f17ad1fb667583dc880f0d6c20343318b9a1fb2041c08311320cc48968449159a2c0634a860c959b22640418331159a101a198c5cb0a320cc48618acd86c233d244cc8c101050c0e286889885d30ba466e830301ed2ac60dd8a6c84cb3ff4193826504512a6e80a8c4e952f144c2aa4a6f879e0f241de8fa094db1b94111c2230afd29867eb867894bb15b40e3848e93bb17246124973965e01e44f3487d855629f2111c365064906b62e48a6e8107020c43e89dd035a088c34385cb12e61112041c87d0b96020a524c5c90c1921f6111912d035a21f419849ef8b9229bc20349dd835a04924dec34f05a522961478ba88efb152457146ff88be1bde1b68c3f0a932c043e643898d5e2d820d6c1ad0d2a155427f8223035a172c2038363225a11243da88a50b9a02a40158229002e17240ee835b19e20f8c2a483890d561d145b189db1646177c0dd836f1e590e261c487c50d561bfc4de8a490efa0dbc6698f71046e3a922a4c5cb080e0d8c8968449114a173401580170b9207741ad83230e8a172c2e689e7037615245e38c3106de3c9479685931e551526597836f1e52152479341ad84461a1c4f78643035a277428a87ed12e506b64f78643035a277437b8a558d0e31821c4d0150c420e2250acbaf0d562e924f7c1ad0f6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8b264bce2d1e2a3d2c7b38ecf1ef23be4081911298af0a6c15b411b9972046c0828e04929f030c0c548fb921a253c48188fb189f08640d84c4986b600b2073c0bd01cd04566248e05022a3bba624c1010206384a3cac43d0f293056863803e98230d842004c0b81ee0b92582c26d0be928965828a24980b127406042e785ce0b7a052c1ab005a02946024a598a2211e40a88a59180730b41ff4a598a222964228840302a206aa55cc68706662ae25f3c03300b92f8e56b8219170504ce3d1813297af0b940638640960b312410c8b04905f19a44174bbf891e18f415a4bb5891e18f415d4ba9853a0a7c0164ba585462e92515c055014a28aa5d2c2a500592e8647c860f172b408c01f4b6995aa0cfc5494b59869a0b82590ca8f0bbe2a323f4c7e91479130e1fd84c295c319a423a82a50c812b1e28d8fcf08ad2ae634d85170f692a6e334902c951303c416f4a7b984219a426bc63f05c1132e4938b8905e6290a25fc4bf16322cfc2658b68897f135c26884cd161d036606c84be94e72b1c19f8a8294db0a94170442d8a3a10b2535ca0102f1296628883f49457014c510c34d05bd282623c845093f71934608492f944e0cfc51548f98a2e1a6a452c333056d1dde4908b4b098e2c520c8c7770322134c25c89428eef2f8c49c84c71735130e3bb8b3e87f723e425d88f909aa245a0c8cba1097a24ba00ec0890a2e0ccc26182a118160fec4fd85cb0aba15540c888a502e2099400e8ff094072c6c2628b5093f7130c4facc43153d278e49186a9124d0fee15083fa935f132449a48f99662132448a484390863fba462cbfb12a612f460a4777969e12f449244c38112145c19984c30b961ddc2ae85550c5623144d78171114b10ac421c7cb07f22732375ca8305de28c2374c6e90976135447c46e993ea132447b45db9612131459844c3953e130c4f386a913c5130e26188a50111130e0bf86e9108616b404483330a2e404c2ae85550c66197c0c7851f19da0fec09f81710a8202a4223834f084e0b4c1b28217036606ec53e87c50f9e405431086bf19f2176c37584c309dd176e2ed85d916f926b60c78bd2928b298c09a46e98dd2282454f46e98536022428b8333135e0aec0a986e901521bce2a085548dd30d3c3f18cd8829f27e450184bd11f5021604280890a2e221c0a744ff831612c20a7c6e90cd6053c0428647066625143bb87ff13f61a9c87587db13ce2cbc51081bb07d23cc437989ad027e191c0448777165e145c5a88463065a3f4c1b284fe944324ec0414a0d951e24840718b4a93f71ba4335814f1a0526b657880889357158c61348e38cd62e941788a268fef085c3fb46e9810a022428b86e9110f18fc22b46e9810a191c04489450eee1ffc343851706661a6c0a788e321d6158c3748ccf065a221c22e8365027e15fc3e290150fb613bc28f8ce6928b238c54f47ff81120ccc235815304ca00ac3ff48e381120214452ccdb199d226627f8fd28fff145c66f89ad07fd1fde1f185c48dd329040dd89e48bab2f1c52045518ac61702053c449014d0df61098aad0419053e042814f0c8e02243bb833305360aec15b8687040e333c31883df196d053e04283330112191c28b86870d36175414d833305760adc0a78c0b0112145c544837d003e2ae21bec1c506fa2aba29bc7fd0cf1130e230845f18050216042866b21d6130c150829b0c560a3404285630ffe2a643bb85370dd2154423087f713822a040dd8a9a8aa327645438b2103761542374ca35144e28bc2308651175114de31587770a6d130e042866b21d6021466184c3010a1ffc44c86e9011219ac1998d03114a06ec57048998c921ddc1998899114b19ac35388a50fb5226619981530de60ad417c8cec8fff120c04246e9918a1ba23fbc5630ae115261478ce889872a64042430988c2117c5a14085810a130c18485488a9b0dbc53d43098c561ddc14d8537167e340c5c087db13ca06ec184836f1659152604284c3153d14de31f80890a2e0ccc0a987ff07fe14cc4a24085810a05fc87587f7010a14dc0bf80890a920ccc2a687da8fef02140bf81248a9314c43fb4537810a05fc4f28537153e02242e587770d0e16ac6278d0303761522184c309195d15265398088810b02142a48333024a1ba43ed90eb0a9b15345964797831e1572374c33302a6099400a83330112145c0a98bf28a930224443813f02a615244d58b5916761ba45a584610a4e13bc3d98797195e0dbc59446e988c222645108a6b195e06ec3cc87930f3a189480a86bf0afe13bc30e851f056233fc06a89508a93221c0a98333135615243748b310a9a2c7a374c563110e04fc199846311c6149c4fd854d09de1ecc6218a810dd228ba4fdcc4308c629b451848e388c6221c09f833311c622962a68b2e8a932d0c2b185491666310c22f865516422a1c4528a348a932efc5068be714b20dbc22f81bb0a91238e4fd8bb517ae3f4c3d986e514fa0d941b583d91735221e04482e98666145c5ca408585d20ccc60580890a2e1a1c4718a9f0b961ddc2d588c5189e02143ed8d03110e27945a7852718ae05c47f8855898af06ec60586f31fe234d2462c5cb01120ccc0a988c5003a0992471c0890d0e28944718a9f0b9616ac53881bb118a2b8662780890eee29ce28b8ae114e5313e2e58fef0106111c3e54a738666) (ReplayFast.packedGroup 6 0x1daa4a6cc0f129a12f45fa44d78c62135a697c5970d8134b633281ed0ade00b2695c267045d34a60f9820c9a4f14641964d2586d615ea691cd211eb63ec42cc8fc49a4334847aa85931eb934862cb85951f6532ce7398eb702ca3afa429c8cd108a06ec429403b807608e46598c9c9a3f00941cb4d1d888e13f46314d159c9613ac7224d0d888e318a684d12704e53226018805c862f031c07e411785260c5a085c117030a32146448c86820304040858e6699bb162c3704cd5818603da662c0b303351b06360917107491d5e1db875699830d6c6164c978d2e185263dc0d518f5325654082ef145d31be06b8af298af03c409d4c4f88661152612c04f03b9219e182886697a72ea415b47bb865e0aea1b1c63b08a20ffc1b18c2c8dd3111c200414f8dd2053a295c52b0292419c3dd4bc78d32115a5dac475096113be80c84ee974311046374b59886a126c6374aef88760d641d14ab9817e052253dc0c3195929ae1aa83b109020dc252cc50d19890dce3b18372864f0ccc1934a378c7a18bc1724a2b8522140a4f7c28d0a05263e2e4838518491e5628f8794885b022c21649518a2a1572403c5cf100d154e0578552889b142c68441518a220542214c32f18ad109e2148695084d0b06160844c928b1cc413d4109878e00dc02e4005821200141dd8ff922b600240008aee921f33bc0444905850a073410a48fb8a26157247cc335039a0ad2417c3ef14ba0dea414c3350d35203613091b4882b1054306477581e204e2081c11b1d9e38b40818ef8801f17240078759866e07545da400f8b8e1724007851d0f6a2b042eac61505121dd22b5c07100ea0ffa299c66703e613ee07982e483572e944174147952a0bbc5214081810228d2052c2810bda184a040c2ef150d007e318863301990066199807100e602843ac8018801f172452e8645001e0ce40e88285192a31e41f5848f04b201cc31a863d0c5e15ac026877f014a006c563400f8b922974007824b0b8e051c00f87b50b922974007824b0102191467785c709f606b426581ab0a66346c32285c919de29741168be10d4e2d745a789e517022dec5968ad507d20e7c10c8f7289f7146c27d806f158d14ce812800e8687132c353888882e702b404840818ad60dfc1f7400f803e003c68d85d50f69003e32285c90f6a33bc00f82eb105228ac00780810c2a1724322868511f233bc28b880d14ba0a04299834302e6401450483fe8d1b0a44141453385120a0404885328103172430a86450b92003c2b687b519de27bc040868d003e0bac4148a2b050224141a148718d4e132a040cba111f2081404048298f6a007c2eac9ad035913062608a368adb0fac247856b072906b62ea8bc711c506ae0d689ef14b206aa007c5c9003e0bac52e8645001e075c59a8049091e084410a863504ba07d43da8cef1209007e00f839c849717241c88b34803f007c28d85c9049631e42b481f70b5218c422b424b8b922ae4140824b0f6a15b400f477796fa159c5c1456d999e18c431d863f091e07dc1018b5886870fac1f781f704063452125c01f0a3617241258ca507dd092e125801f06fe0d0c10187b50512075c048851b157213ec0e38cdd05022bc466788c108de27bc0d585f517a615b443887eb1162225426388288adb171c3bb87eb19aa22042db887284970d0c00f82050406092c2e486450f6a23e414481d703ee06e455c8cdd0122146c27d834b02c22bc447d817301f6325a1a1c2810512007c28d8ab90b920fac2478391036a15b40fa834309f61ed21a1c30d00da08420a3c81f158d007e2e486150b92007c1f7862f0c7a0fac55c828103ee080c5ac81470b92007c1f786350c8a27743da88f90a2e243c14080e90f2225142aa41478b92007c1f786350c8a2ae41a18b3507d606e43da88f9121e0a240488203040a08b40a349458a6a17d20a3c34b02c223ec0b98f7d1c5a3e1c7b38e971ef23b3c78a8031079a017c18880bf028e419c36748fb82f2253c47d490f8b92007c1f58203040a1ed40c8c18f0279007e2e4801f0c2903a607481908b43168432048fd88c21222074c6a71a1a049200fc01f0f6a2ae447e80e90d1a241200fc00f003e0e52482c9ad05020a2428b85c90c8a2f4c1a68905091e18f4317877f00221dd2482d00503ae07dc101839505be009407b8cc114f514ce0bc80710a6503a628b85c90c8a1a6c31a898f01d123f614487b50a2e17244a281d7072a009400f877491f705e4643813f11f61a9c487895111fa313c4824945851206d414087b5200a2ae42e4864518f2123c31a863d0c5e15b447c877f03ea0124108830d031e05e453589448a67145c05585330ab129ae0c785171a1629aa68dc5691a3307cc33385a8957319142e48ab89a2f11ac2378a009a2b18f43178b589a2718d434d4d118ada3122687c2a1153511ce334847293f733344fd44fb831e155c0bc84fb08ad343658c84b9169d342e2988d0902e6155a2edc5db097613445854d098a62272a683cf231d3208dc7b44cf58d4e249a643cc851c1e321c6fa4cf19066170a677c687066623e2676c37f08da0c9266fc07100e63ff2624c5c9091d282603a8c4882a305445044cdd84b608aa626c471189910260a08408835b06b42014cd984b6089a669c219062932e6634860e996f29fc17889108e7f00f439f4caf834e)) (q (ReplayFast.packedGroup 6 0x13cc68644858bae292209ac13d0f5204d221ec3370a362f3a204c2fb10110d2605180a10be90c4e22f84bb09090c2e10c807500de01cc03880791d2239ec1f4814310d50bd60ea8c22858f0e144db89ec8483004401181a080332b6400c41a1850a07720bcc3e919c213b20a0c685014601d40388408822b174c7ee4025860e124200cc141111200641858c431116009443180a1069a028c01186b710aa1ebc19f865f0cc206840fa854110f2090443d4025814201cc03889cf069e30c41894019822a028c050802500420044011817f01ee310c16380192026197c0d081f50bea15040bc887910f6222c4408527190509d6231842e822b02640ca802104ea0454621818a822b015c40b811d022909d640b883100de00840388cb3024e04440918aed1d760c040c541798146028403980710cbe19842fa81791eae3cec7a98f631e220c442c9886882f3028405185f502f2236445b8527115905e603a807300e205e4690843d04ea3d647898ef31ec20444602427580e2164c2df8f0f09d622e20bcc1790b2a164c79b41799eea165c79e41418a4605040bc8275111105e60a0817905ea123469d82090691123610282090142026414585c9091e0d2631787af111105e61638889028205e413a82f59102028405185f5004607d46b4834905e909d605180a111de09d42e485f285eb165c40842758ad2197c2d48c7903f21eba0bcc88904ea05e4431427580e601c418982f50c6618f434b87af040e123a0bcc88310aa05e441e821904ea1724442875300e618147b24275910620f410c8275040e263213ac8830146028403987af1116197c19f8275110105e6037807315f505060a0852302f22222163c0a1069d093e3198cd682f31a0c0bc8d6719e5068603a80710c62093c5db4179814601d403890130c6219840bc81a10a7e093e28583fe82f30084809866101fa0284011865f03ea17bc03880730c660d3c189863100ea01bc16386830412081c1858307049e05e45f6848d1a46206c28783e9116616bc45d450f919616bc46d448d8142008c0fa807500e622dc434885d113a2344574884082f3004404c806d00ea18c403882c70cbe17bc037850f198a12340bc88131102209446785af11c12096442806f00e205e42d785dd190220da287c5ef0a1d148e62188888a1f143c291881b913616bc44f452380ea206c47088c311b6148c45d481b8b5e1aa4467450f91a61aa446c42758bea177c7b74141828209d440d8141104a16cc621850e904b310c466481b9886235a0a0c27502820d2440885971101204605080a30bea028401181f51c46164c80988d6869318cc050802303ea01cc038834f06260d2442f88d111be21ac2cb833f1c390d2635b80a1004607d405180730bea0d24408881b0b2e217446c833f10d1206e70c85bf1c45204671285bf1c750d26050802303ea01d471a8e031c423484164885c86570d6421d83b3082222441d2416582ca062213ac29711110686051817f0a81057e0398071065e22fa0a0c15f034223740398e2700ea39142df8e4f119a028c05081410be62b041ef88a104ea22541b58e3c8343197c3d7865f00e6389c037830b060e0c040d081fd03f2206c714824f1c2a08cc40841a18b2201c470580731c4e028400880231c3e16a40d190a90c7a1c7c85381a11c2a0774118832b20f60d220d0c0731c4e068c0388e0b00de37bc0508237034241ec187834890370084180830b031638040398e2700de07f40fc8e29049e3854119883b01c605fc41f415f8142026401280210022008c44088a71ad6206c412830b0602062c0fa8e011c3e1654727815f104e38440cd8ac118b5209e0868e4882bf01cc71381a30042062c70080711c16057c3878e32904b35ac010882706160c04412818b10b23804071817f1155209e6b580210b5e0c2c180818b104e218470080e302fe22ba40dc07500de37bc7228e3d0822109c010830b060205fc0c5881b10ae225c0718e00914f23342d9850f87be225213ac025002222841cd83e9103e22f20a0c8e5119a09d40518075004a004403888c71162050429e850f103e22841cd88a706de38f2458c0711c1601d47258d150a4a22f44588471058d35ae3d780a30142008c33185f503ea35a672785951c3d359e05180a1052e17d2629c69718a5329614285cd0c291c9e2e68726900f14641c58ca5100d1f56014847702ae1f526b2c335039a0942580cb010aa9358e3568b4c9ac30dbc5714a478d4e291a6aacc771aaa375a6afc18f193d35760598aac9ab714c42aa4d598d1e18526aac3bb1b7d354e3538b5083d3067c0f44d518c3a0ab25cdc6a717351fd63fa857a9a931a446a480aa8ebf417c3af4d4d8ac210ba3e4caef081e1f226a5c40f04a51bae3758b3e956f0a0455b477585fe1dd26a4c5350aa9258e32187b49293266406a8962899b133426a89489a8f01a41ef4a41930a035c5204d418d221a3c2ea4d3f901a1832535c04114d534f61478c1c86c30d8427c90c298a3191c1728bd718a203da394c0150e5134ee0e885d1091d34de0598196835706ac016480d88962032567c9df16ee08645674d358c8a0d7c21185d10369342668491229a67142c28b815882e701140b946cb88c2158c1b7857b07d21b2a698c33f05260c52416c4631059303e2e783ea97eb146c192476b85f2) (ReplayFast.packedGroup 6 0x110c0668e610b32031472c8a690dda1a743b880ed044239940f38cb51bda002c00183ab01c641e2110c0c51cb2033473080ed058a399c736844314d21a742cc820321c6397a076ce6d088603348778e60819b04fc07680cd018a3964736825d1cf208841348e6904520b0c73382011cee37b42c991468443031472c813f01da033473680bb004e088212ec0c51cb204fc07680cd1cda02ec013826b044307d415f8220819b39b4062801b0042009c2188443088239e473a826b03ea02ac15280cd08f211d45b540ed9ce207cc0768e6d0da2215a076c0ed1ced08a673680c51cb202ec110c2c10d6903b67348e6d0e5603142c88e591cda02ec2ff8ff901da031472c8e6d0586399c10091471bd9043672c810d0bd104c63918706818b39b406281311cf209ac730822104ce398c0d1835503c9088606281311cf2030c72d826d1cd2099c7318311015202ec014871f20e6419c44e90a08263088438f80c50262399412e8e6104b6398c0d188548443030c72d80c50262399412f8e6904b6398c188825d1cc2068c05480bb0052429c8338221029a16fc44d41e78b32228c2de8e5e82631c0c534873104f617ec73b40c583ce39e438181311cc2079c73c85e7026239840618e5b045217fc384833d1cde031473480bb005243b415f8351061e053427390c2867b39b40f38e79026239842cc833c83cf08a40628e69026239840148b050be616442fb8e6d1cee0cf4737840308161c3c73882bf086a0ee422a871703cd0cf60988e610876217c36042299cda04c473082291cc610c40628e690186396c05d833d1cf2112c2248e751cde17fc53487090d3a317c382903c867b10c42cc913c845310c40988e610186396c2ff8a6921421c2434e903f045239e47368e710b3221ec2188861074908a605d80270896112473a8e6f0b42317a062c0c31cb6031405d8027067a0d042cf87090452112c22488951ce908a62cf87090186396c19e81311cc2031401388970b2239b411480bb00520c4489e889d829a10ec44dc4e7218639ba44bc5f5068122567378c5f062208a22cfc24d0bfd08a61148e62868339e40988e610bce030c19e81311cc2031401382291cc608be381913c845308bc6398228826339b40618e5b0b3e0b6c73482bf10b239e4738843514d204c41a048919cbe45946f64341804e44a41a08e63061e34aa42cce710da3110c4358ded077642bc2c98e768b3f167c73645a1861e08ba2cfcc7d18fe031c062802703ea063473c859f1bda21ac738459f98fa31fc06380c5004e07d40c68e790886164442c90ae81db0b040764101820208046f6452590b201820c6c59f0b41048673b80190a4a1b4405b8e671cba04840c68e728a4b1494736488b82460172442c1ff0b4d1d2673b85251cbd1b1622d855c821b067c72e810d1ce5180e1d787488bd329dc6f6445b8d2a1852119cd09068208c41198e63061e116a292c435006a0f4c02f86d70b1a1b34362905f0c0639e42fc859308b21f048c98e6f088e39d429285e88c0710d401a83d300be1b5c2c6844b1cea180c50c43f388660d5c1f9486b83fe21ac732488187721f620cfc19f1cd91e6e13085888edf27fc02f4747886e453a397c12300c11c0e21c8e708bcf165473b458980a202d4055413581e203bc02b8134827b061402b82eb0279093673884351cd9086e126821a80b7015463f8c7d2246016c72f802f034a00dc016824d1cd50d562cb8e76833f39dc0cf8e708583126c739419f9ce6067c73583550581067e00c80b300a20b0400583591cde16240cf84490bce165c730826b0155179e0598861086a0ea424b849b1cb204ac62a826b208a39822c4c2c106b239bc43084351cf2179c2c98e650412399c33b85890752125c24d84991cb239d409580fb01ee106c62181ff018e115c2d3894c8b13179c73282091cce17e42c9876f0b121e6a160c861058239e42f3859314ce17e4732876f041216243cd8e66858302cc4308435033e0e941d18597092e126c24c8e611cb239d4135812b089631520cfc019016601443b7869d0e5e40fc3c6876f0d3a218421a80a9089639d424c85450fb239941048e67040a397c0ff8e610b2e0b040cf87470e0639a23ecc60708b11cbe055826704d6398c73081a30b2e07921b0c44706c116f673b872f1cee17ec2cc8443040e39cc73386770b7a1f6482f9069074a21ee0058cb490d7179c73b472f877a39ca395c4351ce1180672c8a772351179e57a85930772180421a872f0e561ccc81f86c50b1a299c1d485e90bce11641a983590a4a102c7378c2d1ce921a67328601077639dc4a2876f0daa45fc5334861876e39ca42fce73077a39da097c12f10bb37b442cc3bf1ce5215e3878e7890ab32d47364849922628bc1798b2c90831abc48d483f8b9a0a146b2483d9382272419f89e68be317c410a483b96d22e2241bca41167d20c62488938904f209c418895b01aa255a418c0d101a626ea413c8f711ce035c478417988c605e2412c51d0849206e53c8ed8902f205c77084111ce1205e209840d1cdd204e21a854f076e1162408c04f07351ea62068c4e8ea7090412b465f87a211648a6805c8c0b302422a45239aaa0ee41e98c6a8a1f0d6c1cc44f380120e8a248c84914162592085caaf057104166428c87021637cc0828dfa891b0f147da441b8836))) (q (q (ReplayFast.packedGroup 6 0x118c293849e85b30ff43ea42d78a2e342a042c57501090b4e20683f285a310d430140db80ea036a167c5cb0f05017e018805e859304ac66242c38cca15ba160c4991741058e0b18ab884d719ac13542b58a260cb2157c2a517ad0aae14d88a484f7004c386426f8d0a3132135c64b13f509a65e288e284cf02bc3e8408181022d72131c3330672336212fc4fd1399097613387e2849b17242f582ae846715842d884bb0465091e1c588210c762fd2119c233200d091632389fc84671edc3cc422f86ca2772114ca3f15220bbc5c24147828e2e22110c2e70315086e5a080d7130d07e669f861481b3036426c8b971266131c5ed41f581c60b3a0f4c2ab19ed079e61882b483cb0fa43c385c0835f0a4c3f941a9807a0dc466e807c834b06ec3e387371aa215f20cfc383181d0636057809282fb035c123414d82321cb4389871c827b0dbc66541398a6a156a085c3050a26115c31f846d08de042a09ac5c30ea20c52098c6bd160a0b4a097c66503e640b4078863f096104b62248c648243172c7ea411f905e29743f7837b1669046e1b7857a821b0a6417d82e282070ce40be410183e6169a07ec047027103b614c82fb153503ae19a81cd0ed5033606680d301aa2582066c99701a2293202ac07500aa09ac52540cb80ea111c055402f820600bc0658eb1023a37f2065c111020e37d2064c649105103161c08d2681730c1448240b7866e0aea04dc6c701b9018610c8d3080b704fc18d402f8236044c093811e803f0144563401b883a101a002c907124e0cfc4854001849a0002001c29b0f75000602d80031cc2007c72c80cd1bda41e40178001006e00d48428e6b1cbe0afc0024003803e03346f68a77003e39640668ded216a428483c8c930d9a41cc001806103ca0e7c7364005834a006c04e809b019a37b400281f50b2228247378e6d219a39da02dc10d003f007c12690b4803f1b3400d801f016e397473880cd1bda39cc1e8872e803f39b405c8e6100b6125c00f86cd20be41a442f835503ca002c1d3401f819a37b4002801f031603fc292401f819a37b405c8e6100b6125c00d809b0132001463f8c7d0cd2031473a84a71ce60efc6cc805f00c2397c01b801f0352086c73540c5888203b205cce6d019a37b405c801b1cee0f0406480c51ce5032600281f3031502e673680ff019a37b405c86cd0a4902e600d80cd000a032409680b88193417c02d80f1019239d422090b48193016c24b801b013a03340028c7f18fa129c25487a3035e29d443081f5086a16441d4405b8036026c04c80cd1bda001463f8c7d01fa03dc15f80ff049a39b40648e6501d6398416d82d705ba0b647348e6700b61b3436986d50eaa151c39882f704f6040472f81a5043639ac06587bc820303fc15f80cd046637b2075ce6d06aa03346f68e6d000a03dc126801b048a0eec0978a751cce04f472e40c9819a37b400280f701fa006c05b813480a700dc1e3805e803f03346f6800501fe049c0c582d11ccd006e7368e71003e39840668ded077610d400d401f803e09c40668ded00a609ac73c8e7110d239b2029ce7100aa007c73b80190c0e02ac2189034803f399473b80cd1bda032400f85971cd9007e0668ded01d6014c02a8e591cc239b41e081010242216c16482c51cd2399c1018e5f006a017c366801f10ad048607580cd1bda39b41e0810100aa398415f8c4311aa048472f82031cce19dc7394101819a37b40758e6d078201547308053049e040415f866705ca080c72f812183d200d43b7410181d6223c0668ded00aa398402986011cd103ae0668ded01d603260648e6081d703ac73c80cd1bda39b422183c1048903ae00c80cd1bda098473880ab0862112473687191cdd033673b8019019a39940808589086207fc7308e7101d639b2080c0cd1cca07fc7308e7704c2096c73c8e630b2a08ba066ce711cee181c066827b0e6639b42c68435110103ae1dc8d2e81b711243cd40cd833e39742a78e72819716d473b40c99ce207f40fb81211cbd031606280051cca032473380cb01fe0ddc53b40cb83f2397c36a8731019a396416b80ca819b1b340fc8e5f0daa1cc483e80cb057e03ac24d8e6c819709e43e18e6281930314369854700ae027417581270be20afc37d40c59b32397c0fc8e67024e018200fd06920be32d40058a66800b39b439581e7000a39840768e6c80370d541224005826239d400282631cc609ac73c80c51cb21bb406d801f2142423405480bb0036397413785fd22b6040200fc01f1cb639b427384fd07ee39ba00dc0c51cb239b4160819f1bda03140668e58800b007c72d80cb0192031472c80bb004e31fc63e81e7000a39e40c681f5057e1ad2002c1e71ce239b40628e59029a37b40028e5d029a37b4736801b004221a40fb87492369079e73680c5058239620a6c86b1cd904c600f8e5b029a079c15f80270262398413481f518fa31fc06580c9031a39e442c8e6c829b39a40a681e79cda02ec06291451cb105360988e61018a396473682c31cce08040fc889104022172098c0c51cb239b424e80ed994239da066c0bb14ee17f200fc0c51cb2033473080ed059239a415f801f069d03b6736872b0451007e0768e79019a3984062813f003e396473680bb015209b41338e691cc60b2418881310452053422084e71cea2ed42a040ed9cda) (ReplayFast.packedGroup 6 0x2943db85eb0c2622141ef44f78c7e0a7c27f4473866e0af2115c3370df505b627b82f502d90806178896682db19ac64f892b09ee072c335822b0d0e10a42df83050b46080426186a7124e25cc5978b75065e0a6c5a0847301a60dbc0dc848b0e5e1e7413286bb02d908ae33881cb1256029411584f701e619cc3538ad716ea2a544f38b830526158c10c883f0e0a031441789731d251c1649380f3152a19445a08f6704022d442de845f15fd080600c83df07b2312c3dd820104ee1c1241fc3051ecd1d56562806116511cbe14e82ba8b6b005c04644f79a02072c27b8c23037227741b2898f0cd61cbc177867102fb05f409244f789ee19ac3da85a391822a5c6678af10a8218c431d85a281fb03f40ee44f78906340441f885f0b6a03cc4328755051e0bbc353899309ee26c22dac83f0eaa06ec2da48658d4e25aa41fc83f10be2194079867101ae1a9c55a8abf153a2a8a432c0f30d4e271c0dd8ab490bf072c062885e90c327540dd8b3690bf19ac092866b193e1cbc3358d03107f0bbc14780d7107e0d9433889f2907f0f640e5472f81e609e63538a9484b30a4c397420f866a173441f81cd050a09e412c820f041a0c14636464f8c9e1944554485785e2247a3d8c531152d15662e4838b19f63fa43d88bf889530da425441cb8e6615642db8aa6816f146c67680b708ae11bc0e5416d827e05b22acc7330ab22a62418c33d107e45e401f45598ab2172430685eb10ad1dae178891c82fb340c0be8c9e82670c143248a23066e18e4099461985de28e22acc5bb0809060e0b9818289b701a41f044cd85120e7223ac55f14a50d162668be909b624d2079c0f315310c960eb81c7005909363078cce82030d141f5863b064903ce65281010b9224ac41884170c1a185400c824d103a03cc0ea84250ed6105434c835188961c642ac40f38202172449588310c2a0a2400c811f082e09340798475070606d440e82c70c8a19cc1a88cef0d4e2d045218b51124e31d456b43518d4e0d4442f447598c22fe2079c5c908ea03cc30c853508290936144824d0155217e000885d92e61c8242dc51310b3112c2aa48578b92006430a8289082e02aa418c1011a3620c21f7c01906f61c1c1f74855985a020a418c6a716fa16dc58d48058ef6172c402842a8ba71a1c2e9410182021012417cc1f02e60f82414c6870b7d04062d88101154d20363bd85cb12f610aa402c5d710091fbe8088ae08fd7142c34d47d585aa0b922d1c5eb0b450d1e1a380aa8f870fa458f42d585320b5415b47bf8b9610aa1c6c51908ae1464307838d0659116e22d85548f7700643c3c5cb0f072fb40fc895082031e0c54c81f302021e1c2f680191a8e02aa3c1c6a70f051ede28b86410ab91e8e46085408f3729b460047878bd6169a3c1cb1b0b762dd23b7c06304210bfe052834c825f0bfc09747558d4e26a23a8c2af181510260e98408864b1a5419247498e662c62099c29f0265124629884908267063c3df88c9024205cc09947338d4e2c6a064c51501911cbe10c8864880f10f42038cce8e57183c22b4723996e2c6238fc2190fb91c6604f81948e2f146c05b8bb9199e013c62245f3867217ca38ac211041a012405a806c8e2718ec68c470d8a361e5a257c0b10125014602884ae8b1301442c4447980a211e223bc05108ed06ae02881aa880f014420343f380a20fca0fcc05103f1182602886088217014408540cb80a2032a384c0511a911c1e02887ee8e0b0144696470380a2350237dc05117a51b56028880c823f014408f46d180a22822360c05117511af60288ba48d6b0144557437b80a20dea34ec051236919de0288cfc850f0144143464180a21faa31bc0511fe1072e02881ca81570144055402d80a200b2307c0511f9d16fe32485be8ba7232404240c98ba60322301c45f0cb21584581460185262c0a29bc99d0a6d17fe50a86af161d17ee1fb85fb011917f628a85cb17da157442180af0e2a0fdc2fdc017139917ce2e9808b04ad05160a290588a9b2e642a68ba68a03067428045e98b963fa205bc887016d179e26a80d307f9175631f8cce874710d41d1414989ce0522181c3650605171e19b8bf50c7e0ada2e0c49b1e950cf62e680c880a3014419e45bf865e04822dec0d3062516d6353895c891b0ecc24645a19f563eec1d78fc689f313e42238c108b3f057c1a645898cd212c445486370c7e06aa239c92716822cbc5ba8b83130e034c54e41ab88e606aa2b7c5cd0c1d151e2318b3288f31a14320847788f211da081c18f0a2e040a23bc47700591496353883689df142c6ad44d9897626ba267c449080512be0398ce289532e3c5d8836d1791129e024839a892311c42574443819a23ac06b890088630cd40e682bc8857145430a842b01620fda212c2f91451101e31f846d08de2abc05b43fd86de21dc08d43f7885632ec21241e588c6050c0f243f38d321a5c2ea43c19a1a15521d5c44918c50e9e2d985611a490e9664789148703004468f4377850a0e721aacc5302fe2a7a1a8c4911062266c0688a5086830ce48524117828611842778116867b0f7c2e3431b832a157218ac46913d90c460bf87da861f0c3c4a480d301a2293a187c93711da035c48142fb82fe1ed217bcc33099e2fea179c95f11d20bcc4c242e78a622fb2171cc9516590b760ab83fe85b7)) (q (ReplayFast.packedGroup 6 0x76c0068101178202940ed86790ffa08745bb892116962dbc2b085bd08be26040d7808515a1076e1788920820302dc0e682830396016400680a50cf21ff40e58b3b16ee2d2c5b7856108be06bc0018ad0816f01640068a8f147a09a40528651051e19e42b287fc80b309e402c8bcb001a0294335810104d202dc178872305061e843e98915123e245c2b3839f0b3a0b1466841018d4e2d440528bcb0cf21ff410e8059001a19ac1768a9f024a117c803836503b61ccc37b840480b309e43568bcb001a016417582690df60bc414189151082247c48b845f194a159c47a81010ed607540ed827d06ca180448541018ace117c119836f06ca244c41482cf12160f8c12c4059814a19ac02c828303c101663538b51014a2f2c33c87fb0ffa0874356800d0cd60164092845f04022de449185670b7a06bc5698101000611bc0ea8b7084031ff410e900706ca1a9c0ed8201124d076e2e481da840333943fe821d0b7a401c1b2845f0fe606bc1468101056e0aec10383dc82030cdc197896c80b30294335830d0202117c02c891f0a0a23fa080c30d00b2245205bc21d0f8e2f2c05282eb04d20a0c05b8a83120e2a14546845f0b7a159c3f98201051a1e140dc81d514362a2a05bc2eb0f8e215c1788567122a245c22f81af121609f40dc81d514361daa02cc0e301f63bea006c66b21d6003413c80438d4e0bc4493400d8d5a193c0e580a50cf2200433e800d00862a345428a910ace040421e8a7e80870034052864f039619e4400867d0d5e19ac0808a9f0b92297402c838b06ce02dc0ea820f183e31242af863500860914197822d085a0f8421e8b2713be25fc56780791d290f864eb8b1f12ee0f84564443d873e12142cd442d93a22c1c4b88ac307c301e410c8e9486cf0294176c66b03c30c347c340598cd6072c356867902022a7c2e486af0086076c28987fd0e6e19ac1868059147e0f845bc405997f206e427a8f7f145a28ec1cf8a32808717fc5a28c3d16c5003613c80a50c9e072c33c87fd0f8e21a443580590e6610145718365014a193c0e586790ff61e7c400867d0ffa1f7c3e386a70d5a1abc4258ae313560d9c021800d16f210f42ac400d8ac60bb44918b4d0bc20e7c2ce81e100190bb62b18bb9087a0bb44eb8b1f059e20a41f1871f15910bb62f0839f0b3a078400688051225003607184a3094a119c231800d0a59016605281cb0cf21fec400867d0c5a1ff43e382ed06ca2b8c588891d168e2db451c839f0ace1784217859d07ae119c23281e100b24162176c0a5039619e443585130ffa1cdc4328563085a20c43a28a3b12fe0bb448f4745900219f43a287e9145921965b683e1147110b605281cb0cf221ac28987fd0e6e19ac2b1842d0e92219451d85e313bd2196400867d0e8a28cc3f4c39f0fd2166a216c0a50f8e212c0dc85630fbe10b4432486b8ff61e7c3fe87c70d5e19ac2ff838912362d145b18ae31356038c1cf83651646128c22e8cb090d3072c33c87fd0f8e0f641b28ae308090f862b3874482030e141f08101040e3e1a418c91714660bb44bb45e18ace17841d0859a844b183c11281b68403080447447458ff62d842174559964e20a41678acf0e8910f62e682850c8e144c198834b10621842123c2470ab104ce61a813285b7195416d4379887a0de205bc43d016d0bb61768af8803f012400f47f79a2e115a3c1c0af1a691d5e21a8756870f0e1c5bd4565967631ec490442d8be61fdc216436786ce15942bd46b58d4e2172327c2830b7f19ac1868269014a3e1a2d1c7fd08de1fea26ec4dd09aa134448844dd922a1374584446f8ac6117c4f7892c85070a0c16acca51531028604c80a105150a0e141866b03aa308c54f428385062a6414c866705f207cc17082e505aa0bfa141c283153224ac2d1881d080e1ccc05283930cd6049420284d11555101e2e58ac10f050fee31f846f08da1ad415c4283953224ac20382830d0e16fc1fd892b15320a0c34385bf080e029432788690e650a0e2038a99125621ac1fd877b0bae2f2c33586a7024a1014875827916a211cc56b845f0ac633e4149828287f7029433583fb0d4e049420290eb16a22cbc22f8b9c90d7193c435877b158221ee67d85eb0c1121ae39980a510d319ac3538125080a09e44938b2f09a2194417885368c9f0f641ef864f00d2172c560863717d9219635380a510d22f2c3358733080a43ac59789270ac6219461348698d4e1ccc26e84c51285101e4958af1080d1d563aa89d2880f101c38c486585e2298242fc805165d1c6628988fb1182155438c85408df72a4417889228b3f02842cf42d5865e0b522a3c54716610dee18286fa86272d1c1898b36853b18f414e829f06f624c2124c2491439216607c846f199d20fe18284288f770cbc56945718976117c2b844d989b22f7c26a893e8c9f09dc1ef86650c9e129a088cef7022238aa052c66b014a2a7a3dbc38517f115be142856e8ce723243da464f86ba13fa052cca5014917c62f882128397193432740a5814a072c33985c91256145c382c60d10b210520e5c1cb014a24ac33985c90c1a105440e8c69089606542ad4673814a1a9c20285b116f9171e6348a54870f2a341778a3a82db272c3d584ac814b072c0b68019014a24aa1bcc3370b8e0adc1c383790d8111ce5f189e6845711cc0e9822a814b) (ReplayFast.packedGroup 6 0x45e4768247128e242449b8117121909e614982190bbe04d2134cb2508a1096617b895284ab2ab415e422f84aa08bc1ea83c9079e38fa125c25904960ed41e38f9284b33e3471883bb1f15095e40b881b1dad0956117825507960f0c72942559c860f447d442519aba0af2117c22f04a20f141e38e5684a339441e68fc6849b1c1c624424b9c660ebc71b42479282251c2938954848b07fc1274237846e16542cb8f80846f3d142c98f50846717245df422f9f563e9c1e98e40845b385c79983bb1e5d08a67908e8d046e3cd210ecbf706d22f52107c2990cce1f52103c033006200020f0cae5043227da0edc36d10ee30fa0e5c66509ee0ada0b6c36d0b0221320a3c66901e2124209ec7730ab903d65f690b1059d02e6235820706b60ffa006c279001a43a2041c07300de095a028c5cb02d9003609e800d0172020c02880f51256051c54c85150c92172c4a882e717da17f41a581930d3614d442185b51829051e041892b00a220a454c40f5810603d4006413d801a072c028ca99010602e400680a500a2051c437813d058a076c33584bf041e194433586790ffa1cdc176413d801a020c0a3866b0279051e02880830b9602e400680a5028e08740b6c51512a20b9c5f681930bf6210a0a3c05101060034052811b043901461bb8050827b0b14007405181720d5404185cb001a02943358229125625445f681930a6a0a1c308805104a206e435384051a06051c69e40f58cd6046c3da4083953202e4495800d010604cc07a8af1014a0bc409e40f58a1614c40b6850b089a14c40aa8557095a03d42144083953202e449582590106078432880a50cd608b411986a7024a051c52187db10ba327c597828f18de11841f4873b0e6a19ec2818419045e1dda119c0a5125607841168ad902f908b633586a7028e08b2114c5cd00e601bc12541e18cd62a7c052800d017224ac11983770cd608a454f866b0d4e091c0f0813d8d4e19ac0928b750e422cbc3ed8d6106de11841f487c50f9a04f480a868b12ea2faa114c66b0d4e091c3568ca5147e08a459e8245130612d43e7424b8ea60952041c50b0f4a14c4041816c848f063c28b8557024a2dd4597851f0a621b2c3ed4245967a2dc46b08b2a846724ac05c866b062a2a7c54b87b10b9a3434289864706aa0914198834b007d087633586af07122d944ed84c10a91083e35784c083970c14218411b831e254205cca9901720034178866b0d4e051c08d417d8b922974125824c823702e44958259001a02941bb81cb0ca219ac40e85db0cf21ff440087370cfa05f408d87df043a1724107823304fa30ac30e828f100a28ba119cb390ace10f2107cb09145a0a3c13e417d93ba308c1b281b902f9072e05c85c912560b1c1258a5d049a21e443984c50172092c052825912560ddc12380950395046e08d8b308087172402141af8892182208dc2bb146502e620286a70172046c5a88675001a029422f829d0efa08cc399411b85de120a05cc40505de083c32880a50ac61ab405c8b3d169a09a422f87fd0ff606bc3dd846e8173003412c892b041e0bbc05c86a70ca20294241811b0ffa19e425d8b5082371a9c2b187c70fbe046c42f40b98d5a1944052833501722cf45a685a304d102e632880a5051a1ff433c80b90bb50a360f08309066a158c05287c70fe6212c146852086130c242a342ef841e24ac328800d014a144c22b832d08ba0d94177831305260c3443f810a86270bac24a886302150bbe20286510a260cb43538365014a19ac57187c50c4a4054400867914062304062851308ae117454b851f0fb60bbc3e184ec85df1f6c4168b2e841f0034052866b067a083c17786190dd628cc14e845f09761df4516823386ca1fe2107c33d04b2083c51c897d166e0d9c06b873d0d4a0c4a107c0a5067a19ac119820f1a06158c1478c1d0ae22182119c6ad0cd6340c2b182330ae232945a64367947225f46378b36867b24ac2898651014a19ac667832d08ba0d9419e830d08090cf61478d02861b158c3fa42f190ce075431e8c48817301ac05c42ed824a32646378b64858b0e0c3fc42bb98de25da14ec4c50dfd09f610e845f200e11d43f942698cf212ec6b14259801a26b44954233994a2cf2103c46b18062962006ccf5040e33d400684c90d4e24ac5788b50845b1a9c3358d03080a15244f3420f9466275c2a48b46840f003426a84828403329454f41e18d0a142c19e41db8b922b04021c42b19f61dec20b8289089202aa006c27921d22a6402185bf001a07545fc836505060ddc0ed80a503c21a9c390880d12e6307c75541e18ca219ac0928c991082034c17886c90915076e1bb81d50496201c04a80a503971a9c42e8eaa810b110c0668934808719ac54f800d0b921d642df400d9532101404282d5001a029402141018b8e0c6a021c6510086158c33c85370ffa1f7c4958805016d0216202800d05aa16fc02180850506194405286790a6e1ff43e3874d0fbe2b8c1b281010b9620941f185510fba11cc2ef8ace82031d5459740b78d4e2cba006c4830086003420280a50ca219e43fe87c715c60d9418a892a80b318cc27b400d80b22a3c02c8c13016e04040528283039601640ed86790ff61e7c3fe821d001a2f040ea8283141a2ddc490888319a216f41cf8981162a0cdc14e82ba820302dc14181cb00b2)))) (q (q (q (ReplayFast.packedGroup 6 0x45c55b82de821b11dc2cf84d681230f8c048810d0f8a18845bd81cb21d5049e14c8866820b03e4017800501d603b40828069072603a440486a3024d02465e689a71426303461b8091174e01e41cf8e8e81f305cc40f802f01f200120e5c9b9144a1f720b9c02f000a287c017800501d620240ea90290d2e03b454f8173039604c43da41cb8d460e4c03489a5039501a6034854c839743ac3ed8b2d07d208747504173805e001407680eb02e603e2048c091187105ce46e883910da2114450830b1179057e12883de821b15fc53e8561188103b607680eb000503b6076810583aa0412076c283005e10a407640f987f603e2076ca9901da172c495860d101a10542d584491729042e1448cb881db000c01780ed021a042a01fd041007d04d63538a028217000c01780ed145219ac08587190f69042e076866b0f6a2b64085410d88d203e2076c003084a03b2044c6a7011103b6001813501e603b43358c9f080a1a9c0928777165e179c49340ed81da07bc08641358006109400180f30cd604d439984050d4e050e09290eb053a2d4209aca99000624ac017902902631a5c34c8130826707dc64b41318c1a20741a88414821b0d3408641218cd61a9c3ed90eb07d22cba030c46300c1045e0778a20822331745974105800600bc40440f9978e40a2064cb5109762d02044c92709aa2d02030c14309e100be17c800380c200141838003022200bc0ea8c490abe0bd4006883b13ca2dec5c08a93171209e456a4061994a0442017c005000600bc1838132805f04446528005060e00345b989e51526000c56a82931712195c1758b8100c2158c10c874f026a1b9c2eb85df05962dec0ef85a680070414044800305360cbc09880a9005e03e43974003800a044400182030c250226002868702220c1c32481170ce6045c088815f0c92022448780c90bda17ac30586410d89032614d832f0192169a08bc111194a044414d832f022e17b409089bc822f0444002830514aa045c306813d8d2a0c6a090c7e30005045e00283070f6904460028307153d04160e6800280c300345c08a9313ca018456a40f98fc626f2064c1f1092626f2033c4d9118901562258540805f02a41438a0e800b001440e8104800b041408b82f1000a0cbc08282470d061d2434b8699066e0cd4090805519d6018c0338111072604cc1a580f9005e03247c583bd1f1d04467f4850f07ed03e6002832f066e0cd408b8121048e1a0c099874906961a5c006805519d6044407c85e900d20952088c005065e0cdc08b81210d060cd4099805519d60ae4088824519f504460068749069601a41c9825480ab0014197834b022e04841238683066e0cd409987490d2e015407c824a80ab001419781170242091c3418337066a04cc34b823f042204443bd8055085504460068749069601a41c9811104a904ce006883a8243041408b81210d061ed4560810a8243045c09980050d320cb41c0812082670754624863d057104861fd8456822308fc04940c980d203242db84a8820b001408b83370d321a5c123813d0c2903e60ea81d307260e641ad842a81eb2c5c3548b1a81232bdc10c8a12800b00141558005048e192408b834b02e602442e58121158209f401f822b06b603d2048c2bd03aa07341238005022e04cc0b980f90a2e32bc0e9834b001a04443418379107607ec04882b717e60a7c5008925020a08142aa84fd0986072a0fdc005048e045c006868310760af40ea81cd026605cc07c834b056e093c0fd8105124904461238005022e0af40ea81cd026605cc65786830696003441d8717022105ce1238117080e091c15e8005056e074c0e685170c7e18cc14f828d14022fca088c3930e9203a40884091849202440b9821e851b14c4255428781520d3a119c5610b36281c2be421f813a17c2017cf97005e3e720e5c34b03963ddc74f82351ed9079e130828a83970d2c41e8f991f363a7c20789d28277019c0c9813a824f087475140c98b6e16ec5f74005800a20fc06441138d4e2c62080c11314de04047d483b71f49044e2d0848d1f4e0ee47d1410187860ec47db40c9822607340f3811311f218e43da80c9022607340938a9e80d301a40808bf08227045c341811303aa08ca089c117048e0d2c00281cb0c92044c56081210b960dec342803f001a0fe43e5883b19d6087a13dc40516e5044e002881d048e044c143839304f61d22143c00d16e509ee006883b039602541238113069601a412ace9b043b327c4f28079165907865398b408397074c15e41119f1e3db410e806903c204061b4836d179901a61b5836d17650166422821910d900162148683040200144928cf5000b0af40ea8005048e2a7c15e834b00b203e4006883b020a01a410281950d8901661238a9f057a0d2c02c81cb001a040441d8695020a043e102861481f309ec07c4105821e04140884059856e09ec02c80f884a301a4117c19511f5049e14285cd19150016123800504aa094405a86c5022f1a0c54f402f875e3e42002c429069600bc04c8195000900be15b86330f5e0adc15e81d30d820a7c319863f03aa049c117839305b2003427f8287107600bc08b4287853e062a117c22f0e9109f634287ea824f091c089c5d5056d043e77e8e39021e3de2082c113024e37fa002c6b700de01c40828005157a203a123c6830f69) (ReplayFast.packedGroup 6 0x19542b1845f026e212467d877b050a175c4f282191a061a3467c40b783e6199c342850b0f3602dc2f585ed069a0d1c150831f0512302c66a8cfb1ab20d8c15740b78a16199c3bd85a5146e33541b140958f6a2bc408982a10222000c00a8b4f0f6a144c32384cb0caa046c5bd8561153e0cc44f28b810bbe04e45ae80b71092340c06281bb012a2f8209cc0030996177c28986470662195468181bb012a2f8406287ff02bd02562d9809482370054150868705d6199c0f98c510c76333a089c7b5002a04440898003169e2dec2b08ad509962e042ef811b16ba149c23180b71092340c0628291124a2f8426386b28237000c5c08a9f0996177c2b08ad50a2611ac08d821919f2340c55887e082270bac00a8113153d04de1f487790522340a08dcca513c9044e0f9866705fe1e6a00ac0150222208c4444015903a0054652813a802b208c0018d0305d6044400a80f90276055c411857502da2dec4f285610376044c078814702721f6c03484610afe1f34352848901ae357c09b411396f62d3c0a1811b022504e6001813900a105b6411812482af208c001812f02ae340c2ba8069167e43ac5a789e5037629f43e686a5109a2c620abc87b0ef5050e5d78c19188e046e2d9816c822f1a94243405797b20dbc5ff401582360bac09d870d00ae0e3400a819102f2045c6674057823604ec40e851315e2015c2e6828511821bcc42d861080af046c411811105d6015c0f581430c1e018c3788b188287333c08d40578aea000c2898ccf065a11b402b876f072d04ee4118a9e822f070c0f58225022d046e41187b4822f07ac0db905509ad044656c8003024e000c33a82d5028624ac0798117028e0444097866b153e01440ab41118d4e19ac681812513ce1f6c08d81bb022104e60c880f10276063c09c8c5700c6077405581ef1512343c827820c83230a8c0f58a9a82e72074399414382e620740a141838c961f920b9c17305aa19ac495870d153e05e62e5851912a22fb40c983f7088e1e8a0b9c00302f20b5433a80f30d4e19ac0928d0313ce2cbc5a8836f200e06ec0b9414381e6050a0bcc00312560b542ba82eb02f2060c012881d0a26015c19641838a26063c0c1819082f324ac1f98a9882e719ac3cc8625109643aa0a1c66b0d4e050c39941578cd61a9c0ab8b2e82ab02ac38485351842297c31f81aa8283253c0c582a9064d04c61388cfa80af1ca46124025804a015c20240b78a4e05e202bc0b712561a9c098800d02e60554337867515e220740a080ff01e60afc39980570e26333a02bcb5116fa15841d3839f0f8a1f342f286890b3a0f5c02b81e3045905ce0aa86a702620bac00680f30cd619d40b981f3021a1ccc001812501d6076c875417380060034079866b02af04945be856101d60ff20aac6a7026219ac00184ca826b0dbc2444131816e000c006813501e619ac35381310c8e340454f87b50e42144c19889e7028222343e6868b1182319c3ed83e921d505061b2836b07b21cca098c00d01e61a9c16a8130826b003468080f30d4e2b5c5c1829119d20b544f341319486279c5a080eb06de326a090c0031a010436035821081cb06ec03c8e848173200c072409395fa2232043c4af012631a43094061984634a40f98b87042202d40f34025804a308c54c40258cd61ed43358a9f004a145c2e48704804b2a6449580870006144c01285c906ee0cec0864025800601840438bf90172144c322833106fe2154012867502421ad475440b9903e02e2030c66b153e19ac3da8061010e1edc578813481730e440a0824c80c319ac3da86a70262021c05280b904d619e43fe83190cd6230409087db0e422d440308ad681731a9c5fc8b2f010e144c3228331014a04c413586790ffa1b8c1b280b902421ad420c40b9810e0e44289881f017209320a0c50d0173055405c4131810e19ac57887b481931a9c06440878cd62a7c1bb808681d7086c52140878262000c05280eb010e049e3358870810f022404340eb8262000c33588710006344409880a501d60e744178bc3024e04ce10483de81d713743358d03024a03ac3904131903a19ac54f8bf91532191462486350c7a18bc3bf80490de21cca093cd07104e3b42043c6a70cd61ab40438bfd01d626ca08bc4690cd203c4258410d8c8a344c2474105827e30ea075c0d70c2e268c33c40a995ba1d6a017cbb300f227e2012c18d0ab9001603c83e90641000e0548005004a00140018667053200bc0f982e1041e1a5c08640058006310c00284250005001654f800301d6001440687b481231e842514005805e0014212809081f3310c3da40ed939e2a7a054c02f085102460178429005e05cc05480ed012102a66218004812302440b9802f000a0a64324902910121a640e281d3153e04c409980a902820b9407c8478815300bc0029029101205cc0488a9f026604c434c86310152041416f40a98c6200bc0028173012240a434c834d0152049c014840307ea045c29f41278c621a640ab8269022f04c454f410d869a09b43068a9e820b1eac13440f98f560d8a048c02f000a310c0178173012203b63248005053209bc23886852052202434c81c503aa1fbc2b982dc812b0e7c119409181da00bc00280eb02e6041407c812700d2102404a902910121a5c34c81b9038a2a7c6578133012204341ff82dd0f56)) (q (ReplayFast.packedGroup 6 0x433c03d40ad8dae017a04fc11d1e9502763b38710813310d47a24069a0ee222a030c06101623a32030c0690132027c04e80af1e3a1a7479f80ad1c36016c059806115bd02d62198f4680d301a47a4840b081e104c7a38cc11e8502ce0568e1b1e96047476640af815a386c0188f4b00d2016c7a4854f1116048c36786d321b614240b28f0d01663d0c080840b081e02ba059c0ad1c363d2c018805b11161b3c86d8f4908260402056cf45015a3a340598f1d1e9601a47a480b51e86043c205840f1e8e0d6c686812709ce3c3409a81631d9904d621a86b8821f3d240598f1d015a3a347a587570f16436c080cca91d9902d60598f1d015a3a347a484130eae1e343b18a6b1d9902be68e8f4680d33d247a680690a8a3d2a034cf4d01623a340578f1d016602d40348f46816b02cc70d80311e9210dc02d82531e92027c205841317763d0a057cf49086e016c3a390a1015e386c05a8f3f0c0e3d3a057c03100b6252c05740b1816202b410940e59296017a057c88b1e9501a670d80311e9210dc02d8d4a80c308c411c82351e421f8c79a405b9e923d2c017c3cf1e9d00ae0c0821700b500960018001820201a4030855b17da155428b802f004a02bc34a810f0a16150c30a800101ca112462c8401104200ac00b81a0800315542858bed000211248964001805e02942ad8bed0aaa145c285813b005e1a54012810f015e01a403081010bee150c0008edd04ae3b947748df9026e3b7c5c68b9107da1fc432f410180d201842ad8bed0aaa145c0178025015e1a5409d810f0a162a5c2fb85430756000407280a51dbe3b947748df9026e10d4207865f09aa2e2a072c0011dd63b9c6fb8ee30f2a081c6a540698aaa1a5428b8bed005e009408786f080c32a5c2aa813b005e291c5cd851701ae262a017c061005e155434a8850805f01840dc813b0aaa145c54b8bed005e15d40348d0301ca26445d989bf17a903966818a9717da04ec017857500d201840dc85550a2e051c0728101026a186c646857e820304043e786bf05660ac4007828f1549040653e8bf681cb1e643ce86250d7e2682017cd03152e01840dc813b0aaa142c28b8bed01ca050c017812501ae26441b48988805f01840dc85550a2e2a5c5f6855b030a00bc5f68a970aaa142c09d814302aa0d944ee80610a2e156c0ab8bab02021f9c5f68b93175a30bc5d7415797da2a5c2aa850b0276050c0aa836513ba018428b855b0bae0da45e881010f3a1f5c80f83b107922f545ec85670ca6166a0aacbe5177a0da45d141438aaa142c5ae8a9700c2155428b8bed0ab6050c0a3cca30249050e0dc8517030a04043ce88fd005f266408582b30e7a1a040b781d1005d042e00786ea820306e40c286bb0d7e0acc158800f051e074408540e580d2269c60d8bf108c2035c244879d0d7e0acc158800f051e2aca030c13b0aaa142c28b86990d2a2a5c5f685d701ca26345fc856d091e34441bb900500c103962aa85170ab6116c66480e5191e0652072c5550a2e2fb42ad845b050a063409d8a9707260392030c0490abe18f452f86f100c22e7c5c9898917462eb40f28ada81cb04045fc8a45174e2e4c4c489eb00d2039209dc5550a2e156c22d8cc9103a065209cc00d111104de01880391bf1049e27e86e8823f000c681411b843233c40ad411187760442089c1d9039200b2088c20700b9042e4b489c514222a8207ec0750b920e740d7860c815f02bc13f40f988764282078c00f035903b60078386816f069c00181dc814f06ec3ae4087886610346d84065a0fa417c24e844109e632aa031ccdb065101860ac826480b3191c032872b03d6115c028c631022100fe7a284411e99003e01f800f10462b64444404380b2237201fc003016e003e001800e802b19a4089400f801e27d41bb801513ea003c1bb8146801f00fc02180f9001e0bac03089ad032203c4028802500c603f2021c03f103a03e4030803f001e029c68d89ad0086021c07986a716fa1ccc42e8b51073e3a9a053c00f002b005420240619532003a01fc127001f0bac0a38137001e046c030400f826e051c07c80ed0b92042c52e800f0c2a13bc306811f0502029c009803f02a9018e07886450eea018c2c44137828e346c0a380ed0b9203e40ab8c430c8a003c40e811f0c2a13343068b4f16f62cfc666845f027233bc56a813b109204dc31b8a04826f132c36a815117022d742b38527026d04ee2e4819f0706324209cc13b0285003e0a380ed02ae03e4621800f0086003c04389e5165a327c41b8138828721244f282eb05e60c3c0a14157828e03e40be80ed85d603b20a3c01518862dca0a1c079000233ac25786a3042904ee2e783830fda3fa209cc0790001046e0eb81f305861af4299832481c3049487580e1165902564da8818802b000c00a8095016f02dc1a14113854a13ea088c63b0c7e1d4204ac095016f198c4154095816e04440018015012a2cfc3da8a9f170213bc5ae8461194a279468181bb124a035407087871091038617e8134816f04440018015016e2a7c04a87b5194a279459f8b4f16f62e0432c856108be340c0dd892509862bac06a8793153a28ac4248ad5003a203205bc1110006005454f8b8103e6025459f8b4f08be1ed417584cb0caa02dc5ae852702262b5418f80e11a06249426184a115d5044e00184cb0a4e) (ReplayFast.packedGroup 6 0xf442a2843700ba197c366905f003e00247a1802785823d1200fcf47089202b2004cf4b1e92151470d83d1086e002c766803300ba1b5c2c684530816318c2738e1b1e963d241e88ecd001600cc02e86cd0f72151421b865f1e8a12643548528800f001c70d8f49007a001c70d803b1d9a007c05f8f0d1e9200e400587651912102c207894b1e8e0d6c0938f4d086e4282003c0071d9a007c05e8ef1017e3c3405d80851e923d3c00582051e7e181c0048b17079e3d2a004c06b19aa062c55d80f312a5001e042807700c23c840038231045208e479f825b0515001e7a782111e423b3400f80bf1e1a02f47788007001200ec0428f490072002c03d86dd207e1b6c36f81bd037e033c01787151e960f3c58b85b90256009c272402f875a01ac7a28cd5092e0e8a00fc03b1d9a00e4005802f06b6016c00f8e1b0eca322420586cf13e2037423d8211009e0f7c1ca401f9e9200ec7a5802f00b63b3401c800b1e8a014c205801f01ba1bd42c78cc11e9a12642a284e0803f014c2058f4500763d2c017835b003e12646168f4c803f3d24042802f00760d6c7a2843500a6102c00f8f4f008e17e42678f50808f3d247a284351e96016c00584590f1a1b7c33884e2803f11ec2058f4b0016150c2a78545096e113c78e8f4d024e011c786812b003d014e7a48f45086a3d2c017805b1d9a00e4005806100fa014c36e86e1207e1b1c2c680dd08a6151425b8f4d0752032c7a78607046e098479f402f9e963d24766803900163d1c207807d0dba1b1c06e802f1d9a00e47a48f4b1e8e103c03e86e10b1a10cc22984b70f923d1201dcf491e8600ec7a48f4300163b347a5873f0dba1b1c240871d001202ca042cf491d9a00e40058f4b010a3d0c1e184810e7e02cc36e8009013502167a585f71e923b3401c807700163d141db843500a6102c2078f4706b6021478e80c10836049c27c8d0d1e1a115c27380cd1c3602dc08840cd86b603f425340c19e923d1421a8f4b076e17dc0058f4d0932151432f84591c361e343c4903f00ca3d3c1d48ef1046e009416440858016153c40980850f1d006e20e80610fa24094030804d083a0d6c1cd80750fa206d4060801b0ba205440898707091d030620e8cc0816f3b340b380bf02ba1b3205ac0bd093a14bc65540b185821da438e40878212453404340af806e222a056cf510bf23d3a04fcd431a8a082a04cc40b083a02d422940858a120622033c3c91e9d016664780d880931cb47a440278a9e3c7200fc0c11de1002e7a480851d9a027c766800b1de2041c7a5400b801603fc63680b11e3a0b24341854300060eb476681711e1a3d1421a806f1e96007c24b844d1e9e0f64013876d207e161c3c687d91e7e012406a84d514ae0164442823716f5016636a80db1e9a13ac7a340498a86008426f40279e8a2bbc1d48f47025a08da010c0a51e9d007e07f80fb01ee00a400580ff00de02c478e817718da351402c8d4307b200560ba81770d361e0c21184a68017019c00f800b1d9a027c07f80b11e3a03dc0138d431a8a03ec0288cd500c208147a58c430592065428b8ccf03020d041318229029d002e74680b11e3a03fc005801f0316008404c80b11e3a03fc7668039129e3c340b3818b0176009c03080151e82416c79a825b015e05040ca40158316008414386768017125c00f800b1e863a340588f1d0cd200547668039010a05847a7801901e602b433b8abb1e8a01241dc81ed0f922dec7a38449046d02b6746800b1e86007c04281611d9a00e400a849701fe088415180499e9e00640308f4507721f247a386d10092386c3e0823704c211243b0409f813e386a042c0b11e3a03fc03fc0610329007e00f80679de23d2c0838ecc808f0d143418258803f002c7a1821300c203fc1be8f45086a3cfc7a78607041a3d2c024804700063a347668039003e16142c181c71a760e141f780c31e1a059c029840f1e8e01fc0338683073a0d1412c4067870a0e0c28b8683073a2fcc03382d7078101fe1ce80cc803f02c478e806101fe065474680ff00163d0c1098f4f00323b3401c8f45086a3cfc303804702c2014c205807f01ee009c00f827680ff3a340058f43008e3cfc03080ff1e9e181c7a284351d9a00e4029840b041a02c478e84970f923d1c1ad88110df2202a029c60500f9011e07f8061075a0df201ec3d11e95002e005803b878a3d3a005ce8d082600f41b2800b0076011c02980751e8e109c1ab8371000602dc42340539c36104c01e80b11e3a026402982530dae163440a40478016386c746858b015900ee0058e1b1e7e3a3407284130dba1e348ce8c9d0dfa08c411a8f211ea2097479a400b9d1a104c01e807f0022011c7908ecd1e9e15e40428f3f193a00ec36e800b06e50216209803d01623c7404c80850ec60dd42408f4a810b104c0588f1d01fe1b743c6873f08a605842a18d3680ff02c478e8f4f003201fc04c8e8d040a021479040b781aa3b3204cc439086e3d4436a8f4c810b15e4209803d010a1cfc36e86db0ec632fc1ba8ecd001603540e0408581623c7407f806102c2065c2a184530f1a3b343b180d306e901fe7a780031d1a104c01e836501623c7407f80611e7e0834303809908aa1e2c86d873f00fe05841188235032e3cd415a80b7073a021476640b3882606a2058cecd02323d2a057c2270462))) (q (q (ReplayFast.packedGroup 6 0xb340538cc70a1607841b28b090082404c34b86330e72014202cc003166e014c59c85b10cd62754518810b034a0c743fe802e80a70a5c092405189b60c6a017c0f3001e19ac3da805115e2060c017867880a303cc00786a71682014433c808909a205ca028c00f0d4e2d04335864d0cda060c5be80031a060144097892680a3035430b404f8d522d7a026cb5f00971aac5a940498cd61f6a023c52501d5011614a883315cd01062ae81f9004100fe42c8f00807b2bc417d402b81a2200c015403b8126178a01cc001153d00be0178d528067064c47d402f898a032449580a50cd61a9c39980c521d62a7c1ec8b2f00022a5c1b284050a3e2b8c3e29015105a00b646087da805723044cf40298c2a04cc3414027994a23d2012c00f05c500860128b00803f003c040401b8376158c1488219052a06c42bb873b008205ec33f823b0b8617140b384110db1001e14881bb052a1cec39a867f142e20d43508cd28003001c28580010ab9001e00f85c90c1a0e7422582610bea308c2b481f71852001c0518540800f2dac31b4001803600042e4801f03f21854039806f0032080c0fb820502720afc0078f851c5e3e1c74c8f69000e0f44004401f8b920094306401b8b9229246b381f9004900060018a490002308c2e48a49069207e200bc0ff002b25bc009c00301e1002e28e8339011600ac2f940098e36017a003c0091e8e001c7a2805b15de1db42c380130a86002c7a5802109c5004e0048f47000e3d1457787710dae005c78e801b1d9a002c5f382c91c35001e00b8f1d000e004c030819880273d147a58007002e3c7400d80091e8e10ec2a18f49076e005470d812b0025005600b8f1d00123d1c766800b0066021c02e8f430dae1634229840b081e099c7464013802e01fc78e4007802a386c0b08497002e3c7400d8f451e960efc24c8f4d004e004c07b818f1e8a001c7468f49009a007c7a140279e8a3d2c24c8f4d002a386c24b80171e3a006c6a18d45004e00a40c780fb00a2273c40180e880533d147a583bf0052006c0638ecd0066058400b8f1d00123d1c7a283590016001c746806f02e23c347a480bf003e01747a186cd06ba13a40ce802c80533d2c40180590171009e24b80151e8a009c00d800900520c5c531802f0a220ffa017cf4b09323d3424b853a8053005c78e801b00c2125c00a8f451e96009c0cd8e1b077e3b34019816100123d1c1ac800b01de00a40038e8d00de05c478680bf07b60d7402e8501005900a60b08029000e3a32014c0171e3a3d147a584991e9a125c00481710aa60ffc29d402782c2005c78e801b1a8635140c7851701f603dc00383db00a200a474684570f060d7c211839a802b058424b80171e3a006c0308d431a8a04ac07d80f700a2004c014806d0592333c1ec8007002a3a3200fc0091e8e10ec00581090d9a1b5c3de86c30b1a0b4c1f887a90bb2139c29c8f5080373bc47a280091e8e006c84680f880373b347a2800b0b82039a00bc0171e92152c005814a802f00247a3801708663d2200bc05b1e963b3400d8f4d002e3d442258f4b00c229a4398802f1d1a01bc022801f02c2023411880ab04c209cc79f401fa16a1c440058048802f005c0178e8c802f016c00b401b9c3600cc0344017802e3d0c7a58f49001601842a786ed0e4a16340b080990fa1005e7a580671e9600247a380171c360d5c76684810082002c850843f0ec61c441b8840b08223a343d68161030d005e1e59077015d002600f8e8d0012011400b8f4d1e963b340308f450932006c047840b083a3d247a182d10ebe29aa00dc0171e9a3d2c7a28499007e3b340138f0d017e007c746800b02c202c47a1801b083a3d242a2852b09ce3d3c1d582370b4e24f467f8c068013005c7a683e30011005e00b801f1d1a107421080391d9a3c847a58f430902349c7a783eb0d0615e40528bf08073005c00f8e8d0072107c04f40399d9a007c7468017083a3d0c7a48d270842102c0138f0d017e01846a18d45007602340b0803906be3c7201dcecd1e96120402083c3001601140258e1b1e420424367850713e20dd406f81bb11ee04344f440178076005c616403b99823d0c2238ecd004e3c3405f801f1d1a3d2c0058061011e058438e86ef012e052489640399d9a3d2c0138f0d017e05347a44027804e3d3401c8161007900e67a48f4b003e3a340138f4d088e13f46328f431d9a002c01c8ef1017a1c74377905f16b23d1201cc01f1d1a009c7a68a7b02e23c7427e844718ca3d0c7a48f4b0072102c12f83c31d9a1204020835306e23d143b1878d0ead00e60138f4d09fa24ea013cf49003e3a347a58027007205c478e8545001602740c44039804e007c74683e31e9200247a585450a3e3b343d6841d083e3d0c69384810aaa2652013c01f1d1a0f8c7a480091e96151421b81610f5a102c20e8f430786114c3c6903f004d007e7668039003e3c7201ccecd00723c340b3800680730f8c01c80091e9a13f470d8f4b1e8a0efc2238f49000e058453d853d008e3bc201ccf4b1e8a3d241db8f451e963b340058f49000e05840b38f0d00723bc40238cbd1e9a151401d40479d9a002c2a1803b1e9a00f627e8cad0052273201dc49b086a019405a87a70d4e138a01cca7b1fd6030c6998554805f3b3400fc169000d00267a58f471d9a386c019800b1e92) (ReplayFast.packedGroup 6 0x1cd43cf82db001e006c1b28cb08037017402c81bb0059001e1008006802b146c3fb8102800f0094006805d000e000400a80c5165e047c13d8059037600ac14a873b0cfe05ec1488025001a43ac02f85630aee307400d871f008a08ec2c9832a802b047c148827b00b206ec01590eb0aee005460e4007800e0162016c2910039001e08f802b04f6001c875402b804a01343da4025800200b454f87b5080e00ac001820100920092015c20100b2327c023805b04f6008c0158185000223ec3da402b80f2011c13d80010f6a00ac0248513001e00fc1f18073027e05ac38586e514fa43aa024c27b00460014875403f8002008c6338781007e047a023c049008e09ec54f87b500b200ac875856310961f1431088048093011c00080c5002a2a7c13d87b50ef61efc2eb83e321d615442b187e100b21b94015857e808f090c54f403f80de003c111403988be19542814001953e0184001805100aa340c01f805d007201243da845f0caa000413d80470f2628ac2b190ea808f1ed401c804900a6401c02b8c9e807f0144100803f002e117c02c80031a0601843da800104f600340dd8047191a0194244406180a21ed4000827b06de101c02d4057897a019a029c0d7010500fe54f803980c202043da403180721ed200ec57721d5003600687b480330354018400d801a007400c400d8006007413d8053009a02140dd8b2f0a2e00fc19990eb001a2d0402b887d01aa1e5c008400d8a2e43ac3868023002221f42bb800d0c3e0ad408288988033145c01f8333010e01c4044863f003201cc1538c2c811301c4174408780b6021c13d80610091021e87583e904f6021444987b30dca00ac0118a7c803b00fc00e408580b200fe01f87b48107117c2444081800209ea027c04f0042180a006c00f001900162b180590056016c0028c9e80ff003c037845680fb000c51d403180622bf405340158766005203dc4d3002901de263801480eb0e7c00a401988a20062039c3ff003101c60a9801880df143400c406d8e1a004a035c6f1002901a60dd887d00620d9439d85e902f601dc098823c80cb15fc3ce861d14c901863da8003153e13bc00c80651a0601a42038af1024a1184030406995e2049406a80d7002226b464f4067935a0042032ca9f194a0164015c1bb023d002e39b874d00150036006802a80af003402b4061801a038202fc00d144901760068ad480b700345964059801a279202ac00d1711014e0068a70803b003400e8acd16e500be2d98014801b24ac54c80010019003e2358018801b101454c8ca5001a04840dd8cc2801b000c006802f0ffa1cdc3e380f3001e19ac2be861d055a340a01fc517007e2a7a027c4b9002901364d680128097045c39e403183760aca00bc031002e010e48b8c8f009100c60248043169a310c54280031466012c2e5804d168e00a4121801513ae06ec2f1873b0c4a331c018404b909e2c7c0258043169a013c65289d6809f012414b804d168e01245a4856118862a142f1873b0e6a189421780a708ba0d941b7804e808300643428040809f27b4028404d809224a40218b4c80170a540dc800a8097000c51940499aa62d3a021c6a916a1002600485d28083002408a403f80120cc200fc65d03e9006e00d811a80332d7c3ed801f16aa013c5ad87db191e00240248a87000628d41478b5f0086005400c8919002e0c445a1803f098e01443558c7b16a61d0c2e98041159500fe0248a8712322d0c0718043002a131c3ed804b052e00fc1cf8b568093310c3ed40438fb605fc3ed8043003e2d7a021c019009a010c4d6891880871f6c34180ff0fb601345a1829716aa2d7c1808a8701f6038c024804319ce00a2021c04307bd01265ab8b5b0bba16bc2f78f06808701546794031852e2d22011c36506d60f6400a4019803201246478b5c8033006448c402186da005200ccb5f0fb600645aa801f92522c7200cc979000628d4068801913b201343ed829716ae005c07f81bb03d20acc5ad873d02fe1a940108b43182e2dac117805080332d7c6528b1c8013073c0048d58802333d44924009803200240ff82091b1a353c6eb86270c46190c3248db70b52165c07640098032002400a8c71002236da00cc009002a148c10481ff0012005432286270c46190c32485a9003236fc6c380ed0b6609ea00cc009002a0ee41db8de080230efc6e840098d2218ac34986430d1e1924314805d00e201cc0378075003215ac66f8009002208c404181f7040a34146b78ca71b9636546ab8c770062005c431801f034602a41f383e502890046004805d0032016c324805d0022008c32281dd00b2014a004c05d00e61a3c349862b19be006403783ad0c8607f410482031aae31dc6b78ca70106010c00482bf001901764b18703039d016e0078d9480b3003414286450c86192400c824110a634e2029c6930d1e020c05040418caa0cfc80e4015802a0a5c3a4401596261d2400a892901e900560018b11145a2c6c3548b1700a615843a48c43191e05fc53f8911002a2c2c1c784b30e761cd4020862504ea15fc1818b0c80a72c6c3548b17145a2c440dd8ca513a101462d68041888a32940008059167e010400b83a48083000459b89d5000628c40dd8059167e014c59c856110ea310c541817f191e0a3c2f1865b1662245439d873504ea038c31287411666)) (q (ReplayFast.packedGroup 5 0x196c147845f01c601d40228090802700440008a8b0052004c1b2802106de00c40124013803e329400c801d0036004400380050026004400388f3097a270a00cc011000e001400c802d00620d9400980268063007c67d803f07b900b60088007000a009c009836f1501009e00f8011194a2702012c0111501006600f8005000e00440108013005e025400540138032241a005c007004d00260108048800b00140188011144e290c32b80011472003400b802d0ac200bc00580750af6281c2cd40058646290c0008a39000e23fc008800d003e00940158013000a002438780fb125e3bf2018c0230646000451c805106de28bc203801e8003000400f402d802a01f200fc007003e278a015c02300a212f400b401f803e000c0d940258006004451380e3002d007e0088025003e00aa014c02300a1009600f80111529007e147802300a201040294005800a0f7a005c00b0b220044590400b8006002c2ef8a3c8017003400f8031001616542cc80250ca60a3c00680170f4215846a68735009a1fd41b2869f093e12040148050804b002c2ca8055006217742eb8653051e15843f9845d004a014466786ab13b615bc5b340258e6e0a3c32985610fe6013423f847d1169007e00b846308be01fc028400b806215841478653001600cc3a187f308ba00b4028845f00a5002e01880550ac20a3c15f85df0bba194c2eb874b16fe007c028800b0f2200944f0401f801a005c22f87f30e86007c2b7800711e90156018828f0ca6011c0dd873b0e6a18943a08a1b0b2a1a8401940318bbe00c45b74053801a005a018c5dd0bbe00045bf40238016008c22b40198062006201dc0310075007e018801e809b00c45794049806227ca023c0310bc501160188c7a808300c44ac400599e6001201fc209000900f6018812880670b2c018c2eb000900b6005845680571aa4548400192520002014c0630001009639380008047336c000401da026000200dc6610001005614b8000802700040148d47027900466218000801f2cc4006c17f0001002e28986b100021a0c34a861500160824035400b80021a540144007991e0002002c683000300c410087b5000a003402e8001000e01b413d80590006340c0dd829100b609ec011801c800b001c02d800104f6008c00390eb000a01fa003c7b5153e090c00180010016001c28c8a9f0b962fb401983f706c2333a005c05921d6004c008800704f6327c68180d100d22a7a003c11f001a00040628007007a005c02a805d0f6a01340078015001600443d0807705b60102007c7b5009a003402e829100aa000401e8017018a001c13d80590e1a06ec00882ad00ee) (q (ReplayFast.packedGroup 3 0xa3c000800d0012013c01440098012008c007400980020034009800500120004006802f000a004c010803b0016007a004c0d500f60a3c004400d801a005c00c80010ac20014009828f003e001c01484bd0039006601180010026001c0028019122a007c00d8561051e001c00ec9270072329439a804711e9006e00680428033003400980050052007400b40018046004c0008007000a0064006801b123a005c59b801d81aa196c147845f01c6011438087a1007a128c1d090a1129644c401a80370096296a00dc02b1239006601180010036006403d8077001a2f7200dc001000e247200cc02300022cdc002801300a6) (ReplayFast.packedGroup 0 0x1802300a200040028015000e004448f8a8d0966014a000c0050026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31318 : (runProg 6 (evenMask 217) (s31318,get4 s31318 0) p31318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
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
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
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
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h23 h32 h64 h74 h79 h84 h96 h99 h104 h108 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31318 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1004 84),Z5282,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1919,Z5791,Z1919,Z1919⟩,⟨Z2888,(R Z6757 u99 99),Z2888,Z2888⟩⟩,⟨⟨(R (R Z271 u5 5) u8 8),(R (R Z4452 u32 32) u96 96),(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R u84 Z1215 84),(R (R Z5432 u32 32) u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2151,Z6034,Z2151,Z2151⟩,⟨(R (R Z3121 u108 108) u116 116),Z6937,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z547,Z4796,Z547,Z547⟩,⟨(R u84 Z1429 84),(R (R Z5583 u117 117) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2342,(R Z6280 u108 108),Z2342,Z2342⟩,⟨Z3433,(R (R Z7274 u99 99) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R Z703 u74 74),(R (R (R Z4987 u32 32) u96 96) u117 117),(R Z703 u74 74),(R Z703 u74 74)⟩,⟨Z1749,(R (R (R Z5648 u32 32) u96 96) u117 117),Z1749,Z1749⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6528 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3674,(R Z7753 u99 99),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4014,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1049 u5 5) u23 23),(R (R Z5309 u117 117) u127 127),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z1960,(R Z5831 u127 127),Z1960,Z1960⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6812,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4548,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1274 121),Z5462,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2212,(R Z6084 u104 104),Z2212,Z2212⟩,⟨(R u64 Z3220 64),Z7010,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z563,(R (R (R Z4834 u32 32) u96 96) u117 117),Z563,Z563⟩,⟨Z1487,(R (R Z5600 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2402,Z6348,Z2402,Z2402⟩,⟨Z3501,Z7491,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z817 1),Z5037,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1782,(R Z5679 u127 127),Z1782,Z1782⟩,⟨Z2657,(R Z6584 u104 104),Z2657,Z2657⟩,⟨Z3718,(R (R Z7798 u99 99) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4236,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1104,(R (R Z5350 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u7 Z1995 7),(R Z5864 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2964 121),(R Z6859 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4648 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1346,(R Z5507 u127 127),Z1346,Z1346⟩,⟨Z2248,(R Z6148 u74 74),Z2248,Z2248⟩,⟨Z3326,(R Z7081 u74 74),Z3326,Z3326⟩⟩,⟨⟨Z606,Z4874,Z606,Z606⟩,⟨(R (R (R Z1574 u15 15) u23 23) u32 32),(R (R (R Z5616 u32 32) u96 96) u127 127),(R (R (R Z1574 u15 15) u23 23) u32 32),(R (R (R Z1574 u15 15) u23 23) u32 32)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6408,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3572,Z7588,Z3572,Z3572⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5209 u32 32) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1828,Z5732,Z1828,Z1828⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6648 u99 99) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3757,(R Z7834 u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),Z4360,(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u71 Z1165 71),(R Z5402 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),Z5984,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3047 121),(R Z6888 u74 74),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z493,(R Z4728 u127 127),Z493,Z493⟩,⟨Z1389,(R Z5538 u117 117),Z1389,Z1389⟩,⟨Z2264,(R Z6214 u104 104),Z2264,Z2264⟩,⟨Z3380,(R (R Z7158 u74 74) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z652,Z4949,Z652,Z652⟩,⟨(R u65 Z1703 65),(R (R Z5632 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z6460,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,(R Z7629 u108 108),Z3633,Z3633⟩⟩,⟨⟨Z932,(R (R (R Z5243 u32 32) u96 96) u117 117),Z932,Z932⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5759,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2837,(R (R Z6694 u108 108) u116 116),Z2837,Z2837⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1013 84),Z5289,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1923 u117 117),(R Z5798 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u64 Z2898 64),Z6770,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z291,(R (R Z4464 u32 32) u96 96),Z291,Z291⟩,⟨(R u84 Z1227 84),(R (R Z5436 u32 32) u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6048,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),(R Z6955 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z551,Z4811,Z551,Z551⟩,⟨Z1436,(R (R Z5588 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2347,Z6292,Z2347,Z2347⟩,⟨Z3446,Z7298,Z3446,Z3446⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),Z5000,(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨Z1754,(R (R (R Z5652 u32 32) u96 96) u127 127),Z1754,Z1754⟩,⟨(R Z2608 u116 116),(R Z6544 u99 99),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3689,(R Z7768 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1072 u117 117),(R Z5323 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1973 u104 104),Z5838,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2952 121),(R Z6832 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4594,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),Z5476,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2234,Z6100,Z2234,Z2234⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7023 u108 108),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z570,Z4839,Z570,Z570⟩,⟨Z1497,(R (R (R Z5604 u32 32) u96 96) u117 117),Z1497,Z1497⟩,⟨Z2422,Z6364,Z2422,Z2422⟩,⟨Z3531,Z7543,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z845 65),(R Z5046 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1790 u3 3),Z5699,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6600,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3727,(R (R Z7810 u104 104) u116 116),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4274,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,Z5366,Z1114,Z1114⟩,⟨(R u71 Z2019 71),(R (R Z5871 u117 117) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6865 u99 99) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4670 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R (R Z5512 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2252,(R Z6160 u74 74),Z2252,Z2252⟩,⟨Z3337,(R (R Z7091 u74 74) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z4886,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5620 u32 32) u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u64 Z2462 64),Z6420,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3585,(R Z7592 u104 104),Z3585,Z3585⟩⟩,⟨⟨Z897,(R (R Z5222 u32 32) u96 96),Z897,Z897⟩,⟨Z1832,Z5738,Z1832,Z1832⟩,⟨(R u126 Z2809 126),Z6664,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3778,(R Z7852 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4404,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1172 71),(R Z5413 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2112 121),Z5996,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3060 121),(R Z6892 u74 74),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z517 u3 3),(R (R Z4738 u32 32) u96 96),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1393,(R Z5558 u127 127),Z1393,Z1393⟩,⟨Z2308,Z6232,Z2308,Z2308⟩,⟨Z3386,(R (R (R Z7165 u74 74) u104 104) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z663,Z4964,Z663,Z663⟩,⟨Z1723,(R (R Z5636 u32 32) u96 96),Z1723,Z1723⟩,⟨(R u121 Z2535 121),(R Z6476 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,(R Z7650 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5248,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1879,Z5771,Z1879,Z1879⟩,⟨(R Z2850 u23 23),Z6708,(R Z2850 u23 23),(R Z2850 u23 23)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3984,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5297 u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1931,(R Z5810 u127 127),Z1931,Z1931⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6786 u99 99),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z296,Z4486,Z296,Z296⟩,⟨(R u57 Z1242 57),(R (R Z5440 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2186 u74 74) u108 108),Z6060,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u126 Z3205 126),Z6976,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z555,(R (R Z4826 u32 32) u96 96),Z555,Z555⟩,⟨Z1461,(R (R Z5592 u32 32) u96 96),Z1461,Z1461⟩,⟨(R u126 Z2384 126),Z6308,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,Z7329,Z3469,Z3469⟩⟩,⟨⟨Z799,Z5010,Z799,Z799⟩,⟨Z1758,(R Z5659 u117 117),Z1758,Z1758⟩,⟨Z2613,(R Z6556 u108 108),Z2613,Z2613⟩,⟨Z3696,(R Z7774 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4072 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R (R Z5342 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1977,(R Z5846 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2956 121),Z6848,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4616,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5488,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6116 u74 74),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7043 u74 74),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z589,Z4859,Z589,Z589⟩,⟨(R u126 Z1535 126),(R (R Z5608 u32 32) u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2428,(R Z6384 u104 104),Z2428,Z2428⟩,⟨Z3550,(R Z7553 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5053 u117 117) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1820,Z5712,Z1820,Z1820⟩,⟨Z2668,(R Z6624 u116 116),Z2668,Z2668⟩,⟨Z3735,(R (R Z7821 u99 99) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4298 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1124,(R Z5381 u127 127),Z1124,Z1124⟩,⟨Z2051,(R Z5960 u74 74),Z2051,Z2051⟩,⟨(R u57 Z3022 57),(R (R Z6874 u104 104) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z452,(R Z4696 u117 117),Z452,Z452⟩,⟨Z1370,(R (R (R Z5517 u32 32) u96 96) u117 117),Z1370,Z1370⟩,⟨Z2256,Z6180,Z2256,Z2256⟩,⟨Z3353,(R (R Z7135 u74 74) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z632,(R (R Z4900 u117 117) u127 127),Z632,Z632⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R (R Z5624 u32 32) u96 96) u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u64 Z2474 64),(R Z6432 u104 104),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3594,Z7596,Z3594,Z3594⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z5235 u32 32) u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1836,Z5745,Z1836,Z1836⟩,⟨(R u126 Z2816 126),(R (R Z6674 u104 104) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4422 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R Z5417 u127 127),Z1182,Z1182⟩,⟨(R u121 Z2121 121),(R Z6010 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3088 64),(R (R Z6896 u74 74) u104 104),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z529,Z4768,Z529,Z529⟩,⟨Z1404,Z5563,Z1404,Z1404⟩,⟨(R (R Z2320 u46 46) u61 61),Z6248,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3413,Z7217,Z3413,Z3413⟩⟩,⟨⟨Z680,(R (R Z4979 u32 32) u96 96),Z680,Z680⟩,⟨Z1734,(R (R Z5640 u32 32) u96 96),Z1734,Z1734⟩,⟨(R u121 Z2548 121),(R Z6488 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,Z7666,Z3651,Z3651⟩⟩,⟨⟨(R u84 Z950 84),Z5266,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1893 u5 5),Z5777,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6731 u74 74),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4002,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1032,Z5304,Z1032,Z1032⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5816 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),Z6806,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4524,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1265 121),Z5456,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2194,(R Z6074 u99 99),Z2194,Z2194⟩,⟨(R u126 Z3209 126),(R Z6999 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z559,(R (R Z4830 u32 32) u96 96),Z559,Z559⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5596 u32 32) u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z6328,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3488,(R (R Z7379 u99 99) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5019,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1762,Z5670,Z1762,Z1762⟩,⟨Z2632,Z6572,Z2632,Z2632⟩,⟨Z3712,(R Z7783 u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4116,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,(R (R Z5346 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u7 Z1987 7),(R Z5858 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2960 121),(R Z6852 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4636 u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1338 u74 74),Z5500,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2244,(R Z6128 u74 74),Z2244,Z2244⟩,⟨Z3320,(R Z7067 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R Z4867 u127 127),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨(R u126 Z1546 126),(R (R Z5612 u32 32) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2449 u79 79),(R Z6394 u116 116),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3566,Z7572,Z3566,Z3566⟩⟩,⟨⟨Z864,(R (R Z5195 u32 32) u96 96),Z864,Z864⟩,⟨Z1824,Z5718,Z1824,Z1824⟩,⟨Z2677,(R (R Z6636 u99 99) u104 104),Z2677,Z2677⟩,⟨Z3750,(R (R Z7827 u99 99) u108 108),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z156,Z4348,Z156,Z156⟩,⟨Z1128,(R Z5396 u127 127),Z1128,Z1128⟩,⟨(R Z2055 u8 8),Z5972,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u57 Z3032 57),(R Z6884 u74 74),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z460,(R Z4708 u127 127),Z460,Z460⟩,⟨Z1381,Z5524,Z1381,Z1381⟩,⟨Z2260,Z6196,Z2260,Z2260⟩,⟨Z3372,(R (R Z7147 u74 74) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4924 u32 32) u96 96),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u1 Z1672 1),(R (R (R Z5628 u32 32) u96 96) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6444 u116 116),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3611,(R Z7617 u99 99),Z3611,Z3611⟩⟩,⟨⟨Z909,(R (R Z5239 u32 32) u96 96),Z909,Z909⟩,⟨(R (R (R (R Z1865 u99 99) u104 104) u108 108) u116 116),(R Z5752 u127 127),(R (R (R (R Z1865 u99 99) u104 104) u108 108) u116 116),(R (R (R (R Z1865 u99 99) u104 104) u108 108) u116 116)⟩,⟨Z2826,(R (R Z6684 u104 104) u116 116),Z2826,Z2826⟩,Z3793⟩⟩,⟨⟨⟨Z267,(R (R Z4436 u32 32) u96 96),Z267,Z267⟩,⟨(R (R (R Z1206 u8 8) u23 23) u32 32),Z5426,(R (R (R Z1206 u8 8) u23 23) u32 32),(R (R (R Z1206 u8 8) u23 23) u32 32)⟩,⟨(R u121 Z2128 121),(R Z6024 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3095 u58 58),(R Z6900 u74 74),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z543,Z4775,Z543,Z543⟩,⟨(R u84 Z1422 84),(R Z5577 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2332,Z6264,Z2332,Z2332⟩,⟨Z3425,(R Z7253 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R Z699 u74 74),(R (R Z4983 u32 32) u96 96),(R Z699 u74 74),(R Z699 u74 74)⟩,⟨Z1740,(R (R Z5644 u32 32) u96 96),Z1740,Z1740⟩,⟨Z2576,(R Z6508 u99 99),Z2576,Z2576⟩,⟨Z3663,(R Z7737 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u84 Z998 84),Z5275,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1898,(R (R Z5785 u117 117) u127 127),Z1898,Z1898⟩,⟨Z2884,(R (R Z6746 u74 74) u116 116),Z2884,Z2884⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1007 84),Z5283,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1920 u117 117),Z5793,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u64 Z2895 64),Z6758,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R Z272 u5 5),(R (R (R Z4456 u32 32) u96 96) u117 117),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u84 Z1220 84),(R (R Z5433 u32 32) u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6036,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z6950,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z548,Z4797,Z548,Z548⟩,⟨Z1430,(R Z5585 u127 127),Z1430,Z1430⟩,⟨Z2344,Z6284,Z2344,Z2344⟩,⟨Z3441,(R Z7284 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R Z704 u74 74),(R (R Z4988 u32 32) u96 96),(R Z704 u74 74),(R Z704 u74 74)⟩,⟨Z1750,(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),Z1750,Z1750⟩,⟨Z2596,Z6532,Z2596,Z2596⟩,⟨Z3675,(R Z7757 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4022,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1051,(R Z5311 u127 127),Z1051,Z1051⟩,⟨Z1969,(R Z5832 u117 117),Z1969,Z1969⟩,⟨(R u121 Z2949 121),Z6817,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4562,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),(R Z5463 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2213,Z6090,Z2213,Z2213⟩,⟨(R u64 Z3221 64),(R Z7012 u108 108),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z564,(R (R Z4835 u32 32) u96 96),Z564,Z564⟩,⟨Z1490,(R (R Z5601 u32 32) u96 96),Z1490,Z1490⟩,⟨Z2404,Z6352,Z2404,Z2404⟩,⟨Z3503,(R Z7529 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z823 1),Z5040,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1787 u3 3),Z5685,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6588 u108 108),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3719,(R (R Z7799 u99 99) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4240 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,(R (R (R Z5351 u32 32) u96 96) u127 127),Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z5866,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6861 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4664,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1347,(R (R Z5509 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2249,(R (R Z6150 u74 74) u104 104),Z2249,Z2249⟩,⟨Z3327,(R Z7086 u74 74),Z3327,Z3327⟩⟩,⟨⟨Z609,(R Z4875 u127 127),Z609,Z609⟩,⟨(R (R (R Z1577 u15 15) u23 23) u32 32),(R (R Z5617 u32 32) u96 96),(R (R (R Z1577 u15 15) u23 23) u32 32),(R (R (R Z1577 u15 15) u23 23) u32 32)⟩,⟨Z2454,Z6410,Z2454,Z2454⟩,⟨Z3574,Z7589,Z3574,Z3574⟩⟩,⟨⟨(R u84 Z891 84),Z5213,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1829,(R Z5734 u117 117),Z1829,Z1829⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6652 u99 99),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3763,Z7841,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4372 u32 32) u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u71 Z1167 71),(R Z5404 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),Z5988,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),(R Z6889 u74 74),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z503,(R Z4730 u127 127),Z503,Z503⟩,⟨Z1390,(R Z5541 u127 127),Z1390,Z1390⟩,⟨Z2267,(R Z6216 u104 104),Z2267,Z2267⟩,⟨Z3382,(R (R Z7159 u74 74) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z653,Z4950,Z653,Z653⟩,⟨(R u65 Z1704 65),(R (R Z5633 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z6464,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3635,Z7631,Z3635,Z3635⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R Z5244 u32 32) u96 96),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1871,(R Z5760 u127 127),Z1871,Z1871⟩,⟨Z2839,(R (R Z6696 u108 108) u116 116),Z2839,Z2839⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1017 84),Z5290,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1924,Z5800,Z1924,Z1924⟩,⟨Z2908,(R Z6772 u99 99),Z2908,Z2908⟩⟩,⟨⟨Z293,(R (R (R Z4468 u32 32) u96 96) u127 127),Z293,Z293⟩,⟨(R Z1232 u96 96),(R (R Z5437 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6050,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),Z6956,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z552,(R (R Z4813 u32 32) u96 96),Z552,Z552⟩,⟨(R u84 Z1440 84),(R (R Z5589 u32 32) u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2377 126),Z6296,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3454,(R Z7303 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z782 u8 8) u15 15) u32 32),(R Z5001 u127 127),(R (R (R Z782 u8 8) u15 15) u32 32),(R (R (R Z782 u8 8) u15 15) u32 32)⟩,⟨Z1755,Z5653,Z1755,Z1755⟩,⟨(R Z2610 u116 116),Z6548,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3690,(R Z7769 u99 99),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4058,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1073 u117 117),(R (R Z5327 u32 32) u96 96),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1974 u104 104),(R Z5839 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2953 121),Z6839,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4600,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1302,(R Z5480 u127 127),Z1302,Z1302⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z6104 u74 74),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z7032 u108 108) u116 116),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z577,Z4840,Z577,Z577⟩,⟨Z1498,(R (R Z5605 u32 32) u96 96),Z1498,Z1498⟩,⟨(R Z2423 u15 15),Z6368,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3545,(R Z7544 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z847 65),(R Z5047 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1791 u3 3),Z5700,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6604 u99 99),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3729,(R (R Z7813 u108 108) u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4276,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1119,(R Z5372 u127 127),Z1119,Z1119⟩,⟨(R u71 Z2023 71),Z5954,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),(R Z6866 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4680 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1363,(R (R Z5513 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2253,(R Z6166 u74 74),Z2253,Z2253⟩,⟨Z3341,(R Z7092 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),Z4895,(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z5621 u32 32) u96 96) u117 117),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2463,(R Z6424 u99 99),Z2463,Z2463⟩,⟨Z3589,(R Z7593 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z899,Z5224,Z899,Z899⟩,⟨Z1833,(R Z5739 u117 117),Z1833,Z1833⟩,⟨(R u126 Z2812 126),(R Z6666 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3780⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4408 u117 117),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u71 Z1174 71),(R (R Z5414 u117 117) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),(R Z6002 u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,(R Z6893 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z4748,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1394,Z5559,Z1394,Z1394⟩,⟨Z2310,Z6236,Z2310,Z2310⟩,⟨Z3388,(R (R Z7167 u74 74) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4965 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1724,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1724,Z1724⟩,⟨(R u121 Z2541 121),(R Z6480 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,Z7654,Z3645,Z3645⟩⟩,⟨⟨(R u84 Z945 84),Z5256,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1883,Z5772,Z1883,Z1883⟩,⟨Z2857,(R Z6712 u116 116),Z2857,Z2857⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3988,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5301,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1937,(R (R Z5813 u117 117) u127 127),Z1937,Z1937⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6789 u108 108),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z297,Z4506,Z297,Z297⟩,⟨(R u57 Z1248 57),(R (R Z5441 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2187 u74 74),Z6064,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u126 Z3206 126),(R Z6978 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z556,(R (R Z4827 u32 32) u96 96),Z556,Z556⟩,⟨Z1464,(R (R Z5593 u32 32) u96 96),Z1464,Z1464⟩,⟨(R u126 Z2386 126),Z6312,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3470,Z7331,Z3470,Z3470⟩⟩,⟨⟨Z802,(R Z5011 u127 127),Z802,Z802⟩,⟨Z1759,Z5661,Z1759,Z1759⟩,⟨Z2619,Z6560,Z2619,Z2619⟩,⟨Z3707,(R (R Z7777 u99 99) u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4082,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,(R (R Z5343 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z5850,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),(R Z6849 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4628,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5497,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6120 u74 74),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3317,(R (R Z7049 u74 74) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z593 u74 74),Z4861,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R u126 Z1536 126),(R (R Z5609 u32 32) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2429,(R Z6386 u108 108),Z2429,Z2429⟩,⟨Z3551,(R (R Z7557 u104 104) u108 108),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z854 65),(R Z5055 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1821,Z5715,Z1821,Z1821⟩,⟨Z2669,Z6628,Z2669,Z2669⟩,⟨Z3737,(R Z7822 u99 99),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4308,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1125,Z5388,Z1125,Z1125⟩,⟨(R Z2052 u8 8),Z5962,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u57 Z3029 57),(R (R Z6876 u104 104) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z453,Z4700,Z453,Z453⟩,⟨Z1372,(R (R Z5518 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2257,Z6184,Z2257,Z2257⟩,⟨Z3355,(R Z7137 u74 74),Z3355,Z3355⟩⟩,⟨⟨Z635,Z4901,Z635,Z635⟩,⟨Z1659,(R (R Z5625 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2484,(R Z6436 u108 108),Z2484,Z2484⟩,⟨Z3595,Z7602,Z3595,Z3595⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z5236 u32 32) u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1837,(R Z5746 u127 127),Z1837,Z1837⟩,⟨(R u126 Z2818 126),(R (R Z6676 u104 104) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4424 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R (R Z1203 u8 8) u20 20) u23 23) u32 32),(R (R Z5418 u32 32) u96 96),(R (R (R (R Z1203 u8 8) u20 20) u23 23) u32 32),(R (R (R (R Z1203 u8 8) u20 20) u23 23) u32 32)⟩,⟨(R u121 Z2123 121),(R Z6012 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3089 64),(R (R Z6897 u74 74) u108 108),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z535,Z4769,Z535,Z535⟩,⟨Z1410,(R Z5565 u127 127),Z1410,Z1410⟩,⟨Z2323,Z6252,Z2323,Z2323⟩,⟨Z3415,Z7226,Z3415,Z3415⟩⟩,⟨⟨Z681,(R (R Z4980 u32 32) u96 96),Z681,Z681⟩,⟨Z1735,(R (R Z5641 u32 32) u96 96),Z1735,Z1735⟩,⟨(R Z2556 u117 117),Z6492,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3656,(R Z7667 u99 99),Z3656,Z3656⟩⟩,⟨⟨(R u84 Z952 84),(R Z5267 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1894 u5 5),(R Z5778 u127 127),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6733 u74 74),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1044 u5 5) u23 23),(R Z5306 u127 127),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z1955,Z5826,Z1955,Z1955⟩,⟨(R u57 Z2945 57),Z6808,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4532,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1268 121),Z5457,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,(R Z6076 u99 99),Z2198,Z2198⟩,⟨(R (R u126 Z3210 126) u128 128),Z7001,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z560,(R (R Z4831 u32 32) u96 96),Z560,Z560⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5597 u32 32) u96 96) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),(R Z6334 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3491,(R Z7384 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5020 u127 127),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1763,(R Z5671 u127 127),Z1763,Z1763⟩,⟨Z2634,(R Z6576 u99 99),Z2634,Z2634⟩,⟨Z3713,(R (R Z7787 u104 104) u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4196,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5347 u32 32) u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R (R Z5859 u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z6855,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,Z4640,Z387,Z387⟩,⟨(R Z1339 u74 74),(R Z5502 u127 127),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2245,(R Z6132 u74 74),Z2245,Z2245⟩,⟨Z3321,(R Z7072 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R Z597 u108 108),Z4869,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1547 u96 96),(R (R (R Z5613 u32 32) u96 96) u117 117),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6396 u116 116),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3568,Z7575,Z3568,Z3568⟩⟩,⟨⟨Z882,Z5198,Z882,Z882⟩,⟨Z1825,(R Z5724 u127 127),Z1825,Z1825⟩,⟨Z2680,(R (R Z6640 u99 99) u108 108),Z2680,Z2680⟩,⟨Z3752,(R (R (R Z7828 u99 99) u108 108) u116 116),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z4350,(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u71 Z1158 71),Z5397,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2056 u8 8),Z5976,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u57 Z3033 57),(R Z6885 u74 74),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z461,(R Z4712 u117 117),Z461,Z461⟩,⟨Z1384,Z5530,Z1384,Z1384⟩,⟨Z2261,Z6200,Z2261,Z2261⟩,⟨Z3373,(R Z7149 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R Z649 u79 79),Z4927,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u65 Z1692 65),(R (R Z5629 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z6448,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3613,(R Z7621 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z910,(R (R Z5240 u32 32) u96 96),Z910,Z910⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),Z5754,(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨Z2827,(R Z6688 u104 104),Z2827,Z2827⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z4440 u32 32) u96 96),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32),(R Z5427 u117 117),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32)⟩,⟨Z2136,Z6028,Z2136,Z2136⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z6920,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z544 u79 79),Z4782,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1423,Z5578,Z1423,Z1423⟩,⟨Z2334,(R Z6268 u99 99),Z2334,Z2334⟩,⟨Z3427,(R Z7255 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R Z700 u74 74),(R (R Z4984 u32 32) u96 96),(R Z700 u74 74),(R Z700 u74 74)⟩,⟨Z1741,(R (R Z5645 u32 32) u96 96),Z1741,Z1741⟩,⟨(R (R Z2581 u54 54) u58 58),Z6512,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3670,Z7738,Z3670,Z3670⟩⟩,⟨⟨(R u84 Z999 84),(R Z5276 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1899,Z5786,Z1899,Z1899⟩,⟨Z2885,Z6749,Z2885,Z2885⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1008 84),(R Z5284 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1921 u117 117),(R Z5795 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u64 Z2896 64),(R Z6760 u108 108),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z288,(R (R Z4460 u32 32) u96 96),Z288,Z288⟩,⟨(R u84 Z1221 84),(R (R Z5434 u32 32) u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6040,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6951,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z549,(R Z4798 u127 127),Z549,Z549⟩,⟨(R u84 Z1434 84),(R Z5586 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2345,(R Z6286 u116 116),Z2345,Z2345⟩,⟨Z3443,(R Z7287 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z758,(R (R Z4989 u32 32) u96 96),Z758,Z758⟩,⟨Z1752,(R (R Z5650 u32 32) u96 96),Z1752,Z1752⟩,⟨Z2605,Z6536,Z2605,Z2605⟩,⟨Z3677,(R (R Z7761 u104 104) u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4028,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1054,(R Z5312 u127 127),Z1054,Z1054⟩,⟨(R Z1971 u104 104),(R (R Z5834 u117 117) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2950 121),Z6820,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4582,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),Z5471,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2214,Z6092,Z2214,Z2214⟩,⟨Z3231,Z7015,Z3231,Z3231⟩⟩,⟨⟨Z565,(R (R Z4836 u32 32) u96 96),Z565,Z565⟩,⟨Z1495,(R (R Z5602 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2407,Z6356,Z2407,Z2407⟩,⟨Z3505,(R Z7539 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),(R Z5041 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1788 u3 3),Z5691,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R Z2661 u116 116),Z6592,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3722,(R (R Z7801 u99 99) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4248,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,Z5361,Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R Z5867 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6863 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4666,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,(R (R Z5510 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2250,(R (R Z6152 u74 74) u104 104),Z2250,Z2250⟩,⟨Z3328,(R (R Z7088 u74 74) u99 99),Z3328,Z3328⟩⟩,⟨⟨Z618,Z4880,Z618,Z618⟩,⟨(R (R Z1579 u15 15) u23 23),(R (R Z5618 u32 32) u96 96),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨Z2459,Z6412,Z2459,Z2459⟩,⟨Z3575,(R Z7590 u99 99),Z3575,Z3575⟩⟩,⟨⟨(R u84 Z892 84),Z5220,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1830,Z5736,Z1830,Z1830⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6656 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3775,(R Z7842 u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4380,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1169 71),(R Z5407 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2097 57),Z5992,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3058 121),(R Z6890 u74 74),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z4732 u127 127),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1391,Z5545,Z1391,Z1391⟩,⟨Z2268,Z6224,Z2268,Z2268⟩,⟨Z3384,(R (R Z7161 u74 74) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z654,(R Z4951 u127 127),Z654,Z654⟩,⟨Z1712,(R (R (R Z5634 u32 32) u96 96) u117 117),Z1712,Z1712⟩,⟨(R u57 Z2515 57),(R Z6468 u99 99),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3641,Z7634,Z3641,Z3641⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z5245 u32 32) u96 96),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1873,Z5766,Z1873,Z1873⟩,⟨Z2842,(R Z6700 u108 108),Z2842,Z2842⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3881,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5291 u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1925,Z5805,Z1925,Z1925⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6775 u108 108),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z294,Z4474,Z294,Z294⟩,⟨Z1235,(R (R Z5438 u32 32) u96 96),Z1235,Z1235⟩,⟨(R Z2183 u108 108),Z6052,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3199 126),Z6961,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z553,Z4824,Z553,Z553⟩,⟨(R Z1443 u96 96),(R (R Z5590 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u126 Z2380 126),Z6300,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3456,Z7322,Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z783 u8 8) u15 15) u32 32),Z5005,(R (R (R Z783 u8 8) u15 15) u32 32),(R (R (R Z783 u8 8) u15 15) u32 32)⟩,⟨Z1756,Z5655,Z1756,Z1756⟩,⟨Z2611,(R Z6550 u104 104),Z2611,Z2611⟩,⟨Z3691,(R Z7771 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4060,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1074 u117 117),(R (R Z5340 u32 32) u96 96),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1975,Z5841,Z1975,Z1975⟩,⟨(R u121 Z2954 121),(R Z6844 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4604,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5483,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z6108 u74 74),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7037 u74 74),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z578,Z4842,Z578,Z578⟩,⟨Z1499,(R (R Z5606 u32 32) u96 96),Z1499,Z1499⟩,⟨(R Z2425 u15 15),(R Z6376 u99 99),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3546,Z7545,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z849 65),Z5048,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R Z5703 u117 117),Z1818,Z1818⟩,⟨(R Z2665 u99 99),(R Z6612 u104 104),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3732,(R (R Z7818 u99 99) u104 104),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4278,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1121,Z5379,Z1121,Z1121⟩,⟨(R (R Z2024 u99 99) u104 104),Z5956,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u57 Z3020 57),(R (R Z6867 u99 99) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z436 u74 74),Z4688,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1364,(R (R Z5514 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2254,(R Z6168 u74 74),Z2254,Z2254⟩,⟨Z3351,(R Z7097 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z4896,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R Z5622 u32 32) u96 96),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R u64 Z2471 64),Z6428,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3591,Z7594,Z3591,Z3591⟩⟩,⟨⟨(R u84 Z901 84),Z5226,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1834,Z5741,Z1834,Z1834⟩,⟨(R u126 Z2813 126),(R Z6668 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3782⟩⟩,⟨⟨⟨Z189,Z4416,Z189,Z189⟩,⟨(R u71 Z1175 71),Z5415,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),(R Z6004 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3077 64),(R (R Z6894 u74 74) u99 99),(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4749,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1397,Z5561,Z1397,Z1397⟩,⟨(R (R Z2316 u46 46) u61 61),Z6240,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3390,Z7192,Z3390,Z3390⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4966 u32 32) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1726,(R (R Z5638 u32 32) u96 96),Z1726,Z1726⟩,⟨(R u121 Z2542 121),Z6484,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,(R Z7656 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u84 Z947 84),Z5260,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1885,(R Z5773 u127 127),Z1885,Z1885⟩,⟨Z2858,(R Z6713 u74 74),Z2858,Z2858⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5302 u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5814,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6799 u99 99),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z298,Z4508,Z298,Z298⟩,⟨(R u57 Z1253 57),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2188 u74 74) u108 108),Z6066,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u126 Z3207 126),(R Z6980 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z557,(R (R Z4828 u32 32) u96 96),Z557,Z557⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5594 u32 32) u96 96) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z6316,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3471,(R Z7358 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z5014,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1760,Z5663,Z1760,Z1760⟩,⟨Z2620,(R Z6562 u116 116),Z2620,Z2620⟩,⟨Z3708,(R Z7779 u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4084,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1079,(R (R Z5344 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z5854,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2958 121),Z6850,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4630,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1336,(R Z5498 u127 127),Z1336,Z1336⟩,⟨(R Z2241 u99 99),(R Z6124 u74 74),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3318,(R Z7059 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4865,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨(R u126 Z1544 126),(R (R Z5610 u32 32) u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2432,Z6390,Z2432,Z2432⟩,⟨Z3563,Z7568,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z856 65),(R Z5056 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,(R Z5716 u127 127),Z1822,Z1822⟩,⟨Z2671,(R Z6632 u99 99),Z2671,Z2671⟩,⟨Z3738,(R (R (R Z7823 u99 99) u104 104) u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4320 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1126,Z5392,Z1126,Z1126⟩,⟨(R Z2053 u8 8),Z5964,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u57 Z3030 57),(R Z6878 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z456,Z4702,Z456,Z456⟩,⟨Z1373,(R (R Z5519 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2258,Z6188,Z2258,Z2258⟩,⟨Z3357,(R Z7139 u74 74),Z3357,Z3357⟩⟩,⟨⟨Z644,(R Z4903 u127 127),Z644,Z644⟩,⟨(R u1 Z1663 1),(R (R Z5626 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z6440,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3606,(R Z7612 u99 99),Z3606,Z3606⟩⟩,⟨⟨(R u84 Z905 84),(R (R Z5237 u32 32) u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1838,(R Z5748 u117 117),Z1838,Z1838⟩,⟨(R Z2821 u117 117),(R Z6680 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4432 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1204 u20 20) u23 23) u32 32),Z5422,(R (R (R Z1204 u20 20) u23 23) u32 32),(R (R (R Z1204 u20 20) u23 23) u32 32)⟩,⟨(R u121 Z2125 121),Z6020,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z3090 64),(R Z6898 u74 74),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4771 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1415 u20 20) u32 32),(R Z5571 u127 127),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2326,Z6256,Z2326,Z2326⟩,⟨Z3420,Z7232,Z3420,Z3420⟩⟩,⟨⟨Z692,(R (R Z4981 u32 32) u96 96),Z692,Z692⟩,⟨Z1738,(R (R (R Z5642 u32 32) u96 96) u127 127),Z1738,Z1738⟩,⟨Z2560,Z6496,Z2560,Z2560⟩,⟨Z3658,(R Z7672 u99 99),Z3658,Z3658⟩⟩,⟨⟨Z969,Z5268,Z969,Z969⟩,⟨(R Z1895 u5 5),Z5781,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6738 u74 74),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4010,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1046 u5 5) u23 23),(R Z5307 u117 117),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z1957,(R Z5828 u117 117),Z1957,Z1957⟩,⟨(R u57 Z2946 57),Z6809,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4536,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1270 121),Z5459,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z6080,Z2207,Z2207⟩,⟨(R u64 Z3217 64),Z7003,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨Z561,(R (R Z4832 u32 32) u96 96),Z561,Z561⟩,⟨Z1476,(R (R Z5598 u32 32) u96 96),Z1476,Z1476⟩,⟨(R u126 Z2394 126),Z6338,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3498,Z7413,Z3498,Z3498⟩⟩,⟨⟨Z811,(R Z5028 u127 127),Z811,Z811⟩,⟨Z1764,Z5673,Z1764,Z1764⟩,⟨Z2637,Z6580,Z2637,Z2637⟩,⟨Z3715,(R (R Z7789 u104 104) u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4204 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5348 u32 32) u96 96) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5862 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R Z6856 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4644,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1340 u74 74),(R Z5503 u117 117),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2246,(R Z6136 u74 74),Z2246,Z2246⟩,⟨Z3322,(R Z7073 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z4871,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨Z1553,(R (R Z5614 u32 32) u96 96),Z1553,Z1553⟩,⟨(R (R Z2451 u79 79) u127 127),Z6400,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3569,Z7577,Z3569,Z3569⟩⟩,⟨⟨(R Z885 u20 20),Z5201,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1826,Z5730,Z1826,Z1826⟩,⟨(R Z2691 u20 20),(R Z6644 u99 99),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3754,(R (R Z7830 u99 99) u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z4352,(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u71 Z1161 71),Z5398,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨(R u57 Z3034 57),(R Z6886 u74 74),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z462,(R Z4716 u117 117),Z462,Z462⟩,⟨Z1387,Z5534,Z1387,Z1387⟩,⟨Z2262,(R Z6208 u99 99),Z2262,Z2262⟩,⟨Z3375,(R (R Z7150 u74 74) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z650,(R Z4936 u127 127),Z650,Z650⟩,⟨(R u65 Z1694 65),(R (R Z5630 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z6452,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,⟨Z3620,Z7622,Z3620,Z3620⟩⟩,⟨⟨Z915,(R (R Z5241 u32 32) u96 96),Z915,Z915⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5755,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2830,(R Z6690 u108 108),Z2830,Z2830⟩,Z3801⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R Z4442 u32 32) u96 96),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u84 Z1209 84),(R Z5430 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2140,(R Z6030 u74 74),Z2140,Z2140⟩,⟨(R (R Z3119 u116 116) u128 128),Z6923,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4783 u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1424,(R Z5580 u127 127),Z1424,Z1424⟩,⟨Z2336,Z6272,Z2336,Z2336⟩,⟨Z3428,(R Z7261 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R Z701 u74 74),(R (R Z4985 u32 32) u96 96),(R Z701 u74 74),(R Z701 u74 74)⟩,⟨Z1743,(R (R (R Z5646 u32 32) u96 96) u127 127),Z1743,Z1743⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6516 u104 104),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3671,(R Z7744 u108 108),Z3671,Z3671⟩⟩,⟨⟨(R u84 Z1001 84),Z5280,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1902,(R Z5787 u127 127),Z1902,Z1902⟩,⟨(R u64 Z2886 64),Z6754,(R u64 Z2886 64),(R u64 Z2886 64)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1010 84),Z5287,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1922 u117 117),Z5797,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2897,Z6761,Z2897,Z2897⟩⟩,⟨⟨Z289,(R (R Z4462 u32 32) u96 96),Z289,Z289⟩,⟨Z1224,(R (R Z5435 u32 32) u96 96),Z1224,Z1224⟩,⟨(R Z2160 u58 58),Z6044,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6952 u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z550,(R (R Z4800 u32 32) u96 96),Z550,Z550⟩,⟨(R u84 Z1435 84),(R (R Z5587 u32 32) u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2346,(R Z6288 u116 116),Z2346,Z2346⟩,⟨Z3445,(R Z7292 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z779 u8 8) u15 15) u32 32),(R (R (R Z4990 u32 32) u96 96) u127 127),(R (R (R Z779 u8 8) u15 15) u32 32),(R (R (R Z779 u8 8) u15 15) u32 32)⟩,⟨Z1753,(R (R (R Z5651 u32 32) u96 96) u127 127),Z1753,Z1753⟩,⟨(R Z2607 u116 116),(R Z6542 u99 99),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3679,(R (R Z7764 u108 108) u116 116),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4040,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1070,(R (R Z5314 u32 32) u96 96),Z1070,Z1070⟩,⟨(R Z1972 u104 104),(R Z5836 u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2951 121),(R Z6822 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4584,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),Z5473,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2228,(R Z6094 u116 116),Z2228,Z2228⟩,⟨(R u64 (R u62 Z3265 62) 64),(R (R Z7020 u99 99) u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z566,(R (R (R Z4837 u32 32) u96 96) u127 127),Z566,Z566⟩,⟨Z1496,(R (R Z5603 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2413,Z6360,Z2413,Z2413⟩,⟨Z3519,(R Z7541 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z843 65),Z5045,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1789 u3 3),Z5696,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6596 u116 116),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3725,(R (R Z7808 u104 104) u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4272,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1110,(R Z5362 u127 127),Z1110,Z1110⟩,⟨(R u71 Z2018 71),(R Z5868 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6864 u99 99) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4668,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1351,(R (R Z5511 u32 32) u96 96),Z1351,Z1351⟩,⟨Z2251,(R Z6158 u74 74),Z2251,Z2251⟩,⟨Z3333,(R (R Z7090 u74 74) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z4881,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1590,(R (R Z5619 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2461,Z6416,Z2461,Z2461⟩,⟨Z3581,Z7591,Z3581,Z3581⟩⟩,⟨⟨(R u84 Z894 84),(R Z5221 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1831,(R Z5737 u127 127),Z1831,Z1831⟩,⟨(R Z2745 u61 61),(R Z6660 u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3776,(R (R (R Z7844 u104 104) u108 108) u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4392,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u71 Z1171 71),(R Z5408 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),Z5994,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3059 121),(R Z6891 u74 74),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z4734,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1392,Z5551,Z1392,Z1392⟩,⟨Z2295,(R Z6228 u116 116),Z2295,Z2295⟩,⟨Z3385,(R (R (R Z7163 u74 74) u104 104) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z657,(R (R Z4953 u32 32) u96 96),Z657,Z657⟩,⟨Z1715,(R (R Z5635 u32 32) u96 96),Z1715,Z1715⟩,⟨(R u57 Z2518 57),Z6472,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,(R Z7648 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z5246 u32 32) u96 96) u127 127),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1876,(R Z5767 u127 127),Z1876,Z1876⟩,⟨(R Z2849 u23 23),(R Z6704 u116 116),(R Z2849 u23 23),(R Z2849 u23 23)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3976,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5296,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1928,Z5809,Z1928,Z1928⟩,⟨(R (R Z2926 u116 116) u128 128),Z6783,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z295,Z4478,Z295,Z295⟩,⟨(R u57 Z1239 57),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2185 u74 74) u108 108),Z6056,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u126 Z3204 126),(R Z6975 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z554,(R Z4825 u127 127),Z554,Z554⟩,⟨Z1447,(R (R Z5591 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u126 Z2382 126),Z6304,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3458,(R Z7325 u99 99),Z3458,Z3458⟩⟩,⟨⟨Z797,Z5007,Z797,Z797⟩,⟨Z1757,Z5658,Z1757,Z1757⟩,⟨(R Z2612 u116 116),(R Z6552 u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3692,(R Z7772 u108 108),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z35,Z4062,Z35,Z35⟩,⟨(R Z1075 u117 117),(R (R Z5341 u32 32) u96 96),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1976 u104 104),(R Z5842 u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2955 121),(R Z6846 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4612,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5485,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2238 u108 108),(R Z6112 u74 74),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7038 u74 74),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z580,(R Z4848 u127 127),Z580,Z580⟩,⟨(R u126 Z1533 126),(R (R (R Z5607 u32 32) u96 96) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2426 u15 15),Z6380,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3547,(R (R Z7548 u99 99) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z851 65),(R Z5050 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1819,(R Z5707 u127 127),Z1819,Z1819⟩,⟨Z2667,Z6620,Z2667,Z2667⟩,⟨Z3733,(R Z7820 u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4290,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1123,Z5380,Z1123,Z1123⟩,⟨Z2044,(R Z5958 u74 74),Z2044,Z2044⟩,⟨(R u57 Z3021 57),(R Z6868 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z450,(R Z4692 u127 127),Z450,Z450⟩,⟨Z1365,(R (R Z5516 u32 32) u96 96),Z1365,Z1365⟩,⟨Z2255,Z6172,Z2255,Z2255⟩,⟨Z3352,(R (R Z7133 u74 74) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z631,(R Z4899 u117 117),Z631,Z631⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R Z5623 u32 32) u96 96),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2472,(R Z6430 u104 104),Z2472,Z2472⟩,⟨Z3593,(R Z7595 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u84 Z902 84),Z5227,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1835,(R Z5742 u127 127),Z1835,Z1835⟩,⟨(R u126 Z2815 126),Z6672,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4420 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1177,(R Z5416 u127 127),Z1177,Z1177⟩,⟨(R u121 Z2119 121),Z6008,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3078 64),(R Z6895 u74 74),(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z522,(R Z4750 u127 127),Z522,Z522⟩,⟨Z1398,(R Z5562 u117 117),Z1398,Z1398⟩,⟨(R (R Z2318 u46 46) u61 61),Z6244,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3412,(R Z7198 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4968,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1729,(R (R (R Z5639 u32 32) u96 96) u117 117),Z1729,Z1729⟩,⟨(R u121 Z2547 121),(R Z6486 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,Z7659,Z3649,Z3649⟩⟩,⟨⟨(R u84 Z948 84),Z5261,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1888,Z5774,Z1888,Z1888⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6724 u99 99),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4000 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5303 u117 117),Z1023,Z1023⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5815 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R Z6802 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),Z4520,(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23)⟩,⟨(R u57 Z1254 57),Z5455,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2189,Z6068,Z2189,Z2189⟩,⟨(R u126 Z3208 126),(R Z6997 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z558,(R (R Z4829 u32 32) u96 96),Z558,Z558⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5595 u32 32) u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2390 126),(R Z6324 u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3472,Z7364,Z3472,Z3472⟩⟩,⟨⟨(R Z806 u79 79),Z5018,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1761,Z5665,Z1761,Z1761⟩,⟨Z2623,Z6568,Z2623,Z2623⟩,⟨Z3710,(R (R Z7780 u99 99) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4100,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,(R (R Z5345 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z5855,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2959 121),(R Z6851 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4632,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1337 u74 74),(R Z5499 u117 117),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2243,(R Z6126 u74 74),Z2243,Z2243⟩,⟨Z3319,(R (R Z7064 u74 74) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z4866,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨(R u126 Z1545 126),(R (R Z5611 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2438,Z6392,Z2438,Z2438⟩,⟨Z3564,(R Z7571 u99 99),Z3564,Z3564⟩⟩,⟨⟨Z859,Z5193,Z859,Z859⟩,⟨Z1823,Z5717,Z1823,Z1823⟩,⟨Z2674,(R (R Z6634 u99 99) u104 104),Z2674,Z2674⟩,⟨Z3739,(R (R (R Z7825 u99 99) u104 104) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z141,Z4328,Z141,Z141⟩,⟨Z1127,Z5395,Z1127,Z1127⟩,⟨(R Z2054 u8 8),Z5968,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u57 Z3031 57),(R (R Z6879 u108 108) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z459,Z4704,Z459,Z459⟩,⟨Z1375,(R (R (R Z5520 u32 32) u96 96) u127 127),Z1375,Z1375⟩,⟨Z2259,Z6192,Z2259,Z2259⟩,⟨Z3359,(R Z7146 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R Z646 u79 79),Z4921,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u1 Z1666 1),(R (R Z5627 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6442 u116 116),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3610,(R Z7615 u99 99),Z3610,Z3610⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z5238 u32 32) u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1842,(R (R Z5749 u117 117) u127 127),Z1842,Z1842⟩,⟨Z2825,(R (R Z6682 u104 104) u116 116),Z2825,Z2825⟩,Z3792⟩⟩,⟨⟨⟨Z247,(R (R Z4434 u32 32) u96 96),Z247,Z247⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z5423,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R u121 Z2126 121),(R Z6022 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3091,(R (R Z6899 u74 74) u116 116),Z3091,Z3091⟩⟩,⟨⟨(R Z541 u79 79),Z4774,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1419 u20 20) u32 32),Z5575,(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2330,Z6260,Z2330,Z2330⟩,⟨Z3422,Z7248,Z3422,Z3422⟩⟩,⟨⟨Z693,(R (R Z4982 u32 32) u96 96),Z693,Z693⟩,⟨Z1739,(R (R (R Z5643 u32 32) u96 96) u117 117),Z1739,Z1739⟩,⟨Z2563,Z6500,Z2563,Z2563⟩,⟨Z3661,(R Z7701 u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u84 Z997 84),Z5271,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1897 u5 5),(R Z5784 u117 117),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2878,(R (R Z6744 u74 74) u108 108),Z2878,Z2878⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4012,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1047 u5 5) u23 23),(R Z5308 u117 117),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z1959,Z5829,Z1959,Z1959⟩,⟨(R u57 Z2947 57),(R Z6811 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4544,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1271 121),(R Z5460 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,(R Z6082 u104 104),Z2210,Z2210⟩,⟨(R u64 Z3219 64),(R Z7005 u108 108),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z562,(R (R Z4833 u32 32) u96 96),Z562,Z562⟩,⟨Z1479,(R (R Z5599 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2401,Z6340,Z2401,Z2401⟩,⟨Z3500,(R Z7483 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z814 1),Z5034,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,Z5678,Z1773,Z1773⟩,⟨Z2652,(R Z6582 u104 104),Z2652,Z2652⟩,⟨Z3716,(R Z7791 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4220,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,(R (R Z5349 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z5863 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),(R Z6858 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4646 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R (R Z5505 u117 117) u127 127),Z1341,Z1341⟩,⟨Z2247,(R (R Z6144 u74 74) u99 99),Z2247,Z2247⟩,⟨Z3325,(R (R Z7078 u74 74) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z599,Z4873,Z599,Z599⟩,⟨Z1566,(R (R Z5615 u32 32) u96 96),Z1566,Z1566⟩,⟨(R (R Z2452 u79 79) u127 127),Z6404,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3570,Z7578,Z3570,Z3570⟩⟩,⟨⟨(R Z887 u20 20),(R Z5207 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1827,(R Z5731 u127 127),Z1827,Z1827⟩,⟨Z2735,(R (R Z6646 u99 99) u116 116),Z2735,Z2735⟩,⟨Z3756,(R Z7831 u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z4356 u117 117),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u71 Z1163 71),Z5401,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z5980,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),(R Z6887 u74 74),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z464,(R (R Z4720 u117 117) u127 127),Z464,Z464⟩,⟨Z1388,Z5537,Z1388,Z1388⟩,⟨Z2263,Z6212,Z2263,Z2263⟩,⟨Z3378,(R (R (R Z7156 u74 74) u99 99) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4939 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1695 65),(R (R (R Z5631 u32 32) u96 96) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,Z6456,Z2507,Z2507⟩,⟨Z3632,(R Z7627 u108 108),Z3632,Z3632⟩⟩,⟨⟨Z917,(R (R Z5242 u32 32) u96 96),Z917,Z917⟩,⟨(R (R (R (R Z1869 u99 99) u104 104) u108 108) u116 116),Z5758,(R (R (R (R Z1869 u99 99) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u99 99) u104 104) u108 108) u116 116)⟩,⟨Z2836,(R Z6692 u108 108),Z2836,Z2836⟩,Z3803⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z4448 u32 32) u96 96),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1212,(R (R Z5431 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2145,(R Z6032 u74 74),Z2145,Z2145⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6928 u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z546,(R (R Z4786 u32 32) u96 96),Z546,Z546⟩,⟨(R u84 Z1428 84),(R Z5581 u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2339,(R Z6276 u104 104),Z2339,Z2339⟩,⟨Z3430,Z7262,Z3430,Z3430⟩⟩,⟨⟨Z702,(R (R Z4986 u32 32) u96 96),Z702,Z702⟩,⟨Z1746,(R (R (R Z5647 u32 32) u96 96) u117 117),Z1746,Z1746⟩,⟨(R (R Z2585 u54 54) u58 58),Z6524,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3672,(R (R Z7752 u99 99) u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u84 Z1002 84),(R Z5281 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1918 u117 117),(R Z5788 u127 127),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u64 Z2887 64),Z6755,(R u64 Z2887 64),(R u64 Z2887 64)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31318 ok31318)
