import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s21236 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130512369127571492) (lf 155653) (lf 155653)) (node (lf 11745452199) (lf 855766398478565398) (lf 11745452199) (lf 11745452199)) (lf 15101305051) (lf 3506553)) (node (node (lf 3288473613) (lf 1130511271360757822) (lf 3288473613) (lf 3288473613)) (node (lf 1581245) (lf 8191291225207982391364) (lf 1581245) (lf 1581245)) (lf 1908841) (lf 8486484158687564480566)) (node (node (lf 50031738707987) (lf 8559964864919107715080) (lf 50031738707987) (lf 50031738707987)) (lf 44535120453701) (lf 206716307161176) (lf 126458467762266)) (node (node (lf 12013887651) (lf 675621310113693716) (lf 12013887651) (lf 12013887651)) (lf 14027448519) (lf 3211559) (lf 1130496974890811412))) (node (node (node (lf 1409392645) (lf 1103490771497566246) (lf 1409392645) (lf 1409392645)) (node (lf 417811) (lf 96762929217568) (lf 417811) (lf 417811)) (lf 15101321375) (lf 9150404801462079504412)) (node (node (lf 1812127763) (lf 1103512763743715396) (lf 1812127763) (lf 1812127763)) (lf 864796144299327662) (lf 16040902862) (lf 116560715481146)) (node (node (lf 1279038238836817932) (lf 891813890416492552) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 57730333810761) (lf 1810621) (lf 1103473177297993736)) (node (node (lf 1035927981531652258) (lf 882786895388737556) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 15101206673) (lf 3408183) (lf 134702523662358))) (node (node (node (lf 73733) (lf 1130514568553513002) (lf 73733) (lf 73733)) (node (lf 101717107957927) (lf 130849266401312) (lf 101717107957927) (lf 101717107957927)) (lf 140752589668560) (lf 109961632350236)) (node (node (lf 117108525670533) (lf 1130525566220091472) (lf 117108525670533) (lf 117108525670533)) (lf 1597507) (lf 679987) (lf 109964048269376)) (node (node (lf 6375596055) (lf 5682263784414951669772) (lf 6375596055) (lf 6375596055)) (lf 8560226109437932765320) (lf 3318163) (lf 1130517864806744072)) (node (node (lf 1342104577880973346) (lf 7010510426915794632724) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 1531272257522401300) (lf 3227973) (lf 1130496975293464602))) (node (node (node (lf 1155205) (lf 1130531061630828592) (lf 1155205) (lf 1155205)) (node (lf 16644513974) (lf 1071957877524906022) (lf 16644513974) (lf 16644513974)) (lf 135805324288199) (lf 8264979114614571089974)) (node (node (lf 5972877333) (lf 5534689829625983565832) (lf 5972877333) (lf 5972877333)) (lf 14295802051) (lf 9224480056518695862450) (lf 1638472)) (node (node (lf 6509830161) (lf 675616915825278988) (lf 6509830161) (lf 6509830161)) (lf 114362766885004) (lf 3162391) (lf 1130496974353940492)) (node (node (lf 103365905514636) (lf 7674737328758622568468) (lf 103365905514636) (lf 103365905514636)) (lf 5973385289) (lf 3539285) (lf 16845832224)))) (node (node (node (node (lf 548899) (lf 134701180977188) (lf 548899) (lf 548899)) (node (lf 16040452263) (lf 882790193923620890) (lf 16040452263) (lf 16040452263)) (lf 1843421) (lf 3416479)) (node (node (lf 5435957257) (lf 1130517868430622782) (lf 5435957257) (lf 5435957257)) (node (lf 35738356244535) (lf 936857580050448454) (lf 35738356244535) (lf 35738356244535)) (lf 991337) (lf 126456051843126)) (node (node (lf 10404369013426501148690) (lf 747672307484590088) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 48933703852103) (lf 1153058410315284664) (lf 136354877866086)) (node (node (lf 3691307043) (lf 6051225691885624573972) (lf 3691307043) (lf 3691307043)) (lf 14966972619) (lf 3326247) (lf 1130507970007253012))) (node (node (node (lf 4630814725) (lf 1130517866820010022) (lf 4630814725) (lf 4630814725)) (node (lf 12282388627) (lf 114361557975072) (lf 12282388627) (lf 12282388627)) (lf 53332690018385) (lf 8043618171436002656284)) (node (node (lf 14161191059) (lf 1130517868967493702) (lf 14161191059) (lf 14161191059)) (lf 860289795624386718) (lf 131407076245678) (lf 8486484160886587736122)) (node (node (lf 990895282651873420) (lf 855758701897170952) (lf 990895282651873420) (lf 990895282651873420)) (lf 114912455614661) (lf 210014640652350) (lf 1103478674856214536)) (node (node (lf 3288653833) (lf 81369766297620) (lf 3288653833) (lf 3288653833)) (lf 1745107) (lf 3440955) (lf 1130512368188047382))) (node (node (node (lf 9664798852) (lf 1130534359763107882) (lf 9664798852) (lf 9664798852)) (node (lf 101717107859607) (lf 101166076330020) (lf 101717107859607) (lf 101717107859607)) (lf 126459072495778) (lf 9150539909450900865052)) (node (node (lf 116558232961156) (lf 1130534362313244752) (lf 116558232961156) (lf 116558232961156)) (lf 13356277955) (lf 2007267) (lf 119859653066816)) (node (node (lf 14966579355) (lf 6272559594774731063308) (lf 14966579355) (lf 14966579355)) (lf 1486237360290619458) (lf 3514795) (lf 1103509461182251016)) (node (node (lf 12685025451) (lf 747678907909849108) (lf 12685025451) (lf 12685025451)) (lf 14161600663) (lf 3260743) (lf 1130517866014703642))) (node (node (node (lf 647215) (lf 138001461477438) (lf 647215) (lf 647215)) (node (lf 1414164371814629418) (lf 891820490707484740) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 131407143526567) (lf 9150422830154240180278)) (node (node (lf 2214764553) (lf 6124985639985762959368) (lf 2214764553) (lf 2214764553)) (lf 1630279) (lf 8121147447) (lf 119860995244116)) (node (node (lf 1335331) (lf 7305604284502109274124) (lf 1335331) (lf 1335331)) (lf 1695823) (lf 3424537) (lf 1130512367516958732)) (node (node (lf 4228259887) (lf 8191291198819703324692) (lf 4228259887) (lf 4228259887)) (lf 8120901705) (lf 3318163) (lf 138002265882656)))) (node (node (node (node (lf 1597573) (lf 1130534359360454692) (lf 1597573) (lf 1597573)) (node (lf 532529) (lf 828753601236353050) (lf 532529) (lf 532529)) (lf 1810589) (lf 3441023)) (node (node (lf 9731940489) (lf 1130534361105285182) (lf 9731940489) (lf 9731940489)) (lf 4362592287) (lf 16644907238) (lf 8043645209526441345082)) (node (node (lf 981886983818403986) (lf 74772696530952) (lf 981886983818403986) (lf 981886983818403986)) (lf 48933166964745) (lf 2105595) (lf 1103463281693196296)) (node (node (lf 6912663591) (lf 7674539170375017906196) (lf 6912663591) (lf 6912663591)) (lf 16040845519) (lf 3309867) (lf 1130534358286712852))) (node (node (node (lf 13221568645) (lf 1130531060959739942) (lf 13221568645) (lf 13221568645)) (node (lf 20669939748) (lf 936856480001851424) (lf 20669939748) (lf 20669939748)) (lf 1585320401457315872) (lf 9150422815860589019164)) (node (node (lf 14161240211) (lf 1130531063107223622) (lf 14161240211) (lf 14161240211)) (lf 175926223028256) (lf 7449944113) (lf 123157785346106)) (node (node (lf 2214846491) (lf 8560172030501967134728) (lf 2214846491) (lf 2214846491)) (lf 114912455614601) (lf 17249018049) (lf 1103486371437723656)) (node (node (lf 7046832165) (lf 6493992585651732906004) (lf 7046832165) (lf 7046832165)) (lf 1794259) (lf 3277119) (lf 137998776336406))) (node (node (node (lf 13422952585) (lf 1130512369932877872) (lf 13422952585) (lf 13422952585)) (node (lf 9076653869361651925158) (lf 855785095410728998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 57731273252903) (lf 123155772080156)) (node (node (lf 3691241495) (lf 138004682096728) (lf 3691241495) (lf 3691241495)) (lf 13624729795) (lf 2023651) (lf 136352327729216)) (node (node (lf 999903581552459926) (lf 7231790286609372577804) (lf 999903581552459926) (lf 999903581552459926)) (lf 14698537163) (lf 3244301) (lf 1103463281961631756)) (node (node (lf 12684976269) (lf 792714904183635988) (lf 12684976269) (lf 12684976269)) (lf 122059885166742) (lf 3244363) (lf 134701180551200))) (node (node (node (lf 1695889) (lf 138002266783818) (lf 1695889) (lf 1695889)) (node (lf 105015911211163) (lf 108863999901766) (lf 105015911211163) (lf 105015911211163)) (lf 131407143297191) (lf 105565330604086)) (node (node (lf 1261056276323024916) (lf 7231790284410349322248) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 1468229558850871362) (lf 2040055) (lf 9150593983432754987092)) (node (node (lf 2886000675) (lf 747674506507845644) (lf 2886000675) (lf 2886000675)) (lf 7449747535) (lf 3195163) (lf 1103512759985618956)) (node (node (lf 7449468971) (lf 101165136347158) (lf 7449468971) (lf 7449468971)) (lf 1558297154224275530) (lf 3285391) (lf 134705744511008)))) (node (node (node (node (lf 106663500726404) (lf 138001058676774) (lf 106663500726404) (lf 106663500726404)) (node (lf 1466419) (lf 101166210138144) (lf 1466419) (lf 1466419)) (lf 6376087631) (lf 7822239228152575868956)) (node (node (lf 14026940553) (lf 134703328460868) (lf 14026940553) (lf 14026940553)) (lf 106115691372703) (lf 909415) (lf 9150449853951027707962)) (node (node (lf 18143888236557) (lf 828759097586614280) (lf 18143888236557) (lf 18143888236557)) (lf 44535120437257) (lf 2105565) (lf 134699301470216)) (node (node (lf 100067236438178) (lf 765693303332274196) (lf 100067236438178) (lf 100067236438178)) (lf 53331750363153) (lf 3473717) (lf 1130493676490096662))) (node (node (node (lf 13221666949) (lf 138001058709546) (lf 13221666949) (lf 13221666949)) (node (lf 34638307581975) (lf 108857557303328) (lf 34638307581975) (lf 34638307581975)) (lf 1153045214564942032) (lf 105563585773596)) (node (node (lf 5704491029) (lf 138002265997386) (lf 5704491029) (lf 5704491029)) (lf 1153027620231151800) (lf 7047094321) (lf 136351925076026)) (node (node (lf 2080595991) (lf 936823495189987336) (lf 2080595991) (lf 2080595991)) (lf 128106595131529) (lf 3219847) (lf 1130512367248523272)) (node (node (lf 32438747488291) (lf 738671708655091732) (lf 32438747488291) (lf 32438747488291)) (lf 1744981) (lf 3506497) (lf 1130534358420930582))) (node (node (node (lf 1206980094371930116) (lf 134701986283568) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 9076653868811560468630) (lf 936849888703545382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 128108608643239) (lf 126454307012636)) (node (node (lf 12282224791) (lf 5460866824533992112136) (lf 12282224791) (lf 12282224791)) (lf 15235375299) (lf 2056403) (lf 119860189937736)) (node (node (lf 4362346525) (lf 666609716570521612) (lf 4362346525) (lf 4362346525)) (lf 14027415693) (lf 3244303) (lf 137998104789004)) (node (node (lf 103365905563812) (lf 855765298966937620) (lf 103365905563812) (lf 103365905563812)) (lf 1108007568218308758) (lf 3244369) (lf 138000118136864))) (node (node (node (lf 113261375897744) (lf 16845832280) (lf 113261375897744) (lf 113261375897744)) (node (lf 9224218816401005428890) (lf 7674737355146901635140) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 8781695141208057757862) (lf 116560447045686)) (node (node (lf 32437539397651) (lf 675614713043927048) (lf 32437539397651) (lf 32437539397651)) (lf 15503777987) (lf 2023607) (lf 123159932829786)) (node (node (lf 15235063971) (lf 936825693675978764) (lf 15235063971) (lf 15235063971)) (lf 6375989319) (lf 3440925) (lf 1130488178797658132)) (node (node (lf 11879702699) (lf 855785094336987158) (lf 11879702699) (lf 11879702699)) (lf 122610245001371) (lf 3375481) (lf 1103478676735262756))))) (node (node (node (node (node (lf 548869) (lf 1130514568150859812) (lf 548869) (lf 548869)) (node (lf 12819226795) (lf 1044917583902081046) (lf 12819226795) (lf 12819226795)) (lf 14832853205) (lf 3539321)) (node (node (lf 5435957261) (lf 1130512370872401982) (lf 5435957261) (lf 5435957261)) (node (lf 12953559197) (lf 8560226106682844512324) (lf 12953559197) (lf 12953559197)) (lf 7047274569) (lf 119858981978166)) (node (node (lf 10404224882845128286226) (lf 693629111553441800) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 48933166964805) (lf 206716307046488) (lf 126458870415456)) (node (node (lf 15235113123) (lf 828744804740546580) (lf 15235113123) (lf 15235113123)) (lf 14966989007) (lf 3227943) (lf 1103478675661520916))) (node (node (node (lf 2483134469) (lf 1130512369261789222) (lf 2483134469) (lf 2483134469)) (node (lf 3959873587) (lf 104465953177632) (lf 3959873587) (lf 3959873587)) (lf 14967070927) (lf 7084387479601361141788)) (node (node (lf 10134659219) (lf 1130534361507938372) (lf 10134659219) (lf 10134659219)) (lf 864796144299327646) (lf 16040902830) (lf 9150539925943575281722)) (node (node (lf 1279039888305586188) (lf 936849886690279432) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 48933703852041) (lf 1153058959936684220) (lf 1130494775062216712)) (node (node (lf 3288653861) (lf 891794094777696276) (lf 3288653861) (lf 3288653861)) (lf 1008921229322158224) (lf 3424567) (lf 138001058545686))) (node (node (node (lf 139273) (lf 1130517867088445482) (lf 139273) (lf 139273)) (node (lf 101717107957911) (lf 828753601907441700) (lf 101717107957911) (lf 101717107957911)) (lf 140752589652176) (lf 8043735265026314502172)) (node (node (lf 85771907383428) (lf 1103509466014089296) (lf 85771907383428) (lf 85771907383428)) (lf 4765294659) (lf 1666396739890462770) (lf 116561118134336)) (node (node (lf 6375858207) (lf 666609712812425228) (lf 6375858207) (lf 6375858207)) (lf 1044945627757707400) (lf 3350935) (lf 134699301928968)) (node (node (lf 12550758563) (lf 7231871355800711905300) (lf 12550758563) (lf 12550758563)) (lf 1098999269653364932) (lf 3162439) (lf 1130500273828397082))) (node (node (node (lf 1286285) (lf 1103512762401538096) (lf 1286285) (lf 1286285)) (node (lf 16644571321) (lf 101166881636400) (lf 16644571321) (lf 16644571321)) (lf 135805324288167) (lf 102266795671606)) (node (node (lf 2214780937) (lf 5682263782215928414216) (lf 2214780937) (lf 2214780937)) (lf 14295834821) (lf 2040053) (lf 136352864600136)) (node (node (lf 6510092321) (lf 6051225687487578062860) (lf 6510092321) (lf 6510092321)) (lf 120960239353996) (lf 3227927) (lf 1130500272888872972)) (node (node (lf 1433647) (lf 891794095985967124) (lf 1433647) (lf 1433647)) (lf 8120901717) (lf 3440987) (lf 138001460477984)))) (node (node (node (node (lf 1161964990027153412) (lf 1130525563267301412) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 16040583343) (lf 891797393312579610) (lf 16040583343) (lf 16040583343)) (lf 15101304989) (lf 3359103)) (node (node (lf 3288604689) (lf 138001460691006) (lf 3288604689) (lf 3288604689)) (node (lf 4362592315) (lf 1044943972181147718) (lf 4362592315) (lf 4362592315)) (lf 860233) (lf 1490998)) (node (node (lf 837756402579759250) (lf 101164196823048) (lf 837756402579759250) (lf 837756402579759250)) (lf 57729796874311) (lf 1121531563521933496) (lf 2031736)) (node (node (lf 6912532515) (lf 6125012668180596998164) (lf 6912532515) (lf 6912532515)) (lf 16040714443) (lf 3195179) (lf 137998642118676))) (node (node (node (lf 9463472261) (lf 137999850078246) (lf 9463472261) (lf 9463472261)) (node (lf 12550824099) (lf 12348751904) (lf 12550824099) (lf 12550824099)) (lf 53332690018337) (lf 8264979100320919928860)) (node (node (lf 10403111059) (lf 138001997561926) (lf 10403111059) (lf 10403111059)) (lf 1581121) (lf 131407076245678) (lf 119859250413626)) (node (node (lf 8117414155484147122316) (lf 7305793433487435923464) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 128106595147973) (lf 210014640521278) (lf 1130500272620437512)) (node (node (lf 7046832167) (lf 999880487445200916) (lf 7046832167) (lf 7046832167)) (lf 14698586323) (lf 3506491) (lf 1130514567211335702))) (node (node (node (lf 109960827576452) (lf 134702523875376) (lf 109960827576452) (lf 109960827576452)) (node (lf 105015642742935) (lf 1044936279626416164) (lf 105015642742935) (lf 105015642742935)) (lf 1892455) (lf 8265123215508996046876)) (node (node (lf 954848892909928580) (lf 138003608223832) (lf 954848892909928580) (lf 954848892909928580)) (lf 13624713411) (lf 2007251) (lf 123158187999296)) (node (node (lf 12819095703) (lf 6493920523659648335884) (lf 12819095703) (lf 12819095703)) (lf 181424653688898) (lf 3383707) (lf 1130531058946473992)) (node (node (lf 11879669901) (lf 765693306419363860) (lf 11879669901) (lf 11879669901)) (lf 16577716423) (lf 3293511) (lf 137999044771866))) (node (node (node (lf 1216014783430770704) (lf 134703329247300) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1414164371814629402) (lf 936856486981271620) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 127008828350631) (lf 7822284278442500816950)) (node (node (lf 5972959253) (lf 6493920521460625080328) (lf 5972959253) (lf 5972959253)) (lf 1468216364308684866) (lf 974951) (lf 9150566961834990714964)) (node (node (lf 2617548835) (lf 7674539165976971395084) (lf 2617548835) (lf 2617548835)) (lf 5436465227) (lf 3490073) (lf 1130514566540247052)) (node (node (lf 7449485359) (lf 999880487445659668) (lf 7449485359) (lf 7449485359)) (lf 1794139) (lf 3408225) (lf 138002668584992)))) (node (node (node (node (lf 1335443) (lf 1130496976098770982) (lf 1335443) (lf 1335443)) (node (lf 12953460911) (lf 747687700647411744) (lf 12953460911) (lf 12953460911)) (lf 1826911) (lf 3473791)) (node (node (lf 11879456909) (lf 1103490773510832196) (lf 11879456909) (lf 11879456909)) (lf 4228341815) (lf 15638249672) (lf 8265006138411358617658)) (node (node (lf 981886983952621714) (lf 1044909887320227848) (lf 981886983952621714) (lf 981886983952621714)) (lf 57729259986953) (lf 2056413) (lf 1130484879457419272)) (node (node (lf 10847144912193109418018) (lf 693635712381304852) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 8781650092566125297862) (lf 3375413) (lf 1130488178931875862))) (node (node (node (lf 10000375941) (lf 1103512761730449446) (lf 10000375941) (lf 10000375941)) (node (lf 20669939732) (lf 107758045659168) (lf 20669939732) (lf 20669939732)) (lf 1585320401054597152) (lf 7379562406379015110684)) (node (node (lf 7748434236364146507923) (lf 1103512763877933126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 175926222913568) (lf 7449747505) (lf 9150593969139103825978)) (node (node (lf 2214846487) (lf 7674737322161552801800) (lf 2214846487) (lf 2214846487)) (lf 128106595147913) (lf 17248821441) (lf 1130507969201946632)) (node (node (lf 7046733833) (lf 7010501419716539875348) (lf 7046733833) (lf 7046733833)) (lf 1728707) (lf 3350935) (lf 1130525562327777302))) (node (node (node (lf 109960827576452) (lf 1130514568956166192) (lf 109960827576452) (lf 109960827576452)) (node (lf 9076653869361651925142) (lf 882806693175001126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 61029808136231) (lf 126454307012636)) (node (node (lf 1252030385236402194) (lf 1130534363252768862) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 14161600707) (lf 2023635) (lf 8265096218100487585864)) (node (node (lf 4362346527) (lf 7305577262904345001996) (lf 4362346527) (lf 4362346527)) (lf 14698504387) (lf 3326221) (lf 1130484879725854732)) (node (node (lf 11879620749) (lf 891813891221798932) (lf 11879620749) (lf 11879620749)) (lf 135254830104726) (lf 3342667) (lf 137999715434528))) (node (node (node (lf 1433759) (lf 134704134553680) (lf 1433759) (lf 1433759)) (node (lf 9224227824150620029098) (lf 114361558040656) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 135805189808295) (lf 9150449851752004452406)) (node (node (lf 1261056276323008520) (lf 7305577260705321746440) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 13490512067) (lf 16712130743) (lf 126458065109076)) (node (node (lf 11208532131) (lf 101164465258508) (lf 11208532131) (lf 11208532131)) (lf 5302214727) (lf 3244315) (lf 1130534357749841932)) (node (node (lf 4228243495) (lf 82469277925398) (lf 4228243495) (lf 4228243495)) (lf 1558297154224275482) (lf 3457393) (lf 138004682096672)))) (node (node (node (node (lf 872488965) (lf 1130507971215212582) (lf 872488965) (lf 872488965)) (node (lf 450611) (lf 91265370996768) (lf 450611) (lf 450611)) (lf 12913153249393756454942) (lf 100066027552796)) (node (node (lf 14027202705) (lf 138001863344196) (lf 14027202705) (lf 14027202705)) (lf 105015911309487) (lf 909391) (lf 8043681238323460374586)) (node (node (lf 15944730714125) (lf 792708307113869320) (lf 15944730714125) (lf 15944730714125)) (lf 57730333745221) (lf 2105533) (lf 137997836353544)) (node (node (lf 126455515504802) (lf 792714901499150356) (lf 126455515504802) (lf 126455515504802)) (lf 12396644407632502259728) (lf 3506485) (lf 1130494776001740822))) (node (node (node (lf 13221798021) (lf 1130507971483648042) (lf 13221798021) (lf 13221798021)) (node (lf 11437512784544503578662) (lf 111056580591648) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 123709958095056) (lf 105563585773596)) (node (node (lf 696341) (lf 1130525565817438282) (lf 696341) (lf 696341)) (lf 1153027620231151792) (lf 1657385142991847472) (lf 126456320278586)) (node (node (lf 4228112411) (lf 8560226073697495678984) (lf 4228112411) (lf 4228112411)) (lf 128107132035209) (lf 3227907) (lf 1103492968507588616)) (node (node (lf 1342104577880973346) (lf 6272640663966070390804) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 48933972254741) (lf 3522881) (lf 137999044313114))) (node (node (node (lf 147335631970308) (lf 138000521166896) (lf 147335631970308) (lf 147335631970308)) (node (lf 136902151184567) (lf 101166210547750) (lf 136902151184567) (lf 136902151184567)) (lf 135805726957799) (lf 7379535399074901999670)) (node (node (lf 100066162565266) (lf 5682227753418909384712) (lf 100066162565266) (lf 100066162565266)) (lf 1613893) (lf 2056371) (lf 119860189937736)) (node (node (lf 6509830173) (lf 8191020978444014092300) (lf 6509830173) (lf 6509830173)) (lf 13624713357) (lf 3260687) (lf 1130493675819008012)) (node (node (lf 96768433094796) (lf 7305793440084505690132) (lf 96768433094796) (lf 96768433094796)) (lf 53332287332425) (lf 3391829) (lf 134701985955872))) (node (node (node (lf 1187857) (lf 138003608961118) (lf 1187857) (lf 1187857)) (node (lf 12953559227) (lf 891820484265033796) (lf 12953559227) (lf 12953559227)) (lf 9076843046387410583718) (lf 116560447045686)) (node (node (lf 50029725442067) (lf 6493929528659879837704) (lf 50029725442067) (lf 50029725442067)) (lf 15503843527) (lf 2039929) (lf 123159932829786)) (node (node (lf 11476983971) (lf 76971719786508) (lf 11476983971) (lf 11476983971)) (lf 7449731143) (lf 3490077) (lf 137998641659924)) (node (node (lf 11879702695) (lf 936849887629803542) (lf 11879702695) (lf 11879702695)) (lf 9224371956933029675210) (lf 3408249) (lf 1130500274499485732))))) (node (node (node (node (node (lf 286739) (lf 1103496268921569316) (lf 286739) (lf 286739)) (node (lf 16040452267) (lf 738675003700281370) (lf 16040452267) (lf 16040452267)) (lf 1810651) (lf 3187075)) (node (node (lf 2214731785) (lf 1130514569895690302) (lf 2214731785) (lf 2214731785)) (node (lf 1548445) (lf 999906875724726340) (lf 1548445) (lf 1548445)) (lf 860263) (lf 9150566945342316298294)) (node (node (lf 10404368998033204142098) (lf 693629115311538184) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 57729259987013) (lf 141303956185273) (lf 1835104)) (node (node (lf 1351717) (lf 675621313871790100) (lf 1351717) (lf 1351717)) (lf 16040730831) (lf 3260711) (lf 134702523645972))) (node (node (node (lf 4630618117) (lf 1130514568285077542) (lf 4630618117) (lf 4630618117)) (node (lf 12550856883) (lf 107764488110112) (lf 12550856883) (lf 12550856883)) (lf 1008928926708908190) (lf 7379535384781250838556)) (node (node (lf 10403094675) (lf 1130514570432561222) (lf 10403094675) (lf 10403094675)) (lf 864796144299262110) (lf 131407076245678) (lf 8265123232001670463546)) (node (node (lf 86322065875085) (lf 101164197281800) (lf 86322065875085) (lf 86322065875085)) (lf 57729796874249) (lf 7449862207) (lf 1103475376321282056)) (node (node (lf 2617548809) (lf 909808493555613716) (lf 2617548809) (lf 2617548809)) (lf 6107603027) (lf 3359035) (lf 1130507970141470742))) (node (node (node (lf 4899086345) (lf 138000118513706) (lf 4899086345) (lf 4899086345)) (node (lf 105015777091751) (lf 828759099465662500) (lf 105015777091751) (lf 105015777091751)) (lf 15504007363) (lf 116558702215196)) (node (node (lf 954848892909928580) (lf 1130531063778312272) (lf 954848892909928580) (lf 954848892909928580)) (lf 5033730115) (lf 2023669) (lf 116561118134336)) (node (node (lf 10671579287) (lf 6051198665889813790732) (lf 10671579287) (lf 10671579287)) (lf 1044949476249747592) (lf 3449251) (lf 137997836812296)) (node (node (lf 102266259726498) (lf 7305658332095684329492) (lf 102266259726498) (lf 102266259726498)) (lf 1098999269653364884) (lf 3211591) (lf 138001058578458))) (node (node (node (lf 385041) (lf 1130534360165761072) (lf 385041) (lf 385041)) (node (lf 1531963) (lf 1044936280431722544) (lf 1531963) (lf 1531963)) (lf 128108608413863) (lf 8486340043499488362550)) (node (node (lf 5972959255) (lf 666607513789169672) (lf 5972959255) (lf 5972959255)) (lf 14295801989) (lf 2007253) (lf 9150620998433449492552)) (node (node (lf 53330676293649) (lf 6125012663782550487052) (lf 53330676293649) (lf 53330676293649)) (lf 120959836651660) (lf 3277079) (lf 134702523580428)) (node (node (lf 3288719403) (lf 909808494495481876) (lf 3288719403) (lf 3288719403)) (lf 6510288969) (lf 3490139) (lf 138001863180320)))) (node (node (node (node (lf 1204357) (lf 1103509463061299236) (lf 1204357) (lf 1204357)) (node (lf 8781505959783715651750) (lf 936833390257373210) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1810645) (lf 3383707)) (node (node (lf 5436088337) (lf 1130525565012131902) (lf 5436088337) (lf 5436088337)) (node (lf 4362592311) (lf 1044949469739286608) (lf 4362592311) (lf 4362592311)) (lf 136904835915977) (lf 126456051843126)) (node (node (lf 981871590655615122) (lf 891787497707929608) (lf 981871590655615122) (lf 981871590655615122)) (lf 44535120453641) (lf 2056411) (lf 1103458883646619656)) (node (node (lf 3691372583) (lf 7231817312605183361044) (lf 3691372583) (lf 3691372583)) (lf 14966972615) (lf 3244331) (lf 1103509461987557396))) (node (node (node (lf 10000343173) (lf 1130525563401519142) (lf 10000343173) (lf 10000343173)) (node (lf 12550824083) (lf 127555697704992) (lf 12550824083) (lf 12550824083)) (lf 53332689952801) (lf 102265050841116)) (node (node (lf 12013723795) (lf 1130525565549002822) (lf 12013723795) (lf 12013723795)) (lf 35738356162593) (lf 909361) (lf 9150566947541339553850)) (node (node (lf 990895282651824268) (lf 7674728314962298044424) (lf 990895282651824268) (lf 990895282651824268)) (lf 110514274869385) (lf 210014103650366) (lf 134702523547656)) (node (node (lf 7046750217) (lf 1071938082556870676) (lf 7046750217) (lf 7046750217)) (lf 14295916739) (lf 3522875) (lf 1103496267982045206))) (node (node (node (lf 109960827576452) (lf 1130507971886301232) (lf 109960827576452) (lf 109960827576452)) (node (lf 135801968320663) (lf 828755801064947750) (lf 135801968320663) (lf 135801968320663)) (lf 61029942616135) (lf 119857237147676)) (node (node (lf 116558702747780) (lf 134705744511064) (lf 116558702747780) (lf 116558702747780)) (lf 14161584323) (lf 2007219) (lf 126456722931776)) (node (node (lf 14966579351) (lf 828743704692031500) (lf 14966579351) (lf 14966579351)) (lf 181425459019851) (lf 3178765) (lf 1103512759717183496)) (node (node (lf 12684976293) (lf 7231916391796985692180) (lf 12684976293) (lf 12684976293)) (lf 14966907031) (lf 3342663) (lf 1130525562596212762))) (node (node (node (lf 1302673) (lf 134703463465030) (lf 1302673) (lf 1302673)) (node (lf 105016045559979) (lf 107764488273988) (lf 105016045559979) (lf 105016045559979)) (lf 135805726941383) (lf 8043645207327418089526)) (node (node (lf 5972860937) (lf 828743704423596040) (lf 5972860937) (lf 5972860937)) (lf 12027736546106405347394) (lf 974903) (lf 123159530176596)) (node (node (lf 2885984291) (lf 693631314334793740) (lf 2885984291) (lf 2885984291)) (lf 5436465223) (lf 3522841) (lf 1130517865075179532)) (node (node (lf 3154468903) (lf 1071938082557329428) (lf 3154468903) (lf 3154468903)) (lf 52232909905947) (lf 3490145) (lf 16845045792)))) (node (node (node (node (lf 1597587) (lf 1103478676869480486) (lf 1597587) (lf 1597587)) (node (lf 12953460881) (lf 90165859352608) (lf 12953460881) (lf 12953460881)) (lf 6510338139) (lf 3539327)) (node (node (lf 14026940557) (lf 1130512371275055172) (lf 14026940557) (lf 14026940557)) (lf 4228341791) (lf 16644907208) (lf 105565599039546)) (node (node (lf 1286173) (lf 828752500516749320) (lf 1286173) (lf 1286173)) (lf 48933703852101) (lf 2056381) (lf 1130485978969063432)) (node (node (lf 100617059360931) (lf 738671705165398036) (lf 100617059360931) (lf 100617059360931)) (lf 1712209) (lf 3391797) (lf 134700240994326))) (node (node (node (lf 11074117765) (lf 1130534359494672422) (lf 11074117765) (lf 11074117765)) (node (lf 20669825044) (lf 999906875724562464) (lf 20669825044) (lf 20669825044)) (lf 123710025212113) (lf 7822284264148849655836)) (node (node (lf 1220629) (lf 1130534361642156102) (lf 1220629) (lf 1220629)) (lf 106115691389105) (lf 860209) (lf 126456320278586)) (node (node (lf 4228128799) (lf 891787498916200456) (lf 4228128799) (lf 4228128799)) (lf 128107132035269) (lf 3187075) (lf 1103489669972656136)) (node (node (lf 7046832137) (lf 7231862348601457147924) (lf 7046832137) (lf 7046832137)) (lf 1728659) (lf 3408193) (lf 1103509462121775126))) (node (node (node (lf 1155085) (lf 1103496269726875696) (lf 1155085) (lf 1155085)) (node (lf 9076626847213796245654) (lf 891813892429758502) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 131407277777123) (lf 1277980)) (node (node (lf 10671546515) (lf 1103512766159634536) (lf 10671546515) (lf 10671546515)) (lf 15235342531) (lf 2023603) (lf 116561655005256)) (node (node (lf 53330676293663) (lf 7453151215494289850380) (lf 53330676293663) (lf 53330676293663)) (lf 119860593516738) (lf 3162383) (lf 1130485979237498892)) (node (node (lf 12685025421) (lf 936849887495585812) (lf 12685025421) (lf 12685025421)) (lf 135254024700054) (lf 3178833) (lf 134701314785312))) (node (node (node (lf 1695903) (lf 138002669437008) (lf 1695903) (lf 1695903)) (node (lf 9224227824150620029082) (lf 127555697705048) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9076870068535266394310) (lf 109963377180726)) (node (node (lf 1269787) (lf 7674512142180183867400) (lf 1269787) (lf 1269787)) (lf 13893181639) (lf 2023655) (lf 1736788)) (node (node (lf 11476967587) (lf 882782497342226444) (lf 11476967587) (lf 11476967587)) (lf 6375989323) (lf 3277083) (lf 1103464382010146836)) (node (node (lf 7449468967) (lf 1044917583901622294) (lf 7449468967) (lf 7449468967)) (lf 122610245066955) (lf 3391859) (lf 1103473179177041956)))) (node (node (node (node (lf 2483101701) (lf 1103489671985922086) (lf 2483101701) (lf 2483101701)) (node (lf 483379) (lf 1044926379994693664) (lf 483379) (lf 483379)) (lf 15101321435) (lf 8486322014807327686684)) (node (node (lf 1204243) (lf 1130525565414785092) (lf 1204243) (lf 1204243)) (lf 105015911309471) (lf 909359) (lf 9150485882748046737466)) (node (node (lf 18143888187405) (lf 855785093397463048) (lf 18143888187405) (lf 18143888187405)) (lf 48933166948361) (lf 2007261) (lf 1103472077786349576)) (node (node (lf 126456052375714) (lf 101165002129428) (lf 126456052375714) (lf 126456052375714)) (lf 15101206735) (lf 3522869) (lf 1130496975025029142))) (node (node (node (lf 7231862348606289805445) (lf 1130511270018580522) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11437512784544503578646) (lf 114355115524128) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 140752589668572) (lf 9150449837458353291292)) (node (node (lf 5704491029) (lf 1130531063375659082) (lf 5704491029) (lf 5704491029)) (lf 1153027620231119024) (lf 974931) (lf 8043681241621995257920)) (node (node (lf 6375596059) (lf 1044909887320686600) (lf 6375596059) (lf 6375596059)) (lf 1044949476249747652) (lf 3252619) (lf 1130514566271811592)) (node (node (lf 163830319898658) (lf 6494001592850987663380) (lf 163830319898658) (lf 163830319898658)) (lf 1531272257522515988) (lf 3547567) (lf 1130493676758532122))) (node (node (node (lf 147336437301261) (lf 1130525564072607792) (lf 147336437301261) (lf 147336437301261)) (node (lf 12886417590) (lf 999900283486847014) (lf 12886417590) (lf 12886417590)) (lf 131407277777095) (lf 7822257256844736544822)) (node (node (lf 2214780949) (lf 630578716770140168) (lf 2214780949) (lf 2214780949)) (lf 11953868501719538221060) (lf 1859795) (lf 123158724870216)) (node (node (lf 53330676293661) (lf 8559955859918876213260) (lf 53330676293661) (lf 53330676293661)) (lf 14027366541) (lf 3293455) (lf 1103473177566429196)) (node (node (lf 103365905563788) (lf 7674728321559367811092) (lf 103365905563788) (lf 103365905563788)) (lf 66526963769429) (lf 3424597) (lf 138000520839200))) (node (node (node (lf 1140957193) (lf 134705745166440) (lf 1140957193) (lf 1140957193)) (node (lf 1548475) (lf 8560181070686570725444) (lf 1548475) (lf 1548475)) (lf 9076870068535266164902) (lf 9150539923744552026166)) (node (node (lf 50031738724379) (lf 828744803935240200) (lf 50031738724379) (lf 50031738724379)) (lf 1035941177416278210) (lf 1693419988264484952) (lf 9150593986731289870426)) (node (node (lf 12013854883) (lf 828753600296828940) (lf 12013854883) (lf 12013854883)) (lf 7449862223) (lf 3522845) (lf 1103473178103300116)) (node (node (lf 12819243183) (lf 101165136805910) (lf 12819243183) (lf 12819243183)) (lf 9224371956933029675162) (lf 3424633) (lf 1130507971080994852))))) (node (node (node (node (node (lf 548883) (lf 1130517866685792292) (lf 548883) (lf 548883)) (node (lf 12819226791) (lf 747682203089240090) (lf 12819226791) (lf 12819226791)) (lf 15101305045) (lf 3219847)) (node (node (lf 3288473609) (lf 1103496270666399806) (lf 3288473609) (lf 3288473609)) (node (lf 1564735) (lf 1044942872669519940) (lf 1564735) (lf 1564735)) (lf 8121032777) (lf 123157516910646)) (node (node (lf 10404369013426501156891) (lf 738665108095631368) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 40136939708425) (lf 1153058410315284712) (lf 1884262)) (node (node (lf 11074289796) (lf 693635708623208468) (lf 11074289796) (lf 11074289796)) (lf 13893198023) (lf 3309863) (lf 138001058529300))) (node (node (node (lf 2483200005) (lf 1103496269055787046) (lf 2483200005) (lf 2483200005)) (node (lf 12282388643) (lf 108863999754272) (lf 12282388643) (lf 12282388643)) (lf 1843297) (lf 7822257242551085383708)) (node (node (lf 12013707411) (lf 1103496271203270726) (lf 12013707411) (lf 12013707411)) (lf 864796144030826654) (lf 16040706222) (lf 119859250413626)) (node (node (lf 990895282651873428) (lf 1071957875511640072) (lf 990895282651873428) (lf 990895282651873428)) (lf 57730333745161) (lf 210014640652382) (lf 1130496974085505032)) (node (node (lf 7046750245) (lf 936830091722489876) (lf 7046750245) (lf 7046750245)) (lf 5704933443) (lf 3391803) (lf 1130511268676403222))) (node (node (node (lf 598025) (lf 1130525563669954602) (lf 598025) (lf 598025)) (node (lf 105015777091735) (lf 855785095276511268) (lf 105015777091735) (lf 105015777091735)) (lf 15504007331) (lf 116558702215196)) (node (node (lf 116558702747794) (lf 1103512764549021776) (lf 116558702747794) (lf 116558702747794)) (lf 5033746499) (lf 2056437) (lf 8265123235300205346880)) (node (node (lf 12819095707) (lf 6124985642184786214924) (lf 12819095707) (lf 12819095707)) (lf 1663051) (lf 3482023) (lf 1130525561388253192)) (node (node (lf 11879669925) (lf 7674593213570546450452) (lf 11879669925) (lf 11879669925)) (lf 14967005383) (lf 3227975) (lf 1130507970409906202))) (node (node (node (lf 647185) (lf 134702926594110) (lf 647185) (lf 647185)) (node (lf 34638576050203) (lf 1071957878195994672) (lf 34638576050203) (lf 34638576050203)) (lf 131407143526599) (lf 102266795671606)) (node (node (lf 5972877321) (lf 6051198663690790535176) (lf 5972877321) (lf 5972877321)) (lf 954873085387358340) (lf 991351) (lf 8265123246295321624660)) (node (node (lf 87046201075363972919820304) (lf 7231817308207136849932) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 120960239304844) (lf 3408153) (lf 1130507969470382092)) (node (node (lf 3288719399) (lf 936830092259754004) (lf 3288719399) (lf 3288719399)) (lf 8120967257) (lf 3277151) (lf 138001997414432)))) (node (node (node (node (lf 1335429) (lf 1103512761596231716) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 84668301180954) (lf 1450033) (lf 1450033)) (lf 14832803997) (lf 3408255)) (node (node (lf 5436219409) (lf 1130531062570352702) (lf 5436219409) (lf 5436219409)) (lf 4362592303) (lf 136355080093896) (lf 7822284280641524072506)) (node (node (lf 981886983952629915) (lf 936823494652723208) (lf 981886983952629915) (lf 981886983952629915)) (lf 57730333745223) (lf 2056379) (lf 1130480481410842632)) (node (node (lf 6912598055) (lf 7305604288900155785236) (lf 6912598055) (lf 6912598055)) (lf 16040714439) (lf 3260715) (lf 1130531059751780372))) (node (node (node (lf 11074084997) (lf 1103509463195516966) (lf 11074084997) (lf 11074084997)) (node (lf 837769598262853778) (lf 104459510726688) (lf 837769598262853778) (lf 837769598262853778)) (lf 53332287299617) (lf 102265050841116)) (node (node (lf 14161207443) (lf 1103509465343000646) (lf 14161207443) (lf 14161207443)) (lf 175926223028272) (lf 7449944145) (lf 123157785346106)) (node (node (lf 1302559) (lf 882780299661443080) (lf 1302559) (lf 1302559)) (lf 128107132035271) (lf 17249018081) (lf 138001058430984)) (node (node (lf 3288637449) (lf 6125057704176870785044) (lf 3288637449) (lf 3288637449)) (lf 14295916691) (lf 3244351) (lf 1130517865746268182))) (node (node (node (lf 13422895236) (lf 1130511270421233712) (lf 13422895236) (lf 13422895236)) (node (lf 7010591510958326464662) (lf 828759099599880230) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 61029942616103) (lf 9150566931048665137180)) (node (node (lf 1237015) (lf 134706147213400) (lf 1237015) (lf 1237015)) (lf 15235326147) (lf 2056439) (lf 1572928)) (node (node (lf 14966841503) (lf 7010429357724455305228) (lf 14966841503) (lf 14966841503)) (lf 1486237360290619458) (lf 3195149) (lf 1130534357481406472)) (node (node (lf 11476967565) (lf 7674638249566820237332) (lf 11476967565) (lf 11476967565)) (lf 135254830104774) (lf 3195211) (lf 1130534358689366042))) (node (node (node (lf 1433745) (lf 138001998348358) (lf 1433745) (lf 1433745)) (node (lf 105015911276699) (lf 936857586492899398) (lf 105015911276699) (lf 105015911276699)) (lf 135805726941351) (lf 8265006136212335362102)) (node (node (lf 5972959241) (lf 7010429355525432049672) (lf 5972959241) (lf 5972959241)) (lf 1468229558850879559) (lf 16712130791) (lf 123159530176596)) (node (node (lf 6644080675) (lf 738667307118886924) (lf 6644080675) (lf 6644080675)) (lf 6376005711) (lf 3162395) (lf 1130525561656688652)) (node (node (lf 4228243499) (lf 693636811892932630) (lf 4228243499) (lf 4228243499)) (lf 52232909840411) (lf 3514795) (lf 138003608223776)))) (node (node (node (node (lf 1597603) (lf 1130500274633703462) (lf 1597603) (lf 1597603)) (node (lf 105564995960976) (lf 1044925280483049504) (lf 105564995960976) (lf 105564995960976)) (lf 6510338127) (lf 6863008536317934354460)) (node (node (lf 11879456905) (lf 1103496271069052996) (lf 11879456905) (lf 11879456905)) (lf 96111964126363120197550110) (lf 1957999) (lf 105565599039546)) (node (node (lf 18143888236565) (lf 828753600028393480) (lf 18143888236565) (lf 18143888236565)) (lf 57729796874309) (lf 2105589) (lf 1130488177992351752)) (node (node (lf 127005875298467) (lf 747678904554356756) (lf 127005875298467) (lf 127005875298467)) (lf 6510223433) (lf 3424565) (lf 137998775877654))) (node (node (node (lf 11074183301) (lf 1130500274902138922) (lf 11074183301) (lf 11074183301)) (node (lf 1499191) (lf 936857579513495584) (lf 1499191) (lf 1499191)) (lf 141302345490641) (lf 8043645193033766928412)) (node (node (lf 237589) (lf 1130517869235929162) (lf 237589) (lf 237589)) (lf 869299194305118384) (lf 663601) (lf 1523770)) (node (node (lf 6375612447) (lf 8560181037701221892104) (lf 6375612447) (lf 6375612447)) (lf 114912455598217) (lf 3195139) (lf 1103490769484300296)) (node (node (lf 1400875) (lf 7674584206371291693076) (lf 1400875) (lf 1400875)) (lf 14698569923) (lf 3440961) (lf 1130531059885998102))) (node (node (node (lf 1206980094371930116) (lf 1130517867491098672) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 9076653869361651826838) (lf 909828290939273254) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 128108608643271) (lf 136349911810076)) (node (node (lf 12282159251) (lf 1130534363923857512) (lf 12282159251) (lf 12282159251)) (lf 14161633475) (lf 2056419) (lf 9150539933640156676168)) (node (node (lf 2214830097) (lf 7674512144379207122956) (lf 2214830097) (lf 2214830097)) (lf 14027415749) (lf 3211535) (lf 1130488178260787212)) (node (node (lf 12684927117) (lf 1044936278552674324) (lf 12684927117) (lf 12684927117)) (lf 135254830006422) (lf 3211601) (lf 137999849668640))) (node (node (node (lf 1695919) (lf 16443179096) (lf 1695919) (lf 1695919)) (node (lf 9224227824150619963546) (lf 130854232637528) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 9076870068535266394278) (lf 8043735279319965663286)) (node (node (lf 32437673631771) (lf 666607517547266056) (lf 32437673631771) (lf 32437673631771)) (lf 15503794375) (lf 16577781943) (lf 136353669906516)) (node (node (lf 12013838499) (lf 891789696731185164) (lf 12013838499) (lf 12013838499)) (lf 7449731147) (lf 3326235) (lf 1130485979774369812)) (node (node (lf 7449600047) (lf 792716003695263766) (lf 7449600047) (lf 7449600047)) (lf 122610245066907) (lf 3252619) (lf 1130494776941264932)))) (node (node (node (node (lf 4630585349) (lf 1130511269750145062) (lf 4630585349) (lf 4630585349)) (node (lf 417827) (lf 101166881308704) (lf 417827) (lf 417827)) (lf 15101321423) (lf 100066027552796)) (node (node (lf 1812111379) (lf 1103509465208782916) (lf 1812111379) (lf 1812111379)) (lf 7084410014100092207262) (lf 7449927759) (lf 116560715481146)) (node (node (lf 1279039888305635348) (lf 882806691161735176) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 57729259970569) (lf 2007229) (lf 1130493675550572552)) (node (node (lf 126456052433063) (lf 855765297221861396) (lf 126456052433063) (lf 126456052433063)) (lf 15101206729) (lf 3359031) (lf 1130500273559961622))) (node (node (node (lf 1122313) (lf 1130512369530224682) (lf 1122313) (lf 1122313)) (node (lf 105015777091763) (lf 127550328864800) (lf 105015777091763) (lf 105015777091763)) (lf 1153045214564942032) (lf 8043681221830785957916)) (node (node (lf 117108525670547) (lf 1130534361910591562) (lf 117108525670547) (lf 117108525670547)) (lf 1153027620096901296) (lf 974899) (lf 109964048269376)) (node (node (lf 4228112407) (lf 5534689831825006821388) (lf 4228112407) (lf 4228112407)) (lf 936859236700815496) (lf 3293443) (lf 1103496267042521096)) (node (node (lf 163831125229611) (lf 828753600833699860) (lf 163831125229611) (lf 163831125229611)) (lf 1531270608053633044) (lf 3178821) (lf 1130494776270176282))) (node (node (node (lf 1187981) (lf 1103509463866605616) (lf 1187981) (lf 1187981)) (node (lf 136352328261814) (lf 1044936279760633894) (lf 136352328261814) (lf 136352328261814)) (lf 131407277777063) (lf 8043618185729653817398)) (node (node (lf 1543675913) (lf 630578720528236552) (lf 1543675913) (lf 1543675913)) (lf 1459205866317692932) (lf 1728691) (lf 9150593976835685220424)) (node (node (lf 4362346513) (lf 8781316788803793485836) (lf 4362346513) (lf 4362346513)) (lf 120960239354052) (lf 3326223) (lf 1130494775330652172)) (node (node (lf 103365502861452) (lf 882786896731209748) (lf 103365502861452) (lf 103365502861452)) (lf 6510288981) (lf 3490133) (lf 16443179040))) (node (node (node (lf 2214731789) (lf 138004682702958) (lf 2214731789) (lf 2214731789)) (node (lf 12685107357) (lf 936856480538820676) (lf 12685107357) (lf 12685107357)) (lf 9076870067985174806694) (lf 8265123229802647207990)) (node (node (lf 50031738740763) (lf 675614716802023432) (lf 50031738740763) (lf 50031738740763)) (lf 1646665) (lf 206716307161192) (lf 1785946)) (node (node (lf 15235080355) (lf 101164465717260) (lf 15235080355) (lf 15235080355)) (lf 14027448523) (lf 3178785) (lf 1130494775867523092)) (node (node (lf 16040468655) (lf 1044936278686892054) (lf 16040468655) (lf 16040468655)) (lf 9224362949183415074970) (lf 3449251) (lf 1103490771363348516))))))
set_option maxRecDepth 524288 in
private def p21236 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x51457c4b9b8a1a143c052812502212e66111829304d52e5e07180df0ef52e561058b93870a129a552caa50e2d2e461c28078971f07940f388129667211c5998b8d8282034a5c1c02d17052da61bc837516d12e2e23883d89713143c0a5824705512e1e10584a6970b02945824757970a2e1c3a981170ead2e1e08e81190ef12e163bd87bb02361d625c1c04900e2129a5c0c0dd0e252bf60a58afc96c72d9c3ec4aed80ea129a462c369094d177610e85dc8eff2d8c3c981310f2d161609787d9026204cc3e08af90f39127e2ad858500d6127c0c94535837a01ac586858a84b7133c29a81670afe096c26c83d484b72c0412d8049009e026419988c484b72c0412d83330662231212dc0111646143c26b84cf00a201b4037807115e60a9417e825b092a11da29cc02b15d914d65808167035214e41bb837b0a6914e658081670efe06a404581eb17021c9c03585570a72162c0b881eb03792e0658c81cf16dd2dfe071879296fb038c3d54b7b81c61ea25bcc50d10822b1c41f4b6781c61e723bfc16716022d9c3bf4b7782e2114c0c94b758bee160a5b9c0a116592dbe0d181a90e3d2d9e5b38049013212cc3f54b6780562c622bfc14b048e2bcc06d800d014601243bf857f03521c4a3bfc1a90e3515fe07480eb0e8914d6286873d158e1ce20b3cb0103d62c8c2878b6716de052c12382a105520aac03b80db15f21efc3eb813116d61454289850d002a028c1aa877f024e209408b864d00d60fbc2aa882d0a6a10942bf842702cd2dc6259882896cf01ec5b34b6f96462db63cd87d701ca20aa5b5c50d06ee0dec5b4c825158e208a5b3c08701021c8c57f875e8c1b023c03545dd8462177413545a58c1a1692462c4b309622312458c44f08a622c25b2c50d158e1da41ac88a896c704cc09c87ba8c17209422988a48a97181c2a7452b8a96182c2954b6191520f344604b5f8ed20f343b74b5d8c0e162a5adc13102322d66035805916af1554302854c96ab143c35d404b80962d4e28a8513005600b40954b5186ee0dec45245438b9a01ac2a1855e8a7b14f45a7c55900d52d36259884296970b0c5a4c06b05da15645a3c5f70b8d2d160b481c4968721445a0c453167f0b1c1784b3d8406071259dc50d06ee0dec59cc853158e214259bc2c707de0d3a59acac711592cce04e80a1160a1f02591cb2316312ad60178ab4966300b40244b2f8bee158a591cb1b16452cb603585590a7a158c0694b2b827204f43d94b298f8604e43cf45618c0a1582593c51503b12c96103824503312c8e28a8b1f840e2c7c0ec4b218be215d2577c5150a22143c0368aee963f143c5904b018a2a143c580805f040e2c7c0ec8b2182f6071258fc05f0ade21fa58ec16d06ba0d6445188bf00520b14005456f8a1e0ad412282a080bf2c04408856f00be20d40d28aff0e9d2c062b7805f03a600d44328b1d106a06a45804b1d8ade2c6e01a858782e6061a2b7cb190fe614542b781df0b0e052c3dc80e301ba2c6a2c3cb1903fa143c2c34b1b8f221d3c01b8ac88b0f161c1524afb8c0e15c22b7c77316321fcc03f8afb03fa143c28681c7038a2044009801700462c143e7811900ae153429a856f16360a9403a814f02960d5446987b9117e02841f781049637161c58cc5150a1e07740f08203162d017e28a850f00da01bc152821500be07740f08b1782ea0712555c50d158e0d6c1ac88b5114623241b682c306022c544698389084a109c55545c38c0a170a58ac36d027a2c4e0358559162314f42e382ea961f15c4586c6070aad2c2e287850d021d0afe28a85110a1e0a8415481fd057d2c2607187b8960f02440244b05828e2baa581c0a301b52c06024874e8b0f0ad443f45418a82161a57fc02b00912bf612380da95f3143c2868af895f704bc287850d026204cc3e787b915f302ac0894af78a1a0de41ba8af5916a2b1c45f4af38a1e01b403782a895e3081c2f9c1730331151e2a385f295df0afc152433780620cda576c09100992bae287850d02252a5e2738a968547136426783d485430a8c03982a095d31394171840d078517762ee85a495cf1394284417f82fa05fc2704ae589c612342834ae381fa047a570c5f90a96182c56fc4e70a552b762fd85958c1216522a2c5fd0a8a16dc1574adb89e6138c298825b0a112b6625e852a95af05e400c4ad589da14aa2cfc60d0b3d2b4e2ed86090bd5165e2cb82b10a8a16da568c60b0bbb18342c9456b8bfe17722a4c5490ad5168e2a285a3047915e62bc8acf8bfe165a566c013002a1122565c17702ea1722059c3cd078e02ca564c09700912b1e1c382d106a92b1605180c29587030c009818684f3143c13e82788b93143c13c450b89e2142a2b2c5c90be21592560c387157f0bf4230c45708c213820bcc17702f2138255ec38906a92aee2788506957313bc2854ab788120d9a55ac33b00992ace1c183a29563125424984ef0a1214442704aaf812e0132556c33900992aae1758aa98736170c30285d4954f07fc25443d7899e0f4a1e8c3d709a60f4221bc5110a26110a21ac437086a148a552c73d07de1d1a551c38106522a8616482fc953f0e0419882fc866f026419b804a953b13642658a9b88220a142914a998822148a54bc4ff152b14a42fc8a938c1a182a548c0b102190ebe1d683af00312a3e0bd82010341) (ReplayFast.packedGroup 6 0x22ea2f9c25b047a20ec0b681bc8937084412d807500e6129c59185110a2a0aec11e8beb0be6126c0ec817304b601cc0cc887f04922c2224dcba70d42096c11e812f093601ac2ad85f10b6208dc14b877904ce20e412487448be7096c0d785f317e7038c3d24b5196a222d41b988be97e322340a687a497df15540354bed86b222122f9c7fd10d209242f94beb97a607a441d425b80ea01cc253825a97d3218422e885097c7099c3524bb98a1a0dd41bc8885093f2b1c441425b84b6052c24f87938f2607d40fb881a8f2720d40f98890893f127c3f980ef11a1127e3c9825b0296127c350850d177220b444687cd17c6211c1338be906ee0dec59acb3511752fa65f1884702e204bc5f3c06b0aae2f96303858b03812f8e039850f038a2f6e0ba81a510152ee612d814b17b62ee45f1852510352f8e03981a90ff706943fd4bdb8eee096c0a58bdb0a4a1f8a5edc37d0f2604bc0358bb90aaa18142a6825b0296149441d81cb17b61d9a5dcc37d0f2604bc03585570c0e162c12d814b17712f5e40f875f003e2f5a5e2c45317892ee6292881b174606f2304c50d0a1e18243f1479384b6052c24f86a10a1a143c042808700fa02243dd87e30fde1f743ac87eb03960d643ec86098fd2099c1f786aa84b7096c24fc49f0d42136c267850f029e053412c87a50f261e6c0d481a50f3e1e640e3879d04ce18245dbc1910ccd182624f814d0f3606a43cf8bdf0d421e4c0a787a5034a1e640e3879d04ce18240f98797010a04bc3dc850d09ae133c28781c10d76162c23f8607158e155c3d5837700d51826039850f02d205c40e2879c893f038c5e68be3093e18222d7c50d06ee0dec5db449f8d421eec0d281a9047207cc097807500e61f745dc8bbb02e2099c14b85af0b6217dc2f88583093e064c5ec87f28c13038c3f180e3179a01b403981a90fc22e2c3ee45f5829e1f8a261c6090bea130a5f1c2ab179a038c03680730352085c3ee4bbf851a2efa336c50d0a1e19b4149869097c3099c14b4bdf80ea2f7603984a6974701cc287816902e22e8a5edc01b17ad2f6622584aa97af046402b4bd59092071c4084bd383de07944264bd180ea01cc1b98377115a234c5e7c47109552f3607187d696d314345b44bcb83ee21225e4c0e30fd117ce03985f2978f038c3f94bc5860e0bb25e1c44b03352ece15582168d432ecc3504bc181c61fba57bc37d15ed2efe286850f0516197a5dbc7e9158e1f9a5d9cbb717652ef6292884897771f640e387d29773021403e87d303a61d625dbc14900ea01cc07187ef0a4a129c3f94bb580da01cc10b46a195f2051c3d280730d412ece0a38b2f81c61f8a58bc37500d52c3659785728bd3002c0358b0d0a6d16462f4859090f303bc43c47fb8a1e1fec58b88368f9f1f3c13388488b8317dc2e04bb182ea07725d7c0a315f92e5e2d985cc97170ad410b4b8383fe129a5abcb5700d52dfe3038b258aae01aa587c06b161e040a58fc83704ce2132579c7b105652bc60b98b248fdb07f415247cb85160aba3e2c1f9038908f6287823c8eef1de457c80d109b6133c3bb814704b22be40a3814900ea01cc26784d90f961f8c3f785250f8a1fca3e5caf9028e052403a8073099e13640718baf0f6614943dc87c5971612aa3bbc7770ef1183e30785a78c12169a2c7c5f10b1d1dde57580a515f22e5c3bb80e90f2d1e2e01b81868e8b00fc358c7450d611de606887cb0f861eec3bc871703521f143df824916fd1de63e587c30f161de4016804900de02645c187c909661f3a2c3c0370b0d1f2e3c5877917521c5c3dd80ef0f95154e2d985528f7b07ec10b47b18bfa16da3c5c7bb01d61f2a11ec17b04020712068c0d1047a0a4c345478980c604b229fc591001617a429f46a195f21a82088c00d005604b408847458e8a1e5c07787148e8b039c072871a8d631ec43f680e30e890f5e0368b30847b03443388ba7050e143428786ab047a0f5c3c987890146036c0a686b10f991e261eb8af08d63149420a87cf0d6214542898511057610fc3bdc1ff17250f5e57c823d01a20f5c0528aeb00e61a8603a81490f66149425387b887af144c26384d9078a143c3508af9047a02ec3bb42bf83f617ca11ec23d0f7603943e5423d819e136411e82bf0ef603943c542bf8a1e144c26384d9016a02ec1e286a081a303445d787c7019e0afc3c480dd0fc50afe26c823d814a2bac0a483d681a30afc287823d0cce0a843de80d115e3143c28a85130ef2049c05b862e8f7b14545c287c517621f0c57887bd03462c7c3df4af1970a2ec43e18af315e200dc3df81a900921c5a5d8c50f056a0a8211ec23d0d152eb627384fe857f0afc0a387c49733004c00681868b4314342878113021e145428980a503a604b20b3c167102d096e26784d907a508f611e825b0b4108f611184ed047a033c5cc8ad504b6183a5ccc4cf09b2104c1e9425b8c12169c5cc40d195f2143c15a8147160a2bcc154800d041601245d680d1172e096c3954bad8f2e2eb407487148bfb17fc2fe455d8aba01aa5d7c7c715f21e925d6cbad02962be412380db01461de25d6c793170a1dda2edc6090bb52eae10e82329753025c5984ba3838a20ea338c2ab0a1e19c45d14ba78a1e2e9634b867185260a2c3384ba3851a199a5d0c21d04612e7e442837711212e760a382a895f3)) (q (ReplayFast.packedGroup 6 0x153e5e48b7c820304042a7888d04162bbe5c4887a8a9f143c1338847047a08140dcc1c517b620b2080cb5b02021a841058c3082032d6c1f7810101fa03fc286837915de30cc1ca8385172a0a5c442807d00360d5416080590aa2153c2fb86070a76155c00581b900d530ce1f78b5b0a261434615838b06aa0b04165836700aa30c40f1820b162a0a5a618c3ef185630be1c584a6985722141058c2a95df2bbc1c28bed170e20ea577c0650a261434617838b185a0d5441d82cb04162e241b3807901262bba617c841110a080c615cb8910e12d6e1f7850f04ce2d6c2f9823d040a07140ba8c2b185b143c10281c5002e14341c5835498571f0c4124b5b84ce2bd61bc8af5072a0e145f687d904b6021400d8b5b184f078c2534bed870a2dee10284a695eb0fbc03285130a1a143c3f2838b06aa005c16082cb06ce015457a8b1504b62d9e10281c4962b02241868b1495eb143c0f181e900f2071404988368fcb143c420823d040a1f4e0e2882502ea1f0e0d2880280cb01943bb46098ede0d64460453f8ee60d644644297911a22243b383ef17d9096e423876110860fbc1ac884080cb0a5c043808504b61f74032856f0fc1019614b808500fa1d6404487eb06b21fa403282c506ba1f92032c297010a01f43ac80890fd60d6412d823d0fb2021c3ee80650fc6182413387ef029a1e5c050853f03a61f4a29fc01d02da14fc0e04297852e1dda24dc26702110a5e3e1829704b604bc03a80730a1a143c57a814f029a2fc45ef849b16f62b1c5b38c270ae2181c2ab8c2b00d5309e08281070142099c3d2449b97be2bd40a787c3052e14342878c2709362ecc5638c2b983a2e7a5d9c8b50fce2d441b8811916c9126e613807300ea096c14b8af5029e2fc40a687c3093604bc286806b0aae181c2b8858b0b9e2ecc5638c2b014204241338b2e98571e943d58c2997fa0d3a5d9c88304ce2eca613cb6715eb096c11e8af517be01cc03a829717e22c040f8849b184b15bc41c4af597be096c24d829715ea1f0c11e812f00d630942b7814b0f4530962ab86070b9e143460a8c23983e30864418ac7069a221260fc50d0a1e307613386aa982b20ec609cbbd108d157e2af806a837f099c0df4b7d8f660fbc3d54b1d91a60fbc3d347c3852e096c03a80730a1a1f0c0a7814d17e22c745bd8ac7179e30040718b7c98031ee41bb87aa96f705345bd4bf197e207bc0f88883179e22425f8c23d107620fc5e78bca963b2c743e1812f00d6155c30385710b162d9c60a87c316ce053c209826717e21f8a5b3c25b047a2d9c3ec4b1d8f8605346008bdf163a2df62d787f2963b096c11e8297180a126c08c8b1d06e20ddc5b28b7c963b046403480fb01fa1e9c3b9836b03a623240df8811163a1634604c5f70a7530165bc8377109130063e1814d029e096c11e8c01180a301e5e58c06980b1f0c0a680fd052e126c097850d00d6155c303858b0b9e30145d98ac7181217d43f4834b97fa0d2a604c0fd029a126c12d823d0232038c3aa81d318252ece3f381190ed2074c5d98800980b096c11e8b6298030a5c12d807500e62f3c59b47c38f8630045e0cbc10f6530063e1850d07de2dec5638bd196fa1fa25bdc297166f2dec3f347c384b60a5c3e18af580ea01cc28684a715ee22b45e887448f87096c11e82970be6052c35081ef18011e9e2868af48d431434441888d158e0fbc44245f396f20fbc42342978eee17cc59b8297180a2f7c12d823d025e1a843d3806b183a30223d3cb37052e126c12d812f0aae181c2b8810501421f0c3d246a1966e0a5c6028bdf04b608f409787a700d61a8460ec14f180f20ec0f888908d43096c11e86a102a22c040f88b628f4f0a5c3d38413029e17d45f8c0e317e11e9e59b849b04b61a840a8856f0fc2038c59b8c0504b601d4039850d0f660fbc3d58355180e0b2c3d34b37852e30145ef825b047a04bc067814b17e220ec44881f100d6155c30385cf183a2cdc4424c1d84b608f4602812f052e2f7c448883b03e201ac03a80730a1a306e1aa8c07059622022f9c5f30296126c12d856f0f471f8407187a28be70a5c6028bdf0936096c11e812f107622443f181f1023201ac3b3855703a6181c3fe858b0be5305660a81028f031f6408b87809833099c60bc109182b00140dd4c138f3a1e645d9c16d03750a5e12d823d17be0a5c42487d916ce303214bcbdf0eee096c11e8c05025e2f2c03585570c0e162c13381bb17be1ddc133825b047a30140978bcb00d6156c2f885b1093601b40398169047a2f2c0cc823717660a5a608c06b0ab217dc2e385570c0e162c18382c305da303e225819b02d206ea5b3c25b047a05345b34c0d8a4a211a5e5c1ef1795302e2098c0985d2133c26c83d8980f15642fb85c70582005c1838bc305d930165ef837b06f2234c0a68b0996121fca601c56f10f51f0e2b787a28937126c3e1884d02962fe65fc87dc8f87126c03a80730f862cec25388648c4b046431247c384b608f424d883703de1a843e18c0184ce04bc035855717ff181c2c581be97fb07bc1338bfb801207025fcc0e30f3d126e03a8073094e126a5fbc54305dd21fe13386968937126c43f87f297eb0bac18388a290ff1a8412d849b164608f45f587e30ef221fc3ec4b7396e61e7243fc12f04ce06fc2c586070aae16bc0354745958e) (q (ReplayFast.packedGroup 6 0x22da440c1e903e6205a12dc1bf027601ac2ac85f70b8e096c5e0839102760f345bd88130c1306e43ce425b87221f9416382f105d6112c18884ab040a21120dfc391170506e6050823916590406080825b037e06e414b888d0a7b14f444042978c1204ec13382968c1301f40448608852f234c0f8850d158e22b41bd806b0aaa18142a6889d10ba12cc4608359052d22762868ac7113a234c456837b03e201ac2ac85f70b8e2fd42ab86070b1601940fd8c451182300c6078c2a980707c45fd4bf591a622b41bd882d109f114c17741b984b6211c11e882d0372213a44ec50d158e22b4183830d113a0d5c46041b983f206e20dfc25b037e02143f74bd7889a1aea5e2c82d11a6135c267850f115a2d6e23f887b88a61aea0dfc25b117606fc446887b110320b46018b2290f7096c29ec84f00ca143c0fe887b054906fe080825b11a60ddc09d81f700d6155c303858b0a7a08f40df88468a7b040412d88d306ee04ec0fb806b0aae181c2c5882d0a7a211c1338171038114f612d882d0202234c1bb813b03ee01ac29e884f8352217240cc5f70b8e2d022a7c45305e114f62aa86050a9a096c0e5829798921dba07dc0fb0015096e08080650a9e096c40c853d1102021403e8089052e081c4278b229103096c080854f103214f42b181f115ee04f403585550c0a15344408b23109a12cc62482969103040457b813d04b6153c40c853d0ac607c403585550c0a175403281fb188a315c444856f10e914f609e8bd70a4a2bdc0f7806b0aaa18142ea854d0a1a2b1c45a853d189214fa40cc54f020220645ad8881010e01f4044829703fa30d2440c1010a9e20645ad85630a1a01dc1aa82cb0582078c5638af7027a01ac2ac85f70b8e22040fe8bc1186e114c0b348818202158c350881b178a22025adc50d00ee0d5416582c103c62b1c57b813d16b601ac5ebc07d0112149429f4b5b8a4a15642fb85c715ee2fd445a48198a9e019440c8085010e022461a884f988a1faa40cc25b0202311c2b181f10a1a153c5638af7027a01ac2aa85590c0a17dc2a6858318a62f0440c8c4b06b20d5c1bf83550582213c2298bd70fad206657b813d0ac607c403585590bee171c40c845316b5206640d816782ce2062629c10115ee04f412d8c470ac607c403585590bee160c2aa86050baa14342a78ac700ca31146298c578a1a2b1c032850f0a7a315644182a5056a21ba629cc4b11513146032850f1667206c59982a4989f08dc1544c4b83e201942878829111205c422982a9046e064a623c1010a9e096c09e82670a4a311c03e80890a7d311e41a817103de2bdc5f34c4586fe2ef604d80788a7b0c3420a839a84b714342a78ac700ca133c28784d904b614f411e883b040e2c56154824b07b114f612d853d162a080c0fc8b89903606a44264b158a7a040412d85630a9e01942878c4b162a1e4c0f581f5054a205c599c2b510312c56286850f038a05d42678ac709ae11fc57b813d00d61554302854d1892311c031889189322d5407e86588ac72c04448453d84b6153c0808af7027a2124409883b03ea2c54625853d0ac52c5612d883b03fa30ca2b1c56300ca143c154823716661e745c4883884b7153c28a850d188a01dc0f1835505822ef411e81fb0be62c5412d805503b92ef66228bbd03f2313a61acc3506b2215a627c1010a4a313641a81a910c92ef60808bbc988b153c0808c4b188a08f45de4c4b80ca01ec043807d0112096c03c837f10ae072c3b64c4582020a1c3c9854f15ee04f403585550c0a15342928c449893006c02d4c478ebe06943ad4c4580ca143c42481c502ea2044555801d00b61dca2a7c3ef0a9e3114442820703fa1f4a622c3ef02022bba2a7c10107de01942878aef110a0aa41528c3f0a9e2092621c071042d153e125854e988312cc4294c3f835221c415a885295df149445f410182022bbc61f8c2e95df040461f8b9302022bbc61fc1ff041230f642e8c3b835220b2577caef094d30e61b582c718570c341764aef820222ec460838f115a30e444681b9108e30ac5778b2a9857143c03282a9061a040445d82c706d630ec615487b856a21ea61dc8bb06d602242e385f70ab201ac0f6882d04961fbc0718b7c987304041c788ad061a0b1c1b58089027606e442381ef00d615642fb85c718570bb45e1c44b094506e6287823d037104065e18101041207fc0f1807707de04f42868c2b158e0d641ab8355058230d4250844b178230de1bc853d109d30d6043807d0ec5213e2e382ed060e207c0d4884e986720dc618c1a9102530ae10481ff0fa52f0e080820903fe078c03b83ef0a1a1f4c563835505822f0c5edc8290352215a5e1cb151783208c57ac1a910a11f4e42981a910490406253810107de133c26c838f071630ac1ec4101972604043e981ef185e0fbc09e88b701120dbc03585590bee171c57a84ab08962d6c4528bcf08ba20940d688bc96b70dbc18682ee95eb0fbc45b8089027a0dbc03585590bee171c2ab86070b160e3c452830d15ea06ea5acc00705d52bd60b4800902e20bb45e188248fa70fbc3e98c2d15ea2de23e9c50f108208f43e9410182022f0407e80ff16b62f6c1ca8c3103c6082c14b8bb900fa006c5ac4bdb96b6144c2868bdb07160d5416082cb06ce015461881e304160a5c58a86a0986330bc5edc3ef0202) (ReplayFast.packedGroup 6 0x4042868065084a109c00f82e91706158c1868c2506f6133c26b847f01f62d52617c2e90a1a143c305845306aa204c00b87c4984b0dec2aa860517ff17541cd4bdb861a007c17480451706158c1bd84cf09ae11fc16382eb0b8e17dc2ac858501f703fc03581e303ea3142022c01f02020e341c88563008a224407d8bd18966214207dc06500ee143c00f8101071a3154022c01f02020e0c022888901f6215c5918875835220a207dc06500ee143c00f81010706011444482a5056a21d2022c01f02020e442b1804501f621c6591858d8966213207dc1010722011407d458589322d52022c01f02020e242c28045110a15bc438404597a2161400f81010722158c02281f1061a0da403b82c717b6066c0b481c1162216325edc44b18722ffc2e24bd18b0a04041c48077003e01942878bdb110a0aa41258bd097b70da400f81010722158c02281f101fe2f260358bc18ab217dc2e38b65861a2cce16382ea8b0b16140808391099e0e3426b847f003e158c03b80650a1e1aec2298b328b0b007c08083910ac601140f8838906d201dc032850f01fe01ac2ac85f70b8e160c628817108a630e40c98c4f1109011600f80450b0a08f4591883a8b0b04041c8804501f7007c2b18389071a0da426b84cf08fe03ec07f854f96aa114c259881681f7019c2a78c4080cf07ac0fa8816808b007c022823d184a20ea022c01f02020e442b18389071a0e0c1b484d7099e11fc022883d01f6019c0e5881303ea2d042c2854280cf019c098875881f7144c02a8362808b007c1b4807700ca143c07f80fd01f6011403381cb10760a9415a883880cf007c08083910ac60e241b4876100ce1d7a07dc01f02020e442b1838906d22104412806783ea03ea022c01b058e01642a885f70b8e312a00fc10100ca136c267850f050e007c03d8085010e01f404487dd00ce099c02288910eda1f9c3eb83cd04b21e5c5adc2390ccd22461c1838d1151011600f808500fa021c3ee806704ce01ec03280450eb61db60fd8078808b04041c480448eb70ba426b84cf0a1e2e0c23f87f310f61f5a29fc53f1191019e3ec81cb0eb1011600f808900fa021c0338101070622dc42b876d058e072c421834b0c0e171402282ea8697162c2e7834a8a7f0ba426b84cf0a1e2d6c414401f82020194286875b04ce2f045638389084a007c29f8891156e316257ac37118061e9a448c50d02020e24563882311222e0c57a48918a1a2b1c1a380f50a2a144c26b84cf0f4e11fc1b88b6500aa04a4448453f803e04045e083890eb6099c0f7837b06da14fc6018aab871206dc28a8b8317b618961ac81dc8a7f1434080838906aa0b2c032842501ea1454289850f11462aac29f88c9060e0e7c3f981290c49007e286810100ca2f041c48425084e0d5416582c1158e1d6c0f7813b00d615542ac86050bee15342ea85c71792225400f8c2f00b62d92617c31907352ade2868355059607ec622807901262ada5e4c2eb11370c44183889a978304045e088b9179230ba5e7c209179d2f26080875b178222e41b4826706ee2f246018bc698b70f343584bc98a1e0da414384db099e316c5c18b51179220d41e6823904b2199a62dc2870a2a136c26785110a1e31641e682590ce20aec34b4c59850e1454288850f10a21f9c15d8c57855a1a5a45cc3730fd203bc45c4bc18eb607bc09d810100d6155c303858b0b9e2f041a58c2f914a0f345e84bc7978e2f225fdc1fb094d2f2e5e584a097d32d843d74bcb835206b45f44bc9916a0f343dc41b9827606e25e0c75b03de04ec03585590bee171c2ab86070b9e162c133834b161221141754b09862222e2422c58b17f520f63058b54903f0e0c1c888c88eb704ec080850d0a1e1d6c563838906aa005c40f8633047a30b40e281f917820dec62646338a1a0e241aa82cb00ca10941a3828701ea1454289851116f220f41bd836d060e21244218359185e0e7c3b0812903fe1f6415d8119106e0ab4319481f8a1a0e241aa82cb0582005c56382870a1e211411e8c2d038a1e4c0fc806b0ab217dc2e38c4d17820bac178830708a6207a422c50d07120d54160834716f221142e385f70ab201ac0f18c2f17951d6e080825b16121d6c5a88377079a2f24600475b961207dc09d810100d615642fb85c70eb608f44208c5316c720fc1e68b6298a708f4163884585d60c444224c4b861a0baa3adcb0903ee04ec080860901f61d6c0808c4b179b208c1e68bcd0f35312e57a83cd03522fe23adc1f702761f4c2a7c06b0ab217dc2e382c70a9e1d6c1754c478a1e07140ba8c37835e1fda3adc3111055153e163806b0ab217dc2e3854e81f701ac08080650a1e07e40e381cb038a05a407d875b186b144c2868511071a109403c8c0f8136110a3adc5550c0a1534624876881f701ac2ab86070a6e1554302854d0eb600740d288250ebe0b1c07d475b8aae181c29b85550c0a1534401875b058e006c07dc0fb00ad18260fb813b00d615642fb85c71082204c5a0883f079a1822584c10104b622fc6078b51079a2c22607c849047a20d41438793027601ac2ac85f70b8e303c45a83cd03721ee2607c2c705d6234618888d097ab212411e8835034a2f5212dc39104b6300e10484a684b70e440df888104b62fd41e68b7b16c52fd644e88a5107e0dac5f688a8913b0dcc1b6884117da)))) (q (q (ReplayFast.packedGroup 6 0xa9415a88790fc1002600f850d01f600241b48b83173e154c24f4009801203ec444801f058222343f183831706154c44183cd17e50b0600480fb1112026c40d8065027a0b045c1879300d6155c303858b00f207e441d81710379154e2b18b6510350b0600480fb1112206c00f850d09ae133c1c08385110611fc2e6856281f7002400f850d09b6133c07d836905822e0c2a9863f158e0f3412c8c01178e2dac11c86828c7f14341b48065084a007c07a85150a262d44454835906ae0e7c0948895176622ac18e863e8aa714341b48065084a007c07a850f05d20dec5a888c9188a0d5c1cf81f911361f3c34d42c18a1a0b0457b88d306f60ddc3a2880085830da45c140fb81f600242a9813b17061e4c03585590bee171c160882b007e316c44542c1978e23441604553803e143426b84cf07060e341c8881f11222d6441440fb81f62e0c5fb800901f62e0c3c9801f0a1a143c2a982e90e02307403285251182211c597c09b0fc91c0609d806b0aae181c2e7858b003e2f5461487a68aa7007c28684d7099e11fc40085530b9b114c38040fb801203ec3c985cd10020e0446085251191173626b84cf05d211fc5fb813b00d615642fb858300ee007c286850f0aa6114c3548267052614944238b450325154e00f850d0a1e30745ea40fb80ee04ec004838b070a0e3c45b882911520b1c0f9806b0ab217dc2e38bc305e1002659785531036002400f85cd1706158c07d8b658a1a135c26782e916b3114c23f87008b9b007c1c683910712220c2b1888508a60b1c2e68c3896ab181c2e745538aa62cbe1b4836d06e20dac5c187a68aa700241ca80650a2614342888553115b110c21247e583f201e23e1c30d0581154e09d8009071a0e441c4879300d615642fb85c70aa6208c5b288248aa704ec03585570c0e173c1c4838d003e154c186834d1149154e09d806b0aae181c2e7858b07220e341c4801f0aa622943f283488aa704ec03585590bee171c2ab86070ae2007c2a982670c132d640844553827601ac2ac85f70b8e2f543048453038e30e43e14009872a154c3b4800910362d5444147698a1a0dbc1b58b34801300242a98b830f2620045fb813b00d6143456385570c0e173c00f88ad165e1ac2004c553003e14341b48769111a220c09e8ac7071e22143c9806b0aaa155c30286070a9a162c2e78349000600245fe81bd10752ff60e5805b0ecd2d562868ac70a2606943fe81d306c5232e29288ba8ed3154c00f876906d204ec3c9806b177620045fb8b55064614944654bbb8aae181c2c58bd517fa2eea5fbc82d17c7149441a4b55915a2d525ddc5570c0e173c1b4801f06921e9a5aac50d158e155c30385cf003e143c5aa8bd504ce0bd434d4b5586d2007c597c525069e22ea456c5570c0e15c409d801f000e042408281a504ce0e54289850d0a2210fc5dd815b0df52006456852511691da609d836907160e3c452882303e601ac2aa85570c0a181c2a6858b0b9e0d240018bfd107e072c02d87688fcb2ff441f81a5038e20022a9c36d061a154c5c18793165e223409e87e4965f154c5c18793061a0db409d87e580d615642fb85c705811e0640981cb0ebd1ac61ca85110a2610fc00f850d0a1e234c3f98bd5085a2f8a160c2e905d60bbc16082c7185e182c45f4553861a0db42a9888d103604f435885630f26114c5fb46b180ee0db400f838b110a0b1c2e68bc3187117362e2857f8c0e173c1a4455386da04ec2a9879300d615642fb85c70aae181c2b885550c0a175409d830d06da007c17582ef000e0424082826707362f540ad84530fad154e1c5813b061a0db4080806b03de07cc3f28813058e072c175875f0b9a154c62441018aae156430385f70ae2171c02282ea810b04ec03b850f0026027405181c5021204141338780808b04ec00f8007058e042413387e4803f0194080801f008a01ec042808701121f8c3ee81fd0fd6109e1c18078808b01142bf8b23084d15fe0228065007e143c0fd84270552092c3584045808a040401f8427165e316c26784d9104621441ea857f10dd2cbe21380450202019426d84cf0a1e07f415282a9056a09541e6888b8fce03bc4554871970e158a3e9c50d086f10dc2124427808a040400f80fb91060f3459787a4808b007c07d80451646222c07787e2808b03ec022801f084e158c1bd882b00ce171c2fb855900d604c43ee81a90fad153e2298b54884f011407d8427184e153c1b9801f0a2a129c105820511121894442454f808a007c2a78311170e222a2a7c0fb008a153c03585590bee171c17582c1058e30bc3e9454f803e04c4253820b0fc5109e07d8045003e109c60188710ac5109e186836d01f614340808065008a1094213801f181e158c033854f01fe3094035454f899e0ba426b847f0a9d303e253820b171103ee286810100ca01142128c0f01f51dfe07a850f02621dfc3f18c4184960aa2607c0650a261444607876c97b708f4267850f09b220ec154824b07a91d6e049876c81f7007c0228b830ac60dec03280fb17b620ac2e385f70ab201ac07f81310eb520ae1bd82e910560b041638c2f0c162c241774c2f8a1a0d525edc1e303ea2ef4414482b86f60bac178831108a620aa07dc01f008a2e0c2b1837b0a1a04040328425084e0c345ed8c2501f6114c61781f100d604c43eb40fb808a) (ReplayFast.packedGroup 6 0xf343d240c58012031429e80070ade2f2c40d456f801203140f4806b0aae181c2c585710ade099c341456f8012031429e84a7040a30c229ec38f020306a441140c5800e21441c78bcf1796205a004c007003e143426b84cf05d200240628b2300be11fc29e40c5800e002400f80c5047a15bc3bf8009018a08f400f8007020103160038009018a1e4c3e1806b027616342b147c38ab217dc2e387c28f4721343c8c8650e03149442e4009818a2e1c00380c51806002409d8c0e80130c34003800917a601ac2ab86070ae2162c02286830c13099c14bc1a9103501160038bd300d615642fb85c70aae181c2b881b7003e2c7c3044009800e0024022888103ce206a022c009018a01ac6188c2d040a2f640224009800e213441b8c2d00110316003801f052e08f40628b230ade1c043bfc13b0d611c0600f8007052e08f40628b23020315bc603806b0aae181c2b8858b02021a0c13386b18966158a341c01f182d15be286850f09372c7c3554101906e12cc42440c5852e01dc032850f072203141608c41165503161c8829700ee0ba403284cf0a1e136458a838b000e03145e9806b0ab217dc2e3830d02022ccc44240c587160a5c11e830d01890a5e1748007003e143426b84cf052e11fc24d813b0ac614f625985cd102d126e003829700ce01dc032850f00d6126c2ac85f70b0614f4154805f046e2ddc0b3453d800e0a5c033849b036e01ac17484cf09ae11fc00f853d0ade06a4416881b106a0e241338bc1107915be17484cf09ae11fc286850f102e2c7c43284530d5114f6003853d03522f8c40d453d909a149443240678f26019c02f449b800e01dc14b849b0966313214bc00707220a5c09e8c3c852f001c29e81b7052e2e3c0f68816852f019403b850f052e0a941c58bc9187e209229ec50f00ee001c61981c502ea14f42b781e7186d15be03b8007093514f603b838b00d615642fb85c70a7a128c22581a91872209229ec07709371fec40b42978716001c5c48009861a001c4408008818b001c41b883b03d20026080806a800f0194004823d03f6001c1b480c50936129c57b853d0ac60ddc5de82968a7b2bdc00f80650ba230d431f449b818a0da40fd82e906e60de414b8c4517062d4214bc50d118222dc55b8424818b0da4286836d06e20dac3b487a7084a2f3c55b88a4800f00240fd80650936031400481fb00ca143c00382970552092c2b78bbd0a7915be29e8381166d14f63f580e30f5d0a5e00380c5001207ec11e801f00ca03ec25382970e021a0a14bcbbd111103ee44880fb052e14942e8429791120e0444140fb81f623241c088b481f70e141c788a8800f00240fd80650a1e0ba40038287055208dc07d8b83160215bc0508bdb03e22cb207dc007001201940fd850f0552092c062823d003e03ec5808c0b0a7a0e0c1c48843116e07c414b456f800e002403281fb0a1e0aa412580c5047a007c3d7879d188a07c43d5829780d61d145aa855681f70ba426784d901f5001e062800903f608f400f80650a1a15bc2538c0700d6155c30385cf0d621dfc0038297084a2adc3a28b088eff00240fd80c50ade129c03287018a4a01e404d88c88adf0314004823d0ade1a6c603806b0e0222241c1888c8e03155c30385cf018a1a6c004823d003e0a5c1c183890e8a22da34dc391070a23022b7c0c5001207ec11e801f00ca15bc603806b0aae181c2e7869b0d63222462287908d37007c286850f183a1c022b7c50d0a1e0e144448c1d1085031600481fb00ca031424dc13b0efd0316062800900ca07ec287856e818b00240fd806509360314341888d186a220a341c23d003e143428785d1183a2d8a2e8c50d0a1e307442340c5818a00240fd849b17e201ac2ab86070b9e007c286869b0d62308224dc0c5001208f400f80650a1a0c343d185d1180e01ac2ab86070b9e001c4468745084a2adc44240078ab217dc2e385570c0e173c2b88009047a007c032850d052e109455b82eb0d06001c24d4297803e211c14b874511751e8e062800903f608f400f850d0d36301c03585570c0e173c358874518362212358c4130a4a1ac234dc0c50ba32fec00440c5801207ec032850f018a15be154856f04961e8a083c38f10dd03ee1c883d8818b031407d813b05820e3444140fb818a002411e80fb180e007c286806b0aae181c2e78c21001208f407d8c0700d6031400f850d0a1e2eec2928c1d108e0e3441f40c58012007c18680c5027604e416087a50712221416383490ba217dc2e38106818b002411e80fb180e007c03580c50aae181c2e7869b111a0e243c8c8850e8b0b1c1a4469b801208f407d8c0700d6155c303858b0ae2031400f8c19047a211c1c486838ab217dc2e3823d18a62102062c30d01f6002403585590bee171c0628c0b020f1a0c43440c580d6155c3038571061a00240fd801f0a1a143c380826718221a6c08381090a4a228c08a809d013e1e4401c82e301891c062928bd48d0707ec124819f08960bba07dc009047a007c286850f07220e3c16080fb093f220c60e883e858304ec09e888c81f70e2c1c88009047a0b0407d806b0fc607bc3ec42c1872a002411e801f0a26144421f80fb00d60b04216888d03de211a160c50d0df503ee00481fb178601162ac85f70b8e155c3038571187230ac02288848013019400481fd0a1e)) (q (ReplayFast.packedGroup 6 0x1aea29ec2670a7a14945e2453d899e135c23f85130a2222d446983ef0a7a0e641c9c43f0aaa2322155c297010a05841b48071008a03ec1e683830726221441288a5055622fc133845300d6155c2ac86070bee21142e382ed05fe01421c9c4cf010a135c14b816101f60f3423f838308260da403880450a1e0e4c40d8883093e158c163845300d6156400486bb0bee03f42e3865905da0bfc0254393819e099c1c9853f17d10e4e13384cf09ae11fc1b4850f07260d2c35d86070aae01ac04687d708a61f9a1c9c369106a1fcc0b8808d17cd03ee1c982e9070215bc2888513087e0da402280fb111a1fbc460857f811a2dfc1a540fb8a1a0fbc07d85550fc615c621686fa8aab143428782670a4a1a9421687f28727135c267847f07260e541cc85550adf221457788ba8aab155444682671789155626784d708fe0fbc07d80090a7b143428782670a4a1aa441a845111ad0e6619d849282c3001c28684d7099e143c39187330e9e099c3558aa5079a11fc43d8738810b1dec02281610f921eec0468085170505865c1877b052e01141b48391071e021424f82ab02c21fbc046869a855722dc04687e882c3099c2888513087e143428783ef05561a9430385c502c21f9c3f582c707320baa24fc889011a1f8a155c58b0ae2099c15581ba869b001c38d808d0e810a5e420829710920ddc0038727012e01143ec834d00d601fc57f8760893700ac557434d90920ddc2ac85f70b8e30541e6883f058e017c17840538062014a14bcb8310821dec421836b000e1c9c0228391071e0a5c03580830ec20d1e0158b06852f210441f82c70f82211c1f7836b0afe155a022c04503de07b440d4045808a20ea042c39106d21dec03585570ab2156c30385f70be215c42c185b1052e021403881ff042d0aae0028171021220941f7882c810b0e440388007055608dc04283470e2d02160388007010a1ccc1a3c049001a036a042c071000e036c006808500922a92155c2ab069a2f841a387be869b206c1a3c1ff02e22f0c0c942978ab617c42f3836910821f0442188470fb2096e1f7842d0835059e1b48373179e220a0a1cbd317d620da032c2c71625001e003877680bf21242298812808b07cc409401f827e050c3d98af90f99002640d85630a1a135c267847f0b9a220a003c043000e0114004801f16022c8c03381a916d5007e004804506d22e1a004c01f0a1a143c0328c1d001100fe15686908013011401f8af7001214345cf8563111a2b1c1bd863e807f011401f8209118900fe022803f02ce017c5dc888d18b6220a02fc16700be0194003801f0a2a143426d84cf0a22143c133825b057604043488259055a0f343f3425b84b630ec02f425b808a017c0d48b6882cf059c032804506f20dcc004800704b62aac45c425b836e145431288ba82cf019402283690012007c28684db099e143c4448c0304ce20a40b388a9158e22dc1ba8be916c208e412c865e82cf01141b48c0300120dcc1bc88b715562302080cbbf0cd901960228009000e007c28a850d09b6133c288806515ee019c080837b06ee301411e81070c7e0aec2d78ac7079a096444282ad0cd9041e2868b348203212411e856e80cf2cec4324065808a019441d806716f20d1c1ba825b108d019e1bc889d0c66211a032c36916f50116003804502020194591806680cb0404105800900ca143c1548045020e07940b38b93046e20a412587af014204e45964107808a00240808b95108608f443a4101808a001c00f850d020e040411e8beb00d6155c30385cf069a308c0048107008a001c080823d17d601ac2ab86070b9e1554302854d003e0a5c4448745110a0d646248766852f0a5c1a6c101047a20e4080823d1076041c022800717d6007c28a8511069a2efc15d866c869b08f411b824916e50a5e00f8c1e8203011414b834d0202059c41a8bcd09350d36022834d0c12007c286850f0d550d3608081070f2601ac2ac85f70b8e01140b3883510260d34415449b8a4a20b21a6c077188d059e0d4804482030404083c13b02621f8a080c101000e2f4c022801f00d6155c30385710b1606a460c881a820301140808bed18610406022800910e901160048007003e143442b804502022c8c40b810710a206b4430832f008e1b6a083cb23102e2d944324101808a0a1c004800710ae125c1c28870808b001c02f8107000e213409d805f10ca07dc03585590bee171c0048101047a0112080c86510ae1e8c1c1882a80bf00240038857070a007c286850f16f6126a022c837008a0c4442d4009800e007c28684db099e143c004836906da0dc41b587690f4e2bd45c3805f02022b1c1e68885104a059c12d410186da04020b3c2590f56031613382390cbd017e2868b388013001c062849f1646017c259800880cf06a40b340098012001c062849f1646017c5e8806701ea0d34035813d16520f3442e434d8aae181c2e7850d158e214c00f834c893f127c25980c50b1a08f4603849f0d6204ec03585570c0e162c2b880f50a79163624f84b3018a127c2b7c1a9106914f642487cf0d05127e00380c50012041e426885110ca1c041e68bf8818b0024032850f018a082c154849f18060914083449f800e127c29e8b86893f21441c78b86818b002400f850d0a1e031411e8c03071e127a062c009018a04ec09c82c11106) (q (ReplayFast.packedGroup 6 0x99c01f405786d61832025c47b0941011602288570fd623040458b16808b0dac035808f011a1f7200fc2ad07de10b436340098ef2007c03980070a1e002402287331036012c41d81c7038a1ff42b881a7111d012e022805f173e1e4c00f881b1746001c3998009025e01b402581510bea015c19881610ece01fc29a4057803e011440d805f173e1e4c5d1812f093e14d2025c06d029a126a022c009003e01cc00384db09ae133c287805f008a1cf441288bf009609643d58239086e21040e280170ae211dc45e8a9f095e22da025c05f008a22fc1ec801e808b017c004801f00e6145428984db09ae133c287804504b2015c0e581c50252005c07d804b000e1c8c38a871b018a1c3a07dc0570a26072c1b14057803e136c267804504b2017c3c9800900da0a8c02b833102c2136c267825905461454289850f025203ec133862f07ae1d5a07dc8130ec21e743ec80c58472046430f4057854601b426b84cf01f600ac2b7847700ae099c2c284d7099e11dc289850f106a1ee446b82390cca0d7c241832d0cb5012e2b88477153d011602f8009003e01b4039850f029a01140df83310096041c007802b038a0312083c06d00990316286850f1826099c06285d10a4a18a42a987f2818b143c1f787ef0ede04643174045803e053402f879300120ba409780730a1e06fc06c80c5008a041c46987ef11820ddc2bf410787de14941c9405f97be007a02bc8430fb2204c3ce836b011a06e2022c5110a2610fc286850f10861f642f98847085a19fc14986a48013007c02284cf103601d45c185631106114c003873309ae11fc28a85130a1e002435d80fd0cb20f5c0934045899e007c03a8b8309ae11fc26d8045104a22fc305853d00ea2e0c1ec88be808b0b0400f80751706133c26b847f00e6145428984db0a1e011412c854f00be06dc0e381cb038a04a40b482ab0732208c3cd87d70f021fdc16380a10232008c03f800b020e015a1ccc00704721c543cc8399034e1eda155c0070aaa0aac4118723089a0e6441842ab8aaa0aac1cc88b08aab143428786650d0203f430e42ab800e1ce4387871b08a6046430e405f899e135c23f850f0546017c1cc82ab1046204c418826717ad153e26784d708fe001c28a85130a1a143c3a788350f7222d41cc823911ae114433286810f9e03f40e581290c390b06267801f00ea2e0c26b847f09b60b0441288bf0c160f6429ec2590f5608e434643d9829a232a160c01f00ea2e0c3c984cf09ae11fc5a8812f09b6011412c80fb00aa072c02f82ab0f0220a42bf87d6855708e41ec82670f39017e287805f04ce199a151c0070e4e099c15540fb8a260d8a022c01f00ea2e0c039850f029a06fc29e80c51829007e00f8007008a1c5a062c2a30389007e00f80070e66011604b80450a1e07e407d81c4803f007c02281f90396071c09d82c10aaa153c0624571812e003c2b7c3330099031600380c50e79155604d838100f1153e022850f03f20714160800f012e01e417a804c818b001c3a7837701890b0609d801f16a2143c02281f9038a072c0e382c1084e0a8c06244278136109a160c01f0a1e01140fc81c5037e0a8e04b80fa837f001c3a785250e8d007e02281bf071e01c428781f9038a001c00f80fb0e6506fe0fc84a6803f007c3bd804503f2143c0e281cb038e06dc5c18bf500e203ec06241079812154207dc00f0091031600387230e821c7c38781f30046020c042cb5700b5011626b84cf0a1e011400f8779027604e4160881b0ac61e941e6847f1106002422980ff0d75007e04287c7037e007a042c1bf0581011600385150a2614342888085018a1de408382a3008a1ccc04b80fb093610942218331009a00bc01581de8937001c39982e90a1a1a842aa8331009a00b40158b530eae1932022c4db099e09642878267008a20945ad87aa808b099c26d84cf04b20114286850f0a9e1aac13382ab086e143424d842516da025c2898511047230041a586070aae01ac2218797066201fc026802b0ea9153e26d84cf04b2099c15580fb871a03ea24dc3ef16fa08e4416443784ce143c33342a3810a0a8a1ecc50f04721ea443d87b88557001c287872316b61c52083c0c50ef2136c267808504b20114003872710762104409879d1092025c11c837700be30340dc810706621f6403f876102c300ac02641078a1a0e3421b405f89ae133c41f847f00be1a32062c7790ef60214289850d0a220584083838f115a07fc0628297812e01e2062c4db099e0964003850d0a1e1c8c38a8733154a03120b0c1ff000e1c9c04b8107071e01e2083c4cf09b206fc1ec4085852e02143bc82ab0a9e0f341748161012e011428681070fc61a842aa83310096126c32681190ecd155644687e30a261434288843f0ae22222083c3cd05d21de42aa856f0a4a041a2b7c267079a0ba4067850d0a1e0ddc35583ef06961fbc303855700d601fc046876f17d20cc424d455584ce0f3417480970a1a143c3f98b1d07260cc4025849b0c52154e08c87728727234c28985110725153e26784d708fe058404b850f0a9e206c44185630aa6114c35d80fd0cb22d4c024454f899e135c23f82670aaa2094452854f117d155613384cf09ae11fc289850d0a22143c29e842508860e642aa86bb1162208c22688308aab133c26b847f0a1e20d445a88d708a2) (ReplayFast.packedGroup 6 0x51406d40838106009402d446788ce11b427042d385aa0b4c270453b83de099c5f3453783fa0ad4283450b87020bf2284c3a90285141e04d821689b70cac17e44d786de0b02267c14b00f112ae00980c2893f053406d449b95fa10fe0068048853f052c0fe82b5048e0a7a21bc1fd029e109a20dc3a915d10ffe217839a87fb0b0c175405f8296017a1fdc339009d0f6600b81868007000c17543d7841612a21e2c2c305d90b3e16482e6859b0b3c16684e08787082c153425789f20942127c24f09aa095a1ccc0a101a50e4e1688ac086eb0dd459f435f89c6142a1a6c03715850d2e2718aba85d317fc2b4400b8bee002a160c60517dd0af62de85ba856f16f42d642ab8b7a1672151c5bd0af909de2de856c84eb17bc2f642738bde179212dc5ef0bbd08f62f7857a801714ec005420d89de2b920e0c4f115cd06fe2718ab88373143c13a41b789c6141a0b4c4e50789059e28683fc82c314341ff41518a1a0fea0a1c4e5078504462718508820f143c13b41018a1e09ca062c02f155d024e04c8ab4800f001c3a7406b800e1c4a02fc20b1721015e08481c10b1e15d2025c2bd0a360ada013c5b30ba50026004802700960342013c02700ae08f4004804b15f2001c38a871b170214545cd81dc80af002457c84db099e09642888515004e0aec12e404b80ae017c28a851300922c1c036804a80af02941eb8aea804f002401380c4808b077c015c093042d009e01380970012017c0244027808a07ec11e8009000e1cf4393802b0e9e0ddc0f7800715f21c5438d8135004e01ac06e807f0e262e6c38740278aae181c29b80070a1a143c2928747029230d408985a10e720274052871f058e1c4c0b68027001500ae003871b026a07ec11e850d0a1e015c3bd802b0202112c255819b00ea004c08940d1800e1cba062c007018a1cca022c00915f2136c267825900890316564805f805a1454289850d0a1e0442025c12d1615011607a80d0801300243bc402b83f6117c2514009801208f40038515008a00ac3998885018a012c04c805f009a00bc0ec405f8ac6213400387330676017a025c02b110a0024022804b018b08245c981670fc604c4426808b047a050c035855b0be2179c4448c030722096c446402b8012011428885150576041c062802b160d041e28a823d03b900ae289802b00620d92062c23d000e03143954045820e002400380450e65041e0048045020d049e17b83d4820f001c11e872704ce143c35b4101800e1c9c1a687410e721d2c0f7836b058e0c2c5a440fb80d6156c2f885e70835015e1c78bce808b145400f8097047a2bfc0ef401f805e2b22004c779003e0024442804501f6001c3998057009503ee2b1884d00bf12c444740578132145419d8ab5009a00ac0f0404b8ac621342598888808b213440d80070e66011402b804b000e1ccc04c805e80970e440254067805e013202fc0070e66068c026802f0ff9015e1c88bdd0fa501162888515057622341f7884d04221434364403f871a11fa00fc01f0012145426d84cf0a220aec01f804510a61fa41568aef1176053412c8ba6808b00fc288851500120aec022814d09b6133c12c8671174d0116004801f00ae1e4201fc5110a2a002415d801f000e144c286803f0e7a209442988bf0fd20ab40228aef1176049c3f485150a261dac094805e808b214c3f482ad0a22145415d850f10fe210201fc5110a2a002415d801f007e011402b806701f6001c1a3871a81f7220400385130a1a144407d8723020220d41c18b7081f7144c286851101f6041c093c1010706073c25981a3100d041e09d808b06ee01ac2ac85f70b8e001c0dc8715079a2d0439c4101884a110c048802b02a103ee0e781a31021019e209888102761454289812900ce1f5c3f985af0eb2020403581b90ab21e5c2fb83cd0b8e2d043f34067855a022c033805f0ebd019e09d863b02321dcc1bb81b900d61d542ac881916bd015e004801f00ae0d1c0df40578a22145415d85130252015c3f985250fdd015e15680570a4a1dbc02fc1190c75015e28688d30ee60fbc08c8636808b220440b87dd00ce2194292885d01f604ec3b1807f00d615642fb85c703721e7c1e68b42807f144428a80090576007c440813b041a011401f80c500be024403c836907060e3408382670202015c2ab86070695041e5a6884880bf002402f41018a7e22a2062c0070a1e1c9c083871a808b220426d84cf0a1e205c41b8b1f00ce219434b8525051a0d2c338885d0c0e09642c083cd16ee214200fc0c50a1e08140e281750012007c41288530346200a00fc009018a08145768515040a143c0e2817503c205a40098007003e0e4403c809102c21caa00fc5110a2a0aec289850d024e05840488079070a10fc02288290fae007c41640458a22145415d84db099e011412c810107de068c40540458276220402285590bee160c5e18193046e036a0b0c00716de1c8a093c0070a261434288850f0e561f7442e809107de01e41c2843f10ae10b4363828b0d49012e26b84cf06620cec025410784ce315a062c5110a2a002415d805f018a099c0838347024d05461cf804c824f001c2878c570e35041e004805f01f7001c1a3872a818b001c1a38726811f156c035403f8a22145400482bb007e0d1c02fc51503b900fe003850d0a1e1c9c395871b154a))))) (q (q (q (ReplayFast.packedGroup 6 0xfb62d384c307da09aa3dfc20703351eae1c682fc85630a2c15847a9860a24d2339c7a90ce518ce3d589150c66290a3ddc14f07a11ee6037806d05491ede12183d48f6713e43a54799844e1e623d5c7b30f551e6611480188de308240cd46d387c60f9c369469989ce1e62339c699052619ca36bca5b14920694492423b84761b5c37847b3835e068c48b47af89f20ed411484e0875f103c1d78019017e05a21b1c06306c51eae527863312311a3e01c80c88cd71a3c149866a8f530a3414586688f4f029c05484e08f4b0294094447789ea11da3d1c3d5093e0f3a19ec345067a0122153c06f00da0a9a3a0c4130e811e7e27b84768f3b0a3415746598cb214a21d0c52f0be90e761d0839d00f1184622286108bbb139c2ee41bb83ca06ea2c6c58d04651e6e2ca85668f332a5428046d787ca1b5a3cbc3b309c1179e05d85e680fb13d403e478187c61e023c9c2f709451e460b182b28dbf2b1c1e7423b87be0f8436f422d843613a411d422b845608b400c436786ce0d922f9c4e70be51e26207850889bb13dc22384e089a7011c079447f89ba134c0cb847e8537089414d81008a8b151427f460b8a1e182a3c0c0bb09791d5e0ae87568bbf177c1e0477f89ee09523bdc5e104ee03c23bcc4f505ee0f3a3bbc21b04611dce1c580788eb30f7425ec4bd0eb11d5e1468756867b0cf401883448edf13d427045598a1e15621b3c35506fe0d9a36ec15b0c7116a61f383e90db915562d484e70aa9161614085848407080c0a382a48ed70ecc00c476995e61402095c0b501ea04aa3b3c4f5079d1d8e27a847e8ec32eac56e8bac8ebf0514055810c8eb314042fd84c18b2a176c26047578b2e17c216cc2d906a9149e27585268eab13c41e7474f803208b43a5c3b509c11d1e2c682b28a7714ec2d9458589c616122eecae10a010f2e24c83ca8b7b0a2c2ee45b39352279c21689ea89830ef426082328a7714ec214842f0b660eec4d5453b8a762a042158a308a770eec4f4842b134d0de609d853a85d70e2c2de414186f20baa069c14101a51c3e011805a86270c4c3874109827a0422303c4e50c0d0d3e1bd884e84830ddc1a7417d82fa09021a4c36b069101fe0a4855c8043008403f46b188221ac2306c14b0c191d061468ad48787053c1e1446d815611b224dc097093515be04b856e8e7b14bc08843f782920fda39cc22504a11cce0fd819e8e5f028c00680150db60b9a120c24103391c7e0b9819c884b053c212442382e2108a2e7c71f0b9e283a241c483090e1c22372c489090a1b92371c097042d17260e385c88917122c24486e2819b05240664611888e00621a4c2c50691150e22e861085bf00a418b82de894713d423a44a1894201dc25142eb827a150c175472b85860db40418b110aa11c9e07489f28e4703ac47c4591882204b22aec3f9021906ee0dd85910ab91c7e08e811712d901fe08e807f00b11c6e207856a8e2f13fc56e8232861f0c3c18d892a8e2b0c345394713864629ba387c70f14f60c9c53e470f863a0c7c5454313860e0c4c1888a868e032b845d646fb926e0c0c49844d18752160a23ec4dd09a20f5223cc47d09a211e236dc40d0ad51b261838a6a8d771aec505811b12ed1aee08e811712d11ac603183668d570a2c56f46a98d52239446c811911c51aa635488dd0236240a354c11d022e236a350c68312411a6e186831913b51a36479830111e11a0e186831914d11a062ca85b50cff0844159467187520f52336c92501ca23f2333c0dd11f9199633280e301d2260a332c99d01be27c2293c4990a4d197e1468ad50cb70abc32cc2bd0c29162e142858a8c9b1654119463f8ba62eaa319c1a9034a2912317c049001e0662312c1c50c3f089430ec27d03710bae161830305d518461c782fc8c1b081c620460b84fe2a62084c3ef02110e6609c839885b30ecc16c84e0884707b40c94351880a0d442114609816e02ec3224607875213e427045e3805a013a25ec4bd097e178a302c28500c607722ffc28d056101f617b847a803701f400d80848bfb0b1c2f445f78a6204422fac39f08850d8e20883628be708cc15586030a0117c610d8232824f13d409345ef932a04644a245ed8bf616545d045e787be17961d283bc8bc70ef42efc2330ba70aac2f0445588aa13822d1c5a30c2105861d88160822313c408845d1823a045c4b545cf823625ea2e6c20102f6066a0c1c1fb0b8d06060c0818309c115760f2855c8b8f05cc0cd44db8592136a2dec3550b7710140b345b38b6610a42178a348b672a142168a32879713ac29442d587660f2c16a84e08b6314bc2d7c4f104ba04422d6c0370191040e09c80a10205168601d81868b3b0dec22682ec8b1f01dc038819b001e01322c6cacf0b6d162e2088788886f10dc22145858a62148a2c1c40702850336052810a818f033400680c68b0314bc1a543ab8756050a2bfc493036d15f620e843c8af71054218457588060eac0b4457189f2094a2b6c4070ad70ea40b445698bc615ac1de456389ce14022b0c2030549156e0b1843282cf0ec40b3455984fa148a2abc7b10561048605e81208aab17f42804553840609c45ce4375880a0582069c3750aca034a2a6c5610a99153e205812c8847108c1d8815088830514055810a87ef0fdc548443b8882146421d453f812e14f60188aac88db) (ReplayFast.packedGroup 6 0x116c4ab8943011a22dc46c830d06da2d3c5a3807500e622d245bc8b711550ff618083fc916f116c4ab836d113624fc097862f128e250c046814b129e07cc5a78b4700ea01cc17f88b585de0d3c22584a912bd22b6072894288b718bc4a388a511b222b44ae88b508b6252a45ac8ad12ba18bc458c1ab128d22b645288d9067622ae0368050915306040e247bb8116250a317c89d114a23641fc862e84ff09fc4a7462f80da01cc317414582961eea0a0c95900da01cc45288d912860124072800f127e25340a08947049206620a0c959114a23644a180e5127e05144a0806d009200bc4a281f30282069c4ae414181de236429e895100a20ccc19d895312ae02340a048a592b203bc4a148a38ff60fe444ec93f1137250c44ac0e512b122461988829153d223e2578956911b12e44ab4005827e08e45a78b2d16ea00140c94133826604d449f824b129d222e22f895d00e201b4037888b11b2026414b85918b22255a445c45f03662572444c957013222164a188d901de2562441c94d15e22512440c02f128a068c422894a90ff0ccc028487b866611942c782fc90f3079c0f6894b165e25221b5c4b912b903e643a808d06d625641ff80f90bb120660f181e503ce07ac4a489471032257a43ac30112a200c417f804e8cb70bb4228895c82f705ec0b9865b0502077a438c2b51299196e0bd81730cb6076a437c33b00a121963b68151128d164625c894a87f309244a642d787120b5a13fc2451299014e16382c512a6254419680528127024c258895c822706ac0d181a912ba251446c84b30126255a03fc12f026604c449f894101560fe403f811304fe164224dc943026211b44a0415182a2257422dc1a7003e25120a8c8450666254c29f8951012e07d4229837b0586250c4a6849b129e014417f833b05da05444ab42f188a60b0c1bd82f082070e64586810288ab116c22a45438656150a369c6d3125e0c3453f46d386020c1c49c423b84760fa43694861974a198e146828b0cc51a4e515890b01ce27c2337c66f05261a4a42ec0e701da03bc4c0484984fa212242dc4f907a5215e39a835b0e75214642888768ecb004417e40cb89c6098c3b240338066032a429c4e304c61e12428c4f70f0920ce419844f08a222ca419c833089a2082427c74309ee1c42426c4e304c61cb2424c279028e04022b4c569142606b448345698366069c48443f1874a15a41f8466185160a34330484782c61632422c09700a12096007801705cd1dbe1d4876e8b9f173c41248319446038c4fc458d843a163240fc159016e266a2f7c5ef13111aee4b78a05023626522fec159016e26522f4c3730bf903e65a387f681ef03dc07c85e8876f046c4b843758d76207a0a8cb971061042e00a83b706ea042c0a8465985161964158470f85161c3c15848438e92230c18688ae810f0224043885487b300ec1ec82e69083138c2484795865e12522e1c4e3092913de27b851d0a3e145c27180e101d603b42e183e307ce1f7c3ca87f10e32098c13082470576025c02888410676110a420c4e50dd9170e07680eb016a210428e851f0b8604b2420c0bb1081170e1a387188b7f170c2df455789d2155a420c4e309ca02dc324483f8176192227bc0bb09ed20f617b876389c6121227bc4e309ca122437b447789ee09621fac4770ec60d5617b849485af0b5c1fa8354819b03340a84837906e15aa3d9c7b300311f3e0a487ce843f087c119469783ca023a1bcc26706ee0de40af869690770ea42b5814300722b1241cc56d080e20de01c8142906b047408b8964906304d4046855e905b20b45258a650346297a416c82d0362069c527482d948a06ac521482b9056046c08b89749057259c08e8a08903f207c4a9478b8f16251a414c011009920964ac8993023226a2411c98d0232268240fc9a30232263a3c5c98b0232265a242c489090a1c22336c78b0cd9206e40d80ef01c627da40dc8fb01ca246a3c5c0ef01c627f20bcc1790f1520660bd845f0335205e1f5810c902707cc0f789ba90231164270480b8f4e030a403c2c706e60bb2085c14902150dfe017818686cb026419d83a30a720dfc1b248038a5e110a3fdc17b040206623dec7fb033e02bc03980da8cb7025c3de402d805a03221e5c3cb0422196a2bcc1ff18862a9a1ffc30907fd0f062bc8ae2817302e41e044d589be13541e94801876a0f5236fcabd0dbd1ff629781b68003000458745a389da168c56a47fb82fe06723fbc373166501fe055807e8e1f1c3c2da47f382c628aa3f7cad117551c3e2d3826b843a09aa312c40d0285081610281810c490e8620483a08807020438743ab88060eaa3e0c50f0f811d1e3a38baa8fd7085410980788fd302f45d545578aae13fa2c6c58d05611f9e018804e8f530c4c49787a912791f8e06b847c8fc3035c1ea87ab07a51ece3cc87b28ae3137c2b8446f88de13822a7c2830a9d1f76209843c8fb3053c15247d7825a04a405285ac8f2f29440d2891c8ccf13e43cb46658cca242c33388ec8f9b08743e6474b89ea1d2a3e9c51b02591f3e0a781b88f9b0a2c13547c984c609423e3c129025a1f040528b8500720024165c2cb00311c9e39389a911ee038c4c247278f861c9c47f47c381ba037c48847c1802e004c2868113160a01d42cbcc2f001108c62cb82308987249453181a914b5)) (q (ReplayFast.packedGroup 6 0x223203fc00b12be113c4a5838f00be2574002805380f20824458400b80be2574005844b089a254c029888e809b01342c7876480a70264448400b80be2574005894700a6069c4a2405380a6255c03f895306f6017c4ae833712a20c1416182ed0b9615040058947013a024c4a58151129a24fc11c894f03fa0baa04ec05f12ba108c0d581a71169002e005807f12a60dec02f895d00a6255c19b8951060a0b0c1768b97128617344a481f1016204cc2af87bb1296060c04e40b18b9a1ccc38f81da801701fc02f8497001611e4058802f02e6006422284a28163125c02f807f08f2228c04e40ab83d62d3a04ec05f12ba014c4ab8337128a01fc4a9837b12a20c1416182ed0b8a2d744a4816d037901fe03f838112ae014e02f805280ff017c4ae807f129606ac0d88947128a023e0b9837e80ff017c4ae814d1286001404b87e5052e1db44a481fd128e05c40a8894f028e24fc09a83310472255c0c9814f16ea0dc202fc9430282017c4ab806586760b0202fc94300be04dc4ad83cd12a603e403f895480bf001402f894b012e0194034808f12be256c1c4886480cb250c4aa80f900ca254a047c05f12960014034895f011e0ccc2b782d110f622044a3408f80be0b144a5406987160cb2032c05f1296025c43f405f801600143a9875100be254c4a6833300a2036c02780710792090c0088abe80bf017c4a8803180620fea02fc2c306020db440c814f1625015e1b683010789014e257895c80930b242a1402781360b7a005c89d004e002c4af8209128e003403781ff129606a402488d88017017c0138057129607ec4a38053001602cc59281510086236202fc0ab1282009c02b894b03fa253c0fc894904ce07ec4a3817100162f9202bc113128e015c46c8013015a02bc3a98751036a25744a68249033a118c4084057804e01bc21f4053815625040988942804f001401380790276253c034894700a6257c089894b129a091c15a82a680a701a44a3802703de257405780ad0ea61d4422a84a8804f04ec4a78069128e02ac4a080ad001601c41b480d3011e009c4a9805312be017c1c8838b00ca255a029c1131296253413c829e804f01a44a380d3011e25240b8836900e204ec4a780ab1282002c04e838d070e0e3c4ad895512be04f41f7855f00ae009c132824100a623640d4894d053e252a032c95b12aa04f4058806481a704ec4a78069128e053c0f3895712be044c4a585371299023e09d894f011e2534123849a811f0da4038813b129e01a44a380ab1282002c0478b2101a6257c089894b10e2085a069c09d00260e441c5895b12aa034c084413b81562504056809d00260a1c0e2813b164207b41c8838b12b625540848267034107b60e28069128e02bc05687530ea207b422a895d03df00140d581ad12960a5c46c41ed8952071209dc1c503ce02ac4a0813b00160014047836900f207b44ad81ef06da0f344a941ef838a02ac4a0813b001601a44a381e7011e00141b4807903da256c4ab84270132252c0d488d883db0dbc44441e7800a01ec0a78079070a255a0e2c00512be079c03d814f00f2255c1c181c4834306844a441e792be02ac4a0813b00d2251c00580b3169e2d1c0f3895305e20d3c4a882ff0fce011c46c41e7879a0716292895a816702b4055837d06f6256c0598952834318740e2406987f201a20b5c46b08e61382069c265038901a600981988017002c0f180130332002c034895f03ee09fa034c00b03c6027400981e7070a0e3c1c8838b12ae254c4ad895500d2068411b80b101a624fc5c685650fed034e009800b03c601a40d087530ea202ac057824d0496253c102845a81630c3443a88d880d3079c1c7895307162554163839112b60e144ab800b00d2027400a800d0ea61d44225845f12ba0c2c17685c515f6034c132822b021205ac058894081a7079c225838b12aa0e444ad838f12a6002c0f1809d002600140e2894903de253c154860d046e034c49f41e78016078c009800500f2079c0e2894903de253c0cd888b1105079e0f1800b002a003400987530ea208ac1da819b02d711a4237400b83c6251c0fa895f094e251c0f6894903c6004c0e281f512be0e2c4aa838f12a60b1c1c8895b093a255c0f6894903ce252c0f9894f00d2027400a800d04ca08ac138826d12820fbc08485730aee2d1c013834912a217244a2816b0016007446c853f10ea196a24ec1f512be00141c2887888b707bc4a4437186e207dc5a742c58932254c1b684af12ba1274162444f871e0014196c1ff052d0bae04b8b8a85bf07fc5c842c5829e14fc4a18951026e0c045a541bd83e206f2160c09900a1053600281e303d60a5c4a54147834e06ac4a280c51295001645288d9000a0bfc455400592b2116c4ab800506de256c0a688ad127d00164a18005129e052c0a0c895127d001622d8957029e051c002893f029a05044ad40058c5e251c22d8957029e07cc002414f811a250a0a3c44b1136254c22d89570c5e251c45288d9128620a4199832d12ba25444ac844f085e257c22d8957025e0b140a382c117fd051e44d895305a218bc4a381f3129e051c0a782ea858b116c4ab862f128e04bc4aa82c5073617642ea85c105820b7c0f681e7116b25144a481c7129520a644d895300ea01b441482fc913718bc4a3889b127e052c4a781f3025e) (q (ReplayFast.packedGroup 6 0x94c061413989f204e441d8249018e05644d2899711ca26644d6899f06ee07cc0b88043052214d209cc671018e04ce0ac885d11c903fe290851b087a107c21085810e7a13e411f82470fda0a943dc820710de043c33880c701fd043e28f8515078e0cbc16a8abe8207146c29084428143110c27c8385094e01bc0ff820910de03fc063825309a220ec3388143014103fe0ac881f11ca06a44cb40a7857e13e4142851f0a2a029c1d482530ada04ec06180a10f32028c3f182790389029e000802904fa0a1405380b7018e05644ce40a78c4e0f8c31840a18f5e030a014c2810d9d006e05e86a280030a14290851b0052094c2b684d10186028c052800113de110c19b890501c6283a000c029050a00042b682530186029c05184d10752148428d843d088610841ab833706ba0e740f180a113e628ec488897b027203fc00d40a1823206844b0402980020334142827d0a42146c063817b0842043c05083cd016e264c4f184430b9e26a41ac81d103ae07541ae813113ca272c4dc89d113be0dcc16381e502da00a404580f70375028613e80cd050a05ec210810f018e000414085210a36040c15082a503fa08dc0f1820b0886173c1ac80b71352264c4c289d113da279409880a101160ddc596410382f6108420f80010a42146c221827d019a0a1408780c70502173c1ac81d103ae075404a80790206082405b89a9132627644f689b913ca272c0b683788207040c0998a0f01ba27ba099c117142a28840d18a1a820726e44e881a3139103fe28f851506e60ddc51c8a4108ce2a8a000c28504fa0a04290851b02f6104c000828705421ee422180ff0bba18c4081815281ff148428d817b050a0a0413e80cd00021ee422182a1082603fc13f81030ada04cc0a9c5810e7a091c43787268207148428d817b08420a14140827d0002110c15281fd0ac2031c1d4858306ba0d340ed40ff850a0a0431d400184fa0334142817b0842043c20f851b0a2a147c2908281088600041d4858304a615b419b80b50186028c05380ff17560aac2ca86030b6a158c081863d09e2160415381430f4d040e1458153056103fe31180ff145e283c08189f281ff03fc0a9c92901c6280207fc2ad051a206c30b842709f207ec12c40018842043c20980c705be03fc31486230c4e05fc168815302be0e941de89d913260fc41e685e1051e278c15583730466087c00082210bd103fe06382c5051603fc4ec813301d21604032892885bf28bc4d482df0516064a16fc6290c4e05fc16883a5077a033c3bd42c58c6e18d40c982c485a3188c0bf898513b2264c081c28d0205050e22b84da8267193c1548649058a18c207fc4e70a0217ec2ca818301fe050c31340ff89ce140430182bd0bf6169c2ca821d05162eac0b381f104fe1f2c1348699026603fc0af841903d605b429a42cb975605641e042c58c7e1792154c0b7107d0a7e355860f0f99016e2a6805a84f3147c28a82a884630564387410b82ba0ac2066c10b083a09f414280cd050208c20b3c5550f99042e085828504fa14841d881670882216a118c60904f107c60f8856283df058c0ac862a828705fc25e410b819a0a1414085210a361b3c34586550dea02f43ab857d0e0903361d88521050a09f4140851f0a2a146c20d810b09e214242b5834b054e0b9405a80cd07260d6c10c80a702f20b2c11981810b2a076c2da820f0d6e1f2c367410b8db6042c15f85150a3e1484142841b03de13e41d8829f028608c439780a7055305ac12a429f83de0a1414f410b83de09f429082850836042c1a882a8857f0a0413141ef8502097c13e82810542106c1d882850a4221840a1857504621f9c39781ee85530bf414f42a789e220ec1ea429f8aea0ec427c83d5014608c214bc7ef0d5506160c285bc84ff0a2c2ee42798d6e1b3c423870484db13943b7410b86a6042a121c50f0485099e1b9874484cb0db41fe4253875220e2126c3010e55090e28a87c681c303843e14241881217d211cc22709b908d601b8ad68463030c06380390755042608486d306220c24181892c82130424118831d062a24ca118ca79064624aa084c10914f5085e3508a6e840b0cec19c86b083ef081c0cf41f587ee0f520f8c7b1056104260848a8883df20c448e41ed89ea0f520f3c3d501461e8a0e2c25304aa081c00541bd89ce08745d081a70462164c215852a834f17b42b141a181c6039446f4193816e02ec31a4183974208d40bfc0b70176189a0bdc5210a3610f2054c0a90ed505861c083d0819b03340b0410d814a04320a8c79b1755053e24186e4829b00bc02741478b9a09620a0c159016e1d1a09ec2f707a104ee00a8011018504ce05d80b70c85044e104877282131b4c18c893481f3026c55940d38cda1a4a059c0c70cc902ae04580aa813b0a0c15d40938a321f4a03fc08d09ad01a6037819880bf05cc2d040538ff60afc0ef4005800a2212005c17f0335001603f844b013a0014034894a800b0274005895f00be2574002809312ae0e14029409380be0daa03fc05f12ba024c03f895300be2574059894708a201a40d5894a80d301fc4a9800b12be017c4ae8943000a009c0ff806912ae01e44aa814f06da0c2c1c882c712b60bb42168aa88167002c4af817b0de1027602f895d0127025c04c859080ff017c4ae800b12be113c4a5807f0132) (ReplayFast.packedGroup 6 0x1de20e4c78b106a0edc50341c5802a06f61d987a283770fdc1e8419b8b9a066a01ac035006e04b20d8c2b9086e10f20cdc19b03f607620d3c0c309f21f820d0c4010a45064e2b8800a830720dc00c417f8002077a044c1d901120772081c0d7020505ee06780f082e30334539416f84c229d20b6c28502cf018c208812882cb0a140b24045808a07620b2c06303bd057e170862482bb065c3cf415b81361db20aac2c305b9054e10d80b50e2d05460d18720828326f447581a5136104e60c88996826715a450b8913034a287202dc21b00b50476142806303c1046e08e85ee822f045c08d8119134d045e002811712f1047635d811d022e258a08fc5170a3a10e2087c00103c1042e13e8100820713e41ea847d09b2137c08140f3858603ca081c6670f6503ce1bd8b48819b29dc2598a628037141c03b801a814314bc21c4089806a061a026c33310f6119400b804d00de066a014c06d00ea0e8a00ec27b0201006e04d83a280030a1400d801d0cae000400d80cd003a00a413e80890d6602dc08540898036033400e802904fa057404480a10d0203ca050c0290112179c2ed85eb07be0282079c7e90d5902860ae857a811300a40ae801b050a0074044827d0502148428f85150142040c13180b7133a047c119859b0a9203cc087411f8752086410d866909f2071406b80c300721422081c02904220502050c02902ba006c066801d04fa1bac09986a2803b00a4044828504fa0a04290851b0142047c09c815102ba02dc08180c7133a097411b869f0bce0f7c2f085db04ee0a8c15585eb003a060a0a8c029050a146c29080890142047c063816302a2191209cc029023e0334142851b0a42022405081390c86031c0b18151817604c209cc51b0a420a1404480a1019a1ba408f8029050a022405e815d0a36148405080c702630f7c4d4411f819a0004142851b0a4209f404480a10052047c352864b0dce1fa42ca85b502b219fa08fc6af0ca203f411841058ba61792050c34b075215ac28482a7014204ec19587aa814313c41d4810481130a0400d80a101121b42087c41b0d39042e16586fc8113043c000801b019a0284044827d0d722eac2c985950b4a16d43e680fd02161bf2081c0fd02ba1c3a050c103011202840008281023e02dc3658bab0b3608f40ad8ae2823f028404481030596043e05b8088820b20ec1e9410384fa1ada050c0890002033413e82810a36028434886c7041a1af40ad80b717561e6c07940a181120004066827d0df2056405b80a081e70f9426940a18142146c10686d881430f9402380f302a21a9a044c2850ca9016e27487168037016c00d8761090e016c00d8089108e022400d82810eb21afc20d86c28113016c00d8001019a0a1414086cb0ca20b2c37c405b84fa000405086ae803b056c07980f1023e048c2198089003a016c1cc40a1850209f434a80cd04fa0a14000801b01420f9c31481ef0be612fc280860104ea15ea050c01b02ba0f9c05082b30ed216d425f864c814312d40ae85030c0209d405040ff8302076a04fc33706c9006e00d82850502027c1dc8192813f027c05a85210ad5027e14086c3003702dc00d408b9492298c0d18a5a8037022c05a85210ad6006c06682850516027c1ee81bd01fe105432140ff85161aac3808615057a06c43e5409f80020a14328408b8036087400080cd050a027c14584e703e209fc2b18419034e059c09885fb0c06169c1f682bd04d205bc3e581e5011614d204fc21d0c960a2c0f8827f0ac6105c0b3815502ca17ec301809f020a169c15e8b2104d21a5c3e540a1896e10ca00dc27d050a02d4290856b02fd000614280290206028400d800101fe0a24290851b087a104c087865e81ff02d42b682a880030284014801b0a3614840008289044610f4209858d01ca168a00dc0a10a361484014801b0be2164c21e8a930e81006e13e80290206028414280b50ada0a34276801b01fe14a454b8615057a12d43ce40ff851a05ec209865f09621c0200dc01b0c61028628d8521087a00a4050827d050a0334000810301fe19a4209813904fa198a09cc70115be185415e84b5055d03fe145817b082604e414b86210d0a03f407f87cc827302d42b68153017a04e433e8117053d054e31083e30c3104e605e8677026703f4387410381420a042d840ff8b560adc139861515b20fca053c0e511c1028614280010052028405380ff02060aa40bd841305162b7c30a82bd0f96043e25a87008207028401485210a361f741458bab0b26165454985b50a5a12b43e540ff89f2148428f85150a360ea4129856d09a202d406180a30f5e19c41e98413083e050c1458bab0b1a164c2ca80ef01ca2a4c2da84430a5a1f2c19b84b11201029e14285210a3e145407f858100520a1406380010e7a0284053821102821912053c28b0a42146c05d858d01de0394221806511de091c47040a1850a09f43168029050a146c0538521016e02840e681c90886145428f852101fe02dc063858100ca05642fe881f035e2392050c51b014e1cf406685210142040c21e841f09f2147c28a82d905ae1eda081c0cd158d03fe2c084f90752094c2b684d110760f4c153813b0656107c3cc8abe814300a405385810a36000439e828504fa0a04290851f0a2a0284081843d083e03fc0328139079a043c1148133018e)))) (q (q (ReplayFast.packedGroup 6 0xf615d803d15f9010623680c7008223a43548148808311b4063859b04b616642a3848105fe010c0a181a5035201041ca832f066a02e40c8861b06ea114c25d40b988da194c3448375023608cc25d818d173203cc09780da8083050c0218041020e0cfc16d81390ca61bcc34480b906ea045c1df818d031203da0a1c9c901de265a09cc0430082063c0c8818b0c3619e405c8375022e0efc07bc0ef06da0e9c07b8986820f0cac1e6843b028616cc29d80ef0de604e433c40b18012031c0538009018e083429881c9069613c456d834700620cec199817d000b001405881c1020e052632981910c3500f60098b99033a050200ec009041a0724063814905ea0bcc298834b06560ccc13d84f115b6138c00e82bb030a1fac0e3803c803b2b6c2fb801d018e0ad40a08b990305052656d85f7003a09ec298834b09e2138c0e28149056a07d40a08185068e00c419d8afd0f460d8416b83d0829309ec2788adb09c606e2083c3750466093408b403d807a041c085846d0292135201ec1c3039600f20dcc1c5030a1e8c26f83b103721d7c0dd41c784f61fac0e38849020e137c236814907a507d65cc8afd0a1e1e8c1e883b107ee2b2c2d08187005e0cfc1c18435084905f623681f507a10076547817d03ee0072106c0090c12106c0e441b1938e272418a89c2801317dc56d8009056a06c40b6400989e200220f3c0ad0e9507961a3812c839314c4278857e8383271c00289c5049a270a004c53115b6138c54d8a9d04ee0834004418580260034566813683072bf40534161973216b20afc9b513720c544db406580ca029a0a0c141042e06bc0d489ae82ab0ea40f341438e0619440e4868682330f941f086ec821b15ac28c81c0820b04142f841038a5e040a012c30100490176006805c814313cc3fe84070752181c268883b07aa050c20f81610141040e2988230820310242ac40a58a461334080409982be060a048c55303b9023616983ce80ff249c0d48a6680f70534134405d8026040a02cc25d06bd0096132802502a9000e50c8003137e03ac52d4003830a245c5988a19051a000c1118a548007026452c836d1432296c02e8289011a17642eb8b4716aa152c001809112fa286401089bf00f601b402c807f022a04641f5810d142101fe03d806d0042016413380a480bb026452c8a5d00ba10b450c405d94ba0a444be8a19013229641b7828900f6017403f8bfe80bb095c04c8a5906de061448b8097149e07a40f28a51149a09ac2eb854b00f6100c521817516ce09c4147805c84d70a2404c8a5900f60e6a12bca6104d6095a148ca1901220a32111c22304ad0a3e08c8a1084af293c04b8256851b061448b42238132296425984b914c2297c22e82228513026452c8a5b06460c541848321122e294c52a8a5f012e012452784b314c102964df80a514ad09ae04c84b314b1029608a8119142202942ae40998132095e48b8a19030b03bc52d41678f1e1e34291412b8f32095a07ac28b00c603d42da85950b4e2eac095826a81eb1f2c1078167023a03d40c2427f801e12aa0fcc1f904fe243c184891084ff0c341888a3c83f328dc4868323147107c62a88b4700ae112c248412d84fe04b20efc51b176a1f940ef40e781ca039c48940e183f2142c0f840a78e4e217405380e10e45029e42e80a711c901de03b8c4285070194401420b801a082a134c34704d2014213fc7a5005900fe1c8803e822f045c50681170ba2264213cc5cd0f7e040213bc50d080a1612127c57b15a61792094c1290d61087e2b883d4832713cc2718193049d087610f821c84e70a0c14c82b882ab16fc0aa412980c60a14208858b0252029434741b18aa618120afc3ad02bd069e2868ac700120e3421285110a26145428781fd0fb20ad40d8419b8f021bd20cac195033504ee1d4856b106e04ec0d3403d807a0062134c09703c106562e681950089068629981a084a7270447781a51365090e3cb8a46847f115c23e401f868e007c0ee42339056208c00240a9803202a405183d284631984337422d94ea28b407289fe844701bc03884a8844319ac145828d0cb9068628681a0841b2b1c3d180150dbd03ee1b780fa83f308340fc832706360c8449641f18f520c4c18781f0843f1a6c4ee830713c1087634688f484372cf4593421791ce068c474420d83f2083418e83151275083649883231505082e00a82e683f307e41058317063224f2105c939063e2a320f7c1ef14e21c5449241c983220722103ca3f127a038c50141f9950e29fc192892e83e700e417341f186261bea0eac21703aa1b2449141ef83de248c184892083df0c4438941d58d060c0448f4169823a05940fc88a882a707bc0a983e907c619d420d867a82a707bc24483e302a605a4362864702b20a342ab416982a607bc1f484e9091205a427f8603057a106c0ea864082d3106c360415383de0f9c1f183e90912054c36286d50dde0a343808413073e10ea0a9c4e909120ea4207815302d107be34586cf091213a427e85f90b3e17ec2ca828d09d21ddc2a281a30459078e0ef87c503c1075e0d48a1e80c301840ac86dd0d95023604681d682bb111c0ae41db8a26090a09bc50f0e9d01fe09b807e83af0db41ff40618c72058c32840118022018401c836683ab05642ff41bd802a0be40de41d18a3607620e6c3b1083a) (ReplayFast.packedGroup 6 0x3407787da808300343a181af10b1008e01c802709c61b840208023092a2332011c6e1004e003405487290e621cdc0f483030e6a0d5c1ae873b0e1a0dcc0118081010a02b609a871881531b84006851f063a0c44449835d03c1010638e87ff0622202201cc09d0072138c3ca40398e92233417b802b8a3a147c28b86e10056010401c84f702cd0276006884110be1d24013803f835e2032013c03f004d00f600681ad03561ca2013c0a9090200f426484c5004e027405680b108f6161c05a877481631d8c05440ad807a02a4013809d0902132426280ad01621c4204ec481001a1324262851709c61394242860908f62bc404e82628163161c057c47b0ec502b62718261019e037c056800d036a1e0a056c4890902132426284cd09c6161c23d82590e1220cc1c283d6804f02a441e8026815300f4006851d0a3e145c05480ad10be02c40b380df0f6a02bc05ac00d0a3e05cc12487fb011102c6006885f0b0e02be0d4882e815b138c01e84911732009c006851f0a2e098c0568afd057502b6265812681531d0c27284f702c21c42013c5c30dc202943a4802b004d0296271848a8083139419482ce807f00ec006851f030e0d74020403d801a212c3968877007a06a4001403d8a3a147c28b858701da00f2015c327063a227a013c899063e2332010c1ef0dc10036006802b004e131405280d90152132426580210ece00fc3f5407d81de1f42010c0210152138c1aa4021804e131405280a90a3a132428b84e309ca01f423d83cd087a08ec01088cc814b009c015800d015213142668255056a11da013c0a90996009c23281ed0056092c28f800d0a2e092415c40278056009c12480a50fe21ed428e851f0a2e038c06e87491752059a052c4e30056009c12480a90996049c2454027815200ac006851d0992147c28b84e309ca21f4244821509161bdc3c980bb007a031c1398113004e0d8a015c51d0a3e138c272802b04c20074428402b805601d427182610e5a1f7c28e851f0a2e03a4071803d16061e82015c00d042a084c28f851709c6098439682b90fbe133c07187a080431324271848100fa122a006c0a50042147c5da84e304be02a426484c5098e132c0fe85070056014c1fa80af07860f4c00680da814b008403b80a909c6097c433851d0992147c263851702a619cc05287fb16f60fd2010c4c5099a138c01081fd03f61f22010c0a909c6141c01586e3015a112c27184e505fe0bdc131884d01961f7c439886d06da093407182ef10d61e842e280d70a961a3c0108852815f138c056c4950916098c43e40a989c61244271848509422354050c4990e0d01e614280f480d713ec0b7406983ae242a00cc42f0cfd003600680ad015e028c428845500d6275a006c0af01aa00340ff801900f20e443bc4019801a120405680af0032025c1a2400d81ae004c05080690902003400981871059028605680af0032120419e401988ce0bdc1e684e3023e006204cc3c90efd00c638f803080f70a0c290807a812302ec260406b945a03ac53a405580c6153a025c0c709ca202a021c0bb0dd90066272823b10ed00560b6800907521394236871b018202fc092804309e21e241ea81db0592006411a801480871c6c05f80c1083600241d484e50086015427a861100962abc068826d012208bc0bb816880970004004871b024a010c06080bf00aa1844025815300d60264287867310d1026638d80c1017e184427a812500120ea4272826d012208bc0bb80fe8123030427a81bd045501ae5c282a104de09b2025c091009501560218009083611b4247814f0459010e004826080832ec40f04015830205fa004c40d0ad60ea441b80410012005403181da802b10342b58041075220dc00a800909f213941668179075e06040b240098012030a020c3a90c49005611382290752103404c400980120b8c06340099732035c00a800d002613e40f9880101520e34004850f0a2a069c2cb8b3d0111002606b84f90452139440083b5081a04ec0b58461001a013c004848b0142001403081328013081c0738008807b1e143c3852280631fec39981d8803b07940634009920203bc4fa4005800a14c427781b7091a002456d86e1003a00c442287e700a2178c027814d058201bc007815f033206c40d189d1139a0c544e740318a6213bc0db8adb037a138c018823f007a0ea41ea83d3014e0d3402080390c49010613f82fb01861e9c09b81a70436165a01ec031018e029a018c01d0062031c035803d0812161201ecadb0a6213bc0db801d0062123427180c700d61b84020803d093e2e6410581e7043a116407c8140807b031c23686e10b761d9c01e83b501b600a40fc85b3085610bc4f44041818e11b43708457079a079c2dd80db005200f408c85b2807b1bb434386f902320412018c40d1075007605a86db0c1100160e4841b039214c41a5801d06660cec018834715b602c42368009018e0834002401d89c617dc56d84f10162083400480c700d61ef400e853103920d2c2408001007a083c15a80410396074c02a82531026010c05c80f705261a2207bcbab0b26166c11e8a930b32151c0c886790c36126429382950242048c25d842d01fa055c07d404195b6031c27184f100d61ef4020804301732edc35a4043828623a2020c0c715b614c427184f100d61ef41a580411755)) (q (ReplayFast.packedGroup 6 0x241ec80e10012090c03e86d680ab01dc02a401980ba039c032849914ee083c07a804f0012006406183df018100660018191009e03541e582870516006434387390d5d006624c84810032149c209841508520214016832f01c5006630986150a8e0af400c84ba80cb017400486f3016e013c38183df0fe5017605180de80b7037c013801700ba01aa02ac097018a14e407b404b8986019c04540278096009c04e891e809729b40578924808702e405a8924807300e449080ad14d100e605280b1123d00de013809d0172247c5508920802700b404e8918801f004c0078492805700b402580a90085005e04e80b91241004e007801700f6016a007c08d0026003c30880d1002e03a43cc8055013602540378b19005600240cb800f002e1e64009861100e2026423f803700720324032406f80de004c007861101a2005c074879900e2165c0158197025611dc01c84a708fd02660388b8680ab03a40cb800f002e1e6404680130c2201c4004882500aa00dc06480a70073005c01c4037813200da01cc3c9048e165c01c40e98026023403680db01d2021c07040e981ba034a046c07100de0234253815c811b021c06f407d81f20234074407b80122092002c00500f90116002804480bf001402f401180f6004207cc103002103de00281de80ef001403b40f586be0042079c0051769006e002801a81df064c0084061800a0182076c0050fd903ae00286e281d3001411040e7800a15e2072c3a10021038e3aa801081c3044400840df837e004206ec5050021035e297801081ab13c400840d189de0042065c0050d9d030e00286c28183001436540b7800a1b32051c48d0021022605586f4810f001412e40838b020042018c005032a00c202ec00907b100b60168923145203bc539402d945229cc07280eb13f627540518009005901660e1810a80af1bb402180ab0bbd011e02388f6809f1cf4008404b91da02d44e94005800a004200ac92514da02dc538400d811205cc0e84001802a13e4000850f0c3e012c06b8817010a021c02b805d001a1122025c4f904b209e417b80571002205a00ac4f900021f3c42480d9053a04f40a340098022030400484f102aa016400283a9081a20dc12e804f01a20d7c2498457002a012a02cc4f1000a002404181550a321424195805881830014004825d021902fe2e786a9013a045a05cc3090dc102de18386e0816b0c3437040b186221b82057c3190dc102b618e86e0808f011c37040ab87c21b82054c3970dc1029618186e0813b0c8c370408d87b61b82043c41d0dfd02161d886fe80f3104403c400d87660032041c0050b5d020629c810e80fb031c0308609135101ae232863280230044385405f84e2080a02ec50f044a00aa02dc0e10dc100460cd80090836004202bc1cd0dfd011613e829b00890156084833f0dc10036006808c8083003402e400b801a002a01fc00d0c1500f600687bc8077003454d4039801a08e201bc00d156100ae00684e0803f12cc493401182a6004427d85a9091612540354011803e00342058533050200ac02a8a9b00c605b40d080110f82061c0f1401f8912195400f868a805f0754370402b801a0402011c0910bd5007e05b805a801b008c28f800d005e061c0ba801e801b003428f81e1068e008a013c3150dc1008e01b803f004e008c006851f09c600e40ee802b00761cfc390872d0e4a00f43a4849505fe112c2718261046e108c2c48b9709661d3422e8040807713940d481610efa03a43ea4037801a015c0ba8187006e00ec394878301da216201dc05702ea061c01b803b039e00fc013802309c6017c0da81a9104e1d7440e877d105e020c0f8882101da12cc22e88ce80bf008c02b81cf02ea061c01d803f004e138c39f87210e1a1cd401e84b301061d243a681f108ba1cda02bc0270071010639b880700ae215a01cc03900821c740d487f4808306bc0a84039801a1ca401c87f8807f008c27184850922230c006885f0966128446a4027801a147c01385cd03b2003428f81730111009e01f802b004e008c2328471118612cc46a403f8056009c011803f0e92117c3a684b30e7d00fe0158027004600fc45388af08be12cc459403f8056009c011804108be210c370834100be00fa020c02b0896008c26484c509c611d424a82ff008201f404088a100ae17142a58083035e1dc458d880e810312cc015407d801a021c27188c7112e07ac079887304c209141248887027e1eb2020c05f008206bc4024041896606bc407402b801a1ca40408858804f003401387290046215419286e1090212bc43184710682003402f8040804f06d401184b90e7d008e0428027004612041a182f700f9009e0158027004600340da804183661fe2015c02b06ae1cea015c08506521cdc163802b004e1c74006872900820bfc011835d0e1a100c2a88b470b3a201c3a6844b04121292042c0a5004501f63b180228083008c24084c9098a02ba011c027004601044044039834a2052011c0270046021403e402b898a132c1c183ce8047008c2718749092200ac265884f024e2ebc396402b804e138c24a8749119a00ac0544023804e008c38e807d1011008e01182ff00720274225800d01621ca43a487310e6e0cd439a82c303461c8422f874d06f60bb45a3800d0e5202b4055871881630104042c1af0103) (q (ReplayFast.packedGroup 5 0x438180cb0176004c007400581ca000e00280cb000601e435b4003800600fa003c0090de500160048015000e182406380050022011a003c009011100060658001000e000c00484eb0932002c37681630cb200fc34f400b80160f7c382400b812216d40058704800f0024000800d0c12031c32886f500c204c2000c00f001a001c225801907960a1c145862d044a016400040078896005400c84a10142000c01d8205000d00360048211022a031c37a80bd08960034030899b01ce12644d640038006005200cc4930029005e05180158012005405d86f4802b0054065401382c60f7c009824f0122104c042856702f6216a00ac01501061c1200ac163001e005433f81630b6e16e4174827501e215ec21880cf010a104c42d401580120f7c37a400b8122002a009c16307be008c218400381ba000a007c0870005003637a8159056616d406b8091048202aa005c5eb0f2212dc2ad400381c2146c001800f00161fec00680770eb6014a005c0130006038428d80f5002a028c00580eb011e020200ac5c70061002e005800f0006005403b815b00410056005801500120f64020804f021e0474019835d0055004e00180e10a3607ec100800c8017000c070851b0a2203d406a84650b9a004c1e4800b03f60032009c00301ea0134069400f8006038428880f500e6004c007801708ca013400e80ee802f003c00980d5028a087a007c06d00e6000c07a804f0012003c0cf401380da01cc00180e10a2203d402780d50012036401e800f8332028c232882500520144017400381ea038428c804f001e01cc036807501e6000c04f853d005a005c02e8333095205c4598834701260062001c00f01e603d40278003014600a40168013004d000e00d8002803b052c069401b801e01d403984a901e6028403f4017801e03cc03a806d009e00a4025802d002e14e4033810e802f016c01b400f81ea003c00b833b005a0ce419980e10a361464004801d068e04b400c8a6d14e209344bf4019809e0184512899d144e25cc1dd8024802f0064319800301c2146c28c804f0012007c03187d6801f006400b801b004e00b4070851b0a32013c00a838107460254007810f030e00d4001801f80c201a200ac0390029006e00c8539029a043a00bc7e7001200641ec8632802703d41ca80430036027400b80130092007a00dca710092033200cc045009e006400d802d01c2015401380090416036c09480b2808b015c0278019003600b40708055004e002410583d901aa011439c868f0252072c02f80a9017e194202bc04f0032006c01680e100aa009c00482db01aa03b40328251043202a402b4065804e) (ReplayFast.packedGroup 0 0x6005c0028001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21236 : (runProg 6 (evenMask 217) (s21236,get4 s21236 0) p21236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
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
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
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
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h63 h64 h76 h80 h84 h90 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u3 := (R (R (R (R Z4677 u50 50) u53 53) u114 114) u117 117)
  have u67 := (R (R (R (R Z4678 u50 50) u53 53) u114 114) u117 117)
  have u5 := (R (R (R (R Z4679 u50 50) u53 53) u114 114) u117 117)
  have u69 := (R (R (R (R Z4680 u50 50) u53 53) u114 114) u117 117)
  have u20 := (R (R (R (R (R Z5179 u50 50) u53 53) u84 84) u114 114) u117 117)
  have u86 := (R (R (R (R (R Z5299 u22 22) u50 50) u53 53) u114 114) u117 117)
  have u26 := (R (R (R (R (R Z5404 u50 50) u53 53) u90 90) u114 114) u117 117)
  have u102 := (R (R (R (R (R Z5739 u38 38) u50 50) u53 53) u114 114) u117 117)
  have good : Claims4 f s21236 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6376,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1167 71),(R Z7261 u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u126 Z2377 126),Z3863⟩,⟨⟨(R u7 Z337 7),Z6572,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 (R u86 Z1541 86) 126),Z7809,(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,Z2666,Z5483⟩,⟨⟨Z618,Z6762,Z618,Z618⟩,Z1819,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5828 u53 53) u117 117)⟩,⟨⟨(R u65 Z854 65),(R Z7038 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2010 71),Z3500,Z6124⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6422,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z7440 u80 80) u108 108),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,(R u107 Z2434 107),Z4964⟩,⟨⟨(R u1 Z398 1),Z6626,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1601 u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z5547 u53 53) u117 117)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z6841 u28 28),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1835,(R u126 Z3209 126),Z5978⟩,⟨⟨(R Z969 u67 67),(R Z7074 u80 80),(R Z969 u67 67),(R Z969 u67 67)⟩,(R u102 Z2071 102),Z3574,(R Z6194 u28 28)⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z6472,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1369,(R (R Z7485 u80 80) u108 108),Z1369,Z1369⟩,(R (R Z2505 u80 80) u108 108),(R (R Z4998 u53 53) u117 117)⟩,⟨⟨Z484,Z6680,Z484,Z484⟩,Z1659,(R u57 Z2947 57),(R (R Z5594 u53 53) u117 117)⟩,⟨⟨(R u7 Z723 7),Z6885,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1867,Z3326,Z6012⟩,⟨⟨(R (R Z1049 u5 5) u53 53),Z7098,(R (R Z1049 u5 5) u53 53),(R (R Z1049 u5 5) u53 53)⟩,(R (R Z2162 u46 46) u58 58),Z3635,Z6248⟩⟩,⟨⟨⟨(R u102 (R u86 Z292 86) 102),Z6528,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z7596 u28 28),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2647,Z5424⟩,⟨⟨(R u12 Z550 12),Z6731,(R u12 Z550 12),(R u12 Z550 12)⟩,(R u102 Z1743 102),(R u121 Z2964 121),(R (R (R (R Z5694 u50 50) u53 53) u114 114) u117 117)⟩,⟨⟨(R u12 Z776 12),(R Z6913 u108 108),(R u12 Z776 12),(R u12 Z776 12)⟩,(R (R u102 Z1973 102) u118 118),Z3422,Z6056⟩,⟨⟨(R (R u86 Z1128 86) u118 118),Z7153,(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,(R u12 Z2257 12),Z3715,(R (R Z6312 u28 28) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6386 u108 108),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1174 71),(R Z7299 u80 80),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 (R u102 Z2388 102) 126),Z3875⟩,⟨⟨(R u7 Z341 7),Z6584,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1554,(R Z7823 u108 108),Z1554,Z1554⟩,(R u56 (R u20 Z2684 20) 56),(R (R Z5494 u50 50) u114 114)⟩,⟨⟨(R Z625 u5 5),(R Z6780 u80 80),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1823,(R Z3120 u108 108),(R (R Z5855 u50 50) u114 114)⟩,⟨⟨(R u20 Z919 20),Z7054,(R u20 Z919 20),(R u20 Z919 20)⟩,(R u71 Z2018 71),Z3506,Z6136⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6432,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1277 121),(R (R Z7448 u28 28) u80 80),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2459,Z4971⟩,⟨⟨(R u65 Z422 65),Z6636,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1605 u127 127),(R (R Z2876 u120 120) u127 127),Z5561⟩,⟨⟨(R Z702 u80 80),(R Z6852 u108 108),(R Z702 u80 80),(R Z702 u80 80)⟩,Z1845,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5986⟩,⟨⟨(R u20 Z976 20),(R (R Z7078 u80 80) u108 108),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u121 (R u107 Z2112 107) 121),Z3593,Z6208⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z6492,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1375,(R (R Z7527 u28 28) u108 108),Z1375,Z1375⟩,(R (R Z2556 u114 114) u117 117),Z5019⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6688,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u65 Z1689 65),(R u121 Z2951 121),(R (R Z5628 u53 53) u117 117)⟩,⟨⟨(R u71 Z746 71),Z6889,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1893 u5 5) u38 38),Z3337,Z6022⟩,⟨⟨(R u86 Z1104 86),(R Z7103 u108 108),(R u86 Z1104 86),(R u86 Z1104 86)⟩,(R u107 Z2230 107),Z3647,Z6276⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z6536 u28 28),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7741 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2652,Z5429⟩,⟨⟨(R u12 Z557 12),Z6735,(R u12 Z557 12),(R u12 Z557 12)⟩,Z1765,(R u57 Z3022 57),(R (R Z5762 u50 50) u114 114)⟩,⟨⟨Z811,Z6925,Z811,Z811⟩,Z1977,Z3434,Z6076⟩,⟨⟨(R u7 Z1137 7),Z7164,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u12 Z2262 12),Z3756,(R Z6328 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6400,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z7322 u28 28),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,(R u126 (R u102 Z2394 102) 126),Z3883⟩,⟨⟨(R u71 Z361 71),Z6600,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u63 Z1563 63),(R (R (R Z2714 u84 84) u114 114) u120 120),Z5513⟩,⟨⟨(R Z650 u69 69),(R (R Z6789 u80 80) u108 108),(R Z650 u69 69),(R Z650 u69 69)⟩,Z1827,(R u126 Z3195 126),Z5958⟩,⟨⟨(R u20 Z926 20),Z7063,(R u20 Z926 20),(R u20 Z926 20)⟩,(R u71 Z2023 71),Z3524,Z6168⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6444,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z7463 u80 80),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R (R Z2477 u46 46) u64 64),Z4977⟩,⟨⟨(R u65 Z431 65),Z6648,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 Z2885 56),(R (R Z5568 u53 53) u117 117)⟩,⟨⟨(R u7 Z707 7),Z6861,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1851,(R u126 Z3303 126),Z5994⟩,⟨⟨(R u20 Z983 20),Z7084,(R u20 Z983 20),(R u20 Z983 20)⟩,(R u121 (R u107 Z2121 107) 121),Z3610,(R Z6220 u108 108)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z6508,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1389,(R Z7588 u28 28),Z1389,Z1389⟩,Z2623,(R (R Z5036 u50 50) u114 114)⟩,⟨⟨(R u12 Z499 12),(R Z6700 u108 108),(R u12 Z499 12),(R u12 Z499 12)⟩,(R u65 Z1698 65),(R u121 Z2955 121),(R (R Z5641 u50 50) u114 114)⟩,⟨⟨(R Z754 u80 80),Z6893,(R Z754 u80 80),(R Z754 u80 80)⟩,(R u102 Z1899 102),Z3375,Z6030⟩,⟨⟨(R u86 Z1110 86),(R Z7124 u108 108),(R u86 Z1110 86),(R u86 Z1110 86)⟩,(R (R u107 Z2237 107) u108 108),Z3665,(R Z6294 u80 80)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6548 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1487,(R (R Z7750 u28 28) u108 108),Z1487,Z1487⟩,Z2658,(R (R Z5439 u53 53) u117 117)⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z6740,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,(R (R Z1791 u3 3) u43 43),(R u121 (R u107 Z3047 107) 121),Z5772⟩,⟨⟨(R u1 Z823 1),(R Z6933 u80 80),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1987 7),Z3443,Z6098⟩,⟨⟨(R u7 Z1145 7),(R (R Z7192 u28 28) u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2316 u46 46) u61 61),Z3823,(R Z6342 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6412 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1235,(R (R Z7413 u28 28) u80 80),Z1235,Z1235⟩,(R u63 Z2415 63),Z4956⟩,⟨⟨(R u71 Z367 71),(R Z6614 u108 108),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1585,(R u63 (R u56 Z2830 56) 63),Z5519⟩,⟨⟨Z654,(R Z6829 u28 28),Z654,Z654⟩,Z1831,(R u126 Z3202 126),(R Z5970 u80 80)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z7070 u80 80),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z2048,Z3568,Z6180⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6456 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1358,(R (R Z7470 u80 80) u108 108),Z1358,Z1358⟩,(R Z2501 u108 108),(R (R Z4985 u50 50) u114 114)⟩,⟨⟨(R u12 Z453 12),(R Z6660 u108 108),(R u12 Z453 12),(R u12 Z453 12)⟩,(R Z1655 u80 80),(R u56 Z2897 56),(R (R Z5575 u50 50) u114 114)⟩,⟨⟨(R u7 Z716 7),(R Z6874 u108 108),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1860,Z3320,Z6004⟩,⟨⟨Z1034,(R Z7091 u108 108),Z1034,Z1034⟩,Z2136,Z3618,Z6232⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R Z6518 u108 108),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨Z1393,(R Z7592 u28 28),Z1393,Z1393⟩,Z2643,(R (R Z5047 u53 53) u117 117)⟩,⟨⟨(R u107 Z538 107),Z6713,(R u107 Z538 107),(R u107 Z538 107)⟩,(R u65 Z1704 65),(R u121 Z2959 121),(R (R Z5681 u50 50) u114 114)⟩,⟨⟨(R u12 Z770 12),(R Z6897 u108 108),(R u12 Z770 12),(R u12 Z770 12)⟩,(R u102 Z1954 102),Z3385,(R Z6044 u80 80)⟩,⟨⟨(R (R u86 Z1124 86) u118 118),(R Z7141 u108 108),(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,(R u107 Z2241 107),Z3691,(R Z6304 u80 80)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z6556 u28 28) u108 108),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1498,Z7798,Z1498,Z1498⟩,Z2662,(R (R Z5467 u50 50) u114 114)⟩,⟨⟨Z605,(R Z6749 u80 80),Z605,Z605⟩,(R u107 Z1805 107),(R u121 (R u107 Z3060 107) 121),(R (R Z5817 u50 50) u114 114)⟩,⟨⟨(R u65 Z847 65),(R Z6941 u80 80),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1995 7),Z3454,Z6108⟩,⟨⟨(R u71 Z1158 71),(R Z7248 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2336,Z3858,Z6358⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6380,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1169 71),(R Z7288 u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u126 Z2380 126),Z3864⟩,⟨⟨(R u7 Z338 7),Z6576,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1542 126),Z7810,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u56 Z2672 56),(R (R Z5484 u53 53) u117 117)⟩,⟨⟨(R Z620 u5 5),(R Z6764 u80 80),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1820,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5838 u50 50) u114 114)⟩,⟨⟨(R u65 Z856 65),(R Z7043 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2012 71),Z3501,Z6126⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6424,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1248 57),(R (R Z7444 u28 28) u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u107 Z2438 107),Z4966⟩,⟨⟨(R u65 Z415 65),Z6628,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1602 u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127),Z5549⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z6843 u28 28),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1836,(R u126 (R Z3210 u118 118) 126),Z5980⟩,⟨⟨(R u20 Z971 20),(R Z7075 u80 80),(R u20 Z971 20),(R u20 Z971 20)⟩,(R Z2081 u120 120),Z3575,(R Z6196 u28 28)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z6476,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1370,(R Z7491 u28 28),Z1370,Z1370⟩,(R (R Z2506 u80 80) u108 108),Z5013⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6682,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u1 Z1663 1),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5611 u50 50) u114 114)⟩,⟨⟨(R u7 Z725 7),(R Z6886 u80 80),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1868 u108 108),Z3328,(R Z6014 u108 108)⟩,⟨⟨(R u86 Z1054 86),Z7099,(R u86 Z1054 86),(R u86 Z1054 86)⟩,(R Z2183 u108 108),Z3642,Z6252⟩⟩,⟨⟨⟨(R u102 (R u86 Z293 86) 102),Z6530,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z7693 u28 28) u108 108),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2648,(R (R Z5425 u50 50) u114 114)⟩,⟨⟨(R u12 Z551 12),Z6732,(R u12 Z551 12),(R u12 Z551 12)⟩,(R u102 Z1749 102),(R u126 (R u121 Z2992 121) 126),(R (R Z5696 u50 50) u114 114)⟩,⟨⟨(R u12 Z777 12),Z6918,(R u12 Z777 12),(R u12 Z777 12)⟩,(R (R u102 Z1974 102) u118 118),Z3425,Z6060⟩,⟨⟨Z1129,(R Z7154 u108 108),Z1129,Z1129⟩,(R u12 Z2258 12),Z3737,(R Z6316 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6392,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1175 71),(R Z7300 u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u126 Z2390 126),Z3880⟩,⟨⟨(R u7 Z342 7),(R Z6588 u108 108),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u63 Z1557 63),(R Z7828 u108 108),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u56 (R u20 Z2685 20) 56),(R (R (R (R Z5495 u50 50) u53 53) u114 114) u117 117)⟩,⟨⟨(R Z646 u69 69),(R (R Z6783 u28 28) u80 80),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1824,(R Z3121 u108 108),(R (R (R (R Z5858 u50 50) u53 53) u114 114) u117 117)⟩,⟨⟨(R u20 Z921 20),Z7055,(R u20 Z921 20),(R u20 Z921 20)⟩,(R u71 Z2019 71),Z3519,(R Z6156 u108 108)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6436 u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2461,Z4972⟩,⟨⟨(R u65 Z424 65),(R Z6640 u108 108),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1606,(R (R Z2877 u117 117) u127 127),(R (R Z5562 u53 53) u117 117)⟩,⟨⟨Z703,Z6856,Z703,Z703⟩,Z1847,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5988⟩,⟨⟨(R u20 Z977 20),(R Z7079 u80 80),(R u20 Z977 20),(R u20 Z977 20)⟩,(R u121 Z2115 121),Z3595,Z6212⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z6494 u28 28),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1384,(R Z7529 u28 28),Z1384,Z1384⟩,Z2613,Z5029⟩,⟨⟨(R Z491 u90 90),(R Z6692 u108 108),(R Z491 u90 90),(R Z491 u90 90)⟩,(R u65 Z1692 65),(R u121 Z2952 121),(R (R Z5632 u50 50) u114 114)⟩,⟨⟨(R u71 Z748 71),Z6890,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R (R Z1894 u5 5) u38 38) u53 53),Z3341,Z6024⟩,⟨⟨(R u86 Z1105 86),(R Z7114 u108 108),(R u86 Z1105 86),(R u86 Z1105 86)⟩,(R u107 Z2232 107),Z3649,(R Z6280 u108 108)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6538 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7743 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2655,Z5433⟩,⟨⟨(R u12 Z559 12),Z6737,(R u12 Z559 12),(R u12 Z559 12)⟩,(R (R Z1787 u3 3) u43 43),(R u63 (R u57 Z3029 57) 63),Z5766⟩,⟨⟨(R u1 Z814 1),Z6927,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1981 7),Z3437,Z6080⟩,⟨⟨(R u7 Z1139 7),(R Z7167 u108 108),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2295,Z3759,(R Z6332 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6404,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1210 86),(R Z7398 u80 80),(R u86 Z1210 86),(R u86 Z1210 86)⟩,Z2401,Z3884⟩,⟨⟨(R u71 Z363 71),Z6602,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u63 Z1566 63),(R (R (R Z2715 u84 84) u114 114) u120 120),Z5514⟩,⟨⟨(R Z651 u69 69),(R Z6791 u80 80),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1828,(R u126 Z3198 126),Z5960⟩,⟨⟨(R Z943 u3 3),(R Z7064 u108 108),(R Z943 u3 3),(R Z943 u3 3)⟩,Z2024,Z3563,Z6172⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6446,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z7464 u80 80) u108 108),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R (R Z2480 u46 46) u64 64),Z4979⟩,⟨⟨Z436,Z6650,Z436,Z436⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 Z2888 56),Z5570⟩,⟨⟨(R u7 Z710 7),Z6864,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1854,(R u126 Z3306 126),Z5996⟩,⟨⟨(R u20 Z986 20),Z7086,(R u20 Z986 20),(R u20 Z986 20)⟩,(R u121 (R u107 Z2123 107) 121),Z3613,Z6224⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z6512,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1390,(R Z7589 u28 28),Z1390,Z1390⟩,Z2632,(R (R Z5042 u50 50) u114 114)⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z6708,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,(R u65 Z1700 65),(R u121 Z2956 121),Z5665⟩,⟨⟨(R u12 Z764 12),Z6894,(R u12 Z764 12),(R u12 Z764 12)⟩,(R u102 Z1902 102),Z3380,Z6032⟩,⟨⟨(R u86 Z1114 86),(R Z7130 u28 28),(R u86 Z1114 86),(R u86 Z1114 86)⟩,(R (R u107 Z2238 107) u108 108),Z3670,(R Z6296 u80 80)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6550 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1495,(R (R Z7759 u28 28) u108 108),Z1495,Z1495⟩,Z2659,Z5441⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z6741,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,(R u107 Z1793 107),(R u121 Z3048 121),(R (R Z5774 u50 50) u114 114)⟩,⟨⟨(R u65 Z840 65),(R (R Z6936 u28 28) u80 80),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1990 7),Z3445,Z6100⟩,⟨⟨(R u7 Z1146 7),(R (R Z7198 u80 80) u108 108),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2318 u46 46) u61 61),Z3829,(R Z6348 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6416,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z7419 u80 80) u108 108),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R Z2423 u43 43),(R (R Z4960 u50 50) u114 114)⟩,⟨⟨(R u71 Z370 71),(R Z6616 u108 108),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1590,(R u63 (R u56 Z2833 56) 63),Z5524⟩,⟨⟨Z657,(R Z6835 u108 108),Z657,Z657⟩,Z1832,(R u126 Z3203 126),(R Z5972 u80 80)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7071 u80 80),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R Z2052 u38 38),Z3569,Z6184⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6460,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1363 u28 28),(R (R Z7475 u80 80) u108 108),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2502 u80 80) u108 108),(R (R Z4987 u53 53) u117 117)⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z6664,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,(R Z1656 u80 80),(R (R u56 Z2903 56) u64 64),(R (R Z5577 u53 53) u117 117)⟩,⟨⟨(R u7 Z719 7),Z6876,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1863,Z3321,Z6006⟩,⟨⟨(R (R Z1044 u5 5) u22 22),Z7095,(R (R Z1044 u5 5) u22 22),(R (R Z1044 u5 5) u22 22)⟩,Z2151,Z3619,(R Z6236 u80 80)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u22 22) u38 38),(R Z6520 u108 108),(R (R (R Z270 u5 5) u22 22) u38 38),(R (R (R Z270 u5 5) u22 22) u38 38)⟩,⟨Z1427,(R (R Z7593 u28 28) u108 108),Z1427,Z1427⟩,Z2644,Z5419⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z6715,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1712,(R u121 Z2960 121),(R (R Z5683 u53 53) u117 117)⟩,⟨⟨(R u12 Z771 12),Z6898,(R u12 Z771 12),(R u12 Z771 12)⟩,(R u102 Z1957 102),Z3386,Z6048⟩,⟨⟨(R (R u86 Z1125 86) u118 118),Z7145,(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,Z2253,Z3708,(R Z6306 u80 80)⟩⟩,⟨⟨⟨Z334,(R Z6560 u28 28),Z334,Z334⟩,⟨(R u126 Z1530 126),(R Z7799 u108 108),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2663,(R (R Z5469 u53 53) u117 117)⟩,⟨⟨Z606,Z6753,Z606,Z606⟩,(R u107 Z1808 107),Z3071,(R (R Z5819 u53 53) u117 117)⟩,⟨⟨(R u65 Z849 65),(R (R Z6942 u80 80) u108 108),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1996 7),Z3456,(R Z6112 u80 80)⟩,⟨⟨(R u71 Z1161 71),(R Z7252 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2342,Z3859,Z6360⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6382,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1171 71),(R Z7293 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 (R u102 Z2382 102) 126),Z3866⟩,⟨⟨(R u7 Z339 7),Z6580,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 (R u86 Z1546 86) 126),(R Z7812 u108 108),(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,(R u56 (R u20 Z2673 20) 56),Z5486⟩,⟨⟨(R Z621 u5 5),(R Z6775 u108 108),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1821,Z3115,(R (R (R (R Z5839 u50 50) u53 53) u114 114) u117 117)⟩,⟨⟨Z864,(R Z7049 u108 108),Z864,Z864⟩,(R u71 Z2013 71),Z3503,(R Z6130 u28 28)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6428,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1274 121),(R (R Z7445 u28 28) u80 80),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2451 u127 127),Z4967⟩,⟨⟨(R u65 Z418 65),Z6632,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1603 u127 127),(R (R Z2874 u117 117) u120 120),Z5559⟩,⟨⟨Z683,(R (R Z6844 u28 28) u108 108),Z683,Z683⟩,Z1837,(R u63 Z3231 63),Z5982⟩,⟨⟨(R u20 Z973 20),(R Z7076 u80 80),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u57 Z2089 57),Z3589,Z6200⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z6480 u108 108),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1372,(R Z7512 u28 28),Z1372,Z1372⟩,(R u121 Z2547 121),(R (R Z5015 u50 50) u114 114)⟩,⟨⟨(R Z488 u76 76),Z6684,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u1 Z1666 1),(R u121 Z2949 121),(R (R Z5613 u53 53) u117 117)⟩,⟨⟨(R u71 Z742 71),Z6887,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1869 u108 108),Z3333,(R Z6016 u108 108)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z7100,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R Z2185 u108 108),Z3644,(R Z6256 u28 28)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6532,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1447,(R Z7695 u28 28),Z1447,Z1447⟩,Z2649,Z5426⟩,⟨⟨(R u12 Z553 12),(R Z6733 u80 80),(R u12 Z553 12),(R u12 Z553 12)⟩,(R u102 Z1756 102),(R u126 (R u121 Z2997 121) 126),Z5700⟩,⟨⟨Z778,Z6919,Z778,Z778⟩,(R (R u102 Z1975 102) u118 118),Z3427,(R Z6062 u28 28)⟩,⟨⟨(R u7 Z1132 7),(R Z7159 u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u12 Z2260 12),Z3739,(R Z6320 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6394,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1177,(R Z7302 u80 80),Z1177,Z1177⟩,(R u126 (R u102 Z2391 102) 126),Z3881⟩,⟨⟨(R u7 Z343 7),Z6592,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u63 Z1560 63),(R Z7844 u108 108),(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2700,(R (R Z5499 u53 53) u117 117)⟩,⟨⟨(R Z647 u69 69),(R Z6786 u80 80),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1825,(R u126 (R u121 Z3156 121) 126),Z5954⟩,⟨⟨(R u20 Z922 20),Z7060,(R u20 Z922 20),(R u20 Z922 20)⟩,(R u71 Z2021 71),Z3521,Z6162⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6440,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1280 121),(R (R Z7451 u28 28) u80 80),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2463,(R (R Z4973 u50 50) u114 114)⟩,⟨⟨(R u65 Z427 65),Z6644,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1614,(R u56 (R u54 Z2882 54) 56),Z5564⟩,⟨⟨(R Z704 u80 80),Z6858,(R Z704 u80 80),(R Z704 u80 80)⟩,Z1848,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z5990 u28 28)⟩,⟨⟨(R u20 Z980 20),(R Z7081 u80 80),(R u20 Z980 20),(R u20 Z980 20)⟩,(R u121 Z2117 121),Z3596,Z6214⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6500,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1387,(R Z7568 u28 28),Z1387,Z1387⟩,Z2619,(R (R Z5032 u53 53) u117 117)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z6694 u108 108),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R u65 Z1694 65),(R u121 Z2953 121),(R (R Z5638 u50 50) u114 114)⟩,⟨⟨(R u71 Z749 71),(R Z6891 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R (R Z1895 u5 5) u38 38) u53 53),Z3372,Z6026⟩,⟨⟨(R u86 Z1107 86),Z7120,(R u86 Z1107 86),(R u86 Z1107 86)⟩,(R u107 Z2233 107),Z3651,Z6284⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6542 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1475,(R (R Z7744 u28 28) u108 108),Z1475,Z1475⟩,Z2656,Z5435⟩,⟨⟨(R u12 Z561 12),(R Z6738 u28 28),(R u12 Z561 12),(R u12 Z561 12)⟩,(R Z1788 u3 3),(R u63 (R u57 Z3031 57) 63),(R (R Z5768 u50 50) u114 114)⟩,⟨⟨(R u1 Z817 1),(R Z6928 u108 108),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1984 7),Z3439,Z6084⟩,⟨⟨(R u7 Z1141 7),(R Z7169 u108 108),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2308,Z3762,(R (R Z6336 u80 80) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6406,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1222 86),(R (R Z7407 u80 80) u108 108),(R u86 Z1222 86),(R u86 Z1222 86)⟩,(R u63 Z2404 63),Z3886⟩,⟨⟨(R u71 Z364 71),Z6604,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u63 Z1569 63),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R Z5515 u50 50) u114 114)⟩,⟨⟨Z652,(R Z6796 u28 28),Z652,Z652⟩,Z1829,(R u126 Z3199 126),Z5964⟩,⟨⟨Z954,(R Z7068 u80 80),Z954,Z954⟩,Z2030,Z3564,(R Z6174 u80 80)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6448,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7465 u80 80),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2482,Z4981⟩,⟨⟨Z440,Z6652,Z440,Z440⟩,Z1637,(R u56 (R u54 Z2891 54) 56),(R (R Z5572 u50 50) u114 114)⟩,⟨⟨(R u7 Z713 7),(R Z6865 u108 108),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1856,Z3318,Z5998⟩,⟨⟨(R u20 Z989 20),Z7087,(R u20 Z989 20),(R u20 Z989 20)⟩,(R u121 (R u107 Z2125 107) 121),Z3615,Z6226⟩⟩,⟨⟨⟨Z247,Z6514,Z247,Z247⟩,⟨Z1391,(R Z7590 u28 28),Z1391,Z1391⟩,Z2640,(R (R (R (R Z5043 u50 50) u53 53) u114 114) u117 117)⟩,⟨⟨(R u107 Z532 107),Z6710,(R u107 Z532 107),(R u107 Z532 107)⟩,(R u65 Z1701 65),(R u121 Z2957 121),(R (R Z5668 u53 53) u117 117)⟩,⟨⟨Z768,Z6895,Z768,Z768⟩,(R (R Z1923 u69 69) u117 117),Z3382,Z6036⟩,⟨⟨(R u86 Z1116 86),(R Z7132 u28 28),(R u86 Z1116 86),(R u86 Z1116 86)⟩,(R (R u107 Z2239 107) u108 108),Z3689,(R Z6298 u80 80)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6552 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1496,(R (R Z7764 u28 28) u108 108),Z1496,Z1496⟩,Z2660,(R (R Z5450 u53 53) u117 117)⟩,⟨⟨Z599,Z6743,Z599,Z599⟩,(R u107 Z1796 107),(R u121 (R u107 Z3058 107) 121),(R (R (R (R Z5775 u50 50) u53 53) u114 114) u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z6938 u80 80),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1992 7),Z3446,Z6102⟩,⟨⟨(R u7 Z1148 7),(R Z7200 u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2332,Z3835,Z6350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6418,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z7421 u80 80),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R u107 Z2428 107),Z4961⟩,⟨⟨Z387,Z6620,Z387,Z387⟩,Z1591,(R u63 (R u56 Z2834 56) 63),Z5530⟩,⟨⟨Z663,(R Z6839 u28 28),Z663,Z663⟩,Z1833,(R u126 Z3205 126),Z5974⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z7072 u28 28) u80 80),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u102 Z2058 102),Z3570,Z6188⟩⟩,⟨⟨⟨Z87,Z6464,Z87,Z87⟩,⟨(R Z1364 u28 28),(R (R Z7479 u80 80) u108 108),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2503 u80 80) u108 108),Z4989⟩,⟨⟨(R u26 Z459 26),Z6668,(R u26 Z459 26),(R u26 Z459 26)⟩,(R Z1657 u80 80),(R u57 Z2940 57),Z5590⟩,⟨⟨(R u7 Z720 7),(R Z6879 u108 108),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1865 u108 108),Z3322,Z6008⟩,⟨⟨(R (R (R Z1046 u5 5) u22 22) u53 53),Z7096,(R (R (R Z1046 u5 5) u22 22) u53 53),(R (R (R Z1046 u5 5) u22 22) u53 53)⟩,(R (R Z2159 u46 46) u58 58),Z3620,Z6240⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u22 22) u38 38),Z6524,(R (R (R Z271 u5 5) u22 22) u38 38),(R (R (R Z271 u5 5) u22 22) u38 38)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z7594 u28 28),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2645,Z5421⟩,⟨⟨(R u12 Z547 12),(R Z6716 u80 80),(R u12 Z547 12),(R u12 Z547 12)⟩,(R Z1734 u38 38),(R u121 Z2961 121),(R (R Z5687 u50 50) u114 114)⟩,⟨⟨Z774,Z6899,Z774,Z774⟩,(R u102 Z1963 102),Z3388,Z6050⟩,⟨⟨(R (R u86 Z1126 86) u118 118),Z7147,(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,Z2254,Z3710,(R Z6308 u80 80)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6562 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 (R u86 Z1535 86) 126),Z7801,(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,Z2664,Z5471⟩,⟨⟨Z609,(R Z6754 u28 28),Z609,Z609⟩,(R Z1814 u67 67),(R (R Z3092 u58 58) u64 64),Z5821⟩,⟨⟨(R u65 Z851 65),(R Z6961 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1997 7),Z3458,Z6118⟩,⟨⟨(R u71 Z1163 71),(R (R Z7253 u28 28) u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2344,Z3860,Z6368⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6384,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1172 71),(R Z7294 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 Z2386 126),Z3868⟩,⟨⟨(R u7 Z340 7),Z6582,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1553,(R Z7813 u108 108),Z1553,Z1553⟩,(R u56 Z2683 56),(R (R Z5488 u50 50) u114 114)⟩,⟨⟨(R Z623 u5 5),(R Z6779 u80 80),(R Z623 u5 5),(R Z623 u5 5)⟩,Z1822,(R Z3118 u108 108),(R (R (R (R Z5853 u50 50) u53 53) u114 114) u117 117)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z7053 u80 80),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,(R u71 Z2016 71),Z3505,(R Z6132 u28 28)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6430,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1276 121),(R (R Z7446 u28 28) u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2454,Z4969⟩,⟨⟨(R u65 Z421 65),Z6634,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1604 u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z5560 u50 50) u114 114)⟩,⟨⟨(R Z701 u80 80),(R Z6847 u28 28),(R Z701 u80 80),(R Z701 u80 80)⟩,Z1838,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5984⟩,⟨⟨(R u20 Z974 20),(R Z7077 u80 80),(R u20 Z974 20),(R u20 Z974 20)⟩,(R u57 Z2091 57),Z3591,Z6204⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z6484,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1373,(R Z7522 u28 28),Z1373,Z1373⟩,(R u121 Z2548 121),(R (R Z5017 u53 53) u117 117)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6686,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R u1 Z1672 1),(R u121 Z2950 121),Z5625⟩,⟨⟨(R u71 Z745 71),Z6888,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1871,Z3335,Z6020⟩,⟨⟨(R u86 Z1103 86),Z7102,(R u86 Z1103 86),(R u86 Z1103 86)⟩,(R u107 Z2226 107),Z3645,Z6260⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z6534 u28 28),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1461,(R Z7696 u28 28),Z1461,Z1461⟩,Z2651,(R (R Z5427 u53 53) u117 117)⟩,⟨⟨(R u12 Z555 12),Z6734,(R u12 Z555 12),(R u12 Z555 12)⟩,(R Z1762 u114 114),(R u63 (R u57 Z3019 57) 63),Z5761⟩,⟨⟨Z782,Z6924,Z782,Z782⟩,(R (R u102 Z1976 102) u118 118),Z3433,Z6068⟩,⟨⟨(R u7 Z1135 7),(R Z7163 u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u12 Z2261 12),Z3754,(R Z6324 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6398,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1182,(R (R Z7303 u80 80) u108 108),Z1182,Z1182⟩,(R u126 Z2393 126),Z3882⟩,⟨⟨(R u7 Z344 7),Z6596,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u63 Z1562 63),(R (R Z2713 u114 114) u120 120),Z5511⟩,⟨⟨(R Z649 u69 69),(R Z6788 u80 80),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1826,(R u126 (R u121 Z3157 121) 126),Z5956⟩,⟨⟨(R u20 Z924 20),Z7061,(R u20 Z924 20),(R u20 Z924 20)⟩,(R u71 Z2022 71),Z3522,Z6164⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6442,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1282 u90 90),(R (R Z7457 u80 80) u108 108),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2472,(R (R Z4975 u53 53) u117 117)⟩,⟨⟨(R u65 Z428 65),Z6646,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 Z2884 56),(R (R Z5566 u50 50) u114 114)⟩,⟨⟨Z705,(R Z6859 u108 108),Z705,Z705⟩,Z1850,(R u126 Z3302 126),(R Z5992 u28 28)⟩,⟨⟨(R u20 Z982 20),Z7082,(R u20 Z982 20),(R u20 Z982 20)⟩,(R u121 Z2119 121),Z3609,Z6216⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z6504,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1388,(R Z7578 u28 28),Z1388,Z1388⟩,Z2620,Z5034⟩,⟨⟨Z493,(R Z6698 u108 108),Z493,Z493⟩,(R u65 Z1695 65),(R u121 Z2954 121),(R (R (R (R Z5639 u50 50) u53 53) u114 114) u117 117)⟩,⟨⟨(R u71 Z751 71),Z6892,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1897 u5 5) u53 53),Z3373,Z6028⟩,⟨⟨(R u86 Z1108 86),Z7123,(R u86 Z1108 86),(R u86 Z1108 86)⟩,(R (R u107 Z2236 107) u108 108),Z3663,Z6292⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6544 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1485,(R Z7749 u28 28),Z1485,Z1485⟩,Z2657,Z5436⟩,⟨⟨(R u12 Z564 12),Z6739,(R u12 Z564 12),(R u12 Z564 12)⟩,(R (R Z1790 u3 3) u43 43),(R u121 Z3046 121),(R (R Z5770 u53 53) u117 117)⟩,⟨⟨(R u1 Z821 1),(R Z6932 u80 80),(R u1 Z821 1),(R u1 Z821 1)⟩,(R u7 Z1986 7),Z3441,Z6092⟩,⟨⟨(R u7 Z1143 7),(R Z7184 u108 108),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2310,Z3763,(R Z6340 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6408,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z7409 u80 80),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u63 Z2409 63),Z4952⟩,⟨⟨(R u71 Z366 71),Z6610,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1574,Z2825,(R (R Z5517 u53 53) u117 117)⟩,⟨⟨Z653,(R Z6808 u28 28),Z653,Z653⟩,Z1830,(R u126 Z3200 126),Z5968⟩,⟨⟨Z958,(R Z7069 u80 80),Z958,Z958⟩,(R u56 Z2047 56),Z3566,(R Z6176 u80 80)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6452,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1341,(R Z7469 u80 80),Z1341,Z1341⟩,Z2488,Z4983⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z6656,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,(R Z1653 u80 80),(R u56 (R u54 Z2894 54) 56),(R (R (R (R Z5573 u50 50) u53 53) u114 114) u117 117)⟩,⟨⟨(R u7 Z714 7),Z6867,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1857,Z3319,Z6002⟩,⟨⟨Z1023,Z7090,Z1023,Z1023⟩,(R u121 Z2126 121),Z3616,Z6228⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u22 22),Z6516,(R (R Z268 u5 5) u22 22),(R (R Z268 u5 5) u22 22)⟩,⟨Z1392,(R Z7591 u28 28),Z1392,Z1392⟩,Z2642,(R (R Z5045 u50 50) u114 114)⟩,⟨⟨(R u107 Z535 107),Z6712,(R u107 Z535 107),(R u107 Z535 107)⟩,(R u65 Z1703 65),(R u121 Z2958 121),Z5670⟩,⟨⟨(R u12 Z769 12),Z6896,(R u12 Z769 12),(R u12 Z769 12)⟩,(R u102 Z1951 102),Z3384,Z6040⟩,⟨⟨(R u86 Z1119 86),(R Z7135 u28 28),(R u86 Z1119 86),(R u86 Z1119 86)⟩,(R (R u107 Z2240 107) u108 108),Z3690,(R Z6300 u80 80)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z6554 u28 28) u108 108),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1497,(R (R Z7765 u28 28) u108 108),Z1497,Z1497⟩,Z2661,Z5465⟩,⟨⟨Z602,(R Z6744 u108 108),Z602,Z602⟩,(R u107 Z1799 107),(R u121 Z3059 121),(R (R Z5777 u50 50) u114 114)⟩,⟨⟨(R u65 Z845 65),(R Z6939 u80 80),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1993 7),Z3449,Z6104⟩,⟨⟨(R u7 Z1149 7),(R Z7244 u108 108),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2334,Z3854,Z6352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6420,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z7434 u28 28) u80 80),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,(R u107 Z2432 107),(R (R Z4962 u53 53) u117 117)⟩,⟨⟨(R u1 Z392 1),Z6622,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1600,(R u63 Z2842 63),(R (R Z5545 u50 50) u114 114)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6840 u28 28),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1834,(R u126 Z3206 126),Z5976⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z7073 u80 80),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u102 Z2067 102),Z3572,Z6192⟩⟩,⟨⟨⟨Z141,Z6468,Z141,Z141⟩,⟨Z1368,(R (R Z7484 u80 80) u108 108),Z1368,Z1368⟩,(R Z2504 u80 80),Z4994⟩,⟨⟨Z473,Z6672,Z473,Z473⟩,(R Z1658 u80 80),(R u57 Z2941 57),(R (R Z5592 u50 50) u114 114)⟩,⟨⟨(R u7 Z722 7),Z6884,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1866 u108 108),Z3325,Z6010⟩,⟨⟨(R (R (R Z1047 u5 5) u22 22) u53 53),(R Z7097 u28 28),(R (R (R Z1047 u5 5) u22 22) u53 53),(R (R (R Z1047 u5 5) u22 22) u53 53)⟩,(R (R Z2161 u46 46) u58 58),Z3632,Z6244⟩⟩,⟨⟨⟨(R u102 (R u86 Z289 86) 102),Z6526,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7595 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2646,Z5423⟩,⟨⟨(R u12 Z548 12),(R Z6727 u108 108),(R u12 Z548 12),(R u12 Z548 12)⟩,(R (R Z1735 u38 38) u50 50),(R u121 Z2963 121),Z5691⟩,⟨⟨(R u12 Z775 12),Z6900,(R u12 Z775 12),(R u12 Z775 12)⟩,(R (R u102 Z1971 102) u118 118),Z3390,Z6052⟩,⟨⟨(R (R u86 Z1127 86) u118 118),(R Z7148 u108 108),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,(R u12 Z2255 12),Z3713,(R (R Z6310 u28 28) u80 80)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6568 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 Z1536 126),(R Z7808 u108 108),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2665,Z5481⟩,⟨⟨Z615,(R Z6760 u108 108),Z615,Z615⟩,Z1818,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R (R Z5824 u50 50) u53 53) u114 114) u117 117)⟩,⟨⟨(R u65 Z853 65),(R (R Z6997 u28 28) u108 108),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2007 71),Z3469,Z6120⟩,⟨⟨(R u71 Z1165 71),(R Z7255 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2346,Z3861,Z6374⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21236 ok21236)
