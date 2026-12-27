import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s40470 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211559) (lf 7674593214670058078230) (lf 90117)) (node (lf 106113677893777) (lf 1035933476472012864) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235326147) (lf 1035947767908483130) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179345) (lf 747678904554258440) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 95117487743109) (lf 3293515) (lf 855768598575562778) (lf 95117487743109)) (node (lf 7046832167) (lf 1035953267949748324) (lf 7046832167) (lf 7046832167)) (node (lf 119310502125765) (lf 139652204838996) (lf 119310502125765) (lf 119310502125765)) (node (lf 1071983720075411622) (lf 891803990382395400) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1946329107) (lf 3441021) (lf 8191246171619522560036) (lf 1946329107)) (node (lf 16040452263) (lf 9150566931048665137180) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 134705073340424) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 7231790286609372577804) (lf 2023669) (lf 2023669))) (node (node (lf 10478164982626875768844) (lf 864791193073483830) (lf 891820490707484740) (lf 10478164982626875768844)) (node (lf 11585104751532957843482) (lf 105565330604086) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357961242) (lf 1103492970386636836) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204243271870) (lf 972854492306014220) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1597575) (lf 3506477) (lf 8191210135125922136086) (lf 1597575)) (node (lf 11208532131) (lf 1144024265575612488) (lf 11208532131) (lf 11208532131)) (node (lf 125908377215173) (lf 116561118134336) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 855766396733407240) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433745) (lf 3490135) (lf 6494001599448057430048) (lf 1433745)) (node (lf 783720904639398026) (lf 9150359765465805717532) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 8265123246295321624660) (lf 5436465227) (lf 5436465227)) (node (lf 16040878251) (lf 936845484885409800) (lf 16040878251) (lf 16040878251))) (node (node (lf 3691241495) (lf 126452897726475) (lf 792724800862027814) (lf 3691241495)) (node (lf 483379) (lf 954857684640153644) (lf 483379) (lf 483379)) (node (lf 121510330671253) (lf 1103512759985618956) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147495) (lf 7010456379322219577356) (lf 8121147495) (lf 8121147495))) (node (node (lf 6936696433977169445004) (lf 1026920779927552054) (lf 122058139566174) (lf 6936696433977169445004)) (node (lf 34638576148527) (lf 125356540198966) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810525) (lf 1103489672657010736) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 7969714097152671875092) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 7674566195271317061658) (lf 2483200005)) (node (lf 303109) (lf 16644104312) (lf 303109) (lf 303109)) (node (lf 98531217785703672605851654) (lf 9371954901322555981888) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 936833390257324040) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5435957261) (lf 3457381) (lf 855771897110446112) (lf 5435957261)) (node (lf 103915728511147) (lf 1008892084880883740) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040714443) (lf 8486529214475047567450) (lf 16040714443) (lf 16040714443)) (node (lf 1958119) (lf 999903577189629960) (lf 1958119) (lf 1958119))) (node (node (lf 14564139169) (lf 954848888546885643) (lf 8191246172719034187814) (lf 14564139169)) (node (lf 11437260579116744491030) (lf 123156845821996) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6375923735) (lf 134702523662358) (lf 6375923735) (lf 6375923735)) (node (lf 2039929) (lf 6272640659568023879692) (lf 2039929) (lf 2039929))) (node (node (lf 6375858207) (lf 116557561364538) (lf 891820485338775620) (lf 6375858207)) (node (lf 1144019871287591070) (lf 9371954895824997842998) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825498701915) (lf 1103490773510832196) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260687) (lf 936849887495585812) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1630343) (lf 3178821) (lf 7305676349792728727578) (lf 1630343)) (node (lf 6912663591) (lf 1026940570868416602) (lf 6912663591) (lf 6912663591)) (node (lf 48933166964745) (lf 9150539933640156676168) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029942616103) (lf 747687700647411720) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1812111379) (lf 3424627) (lf 7010528450110397169700) (lf 1812111379)) (node (lf 4228259887) (lf 9150485866255372320796) (lf 4228259887) (lf 4228259887)) (node (lf 123709085524113) (lf 134700240912392) (lf 123709085524113) (lf 123709085524113)) (node (lf 1949904) (lf 999913472794427400) (lf 1949904) (lf 1949904))) (node (node (lf 120407194837147) (lf 11543830572) (lf 101166881767472) (lf 120407194837147)) (node (lf 105015642742935) (lf 9371954890327439704108) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769417) (lf 1103473178908606496) (lf 66526963769417) (lf 66526963769417)) (node (lf 208915397443676) (lf 792710507210866700) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 35736342732817) (lf 139647305891898) (lf 972891875701358672) (lf 35736342732817)) (node (lf 106115288670369) (lf 1144024264971190330) (lf 106115288670369) (lf 106115288670369)) (node (lf 1144037465621381278) (lf 720652908340805640) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3277083) (lf 828747003898052630) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155659) (lf 3375401) (lf 7674611229068567592982) (lf 155659)) (node (lf 15100813457) (lf 1144019866924613643) (lf 15100813457) (lf 15100813457)) (node (lf 15235375299) (lf 1117015860944044090) (lf 15235375299) (lf 15235375299)) (node (lf 123709890896033) (lf 891794094777597960) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 702640716170477700) (lf 3244369) (lf 891797395594592282) (lf 702640716170477700)) (node (lf 7046733833) (lf 1144039658738401380) (lf 7046733833) (lf 7046733833)) (node (lf 972891882211819716) (lf 136354072559706) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 66527500755045) (lf 91266444738568) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5704425477) (lf 3359103) (lf 972867686445547556) (lf 5704425477)) (node (lf 4362477613) (lf 9371954881531346681884) (lf 4362477613) (lf 4362477613)) (node (lf 48933972254741) (lf 1103463281961631756) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 7969660049559096819724) (lf 2023651) (lf 2023651))) (node (node (lf 86322065875085) (lf 12214255627) (lf 107764488405060) (lf 86322065875085)) (node (lf 12953559197) (lf 8412580088802280210486) (lf 12953559197) (lf 12953559197)) (node (lf 122610379350219) (lf 134701181108260) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162371) (lf 6272586620770541846548) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3391797) (lf 8191246163922941165590) (lf 1335443)) (node (lf 11476983971) (lf 14228217940) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276696404162) (lf 126456722931776) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892579) (lf 936831191234035720) (lf 1892579) (lf 1892579))) (node (node (lf 1695883) (lf 3490139) (lf 7674593220167616217120) (lf 1695883)) (node (lf 59926672416811) (lf 100066027552796) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302214727) (lf 9371927890719907987540) (lf 5302214727) (lf 5302214727)) (node (lf 15973761194) (lf 104465953177608) (lf 15973761194) (lf 15973761194))) (node (node (lf 12282224791) (lf 819740903148535836) (lf 909828290939273254) (lf 12282224791)) (node (lf 3959840803) (lf 1116987273641410604) (lf 3959840803) (lf 3959840803)) (node (lf 9003002017000365523092) (lf 1103473178103300116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040503) (lf 7969687071156861091852) (lf 1040503) (lf 1040503))) (node (node (lf 8117414155484147122316) (lf 1144014369366392843) (lf 8191246185913173721150) (lf 8117414155484147122316)) (node (lf 96114251527134608588390430) (lf 8043735279319965663286) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6510321749) (lf 134701986414640) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 6272640663966070390804) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3211583) (lf 6493992588950267789338) (lf 11074117765)) (node (lf 125905692565667) (lf 981901276059746388) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035937878814244998) (lf 9371981922920320254016) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13134550210374361710628) (lf 738678302235164680) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 3288604689) (lf 3457383) (lf 891800694129475616) (lf 3288604689)) (node (lf 103915728511141) (lf 1144000075715264540) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 9372063002007264231514) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 972885277557686280) (lf 17114718439) (lf 17114718439))) (node (node (lf 118759605059732) (lf 1026906483658555399) (lf 936839988938145830) (lf 118759605059732)) (node (lf 11437512784544503480342) (lf 139649520484396) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12618104422856315781142) (lf 1103500666028621846) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 206716307046488) (lf 7453232280287582666764) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 12819112095) (lf 123154362794042) (lf 8191327254005001420868) (lf 12819112095)) (node (lf 35738356162593) (lf 9372062982216054931510) (lf 35738356162593) (lf 35738356162593)) (node (lf 8523604059) (lf 1103496271203270726) (lf 8523604059) (lf 8523604059)) (node (lf 3195157) (lf 7969876226739257507860) (lf 3195157) (lf 3195157)))) (node (node (node (lf 221195) (lf 3162439) (lf 8191120065332397817882) (lf 221195)) (node (lf 88859811120685952352403462) (lf 1144034161180262490) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 9371954905720602493000) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029808136231) (lf 855774093314916360) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5570224147) (lf 3375481) (lf 7010555471708161441828) (lf 5570224147)) (node (lf 7449468971) (lf 125354795368476) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 134701180551176) (lf 1728595) (lf 1728595)) (node (lf 1704112) (lf 122052770775048) (lf 1704112) (lf 1704112))) (node (node (lf 8043492070650799079562) (lf 981879282806915079) (lf 8191246178216592326704) (lf 8043492070650799079562)) (node (lf 9076653869361651925142) (lf 9371981911925203976236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762026697) (lf 1103496268653133856) (lf 136903762026697) (lf 136903762026697)) (node (lf 16376365244) (lf 999900281742016524) (lf 16376365244) (lf 16376365244))) (node (node (lf 10625756950164884652048) (lf 12886007872) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 869299194036617376) (lf 15301640250) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332690051105) (lf 792710503452475400) (lf 53332690051105) (lf 53332690051105)) (node (lf 3440925) (lf 6272613643467817746454) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 792716004769005590) (lf 1106053)) (node (lf 1335331) (lf 954873081225707592) (lf 1335331) (lf 1335331)) (node (lf 55531042021443) (lf 1144039658134208570) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013431976714698912) (lf 81370839941128) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 385041) (lf 3391829) (lf 6125057710773940551712) (lf 385041)) (node (lf 1333122667527831560) (lf 1144040758250029158) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 118761216090308) (lf 136354475212896) (lf 118761216090308) (lf 118761216090308)) (node (lf 8121032807) (lf 882798990016725000) (lf 8121032807) (lf 8121032807))) (node (node (lf 117108525670547) (lf 3506559) (lf 7453250308979743342630) (lf 117108525670547)) (node (lf 12953460911) (lf 9372062967922403770396) (lf 12953460911) (lf 12953460911)) (node (lf 12544182333624451366932) (lf 134702523580428) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1859763) (lf 5682272791614206427148) (lf 1859763) (lf 1859763))) (node (node (lf 121506572230797) (lf 954863185889493046) (lf 999907981276201030) (lf 121506572230797)) (node (lf 35738356244535) (lf 109963377180726) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066907) (lf 1103490771497566246) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260675) (lf 7674539170375017906196) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3522869) (lf 972859989864153110) (lf 1089541)) (node (lf 15235113123) (lf 15033491552) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276495052932) (lf 8265096213702441074752) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1859747) (lf 720660604922314760) (lf 1859747) (lf 1859747))) (node (node (lf 1433759) (lf 3408225) (lf 828759099197227040) (lf 1433759)) (node (lf 26941055082509) (lf 8412535038512355262492) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 9371954912317672259668) (lf 7449731143) (lf 7449731143)) (node (lf 7315693613) (lf 114361557975048) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416376981) (lf 85771235573788) (lf 101166210678822) (lf 12416376981)) (node (lf 100067571941522) (lf 8486367059599694495788) (lf 100067571941522) (lf 100067571941522)) (node (lf 6376071239) (lf 1103496267847827476) (lf 6376071239) (lf 6376071239)) (node (lf 974903) (lf 828750301761896460) (lf 974903) (lf 974903))) (node (node (lf 2214846487) (lf 109960223064122) (lf 8191291221909447508030) (lf 2214846487)) (node (lf 140200686117047) (lf 9150539923744552026166) (lf 140200686117047) (lf 140200686117047)) (node (lf 14832853205) (lf 134704134553680) (lf 14832853205) (lf 14832853205)) (node (lf 3195149) (lf 7969741118750436147220) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 828753601236353050) (lf 13221798021)) (node (lf 1026915284114751620) (lf 1026937269984591883) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453701) (lf 123158724870216) (lf 44535120453701) (lf 44535120453701)) (node (lf 134155788370116) (lf 101165807435784) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 11879456909) (lf 3162479) (lf 6494001601647080685604) (lf 11879456909)) (node (lf 846773498580123812) (lf 8412580074508629049372) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1513254010252492816) (lf 9150621011627589025888) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 17114718383) (lf 972886377069330440) (lf 17114718383) (lf 17114718383))) (node (node (lf 50031738724379) (lf 1116978477548142603) (lf 8781650069469870669862) (lf 50031738724379)) (node (lf 105015777091735) (lf 8486457131592242069548) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385289) (lf 1103469879971020826) (lf 5973385289) (lf 5973385289)) (node (lf 1121531563521802424) (lf 7010528436916257636364) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14966579355) (lf 125353654517818) (lf 7969930297422576746566) (lf 14966579355)) (node (lf 106115691421881) (lf 981890277923356730) (lf 106115691421881) (lf 106115691421881)) (node (lf 140202833862863) (lf 1103500669920936016) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211543) (lf 8191246162823429537812) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1269899) (lf 3342663) (lf 855785094605422618) (lf 1269899)) (node (lf 1035923583015338118) (lf 1026943867054456843) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333810761) (lf 9150620998433449492552) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407143526567) (lf 972867685371379720) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14161191059) (lf 3473785) (lf 855785095276511268) (lf 14161191059)) (node (lf 11879702699) (lf 8265096193911231774748) (lf 11879702699) (lf 11879702699)) (node (lf 680003) (lf 134701985955848) (lf 680003) (lf 680003)) (node (lf 974899) (lf 5682263784414951669772) (lf 974899) (lf 974899))) (node (node (lf 1286173) (lf 1026915279751708683) (lf 936845486496284720) (lf 1286173)) (node (lf 12953526455) (lf 12214288438) (lf 12953526455) (lf 12953526455)) (node (lf 15101272265) (lf 1103473179177041956) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902529118) (lf 7453376395475658784780) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 106113677910173) (lf 981890280943468608) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033730115) (lf 981901273039798330) (lf 5033730115) (lf 5033730115)) (node (lf 53332555735073) (lf 936825693675814920) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178785) (lf 720658410730946582) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 999900282413105174) (lf 1597573)) (node (lf 3422871587) (lf 1026930675263766600) (lf 3422871587) (lf 3422871587)) (node (lf 11953940559313576148996) (lf 109964048269376) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6913040483) (lf 747680004065902600) (lf 6913040483) (lf 6913040483))) (node (node (lf 81605370723245044590002182) (lf 3539285) (lf 7453223284083444187168) (lf 81605370723245044590002182)) (node (lf 10994466657705893576714) (lf 774704901707366428) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698537163) (lf 139653278580836) (lf 14698537163) (lf 14698537163)) (node (lf 7047258185) (lf 101166881308680) (lf 7047258185) (lf 7047258185))) (node (node (lf 117108525670533) (lf 9060171787) (lf 7010555472807673069606) (lf 117108525670533)) (node (lf 12953460881) (lf 8412535047308448284716) (lf 12953460881) (lf 12953460881)) (node (lf 117112149942421) (lf 1103492968776024076) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007269) (lf 6125012663782550487052) (lf 2007269) (lf 2007269))) (node (node (lf 103914654638221) (lf 1008906381149601846) (lf 114361558171728) (lf 103914654638221)) (node (lf 35738356211743) (lf 9371846809433940754486) (lf 35738356211743) (lf 35738356211743)) (node (lf 999920078253867162) (lf 1103490771766001706) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326211) (lf 828750302298767380) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3473719) (lf 6272613645666841002010) (lf 4630585349)) (node (lf 3020202019) (lf 15301959780) (lf 3020202019) (lf 3020202019)) (node (lf 5302198343) (lf 8412697187890150195264) (lf 5302198343) (lf 5302198343)) (node (lf 59930162520133) (lf 101165404733448) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1187857) (lf 3539297) (lf 101165808025632) (lf 1187857)) (node (lf 11068262641749675245580) (lf 900805692213379100) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966989007) (lf 9371981933915436531796) (lf 14966989007) (lf 14966989007)) (node (lf 1648386740300070990) (lf 882809985133166600) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 14564139159) (lf 10470088732) (lf 8191210143922015158310) (lf 14564139159)) (node (lf 20669825044) (lf 8412616112101741101100) (lf 20669825044) (lf 20669825044)) (node (lf 5973270551) (lf 1103472078725873686) (lf 5973270551) (lf 5973270551)) (node (lf 17114783975) (lf 7969714092754625363980) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228112411) (lf 475147) (lf 999903577860980798) (lf 4228112411)) (node (lf 140200551833759) (lf 8486484158687564480566) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832803997) (lf 122058139721822) (lf 14832803997) (lf 14832803997)) (node (lf 3326221) (lf 7969786154746709934100) (lf 3326221) (lf 3326221)))) (node (node (node (lf 319495) (lf 3473729) (lf 8191102050933888303130) (lf 319495)) (node (lf 1368103) (lf 1144030862645379156) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 139651399532616) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 936836688792256520) (lf 1892455) (lf 1892455))) (node (node (lf 14027202705) (lf 3342703) (lf 7674593222366639472676) (lf 14027202705)) (node (lf 846773498580074636) (lf 109961632350236) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 123709085573321) (lf 9371981942711529554020) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718415) (lf 936859778536783880) (lf 17114718415) (lf 17114718415))) (node (node (lf 85232590831888008332066826) (lf 819749693805658123) (lf 855785096081817648) (lf 85232590831888008332066826)) (node (lf 135802102669463) (lf 8486484153190006341676) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901705) (lf 1103486372645683226) (lf 8120901705) (lf 8120901705)) (node (lf 1007675) (lf 8191120057635816423436) (lf 1007675) (lf 1007675))) (node (node (lf 8191210140627843104918) (lf 136347495383051) (lf 999907975907491910) (lf 8191210140627843104918)) (node (lf 106115691323553) (lf 1116998268757737530) (lf 106115691323553) (lf 106115691323553)) (node (lf 1144037465621479630) (lf 134705073422430) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3326231) (lf 972858890352525332) (lf 3326231) (lf 3326231)))) (node (node (node (lf 80999653353768227677749252) (lf 3162443) (lf 999900282681540634) (lf 80999653353768227677749252)) (node (lf 3288653861) (lf 1144037459715145824) (lf 3288653861) (lf 3288653861)) (node (lf 99135754527527676485877828) (lf 123159530176596) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131407143297191) (lf 792724797103849480) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013756563) (lf 3219847) (lf 7453340379872779288612) (lf 12013756563)) (node (lf 11745452199) (lf 9371900838335818137628) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 134703462531080) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 6272559594774731063308) (lf 811091) (lf 811091))) (node (node (lf 18143888187405) (lf 1144008871808172043) (lf 891817192172601406) (lf 18143888187405)) (node (lf 136352328261814) (lf 1026920777309962294) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794139) (lf 101166076616740) (lf 1794139) (lf 1794139)) (node (lf 140204310388959) (lf 8781541968785162420236) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 123708011454623) (lf 1008911876090232843) (lf 123708011454623) (lf 123708011454623)) (node (lf 6644359235) (lf 1117009263874179130) (lf 6644359235) (lf 6644359235)) (node (lf 12986944728738332016672) (lf 675621309442588680) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3293473) (lf 738672809240461334) (lf 3293473) (lf 3293473)))))) (node (node (node (node (node (lf 155653) (lf 3227943) (lf 7969741119849947774998) (lf 155653)) (node (lf 123705863938193) (lf 1035933476740448320) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624729795) (lf 1144034160575987770) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179297) (lf 792714901499052040) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 95118293082253) (lf 3342667) (lf 882790196339834906) (lf 95118293082253)) (node (lf 7046750217) (lf 1117018060974129252) (lf 7046750217) (lf 7046750217)) (node (lf 119311039013063) (lf 123159932829786) (lf 119311039013063) (lf 119311039013063)) (node (lf 1108012517094375590) (lf 936839987327189000) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5704425491) (lf 3473789) (lf 891802893152731172) (lf 5704425491)) (node (lf 16040583343) (lf 8412724189696705167388) (lf 16040583343) (lf 16040583343)) (node (lf 981901281160872082) (lf 16442523656) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007267) (lf 7305577262904345001996) (lf 2007267) (lf 2007267))) (node (node (lf 88521223397525) (lf 864791188308672523) (lf 909834889216999492) (lf 88521223397525)) (node (lf 11585104749883086422042) (lf 7822284278442500816950) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357895706) (lf 1103496268921569316) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204243140798) (lf 1071933684510949388) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1204363) (lf 3522861) (lf 855766399552307222) (lf 1204363)) (node (lf 11476967587) (lf 1144024264971190283) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853765) (lf 119859653066816) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876195) (lf 882787994900283400) (lf 1876195) (lf 1876195))) (node (node (lf 1695889) (lf 3359067) (lf 828753601639006240) (lf 1695889)) (node (lf 1417261) (lf 9371720694350722990108) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 8412697198885266473044) (lf 5436465223) (lf 5436465223)) (node (lf 16040681643) (lf 972874282441244680) (lf 16040681643) (lf 16040681643))) (node (node (lf 10256632915856606773254) (lf 136348502523915) (lf 855785095410728998) (lf 10256632915856606773254)) (node (lf 417827) (lf 981879282807029804) (lf 417827) (lf 417827)) (node (lf 9003002018649834406084) (lf 1103464382010146836) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 991351) (lf 7305604284502109274124) (lf 991351) (lf 991351))) (node (node (lf 8117288054694580748428) (lf 1035927978913873974) (lf 7969876249829001691198) (lf 8117288054694580748428)) (node (lf 69823216705591) (lf 126456051843126) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321755) (lf 1103490772168654896) (lf 6510321755) (lf 6510321755)) (node (lf 3383707) (lf 8191075026037589147668) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 7969714100451206758426) (lf 4630683653)) (node (lf 827429) (lf 16643981323) (lf 827429) (lf 827429)) (node (lf 127007486189767) (lf 8486529200181396406336) (lf 127007486189767) (lf 127007486189767)) (node (lf 59930162274341) (lf 972862187813158920) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 2214731785) (lf 3506533) (lf 7674737335355692335136) (lf 2214731785)) (node (lf 97318390292621) (lf 1026906483658801180) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 9150612001129799385178) (lf 14966972615) (lf 14966972615)) (node (lf 2089199) (lf 104460584468488) (lf 2089199) (lf 2089199))) (node (node (lf 101165808402580) (lf 954848892238331932) (lf 891803992664358950) (lf 101165808402580)) (node (lf 11437512784544503578662) (lf 125355869110316) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7986733079) (lf 1103486372377247766) (lf 7986733079) (lf 7986733079)) (node (lf 1693419988264484952) (lf 6494001588452941152268) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 86441664369572614550798358) (lf 119855827861562) (lf 909834883848290372) (lf 86441664369572614550798358)) (node (lf 9371810785588483047582) (lf 8486529194683838267446) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510338127) (lf 1103496271069052996) (lf 6510338127) (lf 6510338127)) (node (lf 3293455) (lf 999900282278887444) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205138888510980100) (lf 3195205) (lf 7453250302382673575962) (lf 9740205138888510980100)) (node (lf 30239724199971) (lf 1035947770123173978) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729259986953) (lf 8265123239698251857992) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273252903) (lf 765702099425329160) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3422724115) (lf 3506547) (lf 7969759141945038684196) (lf 3422724115)) (node (lf 7449485359) (lf 116558702215196) (lf 7449485359) (lf 7449485359)) (node (lf 14027399313) (lf 82471626653704) (lf 14027399313) (lf 14027399313)) (node (lf 1949872) (lf 114356189265928) (lf 1949872) (lf 1949872))) (node (node (lf 120407060603027) (lf 11543863340) (lf 7969849220534656024624) (lf 120407060603027)) (node (lf 135802505322647) (lf 8486529189186280128556) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622493385) (lf 134702523744288) (lf 123709622493385) (lf 123709622493385)) (node (lf 2007261) (lf 855785093665898508) (lf 2007261) (lf 2007261))) (node (node (lf 53330676293661) (lf 900825487650652224) (lf 999917871512141912) (lf 53330676293661)) (node (lf 869299194305118384) (lf 14227767354) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1144036915530023070) (lf 738667307118723080) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3293467) (lf 7010456384819777716246) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 286739) (lf 3457321) (lf 8191120063133374562326) (lf 286739)) (node (lf 15101075617) (lf 13422362631) (lf 15101075617) (lf 15101075617)) (node (lf 8338874188302428700867) (lf 1144037459110920250) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709622460577) (lf 936830091722391560) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 774698310208405636) (lf 3260753) (lf 936833391868379162) (lf 774698310208405636)) (node (lf 7046832137) (lf 1144039659006836836) (lf 7046832137) (lf 7046832137)) (node (lf 114362699792580) (lf 139652607492186) (lf 114362699792580) (lf 114362699792580)) (node (lf 57731273498697) (lf 1071947978161569800) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10182981046450943836164) (lf 3383707) (lf 999889284209819684) (lf 10182981046450943836164)) (node (lf 11215908654132681342992) (lf 8486529180390187106332) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 51132995510293) (lf 1103466580496564236) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023635) (lf 8191020978444014092300) (lf 2023635) (lf 2023635))) (node (node (lf 103914386186389) (lf 12214951990) (lf 909835988728627270) (lf 103914386186389)) (node (lf 12684992669) (lf 8486367065097252634678) (lf 12684992669) (lf 12684992669)) (node (lf 121510733439179) (lf 1103512761596231716) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 828747003763834900) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3424565) (lf 891795196571336726) (lf 1597587)) (node (lf 12013854883) (lf 14630838362) (lf 12013854883) (lf 12013854883)) (node (lf 954873085387358340) (lf 136352327729216) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15504007363) (lf 972859988789870600) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302663) (lf 3539291) (lf 7969741125347505913888) (lf 1302663)) (node (lf 24741897609229) (lf 7822239228152575868956) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 8412724220483030745172) (lf 6375989323) (lf 6375989323)) (node (lf 15973564586) (lf 107764488110088) (lf 15973564586) (lf 15973564586))) (node (node (lf 100615985488019) (lf 819740897712504843) (lf 936849888703545382) (lf 100615985488019)) (node (lf 3959840787) (lf 105564659515436) (lf 3959840787) (lf 3959840787)) (node (lf 9003002018649834291348) (lf 1103475377126588436) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800631) (lf 8191048000041778364428) (lf 8523800631) (lf 8523800631))) (node (node (lf 8117414157133615890572) (lf 105562176487482) (lf 891817186803892286) (lf 8117414157133615890572)) (node (lf 96114251522628260181950494) (lf 8265096208204882935862) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6510321693) (lf 134702926594110) (lf 6510321693) (lf 6510321693)) (node (lf 3260681) (lf 6494001592850987663380) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3244351) (lf 7010501423015074758682) (lf 13221601413)) (node (lf 125905692565637) (lf 981901273039798283) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177416278150) (lf 9372062987713613070400) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13134568224772871192612) (lf 747685501624123400) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 5436088337) (lf 3539303) (lf 936836690403262496) (lf 5436088337)) (node (lf 97318390243469) (lf 105563585773596) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 8486529217773582450784) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 999906875724562440) (lf 16040911055) (lf 16040911055))) (node (node (lf 118759605141654) (lf 1026906483658555403) (lf 8191327237512327004198) (lf 118759605141654)) (node (lf 105015777091763) (lf 8043735273822407524396) (lf 105015777091763) (lf 105015777091763)) (node (lf 12618104419557378146326) (lf 1103503964563554326) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 136905775325369) (lf 7969741114352389636108) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14966595743) (lf 123154631229498) (lf 972885278631592004) (lf 14966595743)) (node (lf 175926223028272) (lf 900825483422728250) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195727) (lf 1103500669249847366) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227925) (lf 882786897804951572) (lf 3227925) (lf 3227925)))) (node (node (node (lf 352267) (lf 3211591) (lf 765696606027989018) (lf 352267)) (node (lf 127005875298467) (lf 1144034160575987723) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745221) (lf 8486529204579442917448) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798918) (lf 882795691481792520) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10134659219) (lf 3408249) (lf 7305703376888051138596) (lf 10134659219)) (node (lf 4228243495) (lf 126454307012636) (lf 4228243495) (lf 4228243495)) (node (lf 696403) (lf 90168208162824) (lf 696403) (lf 696403)) (node (lf 1007735) (lf 1071978764487606280) (lf 1007735) (lf 1007735))) (node (node (lf 981871590655615114) (lf 981879285827190828) (lf 891809490222497840) (lf 981871590655615114)) (node (lf 9076626847213796245654) (lf 9372062976718496792620) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368585) (lf 972865488697360416) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 7453340366678639755276) (lf 2089087) (lf 2089087))) (node (node (lf 87046201075363972919820304) (lf 12885426187) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 869298094524989600) (lf 15435874362) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 53332690018385) (lf 101164465094664) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490077) (lf 7305631311597431685142) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 855785094336987158) (lf 1138821)) (node (lf 2617548835) (lf 981894678989979720) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 1117019159478976570) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976446263456) (lf 693636807732150280) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 647185) (lf 3424597) (lf 6272631663363885400096) (lf 647185)) (node (lf 1400875) (lf 1144040758518464614) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 139653010145376) (lf 1663051) (lf 1663051)) (node (lf 7047274569) (lf 891806189405683720) (lf 7047274569) (lf 7047274569))) (node (node (lf 10537312389) (lf 3539327) (lf 8191120071929467584550) (lf 10537312389)) (node (lf 106114751766673) (lf 819749694074175532) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544200348022960848916) (lf 1103489670241091596) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1728691) (lf 7231799293808627335180) (lf 1728691) (lf 1728691))) (node (node (lf 88521223348365) (lf 981884783385329718) (lf 108864000032838) (lf 88521223348365)) (node (lf 35738356244527) (lf 8265042165009354391606) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245001371) (lf 1103500667102363686) (lf 122610245001371) (lf 122610245001371)) (node (lf 3285391) (lf 7969687075554907602964) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3359031) (lf 999881587628425238) (lf 872488965)) (node (lf 8338730055520019054755) (lf 15033171979) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276696404100) (lf 9150539929242110165056) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1876069) (lf 738675003700232200) (lf 1876069) (lf 1876069))) (node (node (lf 1695903) (lf 3440993) (lf 792721502327144480) (lf 1695903)) (node (lf 59926672416805) (lf 9150404801462079504412) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449862223) (lf 8486529211176512684116) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 118759604551688) (lf 1957999) (lf 1957999))) (node (node (lf 14563860629) (lf 864776894657298443) (lf 1071957877524906022) (lf 14563860629)) (node (lf 20669939748) (lf 9150449846254446313516) (lf 20669939748) (lf 20669939748)) (node (lf 7986733145) (lf 1103500665894404116) (lf 7986733145) (lf 7986733145)) (node (lf 17114800375) (lf 7010483400919983849484) (lf 17114800375) (lf 17114800375))) (node (node (lf 4228128799) (lf 109955995090955) (lf 936853183077679166) (lf 4228128799)) (node (lf 140200686117039) (lf 9371900852629469298742) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832853149) (lf 134704671424600) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 8191102047635353419796) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3375425) (lf 7010510430214329516058) (lf 1105927)) (node (lf 125355399856260) (lf 1035944471588290644) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166964805) (lf 125357748158536) (lf 48933166964805) (lf 48933166964805)) (node (lf 134155788370084) (lf 855771894291628040) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 14026940557) (lf 3244399) (lf 828753601907441700) (lf 14026940557)) (node (lf 792728653582860428) (lf 8486367050803601473564) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1513262256791076880) (lf 9371981940512506298464) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 17114718439) (lf 999907975236206600) (lf 17114718439) (lf 17114718439))) (node (node (lf 50031738740763) (lf 1144000076319801372) (lf 7969786166841337839658) (lf 50031738740763)) (node (lf 135802505339063) (lf 9150539918246993887276) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901717) (lf 1103472078994309146) (lf 8120901717) (lf 8120901717)) (node (lf 136905573990584) (lf 7305676342096147333132) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 12819095703) (lf 126452897726522) (lf 936857581124190278) (lf 12819095703)) (node (lf 106115691421873) (lf 1008911876090232890) (lf 106115691421873) (lf 106115691421873)) (node (lf 140202833862815) (lf 1103503968455868496) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227927) (lf 891794097059708948) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1400971) (lf 3424585) (lf 882806692369694746) (lf 1400971)) (node (lf 1035927981061849222) (lf 1035951068658057312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852041) (lf 9371981927318366765128) (lf 48933703852041) (lf 48933703852041)) (node (lf 127008828350631) (lf 999889283538255880) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10403111059) (lf 3506553) (lf 882806693040783396) (lf 10403111059)) (node (lf 11879702695) (lf 8412670146501176623132) (lf 11879702695) (lf 11879702695)) (node (lf 679955) (lf 16443179016) (lf 679955) (lf 679955)) (node (lf 1007715) (lf 5903624713299868942348) (lf 1007715) (lf 1007715))) (node (node (lf 18143888236565) (lf 1035922481355735084) (lf 8191327243009885143088) (lf 18143888236565)) (node (lf 136902151184567) (lf 954863182198292534) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711950553) (lf 1103475378200330276) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544902529086) (lf 7969885229540465754124) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 123705863954589) (lf 981890277923356683) (lf 123705863954589) (lf 123705863954589)) (node (lf 5570601027) (lf 1008922871206674490) (lf 5570601027) (lf 5570601027)) (node (lf 53332287299617) (lf 972854491231649800) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211553) (lf 6125057705276382412822) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 101165136936982) (lf 1138823)) (node (lf 6644097059) (lf 1026930672914726923) (lf 6644097059) (lf 6644097059)) (node (lf 117111478853827) (lf 8412616123096857378880) (lf 117111478853827) (lf 117111478853827)) (node (lf 6778806307) (lf 765694402843820040) (lf 6778806307) (lf 6778806307))) (node (node (lf 1187979) (lf 3359063) (lf 8191093047033168429088) (lf 1187979)) (node (lf 10994520702000933650442) (lf 94568469331996) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698504387) (lf 136354877866086) (lf 14698504387) (lf 14698504387)) (node (lf 8121032777) (lf 855780690384781320) (lf 8121032777) (lf 8121032777))) (node (node (lf 954848892909928580) (lf 105562176487435) (lf 7305703377987562766374) (lf 954848892909928580)) (node (lf 864788446912544912) (lf 8486322023603420708908) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510599237829) (lf 1103496267310956556) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007253) (lf 6272586616372495335436) (lf 2007253) (lf 2007253))) (node (node (lf 121506840682637) (lf 1008906378532012043) (lf 999917876880851032) (lf 121506840682637)) (node (lf 69823350956087) (lf 116560447045686) (lf 69823350956087) (lf 69823350956087)) (node (lf 999920078253801626) (lf 1103500667370799146) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3350935) (lf 7010483405318030360596) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3522871) (lf 828750302701420570) (lf 1409392645)) (node (lf 6778298403) (lf 15436144742) (lf 6778298403) (lf 6778298403)) (node (lf 6912811079) (lf 8486484164185122619456) (lf 6912811079) (lf 6912811079)) (node (lf 59930162520101) (lf 855768595756695560) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1140957193) (lf 3375461) (lf 7674701306558673305632) (lf 1140957193)) (node (lf 11068532857727317475340) (lf 10469457948) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040730831) (lf 9372062998708729348180) (lf 16040730831) (lf 16040730831)) (node (lf 1648378493358686254) (lf 891817184522125320) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 12416458901) (lf 10469212171) (lf 855775195645329446) (lf 12416458901)) (node (lf 1499191) (lf 8486403088396713525292) (lf 1499191) (lf 1499191)) (node (lf 6376022087) (lf 1103473178237517846) (lf 6376022087) (lf 6376022087)) (node (lf 17114783927) (lf 6272631652368769122316) (lf 17114783927) (lf 17114783927))) (node (node (lf 6375596059) (lf 1138746) (lf 7674737355146901635140) (lf 6375596059)) (node (lf 864796144030826654) (lf 9150566945342316298294) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008927827197329564) (lf 16443179112) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3162383) (lf 792714905257377812) (lf 3162383) (lf 3162383)))) (node (node (node (lf 581639) (lf 3506497) (lf 6494019610548032061466) (lf 581639)) (node (lf 3691307043) (lf 1144030862041055243) (lf 3691307043) (lf 3691307043)) (node (lf 57729796874311) (lf 8265096218100487585864) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029942616163) (lf 972865486348091400) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 936845490254913676) (lf 3482023) (lf 8191102056431446442020) (lf 936845490254913676)) (node (lf 1433647) (lf 7822320292945868685340) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 9372063008604333998182) (lf 14027448521) (lf 14027448521)) (node (lf 140203773452495) (lf 972888576092618760) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 85232590957989897477251082) (lf 94561892663307) (lf 891813893100847152) (lf 85232590957989897477251082)) (node (lf 105015642841255) (lf 8412724198492798189612) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332425) (lf 1103500666297057306) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007725) (lf 765688909446594572) (lf 1007725) (lf 1007725))) (node (node (lf 1318945) (lf 136348770959418) (lf 8781650087062056714310) (lf 1318945)) (node (lf 106115557171377) (lf 1144019866924613690) (lf 106115557171377) (lf 106115557171377)) (node (lf 1008928926708908190) (lf 666609712007053320) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162395) (lf 999880488116797460) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9887580933094851559428) (lf 3195211) (lf 7453340374375221149722) (lf 9887580933094851559428)) (node (lf 2617548809) (lf 1144037459110920203) (lf 2617548809) (lf 2617548809)) (node (lf 99135754527523827993837576) (lf 125358553464916) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 135805189808295) (lf 101166210138120) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161240211) (lf 3375485) (lf 855774096133701668) (lf 14161240211)) (node (lf 12819226795) (lf 8265123215508996046876) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 134703730999304) (lf 14295916739) (lf 14295916739)) (node (lf 811059) (lf 6493920523659648335884) (lf 811059) (lf 811059))) (node (node (lf 51129505521685) (lf 100064618299446) (lf 972881985465417790) (lf 51129505521685)) (node (lf 34638576050203) (lf 1035927976698921014) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905947) (lf 1103486373316771876) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204310388927) (lf 909804097522712588) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10805813393) (lf 1026926274868150279) (lf 10805813393) (lf 10805813393)) (node (lf 13356277955) (lf 1144030862041055290) (lf 13356277955) (lf 13356277955)) (node (lf 12986944727638820388896) (lf 693635708220506120) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326241) (lf 828753600967917590) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 286725) (lf 3260711) (lf 8191102048734865047574) (lf 286725)) (node (lf 123708011454621) (lf 1116998269764829248) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161600707) (lf 1026943867054456890) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 101165002031112) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 95118293049477) (lf 3178833) (lf 7674737332057157451802) (lf 95118293049477)) (node (lf 3288637449) (lf 1117018059967332363) (lf 3288637449) (lf 3288637449)) (node (lf 119311039013061) (lf 125358956118106) (lf 119311039013061) (lf 119311039013061)) (node (lf 1108016365720617126) (lf 972868784883023880) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1946329093) (lf 3506557) (lf 936838889426518052) (lf 1946329093)) (node (lf 1450033) (lf 8486511165991677591580) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 8255242248) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 7453151215494289850380) (lf 2007251) (lf 2007251))) (node (node (lf 88521223397517) (lf 900819990092513334) (lf 936856486981271620) (lf 88521223397517)) (node (lf 94905178124557991190806554) (lf 8043645207327418089526) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584816600607743361050) (lf 1103500666968145956) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140203706269886) (lf 8191029990041315360788) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1335435) (lf 3309873) (lf 7674728322658879438870) (lf 1335435)) (node (lf 12013838499) (lf 14228185172) (lf 12013838499) (lf 12013838499)) (node (lf 125907571875973) (lf 123158187999296) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789635) (lf 891795194289242120) (lf 15369789635) (lf 15369789635))) (node (node (lf 1302667) (lf 3391835) (lf 7010510433512864399392) (lf 1302667)) (node (lf 26941055131685) (lf 819740897981153308) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 8486484175180238897236) (lf 6376005711) (lf 6376005711)) (node (lf 15235375275) (lf 999895880608120840) (lf 15235375275) (lf 15235375275))) (node (node (lf 10671546515) (lf 774704906874748956) (lf 882806693175001126) (lf 10671546515)) (node (lf 417811) (lf 1008900880973905964) (lf 417811) (lf 417811)) (node (lf 9003002018649834406036) (lf 1103466581033435156) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147447) (lf 7453178237092054122508) (lf 8121147447) (lf 8121147447))) (node (node (lf 8117414157133615939732) (lf 1116992772206690358) (lf 7674737351848366751806) (lf 8117414157133615939732)) (node (lf 69823216705567) (lf 136351656640566) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241869909) (lf 1103500667773452336) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 6125057704176870785044) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 6125057707475405668378) (lf 4630814725)) (node (lf 3020201989) (lf 16644137080) (lf 3020201989) (lf 3020201989)) (node (lf 927851487757353094) (lf 9371972915721065496640) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13134568226422340206660) (lf 999883785980035080) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 3288473609) (lf 3539301) (lf 7969885240535582031904) (lf 3288473609)) (node (lf 103915460059301) (lf 1035913683047759900) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714439) (lf 9371972930014716657754) (lf 16040714439) (lf 16040714439)) (node (lf 1958095) (lf 891820483057057800) (lf 1958095) (lf 1958095))) (node (node (lf 118757994446996) (lf 981870486713761803) (lf 7969903258232626429990) (lf 118757994446996)) (node (lf 11437512784544503578646) (lf 126455380754476) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7986536471) (lf 1103489670912180246) (lf 7986536471) (lf 7986536471)) (node (lf 206716307161192) (lf 828753600296828940) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10805829787) (lf 119852807700491) (lf 7969930296323065118788) (lf 10805829787)) (node (lf 1144019320927797406) (lf 9371972910223507357750) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 8523620447) (lf 1103500669115629636) (lf 8523620447) (lf 8523620447)) (node (lf 3326223) (lf 101165002719252) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1138699) (lf 3227973) (lf 7674611231267590848538) (lf 1138699)) (node (lf 56628540137507) (lf 1117012563415990362) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933703852101) (lf 9371927884122838220872) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029808365639) (lf 792723697592205320) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 5570207763) (lf 3539315) (lf 765702103586127908) (lf 5570207763)) (node (lf 3154468903) (lf 119857237147676) (lf 3154468903) (lf 3154468903)) (node (lf 15101206673) (lf 134700509380616) (lf 15101206673) (lf 15101206673)) (node (lf 15973613744) (lf 999917870841004040) (lf 15973613744) (lf 15973613744))) (node (node (lf 120407194820755) (lf 954857688062918700) (lf 855780693203468336) (lf 120407194820755)) (node (lf 7010591510958326464662) (lf 9150611975841031946284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904298930389) (lf 1103486373048336416) (lf 136904298930389) (lf 136904298930389)) (node (lf 2007229) (lf 909828289194442764) (lf 2007229) (lf 2007229))) (node (node (lf 53330676293649) (lf 900825483422728203) (lf 1071978764487688286) (lf 53330676293649)) (node (lf 869299194305118368) (lf 14630469690) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1843297) (lf 747674506507681800) (lf 1843297) (lf 1843297)) (node (lf 3326235) (lf 8191048005539336503318) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548883) (lf 3522857) (lf 7231916392896497319958) (lf 548883)) (node (lf 123708011454609) (lf 13422878792) (lf 123708011454609) (lf 123708011454609)) (node (lf 1613893) (lf 1035953265466703930) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 972858889278226440) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 774704907479523466) (lf 3342673) (lf 8191327230915257237530) (lf 774704907479523466)) (node (lf 1333091880531165192) (lf 1117019160485757030) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 118760746303684) (lf 125359358771296) (lf 118760746303684) (lf 118760746303684)) (node (lf 7047274597) (lf 792726996127137800) (lf 7047274597) (lf 7047274597))) (node (node (lf 10537312403) (lf 3408255) (lf 828755801064947750) (lf 10537312403)) (node (lf 106114751783085) (lf 9371972895929856196636) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544200349672429731908) (lf 1103469879031496716) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2023603) (lf 666609717644263436) (lf 2023603) (lf 2023603))) (node (node (lf 121506572230805) (lf 954863185621057590) (lf 936857586492899398) (lf 121506572230805)) (node (lf 105565801250972) (lf 9150449851752004452406) (lf 105565801250972) (lf 105565801250972)) (node (lf 121510733373595) (lf 134702523793446) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 7010456383720266088468) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597603) (lf 3473717) (lf 936831192845123606) (lf 1597603)) (node (lf 15235080355) (lf 14630469643) (lf 15235080355) (lf 15235080355)) (node (lf 1026930679425286276) (lf 139650862661696) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15504007331) (lf 999881586956746760) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433735) (lf 3318163) (lf 8191102054232423186464) (lf 1433735)) (node (lf 59926403964965) (lf 8043600157037493141532) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449731147) (lf 8486511196778003169364) (lf 7449731147) (lf 7449731147)) (node (lf 15168258218) (lf 108863999754248) (lf 15168258218) (lf 15168258218))) (node (node (lf 819742003734659206) (lf 819740903416971292) (lf 972878685722574886) (lf 819742003734659206)) (node (lf 12282388643) (lf 8043645201829859950636) (lf 12282388643) (lf 12282388643)) (node (lf 5973368903) (lf 1103486372243030036) (lf 5973368903) (lf 5973368903)) (node (lf 974951) (lf 6125039685380314759180) (lf 974951) (lf 974951))) (node (node (lf 1302559) (lf 105557411708939) (lf 909831585313407038) (lf 1302559)) (node (lf 106115691372719) (lf 8412670160794827784246) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241820701) (lf 134703329247300) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 828753600833699860) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3277119) (lf 738675008263716890) (lf 11074183301)) (node (lf 94569074278532) (lf 1008922873824018516) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035941177349128326) (lf 116561655005256) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13134568226422339960868) (lf 765699900402040840) (lf 13134568226422339960868) (lf 13134568226422339960868))) (node (node (lf 5436219409) (lf 3309929) (lf 8191327234213792120864) (lf 5436219409)) (node (lf 103915728511117) (lf 7822284264148849655836) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750363153) (lf 9150612004428334268512) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911023) (lf 107759119400968) (lf 16040911023) (lf 16040911023))) (node (node (lf 118759605141652) (lf 1035913685262712860) (lf 972868785957175334) (lf 118759605141652)) (node (lf 101717107957927) (lf 8265096202707324796972) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 134700241584150) (lf 1777753) (lf 1777753)) (node (lf 136905708437720) (lf 747674510937079820) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10671579287) (lf 125353386082362) (lf 8781623064364780814404) (lf 10671579287)) (node (lf 175926223028256) (lf 12885426234) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202833862875) (lf 134703462809670) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277077) (lf 7674737328758622568468) (lf 3277077) (lf 3277077)))) (node (node (node (lf 614411) (lf 3227975) (lf 8781415875692177211418) (lf 614411)) (node (lf 127005875364007) (lf 1144034161448697946) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 9150611991234194735176) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214755541699262988326) (lf 891802890870751240) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10403094675) (lf 3424633) (lf 7969786163542802956324) (lf 10403094675)) (node (lf 7449468967) (lf 136349911810076) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 134701314785288) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 130849266532360) (lf 974947) (lf 974947))) (node (node (lf 981870491076804746) (lf 981879282806915083) (lf 7969903263730184568880) (lf 981870491076804746)) (node (lf 9076653869361651826838) (lf 864791188308705334) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885013) (lf 1103503965234642976) (lf 16711885013) (lf 16711885013)) (node (lf 69826975227999) (lf 7969849200743446724620) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10625756967207516225552) (lf 954868683179196480) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1597507) (lf 16643981370) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 882782497342062600) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522845) (lf 7969714098252183502870) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 891813891356016662) (lf 1204357)) (node (lf 2885984291) (lf 1008916276754251848) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021381) (lf 1144040757645852730) (lf 55531042021381) (lf 55531042021381)) (node (lf 1013430876934635680) (lf 720658405899026440) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 647199) (lf 3473749) (lf 6493992592248802672672) (lf 647199)) (node (lf 32438613270563) (lf 1144050653854679160) (lf 32438613270563) (lf 32438613270563)) (node (lf 1486230763019452426) (lf 126459138850916) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 66527500738633) (lf 936842186350477320) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14295474325) (lf 85770966892555) (lf 765703203097755686) (lf 14295474325)) (node (lf 12953460909) (lf 100067101294636) (lf 12953460909) (lf 12953460909)) (node (lf 12544200349672429617172) (lf 1103490769752735756) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1108019663920054450) (lf 5903651734897633214476) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 103914654638229) (lf 981884780365135883) (lf 1071965575314260038) (lf 103914654638229)) (node (lf 69823350956091) (lf 8412616117599299239990) (lf 69823350956091) (lf 69823350956091)) (node (lf 120410684874907) (lf 134701315325990) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293443) (lf 6125039689778361270292) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3408183) (lf 6051252716781923729434) (lf 1409359877)) (node (lf 1351717) (lf 15033524320) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 9371900858127027437632) (lf 1630279) (lf 1630279)) (node (lf 59930430972003) (lf 747682203089190920) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 1695919) (lf 3490145) (lf 891813892027105312) (lf 1695919)) (node (lf 59926672416781) (lf 9371765730346996776988) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027448523) (lf 9150611997831264501844) (lf 14027448523) (lf 14027448523)) (node (lf 69826438291535) (lf 122058139484168) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12416458903) (lf 864776899690758172) (lf 7305766428382346068006) (lf 12416458903)) (node (lf 20669939732) (lf 109962706092076) (lf 20669939732) (lf 20669939732)) (node (lf 6376071191) (lf 134700107366420) (lf 6376071191) (lf 6376071191)) (node (lf 16712130791) (lf 7305631306099873546252) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375612447) (lf 475143) (lf 8191327250706466537534) (lf 6375612447)) (node (lf 140200686117023) (lf 8265123229802647207990) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305045) (lf 118759604838488) (lf 15101305045) (lf 15101305045)) (node (lf 3260685) (lf 747678908983590932) (lf 3260685) (lf 3260685)))) (node (node (node (lf 73735) (lf 3408193) (lf 7305658335394219212826) (lf 73735)) (node (lf 1026915284114751620) (lf 1117009264881107028) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 126457259802696) (lf 57729259987013) (lf 57729259987013)) (node (lf 1099004218327990436) (lf 882793492458504200) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 11879587985) (lf 3285391) (lf 7010510435711887654948) (lf 11879587985)) (node (lf 846773498580123788) (lf 9150449837458353291292) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12396644407632502259728) (lf 9372063005305799114848) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040911055) (lf 108858631045128) (lf 16040911055) (lf 16040911055))) (node (node (lf 50031738707987) (lf 1144000075715018763) (lf 7674737340853250474026) (lf 50031738707987)) (node (lf 101717107859607) (lf 9371900847131911159852) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288969) (lf 1103473178505953306) (lf 6510288969) (lf 6510288969)) (node (lf 1040507) (lf 7453250294686092181516) (lf 1040507) (lf 1040507))) (node (node (lf 14966579351) (lf 126453166161978) (lf 8191327255104513048646) (lf 14966579351)) (node (lf 106115691389105) (lf 1026926274868150330) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202699612367) (lf 134704133898320) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277079) (lf 936830093333495828) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1663115) (lf 3457353) (lf 891813891624452122) (lf 1663115)) (node (lf 1035927981531652230) (lf 1117015861950873696) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874249) (lf 9372062992111659581512) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805726941383) (lf 90166933094408) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 12013723795) (lf 3539321) (lf 999900283352629284) (lf 12013723795)) (node (lf 12819243183) (lf 8486457122796149047324) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 134702925594632) (lf 6107586627) (lf 6107586627)) (node (lf 1007699) (lf 6051198665889813790732) (lf 1007699) (lf 1007699))) (node (node (lf 18143888236557) (lf 1116987273641295883) (lf 972874283515314224) (lf 18143888236557)) (node (lf 16711622839) (lf 981884780365168694) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 1103478676735262756) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902398014) (lf 8191246158425383026700) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12953329823) (lf 981890281211904064) (lf 12953329823) (lf 12953329823)) (node (lf 6644342851) (lf 1026937269984591930) (lf 6644342851) (lf 6644342851)) (node (lf 12986944728738600517712) (lf 999876089398525960) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244321) (lf 6272631657866327261206) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204359) (lf 3440941) (lf 7305766419586253045782) (lf 1204359)) (node (lf 3422904355) (lf 1035937874518523976) (lf 3422904355) (lf 3422904355)) (node (lf 125907571876035) (lf 8486403099391829803072) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913024067) (lf 792716001010696200) (lf 6913024067) (lf 6913024067))) (node (node (lf 1187975) (lf 3408215) (lf 738678306798600224) (lf 1187975)) (node (lf 11745468587) (lf 8412490002516081475612) (lf 11745468587) (lf 11745468587)) (node (lf 981897982089117834) (lf 139653412798566) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13282196222757368004680) (lf 882802288551657480) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1237015) (lf 109960223064075) (lf 7969786164642314584102) (lf 1237015)) (node (lf 1466419) (lf 900814488306401324) (lf 1466419) (lf 1466419)) (node (lf 121510599237781) (lf 1103503963892465676) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023543) (lf 6493947545257412608012) (lf 2023543) (lf 2023543))) (node (node (lf 103914386137229) (lf 1008906381418037302) (lf 118759604682840) (lf 103914386137229)) (node (lf 69823350956079) (lf 119858981978166) (lf 69823350956079) (lf 69823350956079)) (node (lf 990912328639266970) (lf 134701583761450) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3449251) (lf 7305631310497920057364) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 7010483408616565243930) (lf 2483134469)) (node (lf 368677) (lf 15435874315) (lf 368677) (lf 368677)) (node (lf 6912794691) (lf 9150566950839874437184) (lf 6912794691) (lf 6912794691)) (node (lf 55531981545509) (lf 882790193923571720) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 2214731789) (lf 3391845) (lf 7969849211738563002400) (lf 2214731789)) (node (lf 11068532859376786243596) (lf 954848888547131420) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13893198023) (lf 8412724223781565628506) (lf 13893198023) (lf 13893198023)) (node (lf 1648386740299874350) (lf 936853181466918920) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 14563942549) (lf 10470121500) (lf 7674737338654227218470) (lf 14563942549)) (node (lf 34638307680279) (lf 116559775957036) (lf 34638307680279) (lf 34638307680279)) (node (lf 6376022039) (lf 747680009770287126) (lf 6376022039) (lf 6376022039)) (node (lf 16577781943) (lf 7010501415318493364236) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228112407) (lf 116557292929082) (lf 7969885260326791331908) (lf 4228112407)) (node (lf 1144019871287656622) (lf 8412724203990356328502) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1826911) (lf 1103500668712976446) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 855785094202769428) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1237127) (lf 3522881) (lf 828755800259641370) (lf 1237127)) (node (lf 6912532515) (lf 1008926169741606923) (lf 6912532515) (lf 6912532515)) (node (lf 44535120453641) (lf 8412670170690432434248) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273482311) (lf 999887084514967560) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1204243) (lf 3359091) (lf 747687705076613156) (lf 1204243)) (node (lf 3288719403) (lf 8265042150715703230492) (lf 3288719403) (lf 3288719403)) (node (lf 15101206735) (lf 134699569741832) (lf 15101206735) (lf 15101206735)) (node (lf 140203773452463) (lf 999910174259494920) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 85232590957989897410068490) (lf 864785690750451723) (lf 972878686393663536) (lf 85232590957989897410068490)) (node (lf 105015642841239) (lf 8486511174787770613804) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769429) (lf 134700510019610) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007709) (lf 7010555458514021908492) (lf 1007709) (lf 1007709))) (node (node (lf 35736342749213) (lf 139647037456442) (lf 8191327257303536304202) (lf 35736342749213)) (node (lf 106115557171361) (lf 13422362682) (lf 106115557171361) (lf 106115557171361)) (node (lf 1144037465621479582) (lf 675616911396012040) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3195163) (lf 6051225692985136201750) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9887652990688889487364) (lf 3244363) (lf 7969849208440028119066) (lf 9887652990688889487364)) (node (lf 7046750245) (lf 1144037459983581280) (lf 7046750245) (lf 7046750245)) (node (lf 99135754527527676485877768) (lf 126458065109076) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1108016365720846534) (lf 855775192826560520) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7674737337554715590692) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 8412697168098940895260) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 134704133701640) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 828743704692031500) (lf 679987) (lf 679987))) (node (node (lf 10478164982626875817996) (lf 100059450884107) (lf 999903583229689918) (lf 10478164982626875817996)) (node (lf 11585104751532957909034) (lf 1116992771199549494) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909840411) (lf 1103489671851704356) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203773386943) (lf 936825695286984716) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12953329821) (lf 1026926277217255488) (lf 12953329821) (lf 12953329821)) (node (lf 13624713411) (lf 1008926169741606970) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212113) (lf 720657306387382280) (lf 123710025212113) (lf 123710025212113)) (node (lf 3359011) (lf 7010510428015306260502) (lf 3359011) (lf 3359011)))))) (node (node (node (node (node (lf 548869) (lf 3309863) (lf 747680008495218710) (lf 548869)) (node (lf 12953329809) (lf 1144019867529101376) (lf 12953329809) (lf 12953329809)) (node (lf 14161633475) (lf 1035951066443415610) (lf 14161633475) (lf 14161633475)) (node (lf 123709890961617) (lf 882786895388639240) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 6346382602072256233604) (lf 3211601) (lf 7969885237237047148570) (lf 6346382602072256233604)) (node (lf 7046832165) (lf 1117018061242564708) (lf 7046832165) (lf 7046832165)) (node (lf 972891882211819716) (lf 126458467762266) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 9076870067985174806694) (lf 999890383049900040) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5704491029) (lf 3539325) (lf 8191327236412815376420) (lf 5704491029)) (node (lf 4362477615) (lf 9150593952646429409308) (lf 4362477615) (lf 4362477615)) (node (lf 51132995624981) (lf 134706147213320) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007219) (lf 7674512144379207122956) (lf 2007219) (lf 2007219))) (node (node (lf 121506840682651) (lf 12214919222) (lf 999906881764573252) (lf 121506840682651)) (node (lf 12953559213) (lf 8265006136212335362102) (lf 12953559213) (lf 12953559213)) (node (lf 104576584825607806998102042) (lf 1103503965503078436) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1148553160883421374) (lf 6125012668180596998164) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1597579) (lf 3375413) (lf 7674737329858134196246) (lf 1597579)) (node (lf 15235063971) (lf 14227767307) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 125357211287616) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 909809593067159560) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433739) (lf 3440987) (lf 7305658338692754096160) (lf 1433739)) (node (lf 26941055131661) (lf 7084369465202851627036) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 9150566961834990714964) (lf 7449747535) (lf 7449747535)) (node (lf 15973761226) (lf 96764002959368) (lf 15973761226) (lf 15973761226))) (node (node (lf 12282159251) (lf 774704900767711243) (lf 891813892429758502) (lf 12282159251)) (node (lf 3959873587) (lf 1026915279751823404) (lf 3959873587) (lf 3959873587)) (node (lf 9002984002601856041108) (lf 1103472078591655956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800679) (lf 7674539165976971395084) (lf 8523800679) (lf 8523800679))) (node (node (lf 8117414157133615939724) (lf 1144014369970962486) (lf 7969885257028256448574) (lf 8117414157133615939724)) (node (lf 96114251527134608856825886) (lf 139650191573046) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6241869853) (lf 1103503966308384816) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 6493992585651732906004) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 6272631660065350516762) (lf 10000375941)) (node (lf 6778363941) (lf 17046757502) (lf 6778363941) (lf 6778363941)) (node (lf 8486430125394151096454) (lf 9150620994035402981440) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13134568226422340206628) (lf 84669374873608) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 5435957257) (lf 3408231) (lf 8191246169420499304480) (lf 5435957257)) (node (lf 95119232770189) (lf 1116978477548388380) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 9371981937213971415130) (lf 16040845519) (lf 16040845519)) (node (lf 1958063) (lf 936856480001851400) (lf 1958063) (lf 1958063))) (node (node (lf 972878685320429716) (lf 1008892084880637963) (lf 7969930279830390702118) (lf 972878685320429716)) (node (lf 11437512780695877238806) (lf 136350985551916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12618104422856315781190) (lf 1103496267982045206) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 206716307161176) (lf 7305658327697637818380) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805829783) (lf 119856096297018) (lf 936856481612562500) (lf 10805829783)) (node (lf 1581121) (lf 9371981917422762115126) (lf 1581121) (lf 1581121)) (node (lf 6510338079) (lf 134703328591940) (lf 6510338079) (lf 6510338079)) (node (lf 3178773) (lf 7305793440084505690132) (lf 3178773) (lf 3178773)))) (node (node (node (lf 106507) (lf 3342661) (lf 7969759136447480545306) (lf 106507)) (node (lf 56628540203047) (lf 1117012563684425818) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874309) (lf 9150593976835685220424) (lf 57729796874309) (lf 57729796874309)) (node (lf 56631493189671) (lf 101166075904008) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1812127763) (lf 3252619) (lf 828759099465662500) (lf 1812127763)) (node (lf 4228243499) (lf 123155772080156) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322158224) (lf 134700912082952) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 15973613744) (lf 118754235842568) (lf 15973613744) (lf 15973613744))) (node (node (lf 711654513434574986) (lf 954857684640038923) (lf 7969885249331675054128) (lf 711654513434574986)) (node (lf 9076653869361651925158) (lf 9371972904725949218860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 1103489671583268896) (lf 15101272277) (lf 15101272277)) (node (lf 1810621) (lf 972878683977744396) (lf 1810621) (lf 1810621))) (node (node (lf 10625612834976808796176) (lf 12885426183) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 869299194305052832) (lf 15033172026) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 53332690051161) (lf 765688905285599240) (lf 53332690051161) (lf 53332690051161)) (node (lf 3375389) (lf 6125039690877872898070) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 7969786155846221561878) (lf 77978150488493595035746308)) (node (lf 8265006124671624773776) (lf 13422911560) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 46734143692867) (lf 1117018059967332410) (lf 46734143692867) (lf 46734143692867)) (node (lf 1013431976714764448) (lf 999880487445102600) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 253969) (lf 3375445) (lf 972862188887408666) (lf 253969)) (node (lf 1333122667527847972) (lf 1117019160754192486) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 118761216090310) (lf 126458870415456) (lf 118761216090310) (lf 118761216090310)) (node (lf 66527500755017) (lf 855777391849848840) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14295408787) (lf 3441023) (lf 7010528451209908797478) (lf 14295408787)) (node (lf 11879702701) (lf 9371981903129110954012) (lf 11879702701) (lf 11879702701)) (node (lf 12544200349672429731860) (lf 1103472078054785036) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1859795) (lf 8781316788803793485836) (lf 1859795) (lf 1859795))) (node (node (lf 103914386186381) (lf 954863182198259723) (lf 972886383511928902) (lf 103914386186381)) (node (lf 1564735) (lf 9371810780636921724982) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 101166210834470) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 7305604288900155785236) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3506485) (lf 8191327228716233981974) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 14630871130) (lf 12013887651) (lf 12013887651)) (node (lf 8412670170696942895236) (lf 8043735284817523802176) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1859779) (lf 82470351585288) (lf 1859779) (lf 1859779))) (node (node (lf 1695879) (lf 3375457) (lf 747685506053357600) (lf 1695879)) (node (lf 59926403964941) (lf 8264961085922410414108) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989319) (lf 9150593983432754987092) (lf 6375989319) (lf 6375989319)) (node (lf 130857051963562) (lf 111063023042568) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10805764245) (lf 85765799510027) (lf 999900283486847014) (lf 10805764245)) (node (lf 12282388627) (lf 8412580083304722071596) (lf 12282388627) (lf 12282388627)) (node (lf 5973368855) (lf 1103489670777962516) (lf 5973368855) (lf 5973368855)) (node (lf 7986798647) (lf 6272613637970259607564) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214846491) (lf 105562444922938) (lf 7969930293024530235454) (lf 2214846491)) (node (lf 106115691372703) (lf 8486457137089800208438) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305051) (lf 134703463465030) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 7305658332095684329492) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3309887) (lf 6272640667264605274138) (lf 13221666949)) (node (lf 125355869642914) (lf 1026937272333533268) (lf 125355869642914) (lf 125355869642914)) (node (lf 1646665) (lf 119860189937736) (lf 1646665) (lf 1646665)) (node (lf 125909316706469) (lf 792721498568917000) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10805715085) (lf 3342697) (lf 6272640672762163413028) (lf 10805715085)) (node (lf 103915460010125) (lf 8265006121918684200988) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396644407632502259728) (lf 9371972933313251541088) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114718415) (lf 936857579513495560) (lf 17114718415) (lf 17114718415))) (node (node (lf 1269787) (lf 1116978478555529244) (lf 999890383721447462) (lf 1269787)) (node (lf 105015777091751) (lf 8412670155297269645356) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 1103512760656707606) (lf 6510288981) (lf 6510288981)) (node (lf 136905708437688) (lf 828755799320117260) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12819095707) (lf 125351036928011) (lf 999906876395864132) (lf 12819095707)) (node (lf 175926222913568) (lf 954868679756480570) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025195679) (lf 134703731245130) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162391) (lf 7969885233938512265236) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1155211) (lf 3260743) (lf 7969786158045244817434) (lf 1155211)) (node (lf 819750800901554310) (lf 1026943867054456839) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259970569) (lf 9371972920119112007752) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143526599) (lf 936838887815544840) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 12013707411) (lf 3449251) (lf 792723701350400036) (lf 12013707411)) (node (lf 7449600047) (lf 139648446742556) (lf 7449600047) (lf 7449600047)) (node (lf 745555) (lf 134701583253512) (lf 745555) (lf 745555)) (node (lf 974931) (lf 5534689831825006821388) (lf 974931) (lf 974931))) (node (node (lf 981871590588432522) (lf 1008900880973791243) (lf 7969930285327948841008) (lf 981871590588432522)) (node (lf 9076653868811560468630) (lf 900819985864540214) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930377) (lf 134700912672800) (lf 136904298930377) (lf 136904298930377)) (node (lf 69826438225983) (lf 855760901994168332) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805829789) (lf 954868679756480523) (lf 10805829789) (lf 10805829789)) (node (lf 4765294659) (lf 17046683706) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 891789696731021320) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490079) (lf 8191075027137100775446) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 972878684648833046) (lf 1335429)) (node (lf 2886000675) (lf 1008916277022687304) (lf 2886000675) (lf 2886000675)) (node (lf 11953868501719538221060) (lf 1144050653250650170) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1859683) (lf 738672804676943880) (lf 1859683) (lf 1859683))) (node (node (lf 647215) (lf 3490133) (lf 828752502127362080) (lf 647215)) (node (lf 90067113590792198824411146) (lf 1144050654123114616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175256455500754599946) (lf 136354743648356) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121032805) (lf 999892582073188360) (lf 8121032805) (lf 8121032805))) (node (node (lf 14295408773) (lf 100064618266635) (lf 828759099599880230) (lf 14295408773)) (node (lf 11879686289) (lf 7822239236948668891180) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530437) (lf 891789700288266252) (lf 119311307530437) (lf 119311307530437)) (node (lf 2040053) (lf 6051225687487578062860) (lf 2040053) (lf 2040053))) (node (node (lf 121506840682645) (lf 981884783653765174) (lf 972891881070067792) (lf 121506840682645)) (node (lf 35738356211759) (lf 8486403093894271664182) (lf 35738356211759) (lf 35738356211759)) (node (lf 999920078253867210) (lf 1103489672254357546) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3318163) (lf 6272613642368306118676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 6125039693076896153626) (lf 2483101701)) (node (lf 303139) (lf 15301927012) (lf 303139) (lf 303139)) (node (lf 4899528771) (lf 8265123235300205346880) (lf 4899528771) (lf 4899528771)) (node (lf 57731139264581) (lf 765696601867108360) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 7600842271574581133446) (lf 3514795) (lf 999900283084193824) (lf 7600842271574581133446)) (node (lf 59926403915789) (lf 864776894657544220) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448519) (lf 9371972926716181774420) (lf 14027448519) (lf 14027448519)) (node (lf 69826438291503) (lf 12348882952) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14563942551) (lf 900805696441352220) (lf 7969849215037097885734) (lf 14563942551)) (node (lf 169328146415636) (lf 7822320301741961707564) (lf 169328146415636) (lf 169328146415636)) (node (lf 7986683975) (lf 1103469879702585366) (lf 7986683975) (lf 7986683975)) (node (lf 16712130743) (lf 7674566187574735667212) (lf 16712130743) (lf 16712130743))) (node (node (lf 2080595991) (lf 1105978) (lf 972881980096708670) (lf 2080595991)) (node (lf 140200551833775) (lf 8412697182392592056374) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101304989) (lf 134705074077790) (lf 15101304989) (lf 15101304989)) (node (lf 3293453) (lf 7305703368091958116372) (lf 3293453) (lf 3293453)))) (node (node (node (lf 188423) (lf 3440961) (lf 7969741122048971030554) (lf 188423)) (node (lf 125355869642884) (lf 1117009263874179083) (lf 125355869642884) (lf 125355869642884)) (node (lf 40136939708425) (lf 136352864600136) (lf 40136939708425) (lf 40136939708425)) (node (lf 134155788124324) (lf 891800691847462920) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 14027071633) (lf 3309935) (lf 7305658340891777351716) (lf 14027071633)) (node (lf 846771849111306380) (lf 9371810766343270563868) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513262256791027728) (lf 9150621013826612281444) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16040911023) (lf 1071965570347876360) (lf 16040911023) (lf 16040911023))) (node (node (lf 85231410240267290920763402) (lf 1144000076588236828) (lf 972870984980430890) (lf 85231410240267290920763402)) (node (lf 135802102669479) (lf 8412697176895033917484) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967257) (lf 134702523695130) (lf 8120967257) (lf 8120967257)) (node (lf 1007707) (lf 7969759128750899150860) (lf 1007707) (lf 1007707))) (node (node (lf 14966841503) (lf 136348502523962) (lf 972886378143219782) (lf 14966841503)) (node (lf 106115691389089) (lf 1035933474257109050) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202699612319) (lf 134704670769240) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293463) (lf 8191327227616722354196) (lf 3293463) (lf 3293463)))) (node (node (node (lf 24740957921293) (lf 3490121) (lf 909828290133966874) (lf 24740957921293)) (node (lf 8486322024707295297670) (lf 1117015860944044043) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 119860995244116) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805726941351) (lf 765703198936973320) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14161207443) (lf 3187075) (lf 101166076461092) (lf 14161207443)) (node (lf 16040468655) (lf 9150539909450900865052) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 134703328296968) (lf 6107586579) (lf 6107586579)) (node (lf 1007667) (lf 6124985642184786214924) (lf 1007667) (lf 1007667))) (node (node (lf 15944730714125) (lf 1144008872412823596) (lf 999895881279586352) (lf 15944730714125)) (node (lf 16711688377) (lf 1008906378532044854) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867454554312) (lf 134702523777060) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 14093884496544365527102) (lf 891789699013197836) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15100813471) (lf 1008911878707740736) (lf 15100813471) (lf 15100813471)) (node (lf 5033746499) (lf 1035944469373550650) (lf 5033746499) (lf 5033746499)) (node (lf 12986944728738600517664) (lf 76972793364488) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277089) (lf 7010501420816051503126) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 7969849206241004863510) (lf 1335431)) (node (lf 87650737709102135901454371) (lf 1117002667811340360) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 125908377182403) (lf 9371846814931498893376) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913024035) (lf 101165136265224) (lf 6913024035) (lf 6913024035))) (node (node (lf 1302673) (lf 3424599) (lf 6272640670563140157472) (lf 1302673)) (node (lf 11611234467) (lf 8486276978811053899804) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 139654620758136) (lf 1695823) (lf 1695823)) (node (lf 16040878283) (lf 891809487940616200) (lf 16040878283) (lf 16040878283))) (node (node (lf 3691175955) (lf 1105931) (lf 8191147093527231856678) (lf 3691175955)) (node (lf 450611) (lf 11543199788) (lf 450611) (lf 450611)) (node (lf 119311307415701) (lf 134699570495500) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523817079) (lf 828747003226963980) (lf 8523817079) (lf 8523817079))) (node (node (lf 121506572181645) (lf 1026920777309929483) (lf 1071975470918910040) (lf 121506572181645)) (node (lf 69823350956063) (lf 123157516910646) (lf 69823350956063) (lf 69823350956063)) (node (lf 999919527894007962) (lf 134702523875376) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3514795) (lf 7674566191972782178324) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 7305631313796454940698) (lf 4630618117)) (node (lf 6778363941) (lf 15436177510) (lf 6778363941) (lf 6778363941)) (node (lf 6912860231) (lf 8412724209487914467392) (lf 6912860231) (lf 6912860231)) (node (lf 59930430971973) (lf 891797393312530440) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 3288473613) (lf 3424613) (lf 8191210140623480274976) (lf 3288473613)) (node (lf 97318390292645) (lf 981870486714007580) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 8486511200076538052698) (lf 14966972619) (lf 14966972619)) (node (lf 13503584176538181550126) (lf 972881979022753800) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14564139157) (lf 954848891969896476) (lf 7969885243834116915238) (lf 14564139157)) (node (lf 34638307581975) (lf 119858310889516) (lf 34638307581975) (lf 34638307581975)) (node (lf 5570617367) (lf 1103478675795738646) (lf 5570617367) (lf 5570617367)) (node (lf 1144050661371723958) (lf 7969732107153134878732) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 6375596055) (lf 116553870163979) (lf 8191246189211708604484) (lf 6375596055)) (node (lf 1144019871287656606) (lf 9150593966940080570422) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6510338139) (lf 134702925938750) (lf 6510338139) (lf 6510338139)) (node (lf 3244303) (lf 891813891221798932) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1368199) (lf 3547567) (lf 7010528444612839030810) (lf 1368199)) (node (lf 3691372583) (lf 1008926172627337306) (lf 3691372583) (lf 3691372583)) (node (lf 57730333745223) (lf 8486457146985404858440) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029942616135) (lf 87967909806088) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1543675923) (lf 3391859) (lf 6494019616045590200356) (lf 1543675923)) (node (lf 3288719399) (lf 8412616103305648078876) (lf 3288719399) (lf 3288719399)) (node (lf 15101206729) (lf 134700106678280) (lf 15101206729) (lf 15101206729)) (node (lf 16040730801) (lf 972891874627551240) (lf 16040730801) (lf 16040730801))) (node (node (lf 87421711769747) (lf 11543085063) (lf 999900284157935664) (lf 87421711769747)) (node (lf 100617327796375) (lf 9150593961442522431532) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865737) (lf 1103472079396962336) (lf 66526426865737) (lf 66526426865737)) (node (lf 893021) (lf 7969786150348663422988) (lf 893021) (lf 893021))) (node (node (lf 53330676293663) (lf 139646432919563) (lf 972888577166475338) (lf 53330676293663)) (node (lf 106115557105825) (lf 1008916274136809530) (lf 106115557105825) (lf 106115557105825)) (node (lf 9371954918371161129118) (lf 693631310173929480) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244315) (lf 6125012669280108625942) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9887652997286160605194) (lf 3260747) (lf 8191210137324945391642) (lf 9887652997286160605194)) (node (lf 3288653833) (lf 1035953267681312868) (lf 3288653833) (lf 3288653833)) (node (lf 114912455614661) (lf 136353669906516) (lf 114912455614661) (lf 114912455614661)) (node (lf 1108016365720846502) (lf 882796790993436680) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1220629) (lf 3416479) (lf 7969885242734605287460) (lf 1220629)) (node (lf 12819226791) (lf 8486484144393913319452) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 134704670638088) (lf 14698569923) (lf 14698569923)) (node (lf 13651140118577370775602) (lf 7010429357724455305228) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10478164980977407000588) (lf 100064886734902) (lf 104465953521726) (lf 10478164980977407000588)) (node (lf 11585104751532957909018) (lf 7379562420672666271798) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357961290) (lf 1103490771363348516) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204243271902) (lf 8191327223218675843084) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 15100813469) (lf 1026926277485690944) (lf 15100813469) (lf 15100813469)) (node (lf 14161584323) (lf 1026940568519524410) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212065) (lf 738671705165299720) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162407) (lf 7305658333195195957270) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p40470 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc405b5377862e02da9bac05f05e602da9b9c469099d4dc626385e2a6df00cc03e47c381321f0c45688d70d7d1eee250805507ee1eea9b6c0550f771174220478b81321e2c3dd536b81a60b629b4c60b09cd4d9e24184e68f8b1f1404c5365878e0c6a9b1c39103cd4d8619d826ea42317bc908535f8f5222229aec7bb0131237e47f88df0dfd4d6e2f284d4a6b30fec28f842aa6af0c541f353558bca139a9a9c055007211bc03153518bde13529a7c76f0d7d213646a884ca5a3003c04c92d10f19205e456881690cb239c432534d84460b52438c85110e14d2e02482c72693088c12647bd8f7a0262969c37b01324b4c0ab52118132135490887baa68f0bdc3705345a63e0f3a9a1c0d106354d0697981e6a67f0d3c1f352db84424b6a99ec055017601e4031933b8f521eca99cc0e702450a5e1bd8296a66f168c27785bf0b014cd62df8ccea56b017c95a533385ea0f02998c06b052d4cbe18483cea65b0e541e5532b921a20fe47f883ea653015406181b103ce048c993c8250fe94c9646a8814a647073c17f83c08f73223442887b8888b018425b83fb08891ede40b88ad0f6d4c8606882cb06354ba603780d105964ba298fc8ed10ad1e564568794a63b0bcc137531b8e8a4c663b088eb11fe23f298bc82d1017236c40552bd81324af4031479f8f3e225a95ac2f325694c5692785f6a6271c7c3a25311921a229647f88a4a61f1c943a2834305020f2a986c30525031acc371483da50220f2476c8ef11d94c2e3e18098a613137c30a5307914222dc488489191fe2242982c32106694a1e1e5928710791dd639485c50ee94c0e1908332a603073c1e252ff890a1ba297ec68923fd4bee19383a306fd2426485890925311f263e488f90f4d4be6190837f107a242c4748744a5ef12ec05b52f186424bc2402c0590f82201404c86b504d1204614c809925a22042407c8f7101d4bd610b866904d1200e4738802a5e71fd43d4c8e70f514bc6199927306fd4bbe485883ca5db02cc1e252eb86664b0694b8744811701bc04547b191f21ec2901c6ff0ec2480c46e52aba5561dd23d1c7a3121249da45dc6ff258222ea974c049010d4b9e47c8810a5cb08141f5479b90e202643cd87c4a5c71efc04c486d91ce21b2970c0e70f254b7e03a84b5016d1e4e3c98098904b239c3e947938f261f023cbc79710491f3e47b87cea5bb026495ed2bd0f494b6e17f805f069e09ba96cc8d50fc11f5643487f08f271e4c3ea8122a5af01bc04452d5836e048a3ffc8f70ffd1f7647c87dc90d323dc43452d38fba4b4647c87bca59f0f641e052cd8fe207a20b5c07102d54b2e04f831aa5931f5446a8804a58f1f3c47b87a4a58b1fcc961c8f90f914b0648588dca57f1e5c4034257900e02643cb87c2849f093c00b825682df01c4079816ea57b23dc3dd52bb815602b41e252b9813e02841e252b780be0bfc95ac22104dd4ace8fd8742a56301841fd8448a55f0064956c02d04994aae48487a311f723ec3b052a980e205ba953c4c30bc547f638f91fc877f130c30643bd877e02c41de483b8d921e023d0c7a1107549ce939883ca54b08ac1168714a547098480152a18e664a7e2b6929d8e2e0ddc3a8474d8e2e15a43a6479f8f3e23ca94dc0ff02894a6638f9276a4c7498c41e529791d620a647f88288f3b23b43ce885707951e2e3c5888509a14a5606b820ea5271cb421d8546a5231324372528f8e6e1c5c1ba8750a51b075c1e0928b816a1782944d22b005d4a1e3d18852a50b088c0248250a5071cac3ba52818f46214c1e6527f879a0d1493ec8531067242c419527b8aea497a93cc1e3079949de3aa8774905720ac1e6879d10ad49d648492739216209a938c335245b1d84916882aa4df1324370526d863e09841a148e191c21bfa935c7e9112723bc44948a39146242c3f352698e661e02933c90b114549964519263921623a2930c0d50635497e38b874ca4bb1e7441b8344a4b71bfc45388ef11c149662a3888f1137242c44d525791de20aa92ac319062202da929c3890ed1218617d82a089ef13b427b8417001e218447b8788a4a317d4927c8ed11de22ca328c7190ca14936395839b0685492e2a8924989d61432923c015005610aa922c223058a0a82921c4c3243d483e201920ea48331fc34b8c7aa47f48fc76f845b1da148fe91b8ee308be3b3a91ec09f0146176a91dc4c303aa176a91cc3870ed148de23884591da948d60308444a46721bc918c8d50fa948be3b088bf245b23bc480522b844a089c38a522980c212f422252278e661762912c0610e9a1cd422652238dc21ba417b9221898e02da7ebc4b9243d3e167eb8f850a723f4290fc1cb0bb5487625084d2a43700ac08d5219813a02ac10747538ade1d4a90bc7170ea5485638b87330ea1484e058820ea42323dc442520f80ea12f424e520d8c121da2905c5fd0ed1482603a83fd2411177625b806108fe0fec22345d98bba02cc2ec5209896a1272903c761079623f447f8854a40b0e2c3b45203921623ea900c229054147fe3a2864711d622f647f88bc89b3136427080b6a3fb1d143b991fb91d247e64858908a3ef03ec0b451f58e4a1d1a8f9c4fb09fa00ba8f8c74723df1bc419951ed8eb20c9c1c8837ca3d708a417c8276a3d3168c3ab85bf09de15fa5c9c5570ab22e4a8f3c261051d) (ReplayFast.packedGroup 6 0x48aa28c0c1007e01f2a27c16702d603ec2cb544d8096022a9d0c6312741512e2bc85daa89312e42f054478cce237a33ac02b01de03c4226866f8cde19d438a54458b721da2a21c73b0efd4b4e03582e725a551061ef8768a87f12dc223543d8906112aa1dc8d5114e15faa1cc2f501aa0f6418d543789da15faa1ac5bf03d150ce25288b6a84b00cca12543180ba074c05b542f87b61da2a16c03308d2504aa15c4732853018ca13c7ad111a1352a12c17500f5508e0bb807aa843011c045541f8db21dfaa0ec3d50775506e3118650a8331b0c35554178b461ff2a0ac2f706354e3e02e938ea8274f64031541185d24b8aa07c0b509cd503606a920d09cd502e302820ea813004496b5407894e22daa02c1d7077550061bd82e70fb6203ca00800b0535500e02392d6a7f3034402493f8a8030dec0dc8156a7ff0e2c16b53fd8d5a089c3118252a7f70bd40eb9382a7f30b2c045522183ae48829fbc6290d594fd636280b6a7e703ac09653f180a210aa9d3c1d300ba4e9a9f7c1e900f64fb63d887f2a7d74cf421753e986c60d7438a53e789861132910c30324414f96261844aa7c7188c35653e18f961eca9efc3fb27bb130c91a53db8fb605629a8c7a90f964d4403153d98f4e1ec403d4f7b86420df27b8cf710cc63dea9acc04f26b14f5e25b9234a7ab0ccc41493d390aa0f2a9e8c5f303d14b269648268a79f48c43c853cd896e139a9e5c19d0ed14f26069819f25ad4f1e1fd9234a78b0fec21553c3805a10b29e0c7170ed14b3645b92cca77f142408553bd82e2046a9ddc3fb08994ee600f824ca76f012496b53b5898a0fec22353b38f32209a9d8c3ef08814ebe25b844ca75b064c96b539b89be1ba29cbc77d06060f0a9c2d22f0c954df62a3937391421fba9b7c0d325ad4db6069808aa6bb0fec21753518aa2042a9a7c76110ba0f320ccc19903361da299ec40107fe1c5297dc1bb116d4be696392d4a5eb129c26852f182e24b5a955c833104d4a0e47288b50be9212606b84e68113011c0c9808886db4b9c424436586ca1c341b647bf80be1efa91bc4b3269d48963aa92aa900b1c9497c44f785da201227ac4f509ed486e027921a8f3712a43cd51fd85ce4e6a14bc06b052d242e0639372920f12949a8490580da4df2481c05b25e92406033933c91ff1d548fe48fd8e2e489247cc1b1272d23de030938491df128c9b648e780ce4dba471c75925e123863ac92fa91b7013412648d98eaa4a0a46bc473246d1d4e38b875280c7015403145878eae161a2c1c7570b0515fe3ab857e82af01a40ab407d80ce01f214cc06b05310566034815882bb01a40ae444180b6110203cc06700f11256036849482b701a40ad426980b209a2091c057024501ee033807a80ff019c03f429b80d60a6a24bc06d092d1dc63aa877086fb1d641be45858eae16122c0c7570b010e163ac838487071d641c143818eb20e021bfc75906fd1dce3aa87728eef1d543bb48d591de238244fc8ef113d21ce4778872906f23bc41b48bf91de22fa468c8ff11c5206e47f881a8f1f239c3c747cb91ce1f2a45bc8f726b91e2647b878890f323dc468485f91ee21e242ec85f10b9211e42f88469063217c418482390be208a406c85f10191fb642f87ec838722dc0e148b5916e22d2454c8b71151228645b88a0912f22dc44b4877916e21da3f5c8b70fd5232646d88c890eb236c43a48c191b623023ccc90b0f31087e485821e90a3214446c48cf90a2233a446c8511119219e4288866915b22b446b48cd915a23323fbc8d50fed1e3647c878c90c723e44314761920e1d82472c9050ec1238e47e876091bb240c3b047fd92021d8237fc8e50dfd1fbe47186fe8f33237437f421f8ffa087a0e1c7ef0385003e3cc800e8f231e44007478f8f1e003a3c6c78d001d1e263c4800ea5ab039c02b92d4a74706bc9d1531d80be4c7299bc757266d1dd63aa8774a7571cd43a6486180e62182922c0732489127603a849c8ca71c64329426f80be09ba13bc05f04ed09ce02f827284e3017c138427580be09d2150c0730541480603992008a4b1c6c292444780c2111a096c05d0259021e0378086811b01bc04646578e32195a32ac7190ca914ae38d852a8a4f1c6c29345238e36148a294c71b0a511d3e38b874e8ea31c5c3a851f780e247da0b4c07102d1059e038816682db01c40b6444980c21122225c06108954ea639a925ea453100c91451eb80be47aa9d3c30325ed4e96151824ca74701a4070817302ad4e86317802ea73f20b440fc8db103d068e1c382d08343068c3b381a0a73701ac0dc837b2736055a99cc1b900b20cfc99c4fd78c0a3f5a044c06f019e02229cec88509a51136030844c90972094425539b8fc20a6a9ccc603264b072c2f048838d861e123f0d3250fc1213e456884e900f214444147db91ee1f6a12bc25704d11e560078795100d4e5e06f8122a72b00ac218539380e207449c153918be6133a9c7c1c7016d4e360168430a71708841295389824e03f29c3c09f0146178a3e0c4b90dc902663e08098a70b036425b80b6a70703649b0c4b9016d2ade552839b156d1f3646a87cc8fa707f41f547bf80aa026402a87bf11ce1f4c9b08122a7030f240f3537f90d21e923cdc05500da1e6c3dd5327a64e07b29bec3f7092d4dee06c937890f723e443d537980e6)) (q (ReplayFast.packedGroup 6 0x8fc8264f119e220aac7ee904a9e233c4478c833f1e4138de71b8767014e029478b83e720e20f1278bc2a300de004c01283d71e2e0dec7ae824d1e793c5e1518013004a412271bd57706ee291400980251e5e0f847fa8e371f2e3c5ca3090929c6f029c012826f00e601c4827905b04fe38da7fad0e104163fd2ac2c27b04f23a327aec2ab054a3d72849c3dd0ed13fd61eb83e1014e009413782a300de004c12690932b0a3fd41bd823d1e7956163ac899d2ab616ac11e955da45a4c0a7fac2a3002600941268073047a3fd2797d57706ee29148708f2e9e773fd479d892ca1d323ac86ac82926053cbe7979584a0933e5c1268f169e5f01bc039807107b643a479790491f2f01bc03882ab054a3c72797c3d107b6424c0a88f9721aa3cba874c3d107b6424c1518013004a093478b81511e763e5c86ac37b1f19424e1518013004a0934053826f00de01cc496823d1e2e3fd41bd8f3d9e7a0a9c8744f978546004c012824d07b60f44053826f2aba55e486a89969f1301d403885cd0b353cbe0398f891e5e05d40bb8f969e5f3e2403780731df205cc7974f3b80de01cc79d81752125561603a80730ed21c0c35655678b6e08140d3555380ea01cc3589566a1c30e24037807103fa554c0d081a701fe04542d085b3260a20bc44b95591452560c51750d580e608f478b8ff506f64354734827f21d13fd68708ff5067e433aac1c4ed0a1d560628784ed132d55e603a80710b6255e2abfc50f2afb0cd4abdc8311131412678d82b120b53c5e037807300e23c5c82382a7209155e627c859ca08b07f40d34fdda08a0cfc7ee5577814a008c096557580de01c481b8f8702f23c62ab9d46105ad55c646e88c10c893e26037807300e23c6c81c81791f1155be53683a3132d55b616b956b802600941295569868a557c3a25567a7c628e2ab0c75911a141c603a807328313e3603780711e673ccc7c64f9b8e4a5582799d0711f3605dc7995565907e20d281ed25d121d3e367c6903caac7557c1a25561868a1d1caafc7a111e9557601180130235556e03a80730d62556a938c32124e14cee2e085809edb41f485e81751ed9239e01980632676239aaadd3e31341556651a855d1451555e0fe83e4aaab26442ae899caaa701bc03885b703fe069aaa8c17902e63c9aaa7c8d5121d5286a5087fcaa9b532c286554b8d861b927c6cf8d02f23c82838c17302ea3bfa79cc1771e713ef68388f6302ee3ef2aa4c2f9045209c2aa3d3532a8b4b1c091554385e654eaaa0c6ed0df2151aa9fc82911a20adc19c553d845e08c438a553b844209c2a9cd36d07164b5aa9bc05904261e22a9ac0d507c20c6aa99c06d095622daa98c28b226154be17581c125c554b605f80c91bc154ae06882c3011554a60e78166aa4f1c9c3b9552581aa548e0e480b6aa430354a8fc1cb016d5476262844aaa370bc415f951984460a82484c90911d1545e3928742946f28342098a36a6234c442c0434981ae033c783434186821bc41a45515806601ea998c57d092d1ede15380790f6e4cc2a89c1b701ce055aa88c2f506354d7e9af84d0aa1f22d447253bf80864efaa86c07305f602daa85d2091e091f2623685090f92018aa84c0df01ce3bc23e4c7c9021517fe2ff819b041d541e3c687a6aa0b014401755038e7a1c52a80c4b10cbe1102a7fc1cd01e604b2a6bc4bd29ad53f60e782fb077553ee068808aa9f3495c42b54f5a9ea0faaa7bc573242d51de1c79476a9eb4fec30a54f38c32191aa78c4eb0a9e143aa75c4eb29d553be2fb94ed916a2442a75c54f0eea143ca74c893121d539e2b985b70c1d53962da8768a9c716d429154e18e6e1d3aa6fc0ed02cd53763878650a9b713e429154d985fa4912a6bc403088d535637d864a88671c5c90244298852006421954d380a210caa68c3fd0855533e92f87090ca5533618f88310665532e44b88e4a993076c30754c78b8253162d185f6a98716c427c8524a9831be428654bf8b92161aa5ec4f90a5152ee1ca8380a97317142ab85f6a96f035430681cb244552d618f839b068952ce38786530ca201441ff842aa963210492b9304a94b154ca52850ea95f188c35354ad840a0f92a55c8b10be952a62108650a94f17042c154a5912e528e4798746a943224c287549f8e3e1d1aa4ec2fb0781526e4758746a933046429454978c4e1894017547b8b5651eaa4ac4f90b2d4dde1879376a8e31694a3841f38da21b3c05b81f309ca1842a49c6d1016d080e98f83cc83e7080c0f980b6a9230454292548f820e05faa46d2ef0fcd522e09f81a4a9131d843758746a90f188c3295485862a1b92a41c38f29031b0c3c0547f86420e0aa3ed3190e8d51ee034806703c605f2a3cd33728ea229aa3bc1db07c951d64768746a8e712e427280b6a8e313b42c2530185f64c02a37c06f019e02daa36c015049951ae1fd848124694fb60f393ed00f151a602592d687570dec1d55467809a094a7f1cfe31fcb06dca334fe39fca3f8c0df907e9fcb06f40dc81c11fc9502e06b940aa8cf06ec0dc9020a6c3072c06b9360a8cb00ec02b80bd28c623e43e787aea8c705e403c54618e32094aa2fc6290d4d51762db81aaa6ff00e422b844126fe018aa2dc1cd01e6059a8fbc59123ed51662b88612a8af01e49f681e8a8ab1c54915802f0c4a0952a29c1bd067e) (q (ReplayFast.packedGroup 6 0x570e4318416933326641308a72ab7f14e48be95bb00be01848a0828323b156ee030805d1dca38b429c8ed2ab670e6c89c51e58e66497a8edc7330bc145468ed914f2282197c8a851dba3ca476433091daa3cb198c33491e4a2fb15342ba856d22fa0ddc3a583752b6656fcadd95c8ab7f018402f86290d0556ce32c95c32b9145f62b685750a9a53844c5917d2b66268a8bec0ab2b7e02bc2f095ed29c21d3c39a92bb22fa57bc21d8a910746274aaf7c0ab2b7e02bc2f0917d0aea28841d189b0abdb01848c855eb873617848be55e987362364af3c3cb2bcb217448955e384f23a9aae6d5372b9a22daaf0c7690b7210aaaefc06100be118c141913cabbb0a0473255db9c960a0472755d985060a2c85055d7857e0c6aaeac5db0f05574e2d987689f773eec70182831f555746abd9304a1b343641418e6eab9f452413d9104a1cf09fc13d90e6ab8b098450e55bf8e661d3c2b685750e661534030805f06ee0dd4ae295bf2b93017cae48a1d14e6294c4d185a909d61cc42fa88b11166224444f850d0a8e115422b8e88ab9b0e5c1a155c9ab96285450885a92b9217d2ae5c06100be1a4c21d9142ab9313ac45888b31052224444f850d252610344c2831f0666571e11a82430cae2862ae2d5c12b76570e13095b3930a2664ad9898cab83018402f95bf8d921a12adec27b1dc556ee5398a53134628042d4831f0bea22c445988b91052227c42e833304f20f2c2758731067e1522adcc06100be56de3108682a2b70184756827f22b556d63969373252556ce2d484eb252617d444d88aeab6302bc04e84e6aae71d94ab955af8d461a9433e527f836e06e493f55ad8b72148aad5c0190042009c01691f30a4d56a62628446a16742cc13f90aeab4f1b54ad2c6290cf9568e1fe849c8f6f1cec3c045918b224aa2002c37b054e00140ab800300161eda002c7e325b2205c3da8297000a01e2ad0c57d02b91ede16e87b6ab3f015c0df930aab3b027404d83fd009e00baacdc593241d56661728268ab2f013c21684310a3e123aacac0f70259564e0c494de90330a6440c88510d7556461018748ab1f062ca6f558d91d622f4322558b914605f2abfc6c90e721dfa9d7c48d275e1242377c6ef0de255faac4c5b70c21561e39d83b10f0556160e4950cab031c7c3a154eb8b5253aaa10d4210349536631193e329b21a9aab7c6210ca15346329865100a25342ab3c623053a1aa2aadc5a30b8215faaaac41d084a00ba9cac0152729543e358823f06120af29fbc39b079944562b394c2a1cb01d403993f6a1c339ec8928457224d2036462880d051d433e79082aea08b1ff492b83329fc315b43a84e3788421232157c2af1375255e44d8548855f38dc4ab82af133a29f603a80730e121ab2157c2af148929b61c7883b8e7220ea4abc2af12ae291251ac2e5116d255e4ab8e37146a297e399874e946b0e2471b80a7014a0f14aab498b8e6a1d3a4abc98b1c6e02a405380a500e228d42ed8fe10e660f1452f907922fa0e8cab7815112ad297e53e8a5f0b8a29b253ec5bf0b9229f27f0ce370e9d3d76012826e946b38dc3a78a2f8152029403a80710e161ccc2f0859e9343543c2fb499d8ae61d42157c2af1315250e9e788f8855f55dc71b89631286267439289a12af224f41578a5f2aa655e47ae87590ec2234441888eb260a1d1c07f854d0416051a157c0a700de01cc01280710b4e0544193875920ba3c7c7f082af0ec2211c1bf833f04de4142514c20b07d52686514896312862674517893d0b5a0c9c392875900ea01cc03886ad0e1e185c2ce89a0945f258c4a18a350b5e168419387250eb201d403986ad0c2e2686aa98a29240613b4517499d9d1e433c4ce49918fde225c286494392c601bc03889a1128626441c490449323268449e49439322433c71b89910e4a1d640378073128616a42ae874711d620a44689303056e0ab47a750cf864e1d640378071071207f40d381a10b4203fc19a88312aa61d824c8c5e50eb201bc038955b125a0e248679555132216a4472889703fa069c0d085b301fe5602867c38900de01c4822c5b9208926864b187590b562684867955b132223ecabc9267132e437e0a89336a19f258c39285ab0eb2554c835c8d111d6155c3a349a18b56258c3ac807500e61574823906b0e4a1d1c47588e911a247e435890710d562a2c4d090938d661dca835c55d0b56556c468905b91d641363918746a0931b04371504780ea01cc9f14f8b9f323e2c0ba8efc9f1316bc7c44f6f91d620a49824e379c6e3dba7fac1071fbb0cd47cbc83111ea1d1a7b7cf2112c53d762d38a2e9e7b01bc0098073004a094c16b4f3b8c8e3cbe460882c9e430e1c0378073062a0b5278bc31f066938de71b89ba9d1f0e2403780712acd38de1bb8a452aee438471b80250546004c1268e8f014e009413782a300e6433c78b90df0502439278bc07100e6411c053802504de0f54a9a8f3a9d1f029c012826f054601cc78b8e8f1cee0a2488a4e8f814e01bc039827b2b0a386c6f383d52a6a3a3c726833f02ea24b278bc07300e2413c13e906a9e230e8c47f49a193420e8c5454e37aaee0ddc5228025054601d4037801300e638dc1ea93e30d5609443608f1106f63c5c348869715013c5e7b782ab21f53c46151802500260944053826f00de01c478889a10d2e) (ReplayFast.packedGroup 6 0x3f04b0884630876465c53956119f820a3453a961114e61a3cb128ee6ac2302bc05586852b7544f6b158dfd2c2244f4030813f2b9558ae6fe96112c53018409f8eacac230184b0896251da1584689e844f015e02740309625237a11a4b08513d9f820a3453a913d1bf9589e3788334ac4b3f04b11c28d0ab229d2b10c8eb2bef20a478b513d8ab2113c057809d09ce0084008842b0a3e01847ed8ed0a1ff018402f913f2bee44f287ed0ff08e643f27edcfdb08e611d48eb4fdba3a211dc8e94dfd80c237f47048fdb1f9a587e23a8fd2ac3b23ac44885149fb73f046fe80611c123f4405780ab1fa611dc7e78601051a29d4347868514e537f622780af013a37f422e846308c23f647ea8fdb0c02139ab0dc0210022584e2b3842aa6ff086c10c87989bfb01746fc8e0526fe37f40a085391c194dfe707805d03b60514b09860126fd1e7e3cf8742ac27113cad8937fa6fe382a7e0c44f015e02742f282391f82584c2738e0aac271794b09561988aa3b1ab0bc6210ca5578eaf18e88ac27113c057809d1f82139cb09487790ee23cab0ac94f03c62812b09c2392c26155476f56138472583e09f8eb0ac1721ec40054098c3219128cbc4612812478a7e0d1971f8208e422780af013a0184b07960b08ee04fcb08c4e723a1582e2aa960aac1f118423191971f8208e422780af013a04fc27391e0a32f08e422780af013a465c23184e71fa958364148338a81302bc0558684a32f018402f8faf05063f4a342d5c10bc11a0634287090d013f0611c844f015e02748cb84e71f81465ea04813d0472113c057809d0aaa465a8ced19d08ee11848c9519da31e118c8ce540980ba50240a5519789ce465aa04c44f051a15dc28f9408ab97572c23784572325572e8c0846323115026030844f047256c4978d18d22d3115c8c251018592093281fc06100be449c14191929243147c2bb42398472018449086bd9d5a11d435e4f75821614142bb46bd80c2464a11cc92100c2017435e84752056248435e960d08ea018411c8fd2899b0274a044239889e0a3426689210d7a583c2bb8505028202740308011006a037c11c90c7036240fc7ba92f100be01848a08035015a042c3e587f503ce09ec13f83c722024c848b4503f82f2572a11cc6bd006a113c14689212c1a583c2bb814108ea11cc05780ab0bb613e42d88529047200840089609085908e628280531482247c3a4872311d623a4414889b0a8e13c481f81710716042c4b089b70f8e4c0c11c8788a07f02ac04e8061003a004496b89391e6b059c791cf23207e05dc79a4f2382f205cc791560f88ea11cc03091d6ac1b1af423a84731242582e030813f23ad582638c8768ac0f1c7c3b846bd8aaa24840308ed3123e017c740805d1c4a132c26680af0156014c768813f0282382472b80df036217843b596070f261f1419f88511d761df435e8ed6ac0f017c0308e8105da0bac76b877d1d75248622e845b09961334ae48eb708b6017c22e8e8919d6116477380af0156178409f81411c22285406f81b12b822484761877d1dda19a451d492180a60cfc175879308762482ae0c7392b8157f61ca9298abe3046c0a155ed815a02ac1e883c2abd723ac7b7c829066538c612193029bf73dbc3a44de19bbe37f46ed81751bf5377e6ef8de102ee38c26efc17902e6377aae5c07b27c34f8408555c7abfe3ab2adfc0611d5a116c75b537f80c2384422d8e08a3cf2244458917d8b5217da675c06100ba38bc22d8e24942b018472f845b1cad0a368be828d2b9257b41ba8a1523b633aa4ccca731332572a675c9872b8228ec13095ca942b45f414695f12b910a36afe95bf015e02b4055828d14be53841e18a1514425824af589e2942b15d4adf480b83b6050a146d5fd2b7e15348be874b0aea15b41ba89e3142a28444c285a9063e13acb0395c7066620bc44b88b50a1a17dc41380cb063e0ccc416880b0e622474030805f00a6004400f88331136151c2a484a302420fbc1468a1d26fe1a0cadc861704a633ac3cc428d84c20d0c1cb83c9116e479c14687a526a5581e50884eb0e620c7c2d4891d0a9a014c0108011081a10bc28695b9111e226444896071066226c41888b104c2151c2a48333066a17dc1a184a3087a048408f8041046e032c1cb92d0abfb0ddcaf6d5bf22fa1d3c39a91db2b92581cafe95ecac1315d44c255fd80be57f489756078aea2872b02c03900c6106443187a6ac0713ac9495601870e0c541f549379422041c49b55ff88ba11a48c055fd8cc64682af9c73706e61d3aae4c0612b8a476423a8ed2ab8b117422d8ee8ab7f57ccae4928f22fa1324030848f2b7d4f5618f93d4ab7f56fc8be806100420044afe95c508b211cc232842d1d8957f603088d7130a098450e95f98e6a56e2adfd17d2bf21324030848f2b7d57ee1f7937eabf345f42648061091e57e286bc06100be3a0486b8285223557e68be95f7015e02ac030805f142a28442f995fb224e4504afc90a6abf702bc055805f00ba14e47fd90051fce57e62ed813b298557de030805f08b211cc74055bf8a9e154450a517dab7e45f4af955f59e5e0ccaaf9d1db24bd57c605780ab0bc157be52982611319476e05780ab23b556fe8be95bf2b93017c8a595bb0506478aadfd17d2b7e5722ae2c98527525712ae4c05d00be4014add82832065)))) (q (q (ReplayFast.packedGroup 6 0x18443b8ecf0a86235c7684fc9821626663e587de8a87150c43b8567133137be0bc93ee9333113c01080110856381a43bc5430bca018402e8e2519f21af407f844f0042004443b8e57036226643038567085658bc7628def008605e47e3c0bd27dd266643b805d028921de030805d1c4a18143058ed30a6a3b422a1c44f015e027427380611d5a01747128fc71da2050472b844f004200447678fc90bde150c3a5856d06ea381c21795b91331150e0308ecf1d5a01747128fc71da2050472b8fc90bde150c53a8877081a381a43bc69b10ed3f26030805d1c4a3f1c76886bd01fe113c05780ab1da60a3411c85e10bb615dc53a84f90b621c8c294840d10ee1a3cae08a7290ef1d0c43b847a9f8f14d42aa96229f83018472a8e5908a2395a703c0611c0e3b1476784671da9381e7dc8ecd08a23b8a6f6c4511d0524866f884511bd9236e74e84511d411af649086bd00c2236cb088eac91b7248446d80611c0e04fc7044e2380ba388c2288e289f73116cb0c4a37889e28da703c6bd1242236c7dc84551c0d3ee609f8e109c0f04fc70349219f8211bc4908fc71f7201847e94fc78d7a0184ae5407d856201f27e0c9210d7a236c0309181027e3f1a490c46308ae1af446d80612b9604fc7e546bd91b6248422780af013a008400886bd0856147c7e0845d08c63f542b384e69f83113c01080110856147c02e85411bf13ede02e81b5037e385235ec0611f6e1af47e680612c3e3822269c88d09a51af635e8fb9827e236a7dbc8db1f33113cb0d95ec9c1b02ac00e92a88d7b113c01080110d7a10aa405c83106711af635e844f11b6147c4058f990c1656c2405c05d10151af635e8e0d1d62118c8cc4e0d92421af422e805d0a82387a35ec061231a018435e4dfd8042004428d842a91b7236c2278021003a00446fe85b70b6a10ac7db811b1c193ede00e8011023601847db8e0908da3f1a7dbc46108a6381a6fed5ed1bf938360308e0d1f9e115c7e44fb1803a004408d4dfd924201844a68fc091b7248446d8fb11bfa3edc0308fda9f6f017c230845d228e09fc8b74fb192423edc46d90fd22b657b42308fb121fe09fc7dc4fb18b7a017c89e8fb09f6f24848ad95ed0b7a018402f8fb7227a3eba7dbc92111b6456caf685bd00c258c489e8fb6ac6309fc87e562d8e8a4a5c19a515ba1fa236c02f915b22bb44b413f915ca2b7018402f846122b6449a87ec0612c5a43f4af6c44f2b6143f649090ff21f9465e22f846b1d8943fe2de913ca1fb018487f48db80c2236c87e90ff9c12383422f8e10a1fb236c87e846308c23f6287ec0611f9e11dc7e948db9242007caf6919711b637f48e8806121fe09ec87e519780c237f48ce85bd089e02bc04e813b0c1e139a6fec06100ba37f402e8531232d58b67568eb308be3ada4a6c06123a248fc4a684591dc546f6b1691bd08ee4702b16c46d08de475aaf6c44f00c21da4b07962d1b9746fc6e5846d1b8146fe22b846308c2472a7e0cfdb1f81465e2a08e2a9f83018402e8dfd9da214d4712494d80c248fc77349219bfa24847e0894d237e58c4227845d08ae11848cb95ed08c61da402f801f11b6442413d914ca32f465c8e485fd238958c67e0894d237e1184231805f2c53453413f9174abdb583c6e251d188c2118c22e91e0a37f37f44908fc1129a113c03091bf23a211b423991bb2c5246328e8c061089e463c8e884692c5246f28dfcfc1129a018402f91bf227e0a0c8eb48db8592236a8dfc9211bfa3f044a691bf0c0a01740a5894d08ee24846fe8fc1237e17f40308dcd2c621da4b1995ed235558ce02e80612056017c8a1833f130d57b61e895ed23ca0de2b18c06100be450c13f916b00c2373402f9143015a02741b8831b0ed20b24ac1c27b22054bc6182827f21ad46fe227806123aa464423692f1237d25367e089211bfa113c030894d2b0658c47688ecf08ca58a47625631ab06113cb188edf08a258a47645631ab06113c22c84532c523b1ab15c909262558a68cb813b0c29560e0308ead1d661164758494d9bfa24847e0958300ba18140a589211bfa3f04ac1806100be2534b15845f1d0258a436f86811dae198451d562980c2017c74082812c5158ae4a680611daa017429c8e2e9cb73b542298ecc929b0184768894d1d921154773494d8bfa113c67f962f1be60084008842d1dce17f4b1886051cb6017c7428cff00c23b4405586632c5648e41c5958f1c8605d44a695b927521cf41bc562b99fe02b404e96332c560c6cb14563380be0a04742563199fe1da2b17c09d002254e43b4562d80c233fc67c845319ed58a60309628ac57018490583db2c533a9c74f845f1d45583e01080110e361c642175583889e01847728eb51da6114c76592f1a27a465e01080110a4210aa89ec13b0c1d3f064908dfd227a3f04300813f1d693f066fe8921227a465c978813f0ace1144755844f1f814e7645b939ca5e337f489e960e946f28dc5125197a27a58a46fe51858b4a560a89ec9211bfa44f422b8469081a01848c28601232d4616030813f25e144f64908dfd089e018489e8601027e159c7e095ff230958967cb9304a32f04fc8c8513d889e159c7e0813f230d3f060108011085524866fe913d1f82465c1468921027e584675b84551d5524862278920a32f0a342278061027e2484ae54fc1a27a) (q (ReplayFast.packedGroup 6 0x103c22780af013a381c18587f909ce050448f80930c02159c6f68a3711b61c6449048db813a0044a9c80af004212741e88765146e236c3118f350b2a0d4c1a587149243181c3b44093889e014c70683ef08aa248404b8095012646747618ea71cbe02bc04e83c91a29383622780af013a017c0298e7f1caa3a7475c82df036203241e48e0c9243037c02f8053008624847258e4f1ca60b7c0de9453067e1e4c3e8952d0f1a3f3c1098e4d26963922490c04301be017c02981b112423a6c73c9453067e0bac3e887930f1a3f3c05e82131d1a37a49a58e64924306c4021844f015e027402f80530192248473e83c905c238368ce8d15a6aa07b2490c0c90362014c16f8d1525c51fe66c8840f129a459c18586bd013a00443fc95390282113c057809d09ce18042b389211bdb150476549218ece02ac00e8011003e28dc46d8e0d0b2e059c387838b1237093432a48db81fe377c0d089388ff325348b3830b089e02bc04e84e70c0e159c3b48719146e33da3cbc71b0e2e15da21cc09d002254e2185d167081e1e5c185806700d2248468b8e4108a238f2185c797081e459c6f68e0711b60b7c4a68d9102823f0406481b10d7a037c029843906163b1c3fc83ef00863f3a3fcc0531d8e3a541f780430f1a084c73782c5228d1e5e20791671bda381c46d82df129a36440a08fc1019206c435e80df00a60c2c76383ef00861e5c3fc919d0872079c7e7878d02e205e474a821312423f4c73747f980d601a448d8e951c820dc437283e70d864c023cbcded05be032405680ab003a0f1c1e48ebd0f2e01b40348ed91c824aa41dd83c10b261b0c1a9877e8f2f3b1c02183ef036237b406f805308721ec47e7878d1d2a084c7378fcb2696248221cc4390f790c2e20791671bda381c46d82df129a36440a08fc1019206c435e80df013a00442288fd506160f1c1e48eb9237607a40b8817925ae2482185c2df019206c4029801f03da1fd43fc919d104a1e5c035945306163a4475c82a310c146ee0d880530fea4674412806b00d223e47488e3d067653f27bac0df116e1f1c7ba519d8fe210e445b5171817a4fb2703c40f22ce1af46c8894d22e2381a43bc6bf07aa21da6f6c05f1bda39fa8b8c44f015e02748b8844f237605048ce80af013a1da48e0857309cd47068dd942f227a02ac00e82a307160b341bc81670676377ca32894f0d3637da8ddcd0308aa33da8cece5508aa397a87fc0af013a008400890fea2e3181c2735167a2ce103c2318457129a113c057809d09ce008400886010ace10ac2a091cea2cf103c231845d0d7a25346c8814100be46748dd92f12292470413f844f08ae11748b3846322e20b2c89e52f188ba118c8e08f7d08c6117402f914902f2019c061803500a6004400f92f10fa21ec49d28078a5e306c4061803501be23e412f825b086e10e496851c188c6117402f95cea377117423190caa33b25342278dfd081e115c22e8463238d459eb078dc2929b103c4a686bd01fe01748b381449e5305e40b98f28a2cf4674302840f22ce1504207846308c2478a8cec44f015e0274273894d081d459e8b38539081d4606385925ea2cf1af407f805d028a103c4a6840f089e02bc04e84e70c0a456e2a08ee4a1af1c2c389836e9b23364486b95bf1d6143feb0984e69b23103c231845d089e02bc04e8061233a46649b48d90a1af364422780af013a4da435e80ff0a8701740a4440fa1fe150c03090d7081e113c057809d232611d49b4918ca1ff1af402e90d701fe052286bc40f0a861af403090d721fe456c8b3847722d5456e87f854300c2017c8ad847722df09fc8a1515b80c2017c13f913ea1ff050420750eb837e048a86bd0d721d543f687e846908de474a87ed1bb08ea4702875c06101fe113c057809d004200440a08fdb237a139ca06842b085a1824292870f0ca60b248a350d7889e0184b078dcd099b11bc6e0440f8a86103c266503f813a004404544cd80c2017c85382832191103e2078fd50a8611d423484cd0d7a030c01a844f00c20084008903f01be06c40f487f50f96042c28290d69fab17947ea50d78856470281fc06100ba40aa207c40f0a860184aef91d2899b103c35e80ab00c200740b88173099a059c84244cd8d7a05c42a1847502f201842668f769e8f1c8c2a388a129453cd605680ab0775364635e80ff00ba050a68bc0ab003a063c0b3440f881e06c402e8061036a40a435e80ff2bda18040a2440f889e02bc04e840f09cd345641280df11f2096c3c7440f8a861af479a87f5081e43f4061803500c2017c02e8d171ffe364406f93511a2a44fa68bc0ff00ba09ec48a81451a2b181cb17491580c2004400f94611afd103e2a186bd006a1fcc3d884c901fe018402f805d00a640fca2e8d15122a05142a685670ae624fc4a784eb0e461a6c3a188f111d221d444d84790a96103c06f8fcb0f1a3d1c68b937ea07f150c35e80c3006a1fcc3d880610eca1d9c87f9463054640fc89e914725e2435c13d90eaa28f00449dc513d815a0274a17831aa1ff018402f8f4705063dda79ac5e50a861af406180ab00c200740f4817121fa3cd268ac0ab02e2007403086bd21fa3c8c0b485af02f2018468a8768a1fb05c42664fd58bde08e27e5c1791f953f4e04e8011058e021a7e7c06b042e1e327e5c0bd00f521de3b583c28a87) (ReplayFast.packedGroup 6 0x587ab34d66915c616ac63c56698b5216b45735663860a1b8a461c8c3118a20c444b9663066d599e18282d0ac3f1bbcb0f566585a20b5402492d701a61ba2b09c39b2c25598e37e8512acc31acc937565f820e1bbcb25558d896a5632b2ec24329e5596e34487448deb20bc41888970ec21bd428956598e761e0ab2bc10726a34d4428956558aba32328f3c5c523ce451ab29c54f199926862e289a0aca3155c655564f86f2050a917d22f0c8d593618f95eaac9756e43a3524f8bee493c3a154758e3e51d2b24c39128ad591e0498a20ac8b024c50f49e38126278ab21c39b28ad41ae391906aac83073c1e054ab914a52aab1fc305079d4d169a28746ac7b1cac1cd8772ac7707bc05b563992221dc2b1bd3770dc958d60839296a4e749cc7bd52718eb249c2b19c3952626498c7bd5297a60a4a5c98956318e721a1ab17c40907fa1942b13c2310446194aa21d443121d588e93a8772ac4307340798168ac3f1d1c9aac8eb105222449aa561baaf6143ab0cd5eb0e91584e4158f16a81b1d54a065611871e49e2b07c8eb0e9157b646887fd11d6495cb138744abbf1884ae555d983c60602ae7c1070671532ea658512ab971cd433e55c9904e0ccaadfc1f506ee0f92adcd60d11d54996276955b0e3e4992706c50d0a8e11442fa48d79c1a235aad8c5c12c55529627594a4ab4300641295265a4ca1d12accc7010ed1563626086e49d233a440a55539a8fe49cc981552f92121d1aa96c5c50bed549644f8546a9e31dd4a76917ca9cf041c8a354a5820e5292a5fd31f24f1529639194a4a94f078c2ae9456a94758848fa5463913220c478b5457840647d2a21c8ed262550b60e280b6a81b234447593129b23198c6c8540b86e20d929f7c39511c54fb608393c98a2a55ec19c4a11812628429dcc4830d014e963998782a72f071410753919ade37642f78dd4a6d34cac3b953558a1e4d4637e8334a6331d5438f947ca5e34c643a4400585c20012969c1b925a520163ac88049bfb031c6fe445f8d12117a11cc0bd047142ceaec90b2a37f0164a974eb9818607a21d5c2e7075519d626286748f37031c3cd407d81aa3ae201ec03d00f93f3e02c8fce9f73118c7dc51bda37e46f2963c1bb2b414ace0ff94e6a48b030403d45ff839617fa91fc2f52a49480601d9462a3ef13bca5f51d18b46529a76cc0c128590a5e1738296920f032c483490589522412481c2e9120524060198900845708ac76c4d4589423512675c1d119d547060e8830a91b7034446d4fcb80763f2a8ddc0c52a5946761cd88d8a2cf075c9cb51478b5253c289ec0d32a7143fe0e5940a91f3015c47c459183a21642821c2fb248940ce0e891f6a04b011c9e4500d85f248027f9c06900d651fa7edc4c71fab0bf405b4fd3898651aa7e0c4f91f6f045429442bb848e0aea7ccc5630c193dd6110826e9e730ec43db4f358d1a08fc35894f29e530bcc13a4f13805200541294ed9869a09ca75cc3e1041d3a9e11082729d3b1c4c1b54e95a58e018a748d3f3029939fe069808c9cb3131c0eb877d0bbd395610b95989ca7013408d4e4d8b4a16b45724e3d9e523ce48214e238b6a149270bc73d0c4219f2706ce0d247d235e7068ee311ae3b9a56fcc5d020e2b7a706d1d11fb5381e08394ea8b2303ec2c84dfd88e64e426f8c767053e0b5a128c22304a137be27c85989bdb18b40174d918e3e4acc3b84d4587e2125a68bc04508ce190420c4d158782510c1dd4ceb897e164c2ef4a9d847a090c54e4a738b6e4812526cb870a9e2e0a50ac22104ed2536179827091b70b0c02580868d7b01a407381b725a1117e39086192b1a1d1221cc5530aae2932207c6190d121d1447588bd11be1d6c32240938872024c207805d08be1184231903088bf0174715845f1c5d10e621c805d0126103c22780af013a1af446d84e71c51236e0498cea8d7b017422e84632bda40b221cc0931b22103c35e844f11b610e422b894d12420174b078d44929b118c300860b00ba253450a81b52065285602e8ff0929b118c305805d1fe2115c227894d013a017400895392c363c4a4a6c0c30eca00d430385e500ba017c0bc9457054644f48a3894d04fe0a147f9494d88ae113c02e961b201910e646d805d0126338449084391bba017404988db0c1618047168fb71c2a179435e803b017a05e4717894d0546515a4a6c09300ba017c70c914704fa385a46dc44f081e024cb0d805d1c46115c22e90248d0b1694276850c84c71dc48fd8746847300ec6f74093929a024c22780210022584c342894d012636440a091670d7a103c11c8a1504c51a1635e840f1b2225348b380930472098c05780ab1faa10ec2a08a730d0a5722269c1e909a61fea131c14101be113c02f80530042004446d806700763e6476c8e831cb212a41fb81b102f202f421585050ace15b40858f750f8e1f3c3c4826311f1236e22790ff11b528de300944a91b737c422785411dc2586c6fe960f015e02ac2ed828d0aee145c2ce8d170ed108e60499167129a36440a086bd081e03fc22780af013a008400890ff08561274282851b0ace08e446d8df101164b5c1c581a50b2615047704239881e28c42a08238923f1b0434048db807615e406f8e59036205e408587c70fb615040ac8ee10b2639023fcc2c106350c2e2c981688127459c4a68d910d7a))) (q (ReplayFast.packedGroup 6 0x5e9c3b85161aefa336c2a78c3499b70ce4413882f25de225c92591ed174d331e75b916104fe44c262fc7190716511462f4c758b7247cc01781110a4901fe8eb91df07ee01fa62fc71907165dc436286c12f121a8c31182a30ca2194c163857718b65a6c028842b07f60fb4a8d8235248e1034149817100fe317c37484e7013e035c95481a101fe31d4615969b24e64f245fc4c758e3e587262fcc5f18ea1a4c66d4c5f98be47c43428691198d47c644c8897106223cc8f841a9835606a40f792a880ff3e048ba91d700fe477ab0ec7472c3a317abd4c12902895e9eb1e839516ee17045ba57a583de0762bd1d30317f55e863898366a6d30e549b48380af3f07fc309579d872a0df2650c5c919413a6688b90e71d315e6e198933c979f2f3c1d18b8296fb0e6c1ca8b7ca4972f849258bfaaf3320dc48757978b6e4f02b1dc0ef01e21c520fdc1fb2c755e560e483c0aee75dcc88b82831d315e4e0e885e080ff12a405f84952e9601fabc8cee712023e02bc7c37506cd49ce981839524e55e36190831f16ed5e2e2e28bd2af130e2c31187190d5a130432883fd2ba61272500ca050d222802bc3ca950d222a42bc2c5c513915e0e50289ab2f0343a4989573bae7658f2bbfc26124995df65e08c0b1882334c1c8826122755dee190855d2c3133461308cd0aef3017405583c106c95dde04181a6aeeb14042cc56b38e8a4c4cb5953d587224f52bb9c281051639eabb8c5b70ed1510ea219606aedf15dc0a2576d8b6e48e2bb5c38b01060c4c16a4b378aa6156459b56e1848e5b82bb4c70b0a455d9e050809f07855d960ff8614aec7137c24757618b4a2e72bafc2f507855d761cd83caaeb715c498457598ae6497ababc57327514c1e39493070ee15a0e39a9682a6231ca42e484ef26221dc294ec57325395d562098c56aea715cc8f241f38b6e07cc3bf47a38b7a1e8aba8c5a918f55b7692a83ea9bdb5b74323462b8c5637b2983d3070a911fee44687faaa5f1c7ca9754758eea51d4487495792ae23a2a3cc55728f11ee63dc84ceae9f091c378574d8d9255fc37193fb0dc15d2e42f87aea9371c94a4d5723ae46209aba4c41318a15d1e39484ef0b924c4493b57418b725d02ba2c31f0e622352654c5a90b4632a2ba1c14f034953bea779276ae834a7c3859738aaaf0ddcaab573f8e6a5c52b9ed19d2e7749d4b3e5739822a15b42925737a9f20cd2b9ac1fb01b55cce25f85daae6315b48f2572f8ca20144126572d8aea47928fdc74723f61dcaa3cc72328f15cae05984e6ae53131c2ed57278e721e02b92d1f92125598646888b1121a5982b91d2670b01598639485c52cc15c862ba96d2ae3f16f4146571daaaa1942b8dc6532e331944b8bc051255b4ab4215571586ea1d3ab7fd6ff0b39522e0a0948aae270c24af4571181461782b87c8d1121a1dc23cfc7230f3e492ab86c6cf09b61b82b85c54f19215a8e2de8782ad375a6cb515709829e0682b83d2510e8d540e00b802d0855522638c86212a051bc6a44883106661bdc378947ca67713b499d4c5f8d22317a506c0931419317e34d8c5eae0b0c7c3928342995f0c241e54c678e760de262dcc5b0a9e155cb824c5b98b6154c6334c5b995e156462d4c678aa2319ab82c55518c15c0e38f87250e422f1ab80c4bf09825a1ab7fc4bf0bc15496a9288b2a35f07240d250bba17646c42f990bea17717b42f590baa17b42f48d785ef23695bf61c78782a91323d4a4456fb82164b140f454ab8b7e52ac8f452e180ae4b82b7cc5b9022a15ac295569f822a5a7ab7bc70b0a2e497aaf3d5e70ee55bd611e8332ade71724b0356f18d0619fcb77c4c524695bb6b1e839b2bcd5bae07f8fdcadd308d497556e7a4560932b72c23d2cf95b3642a83ce8303078cb668180a3cf153c8f356e385620ce2b70d3132dbf47fc47586fb1edd5b7637895f4adb7011c04356d991ea47d2b6bc38f0f395b562b696d386ee485ab68c0ff2d9f15b4a6156cd8fd21fb492b87610dee0cd2b65cf2f29e55b0e35896c28aff13bc2bf56c9848e2d62b63c5a319095b161cd8774ad87091cb3856c18e7a18b438a4fb78b723edab5fcc250b46308ab5ed3150e8d5aee2d884f90a46530cb5cc3fd2d6f013c21656b58e3e5ace3908c9cad6348a434056af95da16ac64856ad8ad61492b55cc8d0b562ba2b54c1e327ed5a9e2d884f900a2013429456a3ad4631da3cec79d0e895a961cd93d4ad47168c63c56a18b4a3212b4fc1fd035559863b896610be918de31b9202a3df20c48f748bf917e215ab4ec1ff2b11526e18f88df29355a6e2d285a91905584e0f19612ad331c04381867caafb55f428a56978b8a1dc2335c43b0d1e1564335561b8aa213acb0d466b8e8e23c4464866aad2b091c97ec6190e424bf2b49c31f0e5e1e629a3d3470dd1383645a88a1112e1ca427585c51c19518ea319146ad2313acb47d61b1e2d53c62e294f0ad1b0dd4a70568b848e5936b2691f4abd70c7caf58746ad13157c8fa56878e661dfab42c6b30dc15a0e2b7925eacb71c84b2d568189921acc372567f848e59f618f8332acf713ac287480b90161d82b3cd6170d021b9c70b92b4acef091c19c4409805a0064204567581b20c6ab39c4df0dc14a461829290ace353343b0566f8e0a166248dc4c1016d102620483fd123559b62ae966b820e) (q (ReplayFast.packedGroup 6 0x605603880750b395ede8de8ec92f6e3b9ac09c3530e29604636686e6b01f1c2c38680fc8c4b189420f8650800b02fc0025161a2c2195ac06c7dd0f4d602e33b8714a8bb0e24102945cb01316f4307580783ae0f02c02cc4d0b523142c01c4b509cd600639e86828eef13e427e92a880ff01fc2dc8776afff189c12486529897071495447778eee0e2cb044bc99792312a089c1c9034101fe3bb838b2c12506c08985b30eee01fc3bb842b2ffb092ca43407f87fa01fca5752838b8a4a0abfdc11503fe159c30781a10b221492b11c3952c464c0abdec6c72fd21b923bbc7772f7a5f72a64c5bd29920f323bbd4ab2ff61ddc2a6811529855fee62d8776aff3159c30757f7a58a042abe4c3212fe11ddebee87772f7b52acb84c115222952ae31197db0ca509061209302a8ab08f4bde51c983b65c227e0c5a329551ddebee86230eee3f0432a47778eee5f7421391c9193e13e4abc86232c8e1c64329823528da1074a2a871d2f921d1a8e4d1c92fb9300e3ab875918051ddebee87772feb55bcb0b8621084e4d24bf057f397ce168c5f257e18d821aa2be7d303180f0a947bd47778c465f74bf097f3180e5f7408997e11856188c8e484f9168e2fb411e839524e64fbc9818293029e209c354859923f21acc2de8776a393109cbe74c07980e188c32a97dd1f835f847e04c07a93e5f748e4842711d620a438f86230ca608d49a486a90d66098c62383950b8a301c5ef83330df619aabe7d7cf290d472608997e12fba4724a4f88eb179a20a4bc151c98c464724bf9c6551f833f04bed51c98c46109c595865326921aa435991c9188d5f561498f7aa3930e5458f51a3872a5ef28a9cc7f0b523242876d1c9234529e653c8c92a1c701d4bea4f3f9e7e454c7af82ab21d93cfe79f82a505623d5a79fcf3f054e438abf8c39506fd5fbe2d485faafdb16a461051cd8136029c18d51c9a3921dbc8e6577582c65dd2bf5c5e10b355cbe05a972eafd30bc417b86a8afcf188cb0b86c12fcb546c35457e385e20a82b8bd56f2e2e585abf0c5b92fb95cae04f972aaf73188cbdc8652afbf02c496557ddae32521abe7d3492f9d5f6ebe793492fb3188cbeb572f81460c6a089c71907125dc41c48719288a044a922c03f2489044e1c4871902261da220ec711044a5cba089c1fd083a044c1c4831505aa0f9c17d960106e20f1404f9164af935f2447557198c465c62bb7c1cf2551044ea43976f02260934016862708561942bb7c5b3290e10740d0946d25520734bb7546d805251b28b6cee52296451613f91729db7451476d827f22d95f5e0288650afab0ff401757d387fa563424e57d1801222dabe7c6230d521ab4362840909395f3618a82d8af970c548b257c990525f1e9818beeaf8b0e24b0457c3880e1272925c62324955eaebd58378905720ac199515da2ba3aca2bdc83f11be15ec1bf436786ce5eae09c836ea33f0bfc138441daf5610748cf8049049a189c3285629ac523b9abe0c15f034a071c07e54b58e5652d25e4cc1707222f22bdfc39507995ef665794f926055eee31197b9a95e1ab4111977ca26f44dc8b1827f1d7d5eae38c838b2ee2020c20e97ab0cad5ede22a8ed0a33f107432b517ba2f6466c3b7919eaf6b13bc2758ca6af6759f495594b4af6305842cc57afa62623ac41497ada6062f32bd5c2cb22c9558e38f9563293d5e9e09481d8971b1cf48fd871496fb2df45c654e9a9d21452bc5d3c919755e261ca8b6eaf0f00d403150e7847a54e2526ca4d1cce439c869428f847a0a3abc1c23d260530ce619839517f153ee1b580f70e291076025841d29f65e0abc2c45b08ea3ab2bc1c41d2c3a1ba2bbec6ad0d8e0a82bbcc5670c2947ee19691faae6b017c0569778ac3b012c9b655e183aa052a97fc379024e051274ccf7b24c61d22526ca4d1d31492ebc486a8a3f70cbc01751df8972139a20ec41d0596020c1c587192ee245968ef86e8a23f4594761827f22753a96752911f05163a1a752c28105063a928f8c30104e1477e27384bb0dc5311e38f91fa98271dc43bb872718260e5462342638e3e098a8afd12f1d6a09fc8af4b8d97b20e8c5c64ca18b8a32828b0c42b0c4a194a66dc39524ee4cac1c04c5f8bb227dc2f0441d8096107253cc5a91901293614282791cf527de0b081ef034910761c587190ca61894af0407f8e320e2cbb886c50d825e2414f829d00e60a4c31182a300fe194432982352a360b1c20e8c5f051a2804bc292730b8a27da500ca790b7e29a24e4c9bd0a9e27222eec54f14b1107620e8653046a19442ee8c5f140249cc4eb869113a51776bc38c5e883b107432982350ca2108438c97710bba293462fd555170602dc2719734949b5e0c939843913ad17762ee8650883b194438c9771083a10842ee8a4d2aaa153424784e3016e2e0e0af810d03de0682526ca59152a157453c441d883a11322eec44f02e24bfcbc8407f8e320e2cbb886c50d825e24351829f053a0a4c35981710c460a8c62f93c1290e16842dc82352a360b1c32894b30dd209c420692470bba139c04f80d7293a4aa40d080ff2d1a0cc438a871d00fe336c8ef8339170647c45264b8386724f248f88b8299b7336c6248693183d01fe38e840d0526331c3a5807f22c2477c526833923e3209c8fc87730ee20e8cbc551dfa3be583448651df8ee6) (ReplayFast.packedGroup 6 0x5a48ee8f7f211a01b41fb84a9006602ec0db80630f4a21a43e788b70882099c96a479b815e02ac2f08a310e821c7402f805d2c8e024c3a382632a5e284c47588e911e60bbc1c785a309de51e4452889b116a1de47f291e90a92151c2fa873f130a196419f879b1d0d4aee5239866a53316e4a4849659462619c2ab896494c7017c02e914b067e40ba4b2ca63015616c44b2870130a9401e41f8a889feb02ac02e801d06e2059c0fe81150285298e4b2814f01561abc1d38a3130ce1c7402e801d14c63fd41b88779071e49dc0b3890d03fa20fc0a18a8901fe53ac4de4ff58e821cfc030805f04c61acc3404e1d8e821cfc32c83c70e3a1d1c3eac4eb0b5223ac47488f3112247e444d88b51c1a451c92492992c0e151c2fa85f7020e0fbc0d984b10fa9298e3a083c70e3a29642d484eb14c61de439f9647134e196422787472d7a23ac47488f31122226c45a9147249215242a385f5020e0fbc09084a30fab032c0f387d50881298e275871d071e4aec39e8a9113ba1d641908a89108223b444f88d50e8619742a34965b0ce0e9c05780ab0d5e178438585990b6216cc21c801d0022046c2d08a31015a01744b2838f078a0dc40a181db0bee22c4457889123f24a642e349658e821de439f86c100c2017c340477980be0174a0546af874e619c51880af0156291c35785db0ef2259438e874711e622d4531926f0be9298e2d5893892cb1c047d746afb0ce28c452383a70e021c2c35789650b66615a4b2c6af0e1602ac04e801d0022059c2cc87670b624b5c38e873b12ca57bc4948ff51319259618f964d1fba08d411e97cd12ca041c49246af8e3a1ce439d874711e622d4474883311d6220c1c7877b1c3a17d42fb80cb14c6401c452883f0e1225ec8f48f7b09260a4c35750078eae226c41988a5107e20a4029831f06860d1413089d309de47a499b930526063dec2a3937f07ee12a402082e50d793bae0308ed30cd23baa531c99324da298a70ec5a31455298602f8e8720b2018c0b99340948f155c51843a79462619c1d38a470e3a1ce439d85570e8e23ac44888290a7a16fc2de870914c2268c53189d330c61d649818a53293608d42d492490c7a103432a8a7e99c7041c78b4a618e3a1cec2ab874711d620a429e85410b7e06fc2de87091c3a2984c31898d137a0c7c3ac930311be08d430c8653149d298604988290e3a1c2c6718a1314921d6419093050ad6237c07f86190a4e10845304fff8b720454b564e1d9122155c8a381071c3a3ffa48ccff312313ffe380899312523ebe2d992529c3b024c1e3806100be38741308faf227d3876130984a9a7b03a406f850e99c716fc4e14a8986420dfa523ca310b8a291a4b9c65515110e9e51898670e3a0e9c2ab904d11d220cc4b9837130a20c7c1a395eb00ba09ec13e8e2e92e7619c5188557209a23ac44883a70126617c2e2805d202e21362b585c79462017452c914701fe041c0a181fd12a5152e2b594c2874f1cec39c876b0b7a28c4c33871d0aae171c2df85c31a7a268c531831f209a3e6c47588e9105220cc1a383a709d6618c52943a7878e338c175889b012601742a5879907f21104437884d074e4c0cbc1827b04f225cc18a8e1c99c701746714d3d9462619c2ab871d1ffe1d1c47488331a7a0c7c13083469a7b1c742ab874711d2226c2a588eb105257bc69e871d30f534f602f805d1a7a1e6432e9006b0f70174333879919c7338c13d8332abdf1cec190897a9fff28c42df873b0e7216f4030805f00ba13ac29d8fff30f6618caf7587b80c2017402f8fff0e7609844c958638e021c2cc315879864e0d0ac3bc6b304c536463348d90b0eb017419f9018a14f017407f8107028607f44a74faf80c2017c740813f02823ebc8539873820e0424c38c0c303ce4bcc0315867b0ce2902c37c4eb0b52018402f805d229640bc8ea986b121a244444888b51c1a14342fa8a1f30db10342648488b0d71c7493b8771067e19a44d2873d151961a638e806100be017493b8771071e1acc340940b0e7d619e51898670519280651885c51401619e399972130cb024cc2f58638b62615ec2b8598b0c3018402f85c50a8214d45488261227d617e2e28a20b0bb15ac896585b8b72494ac2cc5c51529615e0559855803a1da4c29c38902cd61462e289a6ad7b16a42ae96bcb09f052c0a481fd02356136b1e97992499612e030805f224e61262a0912eb08f1d641908798b08b0c9c1c88342b08708d414982d0b0830c54371583f91d660f64489248b077018402f805d0e7a6004388836eb0731084ab74a75887229542a78a74ae7319e48f843ab83720eaa05fc5b92e7100f605f803c8bff033c2ff5201817a4802bbac5b32ee960de3aa8c02a9b716c4a6d56e38e6e0dd44ce523785de48da3c9c0570f2549fe0d7927ea7fb0afc9fe56cd88d200e4031553fadc60ad63ad82b52a7e5b32b71c8d10ffa215492b96e3079d53b62fa94ed24ed0c36189830d016d606e2d7981ab06b1ccc3bf8303274960ce39c86dd0f0160c6272981cb05f5d3441d582d820e4c12c15c04f085560a606b92f6b04f1f74a895825841a6072c11c5671c45080e1018744a9271b3ca4958218da21e122e8c5d1283d607e17b9520b03b0ed41d980b6b03717343085737ae6e5efac0cc1e30b5617da484c9092b01605e354900d0d0d))))) (q (q (q (ReplayFast.packedGroup 6 0x3342a5828d073a1ce439d8a8d2c8a269418f865d0d5e29542d481df03b645f43cd88b111a220a4448967d0f1649220efc28d0e161c7451881c30e722a3439d9645134a0c7c3578a5509d616a421e843f12461c2402f80530d7a077c0f287cd106a22743cd82670a92047c1324267851a1cec4d2871d308a275a132c31f04ce099433392d10dfe264402294cc8f9b20a4448967d24921e2c468879b8eb2275a3c5c40d046a190c32a8a828d7b13ac8be88b1116622e4414889f10ba59f42a483cf079a0cfc1428e4a8d5f0a34518805f00ba15ac94c96af2c2a48647f685f7215635ac29f944711611976066854b051a086cb22870b0d7a03342a5828d073a1cec4d2831f043628c438e805d14aa16a42758547113a227c41488b3066a19742fb439d843603340e1854b051a248c518871d00a62a5435787cd0f3629542bb85a909d6113c2a388a1113e244445992770ee217dc2fa839d073e129c0f2878a911f15acb2247cd843603342a586af051a59142b5854b051a033410d81c3015e02ac2f087cd0fde1cf4546843f0676017c02e90050d5e2a544918a3114aa223c1c7839d073e0d940a0813f215a3ecc0f281030f25223ea7894eb2272076c07f835302851fbe54a80ad0156017c4d283c32b651f3605780ab0bc2152c14680cd152a086c0e18a31015a1e6c52a87cd134a0f0c1cd888f2bd11f3627585a90eaa248c38e805306761cf4546843d0cd2199c3b89307121a244444888df116a451c69e83230bee04244a1479b843603342a5828d2c8a15ac357c0af015617841468a951462070c385806100be0174c3791d5229640bc52a986b122222d4c0c9299129d152e2a580cd1462616439d821b0e722a341bc86ae8d7b28c4030856b2532585490c90c48d5f269405680ab00c2017c02e86bd202a449c19f83bb0d5d1af602f805d0a8209847fd45c380c201748c78541202d152e51885c50e661cdc39a89a70126617c2ba85c51522017c02e98612545070e5188a05051a1ccc2e28a06819b086c06681c314621c7438485c30b8a281c39d898113c6593411a874711d6224418f964d1fba03fc35e854b13d91af62d49249081a26ac3ac906b0c8619544fe45c3946216fc4f840cd838628c42df80cd0386170c38e874711ea217447588290e82086c4c9831f2cfa3f7411a80ff06f21af23bcc5a9249261b42fd46bd80be01740a181db079e18761828a4c8b871cec50040cd8386086c51880cd0b4216c42d99219003a004408d871d0e8e23ac414874100ba170cb3681430b8a319c52c45c3803a004408d805d028617143e68378819b28c40e1871d04361c2c2de8599029e03340da81e503c6170c18f8fdd01fe0cec0ed874100ba593a2e1ca310e161c743a388eb107e2464414809300a6170c2e2891d0f9a1af43bc897b131a1e6c3ac832115124c0c1c9947f09d6040c08492e3042a237c30e878e819b070c51880cd0b561fbc51881c30b8a1c743a388eb1052261c3e6c73b0f9a254a48ed85f0e7626123f7c1c3146203342d585a90e3a1d1c47a885d079a024c19d83910fde26c410d871d0e161de235ec9a70e72268a066c71d14621d1c47a885d079e23cc45a85fb019a014c1e682e103821294475883f1232024c3c546af80c20174809854122f1070e518821b015e02ac0e1873b0bc227a438e874711ea217402f86bd0d5e0f2c182915f06a644e4447c27f1d811abe39d871d0e8e23cc45a981912a617e419d88e9113623ac41487cd14d213bca3c8549036e4b5435787d10726609a3e6c7010b662774bc1920512ed1af6a978395136d1abe3a388f3116a23a444d88eb114a168c277947923d217d42a4806909424b820e1c1c30e721af435789a72a5e0e544bd46af8d7a070c39c8a310e3a1d1c47988b5303223a48fc80930e82086c385805d233a0c7c5108fdd0ef203fc3578a58838728c438e874711e622d435e981911d2226c41988eb1052024c3a0805d111e261450e891d063e59f47ee80ff09e6070c2fc87cd0a0a45f42bb81db028917e647a885d11e622d40f285f9073303341e741c383be04841cc927f038513ce06f84f30a911f36020809300c2017c029810b0f8e1f343d580631252151c74084f12a6d24a621f843d2b99223e518871d0d7a1c2c10d874711e622d4c0c87790f3603fc3a0805d0d5e28c438e86bd0e16086c3a388f3116a60643bc8a248fdf0e444de479b8e8e23ac44891471fba0c7c4c6477980ba15ac94c92191252051418f96ea8d7b28c410d871d0e1601744c089e3063e1af44f6856b2532486494d8fdc8d7b1d043a388eb112201748a396bd0cbb03fc32e46afa2fa19760ed964e8b8f1aa4149947e874f124c353421ba576259405780ab0d5e17841d38a3130ce1d041e3871d0f36284c2bb844f0b8e38743a388e923f261a43a388f3116a23a444d88eb114a22440298a5914d232a48a384eb2d7a1d5c8f493370bea0424a4d85490a8e032c0d883f70952053c530821b04be1af22e3c79b0e3a1cf41b88779071e60dca978a591522277427585c70642223c44b87ef113623ccaa0865d0e85284e02e801d0022284c70e8371309d38764d38e1d1319284e772805f2296298c8cd91b507aa45123cdc0af01561784385809d00c2017c02e805300420074008879b089e15ac8a5902f1dca475494c849d25ae) (q (ReplayFast.packedGroup 6 0x4d5a426c05121c51fbe2a9983f293d1f5639597b28f9b15f482847c98e5640f446c479b838a059a3c5c3f1008a1e423bcc1c9259d1bfe01a80e102e6030c35ec159301a018a357c47f27bd199e07081af02b11976236941284630a8411886a68c3b17b40da8eb88bf303cc8e045dd806a1f222e1c60123bd152e06984b525ae006424e451d8c461aa221fc6c30dc50fe68038854873f1b0c354439d8b6237ba133c1db07b25a8c2fb425f8b664f0212bd305043755ec8a341df8e465892081ce5d11f238b2029c21b019a077c08180531462097c12b89a715220dc405680ab078260ea12bc54d209a23a48fc80930e82018402f85c50eea098c1c786b304ae0f1c1ca97ab0e221a1c4e9425f843603340ef810300a6153405780ab0bc228c409f814104ce1714c3b825e84cf014c2a68a31209a23ac4488829012602b4055805f00ba269c51083710ad629642d49249081a0f044ee836f26061c4411a824312e5097e049805f00ba1714131825f200a42b4743825b1f65097e030805d0cd23bac86390291fa2096e06188f9006a3a5210dc0cd03be040c2a68a31209a23a48fc80930e4602bc05585e100c2017418f821b0eaa17143ba96c504c61acc12b825b067e19a4814425b80c2017c02e9141200a199429f879884af1714391854d00c2017c3ea8257143a18a4343425780c2017c2b5868114a5086e0ef81030a9a024c510856b146229642d489dd209a23ac4489249081a13ac41487592606526c11a82430c2e25ca029c54d1462413447491f911d6224404980af0156178402982570436096a12bc54d00a628c482688eb1122024c05780ab0bc2095c12dc84d1441095e82688e923f2018402f805d0b8a1dd41319191225e0e3c3598d9106ca1a044d14053946241344748723015e02ac2f0806100be0174029973504b6614448b89a7130236e4131952f2032464489785f905de12c41cf853f1b224dfc12b425b9462413447491f911d620a4391805f00ba0c7c10d8a072cfa3f7411a80ff0286076c30e93448437017c2e282670ee9040e0ef80af015617840668a31015a017c02e810301fe04fc10d828d152a096c4d2836506d60e3c389877529d6275c1e0890d14aa3fd441f81150a3a1664544894f02a2299212dc13f01fe15342e18a950b52152ca75825f067e612a10dc1df1462086cc2c410383be02bc05585e114620e740498103051a15d4c2f4103812605042a6806100be01740298a9530b2248cb22856b14aa16a421f825f04b606c450281e502060fe4b9e82792bd10fe650296450ad6295427585a90e52248c2a683f90eea53b4486890f1226224444f885d07960c1c69e854709461e4a1fcca05072a275a081ca0500be1fbc7438fb3067600d403181032a89096e2d4825f1246024c030805f00a60f1c1b889a50242096c19f8e8730e63eca12dc11f063e13ac2d48e0729d6042412d425f89d61ca4030805f00ba15249838e2d200a40a444e84b10cd2030c44895fb2491096e09098711da63a1c09087290eaa0cfc12f825b0eea53b448680cb0946237c1fc92d0887f39747d190ad218e3fbc01a8103087d0e760ef854d015e02ac2f08a3100ba050c0ed839d30b2152c2e1c88f14a9152e54a87291246017c02e80530b5213ac2fb88b1116622bc448889f23f249248a385490a8e1dd402190a709e60e3c502843f06ca1fba1cec1df14620a3410dc57530c9077e0ef80af01561784518806100be01741ce875504361c7c2a5949f11d247e42e2877523aa452c8178f8514c60bac29f8d9101be06f4091937f2591152e523821b94620e742e2821a887f14fc39485c50eaa16a42fb88b1115e22448fc937f24921dd41f793cf28a50e760ef80cd00ba05140ed85c30126288451880610aae1c8c82688eb11e6224445a839d1402530c3bc8a58873b17dcb5e85a314b2530c53441df819a077c1ce854b087d170e92f8a948a97152c07f8a3100be017408a895324be2a543918fdd209a0c7418f88f5134e21741b8836f2c22281a2a5ca3100c201742ab8a95051a04ec29a85310bda3faa21fc39d03be0334518805d087e155c54a929f022a48640a5443f815e02ac2f085c3087d0e760ef80ff146229648a3889910624c144ee41df815e02ac2f08a3100be0074008801f03be046c0b885c52b760a3453a914b012609fc13d9173220e093415182cb12023dfa133d875225d077e0ef8a01051a02bc05585e104ce299405780ab0bc210fc2778a310e520a343aa80ff022a0e744d2831f1e2e209c8fc92670f321dc48f48617074f1acc1d3443f80c2017421f9018873b0a3405780ab0bc228c409d83712c2a0e74866443fa33614e48c84267ab761ca451880ff00be155c8a5827b2c95077e05780ab0bc2077a10dc28d1481077e27c85b10b3202ac00e929902cd070e0b88166819b1c2c0ef8267017e077c399828d14021c2c8ed82670b6616640a78a310e6e614406685ed04361d040e185dd1392238441f88552f7d099e10d80cd0a9a017490c814503be1ccc1468a0123b61c2c055801d0022046c2d881670b31077e51880cd0aae033410d870b1462099c0ef961484cf086c066854d00ba099c90c814b18ce0e7651880af0156018402e98590bc23fbc29c90c684cf033438581de84cb5794bdf41df8a9a4a6453a40cd84361c74384870b1462) (ReplayFast.packedGroup 6 0x297c13882531cc239dc71a8de51d16085415589af1cfa0eac1b68296935f0d443be8e190a823a1a4bfc0a7002601cc012807115022a3c4ea95f3140609c41298243260638cc7318e6110520dec14093d292c321fc03b80a7014a25845478a9313aa57cc1e08a03072a029c009802504e2094c73e827d1cd1258643f80772abe198c34680a7014a00945438a8b13a257cc1e089ff072a09c473e4881abba398243fc0772abe41c443f8663147d21fe053802504ee029403980711cee38d41e28e7d219e21ae1bd89af12fe0e6c4f0481780ea01cc3564077814e02944b08077102e1cf41e2481780ee258405380a5078a5c54522415b82ea07a203bc9612abe016c03a806f00ca01cc03889db2e7e55dc7108e8d1fc621ac7098ddd1c3638b4713857d095e0fdc24b82e70afa0dec440887f100e205c96c87c5258e056c03b800b052d21aeb9f898b2aee38840de865900b601d4037806500e601c42a08edd1bea391474b84a906f60b9c765886b10da1f749719513017a05dc72e813b1c1d3b2e03a8edd07ee12a401380130882113c22a842d1d9538867468e210a823b02746c735004e004c74696831f2a497c21786011f72283a746c0a9014a17824edca87002601cc012807113b6094c1218e691c660dec7314de79bce398c1588e8c92c31ce43148960aabf5634aaf8a44ab7302a405285e2aabf1cd43a78375014e00941378e810026557aadac68d150d56ce53e874eab1b029c009802504e23a04aafc27d04a639b2aa7c697048656e498955418ebe45e634b9178aa7b0b5ca9bc0d125ad04061928101066953c638c940aa9d7340c6ea845d1b9953361109738a98b22f47b7cf6f0df61922a5bc593243d0866109821906655246ae187a6a8ff090c65a54798e4a4b04b3e547586f236eaa33c0c72851511e121823d16b5502e165824ea7a31bec19953cf8e321c6c1218caa8d0f1ac434353c3840a183a45dc8bb0c894d7606396cc95c31c5c38d8c61020e2b829abc76303ee075c30753418e4a080a94dc4e525354c9e38c871b26b94c5e0fd80b703a2404a970c11d02914b46262848ea59f1d8c95d52c9a2be1b8295dc4df273652dc98452ab89c61ba2952c7632547138494dc2090c294a1e39e836ea4ff18a4354525984865e02855c6c30dc242ac371521993c63ca4371501ba262406c19f917e851f4c5c14751dd8c521b4c35451db872247b41e582932ccd475604182d8a3371c6c1c594448d0f091c4ee435b8e2a1a1c952835aa31f005c9e1435b85fe0d6c1375179848627728afc4c7303d45161d187250d22441caaf9312a283131c25f945ea2431ce4369867ea20f0984c3c50efa1de578c73a50efa20e09fc13d90eea20f43741429120a19b015402b805b1c49431e14382791d1107ae2f781eaa18b0884a3350bd8e3e1ac4b7050bb915e0ec43db83e9040e524a856c71b0b621da2855d68727f649a2853c5c12c0d42362b3852aa0a7037c0d896faa07b1fd40f449198b72246281dc243164d40be0278522a05349242759258a00b0e8c193837c9fa318a4bf04f1fa00a3f4478f5019808e4db280bc5b90a514056360945ea0271d943b181a4a00b05e478f4ff782f205cc78c4ff5a2f2198c8914c498e165e825c5cc4917ae0e8c5c54fef8e5e0984c224fed896e112a7f2d1ed07224a1a7eed81d0f053e86af293f69f3b16b44684f958aca497a7c7cf8f1e053e1e7c38ef69383041c4e04f939e123e4c0ba8fa09f1f3e740ba8f8e9f0f3e1c0ba8f949e3f3cc40b98f1e9fa305dc81d4fb3848608f458c4f5d9eba02da7d1c27f1e993e6601b80629f0b09d4138835725493dfe01980789e3739d423091029d2b188c74a4eeb81ce056274ad7e9270538ee1c481a69c3b54f41504e0d897e568a703c1b130e137b62bc8168880310042164db9aa7a21826c8d0531c7609ec8254d6b88fe111269ec3f709521102654c03300c5319e2da8567029a183c0a2852506e20754aca4a958b6a5de2534c01514d10dfe193837e952301ac0348f1a94d300ac2164a63805a00acbcd4a6183624c9c0914a599ffa408c13e8ff6948f0e2cbcb4a1381964f42503d0bb2179281611482f904dd28066658cb30aba335a4fec4bd080611324f8c4f10f1d27b62d785cd0b31278e180827493bb27743768dec93bb5b7c3a249c9820e16b4b0f49ab8b7e53124d3c30114292586364867c8cb7269c32d8b4712c2258c3488697168a2d0cb0b982f046a2d24a4f88eb10524c0c58f49a78cb62d1c2ac8553166a2cf43488697168a60e45a149a38942134232dc65b13460dd458a49a3934626ac4d3972d169126ae59a86930d322d14b8b8b42934f269c4d189ab168a49ec59a97170d322d0a4d5c69324f62cd24d3c31f0cb61c2439a8b450d1a09845a18653046a0ddc595924d255659f24d1c9a30ad24ea43a68b450e121a34a548b4293472cd42b6869327522d124c3c0512de22606135824c8cb7485c32d856d1679196e90b865b0ae62d0232dc74f09d61cdc58a831f0e6a2d1490b854d0e3a297c5a487550b8a16a42ba8b352b6a383432d963892ef155ca3a49738b6a137c7cc496581fe388a4a9c5bd2bd1250eaa79276925312fc24e4923980a0e8c5de491d8c5219fa48cd1f30a4522ceac686c50d4d22be0fa83af07d1227624d8596913315c4bcf488f870e))) (q (ReplayFast.packedGroup 6 0x43bc4018699178520264018cd90d3243ba401c69321dd14462a287950a22145e639851718dd1e565cb85171729151660e8c1b0a2f1a348774511ac7a57dc4864437afd20a4636386e284d312e4b9585e084331c5c3b490ad0b6a489a03cc219242e0ddc10c925f0e6e1c7403c86e10d661ba418285bd051a306462c822b8ee208ac549891284572dbcaf48bca84330864a0d80790dc21b0435985bd0ada0a3462c968d18aa1c9c3b8890f0eaa314c30c8c4d09d65d145c842198dc21b143748a0d051a24b410c81d11cba4ddc1158ceb1c7908ae10c81d1125a1b84362828d1c8a178a10cc6e10d8a4d1c374828d0ae615b42f0809f03ae38d410c87672b7e10a4a4395d727c50866370828d1c4a15b471a85730d8a4d1c3748e272781084e1ba836480f31b8436093e511ae15b437086c127ca378c03c821308b6118c46b82190e963ac210cc6e10d824f946f1828d0522075c03c821308c6116c75e86e9268e235c71f81d11c8208ac7418663067e10dc2a2853f01ce01a4206854d00b61acc2de9715178e2ebc1758771121a20a444882190a2204243ca826885234d1c37086c50d824f9446b8e3f125a283405b828d1cc501e614886e10d824f946f1807908c6116c714407985221b8436093e51bc601e422e8e2e85231b8436093e511ae38fc49686c5268e283414681d51cc602da109ca0d0dc21b1437486c127ca378c46b8e3f125a01e422e828d04263b0c91081d71cc1084e37086c127ca378c03c845d1c7e1ba446b934704260cfc74485171d6d084e37086c127ca378c03c845d1d6e1ba437086c127ca378c46b8a0d0d8a4d1c71f892d2a4201e422e8e5f0362032c68284a300b60c1414685171d120bac1098e4703a2397405b937701a237dc72b8067009e4b8c708882511f1084e175805b00d24b8c21d853f0a8a200c134821326fe20241484079941a1b8436293470dd21b049f288d71c7e24b4a908ee3219646647329223244206b40ea81d1236640b48458e6d00f23df40258e212642441413d8517229101e607380c3006605d4734807905464d949944e6d86760cfc90c91489cd3039c3d987af0f6a20943ed87f725aa4d8c0ab4e658dd21b8436093e511ae1b1471f828d013e398618b8e609cc74e1c72285e09c7f1b8436093e51bc63ee471f91c708ae3b8a71fc45d08a23b326f1cde3141a1b8436286e911ae3b5487e892d051a38fc9bb8e619cba395c0289487085139762b285e09caf10a49569486925b004c0139047125a10ba71fcde323a63b5487e88d70dc21b049a386e903aa075c0e581d1205642248c98517228638fc13d80512205145e38b822b0a2e3e1271fc0c7035a46ac86480e700d20bac19f8e3f26721e4c7bb8825099605d481e4e3f813e388499095829c43223c0454de380360a3446b8de31d9e119c7628e211c4b15cc2ec4e21851a1ba437093470d8a1b0450695211cae15e47228e211d02550c1158e6d0a0a147c2f08e09035a07540e880411c4a38fc07381731f920562722c6e10d8a1ba450685650b9e4ddc71e8e358d3e38ca710c28d0dd21b849a386c5141a548472b8e2127825e4c71a4e3daf7210a271ace3f1c4e1a7c3518e93042e38cc28f85e11c12075c070817323fa3aea719d4d10851389e2ce85e10e161c3c04f874f0d5a0ddc3fc4de38dd21c5c87e8de30ed2388628d8de70852384ea438df5aa364f8a6f3c5891c19378e50686e10d8a4d1c374801b2a4211d486190fd051a1d9c2b98de30a0a147c28b85e10bb23f340ea81d703a200d481391a50b3a421406f86a302e6455408594010f8d378e214948700a2540c3749101290d08aeaa19487045609dc00b802d085d08ae38b87370e9e09c4115801727d50a368f290710d8642acb4386e10b7a18041464ddd8b6e07fcbad4a9390ba4cb200dd04700352a3e27585530a1d2a2e8fa926323d92a1e71e8f929503158c984401b80361a5c51c4a2f80de01cc9ff49f58ac6388a4f0cfa12339006e00d8a44932f02a4052807500e25faa00dc01b0152009c4cb844c938f0b9c3c949c185060a2c7d549978152009c00d92350e6a49ea49ac06f0046004c038811b0276069a498c70d0e2219f2490c4df0ae2123a03bc3212e6d006e03b801b148921ae49086e880375a34ad98a2f05060a2c144886b00364792496c0a9014a55e42b285da8037029c05283bb003602a404d8f5d00de01c42b6813f028206844cb893512624f54496499780de01c44f08f8d2aea3e1c1bd89c090d721acadc80a5015201d4038899710fd21ae03a807110d6167c4cbc70f102d21ae517801b014a02a404d80a71eba0a0c54083c300ea01cc038886b209e4444887857d138e27d41c8899690d728bc00d80a50152026c0538f5d05062a04abb807110d641542a08fde90d755dc51780a7014a0f0c141801b0152026c7ae886b1ffa150489a4a81814e02941e1807300e2444c89c886b20b128beaf990ce94070a0c145828921a127fe277858093c301bc0398071209e3d040ba8177213e04ec7d449db8176239a4eac6631dad27460bb8f2c935f3c8c7c7497f9bce25fc6f182a51bd125fe15382ab1cc901de823807692c3029c05282af07750db603a80710e160db4517487f8bc20db62d7859c80ef258443f80772abe25fcada865f0cc61dac19d80a700de004c039802500e2) (q (ReplayFast.packedGroup 6 0x352a50dcc1b0e0e1c1409280fd062a1c5c02281c502860de419d81d1035a286c06e87630e3639143088577089e331c03195451a8d374eb9c86e0998f306c3838705024a03f402281c503a21d943b197c1062e113c6634c1b9436011438c8f1300520c3c6e981270272306a6e9c7191e26011450d801d00464ddc7208e45093e00ac00a8dd31b06349c01a8e5d093e1c6438b871b085e35f42348e632d99374e0228a1b003a008c9bb8e411c8a127c38b871b006e374c730844500c6398e3d6888d26b615da730c045006e127c72ec44f1c5f4d7c0314dd39436007401193771c820c5c6a38e571b9215047178dd29caf13143704e47888a3e62722c0c7018635a40a08db09c831c5c38d84db09ba15da50dca1b008a1c647898d850512375a71fc1bd04f636f41a78d9294371534022801d00460c5c18783151436333405b87070e0a049407e8e35838a0512666c7170e36136c26e8c5a9437153438c8f13003a008c3b182a31436179430a860d2a42130c24f8ccd026a37dc6938d31006e35b26fbc0351ada372429c8d469adb031ca154ccd8a9a1c6478980290292049c60dc26f1aee2e5e13d8d8c94371c5c38d8c5b089e286c38c8f130e0e1c145cb80fd026a23346bb4b97a72e05c40c28901119a343a50dc54d0e323c4c38b88cd25fe35da466c7190e2e1db49e78553048633323b6c7190e2e1c6c2a7855728fd135e262844c808b0c5418b80150e323c4c06e802b00521c6c1878ce91c220cec0938ce1008a33f436f84451a06135c67381b102461f5c466876d09be10c467b8641143609c413e8cec9437340c38c87030e021c6c32c867d0d3a120c67f878bacaa59423b6c0dd062a0c5c00a8e11024e338419d830f008a33f422284d719ce06c409192311a061b7c02b87191e2633a401587030e021c5c38d842f19ee19046368a1b046e1a443c58c6b19f648a433e44d78dbe341c6818e110e323c4c67480150056007401187010e2e1c6c18281db26c234043bf84d7085e33dc3208c6f183631b462e876d0aa64d1226bc127003a008c380870709b648fc0fd8369027637da022c71b0e324e5426b84c9062a38440938ce100ae0cec38c8f1319d2037400e802300520a8c67b80451a061b848af8d01037e048c3e887b128a233741618cef00d608543c683ef04fa33e4b9c8cec89af2e5c67383151c220cec06e8d6d01d603b46708ce5036e048c3ec888d09ad384638b8e1089af032c26b85f319fe04fc6794d6d89920c5418b8e2f19be339c680890711122094679871706f20cec09388f919c1331e38c8f131ada00dc6634d6d818e1c647898015054638d403187a70f5a1ec44468e3d1ada480496b8d1c9c7b12942684e359a6a0a246934e2f803a008c3838705244607540e880fc9bef007401187070e0a37dc0e381c501f9389e3d480629bef083c2b892ce998f00d46934445998e11146fb8dc71b8238962318cf69bef113c5ca4d05aa92550c16b4445888a331c5cb844f0e321c6c2148dc2888b1c0c36f8de5198e113c682844519ed341625b844f246a364415f8df7198e113c38c871b085234126fbccc7089e1c6438d84291b8d331e5cb8703062a0a8c6fb846d08de375c6ea8de30dbe0cec7128139027e05046638d351ade51946f28d1e9c4b37dc2378dba9c4312dc0949235004e23da6fbcdf71a0538461bc8cf29bef115467c8b97089e1c0c67e86df1bd348a43534de585861aa26f1c71728e9364601680192ae534161448d7c998f33842378d4c983b00649eb4b97972e119c2348d02975f012c9934b97889e1c6438d84291b8e11d467b4b958e321c6c2144b778e6a2476360891c96732a4c87b913104f63ada549ca93050609f47334a93a1a60a2473d4a7d9e5228147e84a5983ee184a4e0c1f70c1d265e4cb89c11bd20a046f249c185060a2c7a149979ec23e8c6fb492daee6331a10cc28d0e2e01e410c920b04d11fe685995db1cbd107620e824e8f2b15142efd091050639222a2c28904fa392a28bc39507362dda288c5df132e02da10cc0790432497c146860104d108ae7dd822b1c2209fc7da425581f2059a115c9c10502380210cc21900f212e42de8a0d051a1c2438e87350e6e29f4134843727ca1794302860128e6485c0d681d503ae07442e785110d521ab435986df1c1a1274a68802d0056006413b913d028a0ddc08d8171148e095411597b71e7e2ce459d868d2f2108ae3fc85450f2a145c440822b2c7a29648dd890f122620dc42e83cd03d21fcc3ee8d912a2614e4c22827f1d751fe68de919721dd144603c828d04d2180490b8709086e139428883db0ff114462888a7d00f2283414682690e1210dca3981d50c0218140a2488187365e22401cbb317f60e4461a45118e6e1cd48f5892d043201e414682690c02485c1bb80ff0dc61a8c35987370e6a47ac9f297b90852093c28897b7237a200c735846b1e35200e12791eb1101086603c828d1526200c10c4a938972497c7ca972b1cb9200e03c828d04d21594146807904d229f45068709086e51cc2e787350e6e1c2c3b385bd0e2e148c90486a70d5a1acc36f880324725ee48c7977c900747ac401892d858a20264048881a1de0a1c144827d1cf120268778a031101200e3b385230a4a013c07f91eb24124d24bdc8511101224b487788030d32310cb898b62925b) (ReplayFast.packedGroup 6 0x364a35ec3150e2e0fb41bc833b122a0b0c03781a7008a1d8c3808707062e0a8c09d8141026a344c2f281f703fe1e6c35e836f26ea127c26e860d098637dc6a48e3f1b7a374406f80c71b36271e03589c68d7b0d3c35e479b9a56348c697879b1a4934be10a833b25aa1f4497382971a5d344e1f681410276069c68988cd1a6534be696834f1a3b09ec6944d1b8fa24b9c14b4d1387da1c5c18a813502820de419d89150586069c18b82a3119a366c6a4821501be38fc09187d125ce344c03e93970392356c14b8dbc9a270b0c6cd8703061e0a8c0c28d5b052e36f41cf87789a1f064c57043ed87da069a48ac445034e0a8c4ed82891a3d239e1448d348d7b0a2413d8d9487db0a246dd41a7888a0fb406386bd1a1e1c64ab581a7061e239c68d8d132d9a1eb444684d1093e12942518d1d122a548268dc6bd1a62343a473c3ed0546031c47343ed888a1af468782bf0e0634bc1f68d1a9a5f0a8c4ed4d0f8d7a0a8c68780bb088a239a686c4a51a1717ac6b646bd8596342c35e8d0d089e11a45d78d7c9a1b1af46858d0d05960b0c6b9806b034e0c5c1878d2f02e206140c98d531a4e00d40708061099201bc02a86e1098a457c031946f271e48fc6c387a5035a34e46bd84a50f9e1f6c45b81570742048a697c6bd00c2342c68682cb058635cc035806f034e0154022871b061e2b8469380351a5e005c6a084c522be5ce4a378d871ae2018c0d684a505ca4b726a0c7030d5134be18b92d68d7b342c2648d0d0596069c022871b062e35fc22e8d2f1b121af42458d4115be349c570c04702352b7e38c871b15c21a5c56f4d41859635fc1878317034e34346858d2f0d7a35f41f7803908ba128c1618d7300de01540b881850326354c69380e100c64b4c3d38d7b1f9e07243bc8d710d9e4dd235ec45d059601bc38c871b00961f946c0843128d200840b881850326457c6a98d271b0e038401a857d03761af2697d26f1a151f9602587190e361f92688c9a3110e21ec24a4d0b85960b0c3818d0a9a1b0b2c1618703018e342e6c183ed8dbe1aa20d3c30f062a069c06180bb1abe4c8468641a7888a069c68887190e360c3c18a83ed1b06370c99082bf00a2364421843ed834e011438d82a307da342c6988d671a2624040b881791ca634ba698c2bf1b221c6438d8d2180a210c2685c71b1abe35f4687890102e205e46938a1b809e046a1f6c1a70e321c6c1658d7d00960fb43f2c3fd08610fb60d382cb1afa012c1618d7300d6357c02a80450ec61c6438d8705061e36042508d0b00c6000c01a8d27023606240b88d530b3a4b4c2148a1b086206bc6bd975b07f60fb43f287c502b20ba42be8d8b1cb2361a1f6cd7f10e20fb2685c4a10f4a1eb4434888d120e37f46c38d851fa6286c6bf83ed8f76362432c866304e235c20d3cd11061e0c5415180391aba069c1658d8308d2018c3d487ad11120fb44d18d8087db0b2c6c182c3008a0c3c438888d120e361c25f8d0b07da3622685c5790b26342c6a943ed893a483c01683ed1afe3f4413884a3088234663318d709a1706bc38d80630dfe1e943d58d270fb61fdc023811b02e2284c0ac8d8501ce04cc69c41a785460c541878d111aba00e402287630eca1c6c6988d1b1a1e11a415f8d9100c61eb444689071a3a348426389a31a3212742bc85931a16069c0d786ff1ca63422690d2f51a4134c602282a3088a00e46988d411b0534c601c871b00c624043d3817102f21ec472994511a61357601c8d5f1ad24c842348d0d1a83514471387b29a231c0c36f8d111a82357a688c4450dbe1c0c380830f1a2219fc33e805f096e10bc6ab84830e0637946ae8221256a518402697a89abb017c3b282a31b0a0b5c6878a05120205d46a98129272634e429a8d869aaf1c0c6f44d4f8ede3162688c6df0e063444aa486a89a231b7c3818d111a830afc3544d119b120a0c6b84a1b8e321c6c00b938c885f1c643b2831726ee4de4037956c808b1c6438b8317062a00547898045143603ac076842f06f204ec086833b1a2234e46a98d5f25aa030c91887ab088a32a496b8d0e9a231c6438d9395008a10bc50d810d0276005418b8d411a220a246e34d41818602ec96b8d0c9a230c5438b842f06f20cec50d80ed01d601146888d409a970a246a64d11851234426a0c3150e2e10bc1bc833b143604fc07680eb008a356c2228d4925f23e62688c46d1f321e943e78c1b9a9a4b546ae442f9436011400a8317085e030c05d8d63275a3442217ca1b01d6011418a83170e323c4c6bb80371836007401193771a82127c01580150e2e1c6c0a58e411b6239842178dad1c8e11a47314d41893e043409e820f1b66179426e8d6d1b61306e0598a1b01d61c647898d77008a00a41878c1b03ae36dc022801d00460c3c0148a1b01d61c647898d7701da355c60d923f1ac6030c6a080dd0056391c3d58d470a8205d46d78d11089a0b0c7e84d47836e4b643fb943502b1306e380870706d209bc5cb4a1b808a1c6478980dd0e0e1c5c3828315183606b409280fd038a050c1bc833b1436349c69c8d5f006a048c0618cc7a4621eac222806294370c3c0148c1b0e0e1c1409280fd039e1c0418a8717008a07140a1837906de09c432c833b03a2037401b8a1b0dbe111466387a51f32030c6a1c2891add331e0d687cf10f2048c6a78d43246e)))) (q (q (ReplayFast.packedGroup 6 0x4bda6b3c0c300c5358e0638dda814b376c78680a51ac30a0c77b4d5d8d463c126adc0c51bb5355e6668efe814b3c346ed80b105120a2c77a8efd1df63dd4a9d83551dde02947799535057e3f4207dc483245102966ed80c3035a02c405580a51a1203ec7878d5105123bd477e82211eea550c6ab8357069a0cec32c86711e061c5423185411e160744778950925aa551c3ec92311e0221c43d58cfb00c6140400388ef08823c1c254950a9aa3350c6ed40fb9bb603ec6a1c28b1df503ee6ed80c31a863bc40e88f0b096635440d680b10156029402a8d0905123bd477e82211eea1504aa1833b06ae0d3478186730e2a03ec67d8f0126a6551cbe887a49aaf02c433c953a9aab1b7c77d4d439aa2376c6ab8f030962350c6aa4d579bb6355c6a1c2211a85355e0738d511bb6355425384ad1e0e3c146a18403035a02cc0588ddb1eea0cecaa38f0108fe48d26aac0e700d206b405887be9aa3376c17482e31df23beca8d8d429a970cec1374d498cf2135a0e9c1d30259350e1448ef49a830b841778efb1e1e036425d93749a7714e40918f09036205047794d3780be0d7c38a933d01ee47cc2814d33894212561f884949a630a247864d2f8bca07b2695c3d522cd34a625292109a4b0a2c786487f83ae1df4351887f0bc5348e0d982e1116d347603582e725c5341668281351df9346e09c8efc9a270b7c1728efb26f63be2683c4bb0efa18042f04d059bb605341aa8cfd9dee0a0c7864cfba67a5412672d44b1a8933761aa8efc90330ba440c4ccd869e3bf2663c2811e1931be45686ba983b006c7864c1baa923be260ad4b115112f261c5886097170e2c04181aa970f32bca7c96f496fb149494c94de8f8302dca4987c1283d2dee3588b4896c33c7c7c54adf971630541c88bc6926b2f146228391182123363f28b8907462f523f2c39b072a2de23b6cb8b07360e545bd46bd96fa2f22268d1f5178911165c383a317a510be5b58b610aba2d521f6c0c303cd0da62d997b0834f00b41168653086101160d3804519ce0fb40a0813519fe338429c853519f23404030836887db069c67943698396130c2174045834e0c54022833b1c210b2e1f79500852f128c268404583b6069c18a82a307da017c222876d1c2233f467080cb036201140a18cdf069e519406f88f919ea33743e882c305964b9c6778ce9042a271c14b849f094a339421781d11a01011618a81a70eda33842228cfd1c221af41f6805f008a1c043838765062e0c3c09f8369119a24d468282710fca00b424f844c926b09ac6e948cd8e021c1c3b68315034e384435e813f06d233842228cfd07da017c022831719f2128c3f283ed0eca341422289148fcb06c4065871b00de0b0c570818919de05c4672806b01ce4b543c9882505d21fd468381e9244217bc680476d8d7a069c3b644458d7a0fb40d387030e020c3c18a86df088a1f9433e827506aa33ca3f2c4831c423842222c4450dbe1af41f6805f034e1c643808707062e0c3c18a82a30fca12dc241842f014a23343c08c1b126a4c9c7088d031a0e33a467a8cf706d2190409f8c6f19be1dbc56f93171a01306e99088e719c23374026946519bd23360d38315119924d62418c1c919b233470847e58dbe1af41f681a70e061c043838765061e19f4aa18d052a9209c413a82110fca23341b447e5827e338467c90cd19d233bc66f804100d6037c47c87d10f1a0fbc1fb8cf70fca33ea466c34f19e51af646686bc922b1b0437046bd83b61af40a548cd87da076c0d380450ec61c6438b831506f20d541a78ce119fe051467a90c519d224d448a8615119924d638d82a305862b846778189042a306c6724915834e1b7c67481db19fe1d8c38187010eca341433e8d572eb623323cdc4c50f35239e38c938a8f375ce433c802d08990fb60d38ced034e0fb435e876d827233ca35ec05d062a069c7088129085e127c0ed87170e360a8c67f86bd18b633342278cfd019617cc26a8cf3110e04c43d88cdf2402233466e82cb19d11af602e87630c2a183c26e81d5085d0fb635e83ed034e1c043838315054638446708cf919ba0daca328cdf027e14e467f46bd87da069c3b187010e0e1d9438b871b062e0c5415180610d7a0de41b78ce119ba519466f8935027e1e6c67f86e124421db23cdccff00c24fec3b6c5351a011af60d387010e0e0c541b58e1087db0b2c0d38d0304fa33a21a8c0df0f25069e35e80c307da0c5438b83790eda0d441a7833b122a069c02284451f321e943e7827b0e3634ec47c92d51a5235540c48ae08d7b0fb418a871706f21db41a786bd034e09ec6b0476d8d7a069c6a183ed0eda04e43cd8d4b034d1e6e0d383ed0eda04fc47380c3034e0c5438b83ed06f20cec01b8cc711f11db648a82c3034e1db41448d9c8edb245438b831507da1af40d383790f36344c0a2871b008a2b840c4833b054608543b68d651a6e306c6a8476d8e2e0c541f681a706f21e6c689876d051236fa3b6c1a7042a245438b831507da1af40a2871b008a2b840c4837906760a8c3b68d491ab6306e68d92d48edb06cc48a8717062a0fb435e81450e360114570818902e20de419d81a70eda3ae43fa8289104a306a3b6c76d034d344e09883551a391e6e35e83150e2e0fb41bc81a70ec603fc0a297a900ba0d54217879b119a333430a479b84f6) (q (ReplayFast.packedGroup 6 0x3bbc29c8f0902823bf2338cddb1ab63bec1798d6088b7118ca8043ab836a54ca17cc0d91ad10b7e6ed82f905be355217ccc1d014a344c17b938285bf017c6ab415d80561f5c781815d1de20b7c24f84af09523c2c3bc8f0485bf0be477b86711e161f5c78186731dde029429c8f0905be358c6ad867b1e0e3bec05a86011b220bdc17885db1e1e3be43348e552c1624c216fc7d71e0619cc77785391e120be477b86711e16057477880dd003a008c16f81b1037a04847798eff0c06240c6ed88771e1e3c1433483f707564d8478388ef10de48c469d8efc8757180c05080b52732487c1d98163272d0b7e17c8ef7100e3bfc16f82f51b5d0b7e16f83ab0f7e3c3a16fc6731dde0be477b845b1dfa0cec4038eff0ce23c2c02b82df014a1f144288261198e3bec69583d50d7e3c3a22dc6731dde0b7c06e845a900f19cc77782f91dee0b7c06e833f08b7116c78783ab0f25116e22d86731dde0b7c06e87930f7f1f5c78182f91dee19a435986711e160574778801d00460294035806d147a3be478284bf0b2602dc9c386a52c61116e17c8ef70ce23c2c0ae8ef10fae3c0c05280b508b601ac0368ef91e0a0bf42c98f0f0bc61a9433496311479116e339845b1ddd0be63388f0b0f7e0be477c806b05be0bcc77d8d5b0ce63bbc02b82ff1dfe06f43e28807126222dc3f880b5014a213c77983c9037a34bc2ed493182ba3bc43eb8f030af2164c4828f04909f1efc17c8ef900d60b7c1798efb1ab619cc777805705fe3bfc0de87c5100e02d43388f0b02ba3bc43eb8f030a723c243018877243e3c142bc89048f7f376c3398eef0ce23c2c33d82df01ba00a442787bf037a3bfc01489309207131c3be939890ef12fca5b484f8ce23c2c0ae8ef1005601b47828801897e1de62c9849c8cf7007401180a50172358c05b84b91e0d19c63398eef0fae1de21d5c06b00da357477c415d8ce2057478783ab1dee19cc77781b700d21f5c78182df01ba007401180a505ee19ec40080b701b23c1c2518efd0a821e4c785833b067e34ac77f480182ba3c3c3398eef0fae3c0c2638dac8ce33bec1d58db082bb0eac77b86731dde19c40ae8efb1ab6213c6ed833f1b7e3bfa0aec671016a1f5c78183ab1dee19cc77781b701ba029417882f51df23bfc1bd833f0a8214e4481884f1e163c244008d630fba3c1c51b815c8ce319c41d58ef71b5e19cc77783ab1dee213c77e833f1dfe1f5c78184b1036e0b7c0348057261622b46a58669014a21da427c7d7109e3c0a6a5c7d71e0612c43398eef036e01a416f80dd06761e4c338c7d71e0619cc777801d0046029405c8d63016e3c1c25c8dac875700a41d586711ab6253477d46718756352c0148db30ce1352e3eb8f03003a008c05284b1095e128c7878f0b1e0e0c049c18d13801a376a1d5c02907560bfc498cccd04dd0eae1d58f0c909f12c4338c6731dde01a40db845b81ba0b7c3c943ab9dfe053c3eb8f030ce6007401180a512620c041d5849f0946344c05b43ab8ce61f5c0a78931060219ec33886591dde06dc0348f0300ae0b7c0158015003a008c01480a51a124c2c3e2884f10e2352c2a08f0b098e02dc689845b08820fdc78283ab0ed6178c2808b8d04dd0eae1d586a31df124c6c0789310cfa1c3c07e47d79b6e3bdc3398eef0fae0cfc77f8ddb1b7e0cec0528efd198e507477d4dbf85ea09fc77d4db79bb61f5c19d8029263a00326c8c6731dde007401180a527f6036477f9375067e3bda3ebc7d709863c2c3398eef093e06fc25b8f071ac6037416f84bd1e0a01b43c947d79bb6337477b800d005202943eb82f31b6d1f5e3398eef01ba364417b82f305ea0bc47878ef71dfe3be478686611caa4afc3eb94529b2319cc77782df01ba007401180a5016e23dc05c80d51e0e376c77981b102461e4c91880010f5636426dbcc1b1e1e19e41384d4b8052352a6d9c33b04e536c66638ef69b5f331c77d46738ce6349477d82f31a9134966928dda9aaf09fc77b4d518cb227f2339c6731a933bdc66ecf0d14c30a0c6ed467b803a008c05280b91ac602dc25d8f068ce7337453043c18ce619ec38a42df85b600a416f83c104dd344e78380d91aa10f066a48f0f1a263c0c16f80a51a120cbc6ab86d30daa0f0407b85011dde178c6d6c5411e15355e16f82db005209c26a4c2df05b600a413782ef1b5a3bfa689c2df1a26355c16f802b05de35247874dad999a0b7a689c2df05b62986014826e8ef7150477743c18ce2602a16fcef705be3bec052802305b60f041758eff003a02dc1728ef905da3c3c01580291a12218418983bb293a0cbc3be877b0da63c2c07b84d71dde1de62a08f028783007477b8d131e0e0b9477c82df1df60bac77f82ed1e1e024416d80dd014a34242638f0b1b5a0f143bc83c106760cbc77983c707aa1a842f794fb06c629847774dad85da1b647874d1385da3c3c05284bb1a251dee3bd86a10e2936763bf8d9b8e121a9a694c1b51a511afe1e1876b0d7d306e25384b1095a3c1c7818f0500ea23da006cd251df5001e0de80571ac6001c6cd87a50f5221a43e78123001200346c08f0f0f363c0c25188ef1a3a196460d4d9b9ac6364603184751e19001e0de80571ac600040038003006e048c77a87d9104a550c438865911de3c0c33c8f0f1b03129c17792e29adb12842674d6985ee) (ReplayFast.packedGroup 6 0x1754a0f4db181ea0cc26d7d2c90dd1204603588109b5b182c4244d91a8da394a6b4d10d06f6448a6b1c565242d344e68987829ac349f41a14d5d8486191a43bc38f10ed356e3ac832711bd191e46e8761118220c43234d578d62091c45e88290c8f4f443234d558c2e1bb484986a88bd30e5498c949f2a5e23d42f4885d2f7d353e874949e9a97049c1b74d498aae41326a1c1d50bc135061ca87749a7749540ae4d31849e4d341294d2fa7421ab2695c1b103d13496388832f065a5c7268dc6890e424baa689c3e507c6457c3c04d1182ce05b40e885969a1312b424a4d0585fe501267ec0cf011933ee2d693ec99bb1b0c79c4c1f87220e8c60f4ccd896a1272663c46d0c3a4bcc6b34cab94264b149df45dd81c21772379c4ab266119163fe86f30c89317e1c390ac983b03b40b44c1b808e4dba5f9c6ad17a71304ad14b4d8b9e0da2437c24310de0ce2592cb25169a393c13d90a0969b0a1413c8e4a964b4254724827f212128de121832125d5177ebec94868a8b28dc2a285df14c217bc86c4a61a1b60a0c73945458a8a0a2413e8e870bde3a0a51bca37213a442c2f79104946f28dc530827b215e17bc8a74a619cbe17bc7744a37ab7a45224e5d0151fa2483cad749318aea248e39b875092370c5437449038d8e4fd2477c6f323fd21de149837c90e30e2c0d2486f9e5e1922427c20928b1201e03a805f0602246a3ebc075097e547a3dfc5c5197d1dee0e897328cf347c43544677871252b2339c31507c51006a5784010d4d16062e8929b016d145602f877a868b16b408395d10a29077e15c939f0665048621094dd0a4d047e08f83450b7219dc339870b253204542a6812103be16f42cb870b068a3ffc7db83fd17be04544e585b9146212642c08c05085a1a5402596a70d0e2c941c581ab05b20b5c17881fa8b031c2c1a287351ffe1ce403f41df8ce619dc1a285b9023e045438592990a9a0484a4f88e923f21cd47ff8fb70e721c24131919d0d662f4c1c481fd0356012c03f842d09361a9a090d49f11d247e447588a517fa13bc2e4919d17a60e240fe81a5029e5fcc2c0411f868a141433b867302e21c2c19383a325321534a4f8f9b2a5e23ac090811f0b9220a441f81df15124c0c0ac80411f910e162a69298868b19dc339871d0e161efc2d9838517e60c9c1d18679068a2364b15890d121e20a441b834304fa4c0a1a2c3a3064e1c7438585bd0a6a16641a2814f200e20d233cc3a30fad0e1633986770aa6527c47491f9070a19e446c43858ce616f41c286770cf30e8c5f343858f7e16cc3858599029e19cc39e86770cf2201c5f38553188e1acca4f88eb107e0c9c1c282930a39201e2d98cab180a248cb2a87d7a93e54bc47585bd107e16640a78a888f7f19e4339873d0f7e32ac65e96550b92248ca9747bf8cee19cc3848653046a1efc6508bf307464c0c93a88d88f7f154cb2647bba45a5b923c3ca05241e1a0233cc71d0cf223ac34b87448ef30d1429a88d88cf319dc339875502e21ce438e883f0cf21de45f383270746154c275949f2ac654bc62388df11d2048408f85c90c3620cc1a182ed200a238414c87e102b11de65a6838b0ef232843c3838f073630c40fe888e8f0f1a5cb154779907e20a438585b317e60e8c9828a8901fe053c2cc859d097e317a33cc677105259fa33bc73d173d19ce39c8c928ce31a5c66743ed83ae178217cc4a5038222da16fc3032a4508a6929831a838703243bc415d87120f9a089c1cf022502960659432801b012c8714009aa52218495485b31715001e6a4800905f2026c6ed80a502ba3bfc1708d411df63c1c0038228801300246a482f91bb6003477a83ed03863c0c6ed84a5094e3c2c78786790ce5070e25184b1095e3c1c78782df1e15003611082f90142376c138800d05f2028405280d918363c1c78784a30cf23c0a004c00919ba3bdc0aecccd1bb64adc0e140099bb633f40ae8efb001208a66ed92b5038734c477a415d8012376c142827f02ba3bd41108ef682bb0be40508ddb04fe09bc77b40099dfe0be404e8ddb02ba337477b81c300d601b477c8f0504520024780884d1dea19c41f6cf0701b20fb2338c15d00d63be4114806d1e0a0be404e884d1dea376c33b83ed850a3bea1a4c60310ed00260e1800900020cec3388eef037a0be405c8ddb1a4a3bec06c8f0708d2551403141c3867619c477781bd05f202e46ed8055116e4b8c3f88825038619dc00641c38ce23bbc0de82f91bb605740528f07069203647798efb25aa0f2477881c307d91dee1108cfa8cef001c6ed46719a3605740528d0502590d56227922885f33c346ed828b1df63c3417c86590ced0be66ed82f900be358217cc01b1bb605740528d0905f20a0c14486771dee3bd477e9375256a08841ab835525b6127c1a6867119f63c04237877b2bf63c0a3bdceff1e1e130c2218f0b0f0e353a17cc01b014a0bdc05b82f90cef376c14182891dee550c77a42f9814a006c17c8f071bb6130478284c51e061eec43887ad098e3c2c23a8d6314c23bdc33b80631bb605746848039006e3c0477a92b5044233ec1af877a8ef30b8c97146bf894611449d8467b89423442339c4c3089a009c7868d43014a4dd479480d91e0e001e77e833b06aa0d3c77780071dfd19c600d8d5b1df6358c78380a50ce223dc78180c31de6))) (q (ReplayFast.packedGroup 6 0x3fc7598a31019a05240a1854d03b6014c8be85bd0f861c8c3a388f510ba5bf41e6436b80be01741b2836b071e0c744159591046a2a4a3e1c9e90ea628346878eb31462017407f81490a9a050c0ed917d0b7a02ac04e820f00be16fc53285b31b6a0d943e1838f0b32427c4eb4db593d21d4c5068d0f1d66017407f8a31028605242a681db22fa36d42de8053019a2694398831f0f060e3c6b0827b105545f602f805d22fa22c445c882910ba0f341e7838f060a0d947b389a52cfa49f611a8a4c9ecf1c8cb5e4eb381fe15c42a14e1f836a07a26dac06100ba387c2a08eac9a1f27a43a98a0d24fa1414227805d003a052c0a48ab503b6343c0b881ff146229d42d48eb31b6a3d9ca9f8900a4fb153493e961f0b5215c4518527d8ae228c412b89d6a03728347fac0612ec51d4ea708753015a02ac52f83c313d2297c030805f01262614510839b20361d3c39a8ff514391d4e3a98a5f00a549d602f8a4ca4df01842a6855d091e137c51852598b6a183280dc05f00ba406a8b6c05f22d9407e8d3901e950316d4540523784025dda66bd81d1a2531c691b8cd70d3231c291bc6930d1a31b2918c6a70d5a0bf470e522d892647a237ac6f5066a1bdc37e94caa44f16e4295521f8e1252a2908c56d299d04862b58120a417189c1108652a3ff0c84414930311be08d430b86529f3f48a480a4f379e6e05dc0ba8f9e9e6f001c0b98f36a3fb01c4a164d378efe0f121afc35f237634da792c06700da3c9285bc71520f3163c25f97c29ed342dc7b4817520f147c60a897469b03032c6c049c781be271a4a6d1f1129a1b8a3e8c7d110c610628d4d1f30a51469e8d485410a6a469a8d4d1a90a7246d2808cff120460f2480851d39e1e149a1bdc37b17b130be2778c2ea3771c5427fc50109fe00ba8d9c03b2845394eaac8a44938f06f44e340f181e2394a8d2c615039618328b3c4df091145563c1860f1bca18327f0c3750e6e3f828a4c04904a5450e27286e4a2731d543ac8c16a243085c1728298a2271204a6b51118c620a7c354510f8b5a041c4055107a63211c4a0651058a0203f27edc0731fb52b2603492fa956f073c12a4aa7956e2a9c56450a18c32090c85051018b92333a874d0e90e8543f62df84ef266e26ac2a4814f03b604740ec50ef8eaa59c286dcc7f0b5a2bb286cd1fb302543460d081ab0b665dba865c06b05ba4b8a7a9c06b00ce3d4a7e6cfcd2ffe555280ec5310a6a4072864cc970d622d1a863c6b10cb543161218e310d1a5b2a861c38b15d942ce3b38571257542ae39d85cd0f0542863468648a13f053c1fc432f865e4e2284ac7270b8249da6b0cd610799424e0f1815110793fbe7c995651fdd20f61c8883d1f254246392962ca11722045f050898da6517a842c7210d221d12815c39520554166143932c926b170449a43f987f20f3282ac4c1093940f63b38855121a0f347d195fc877f1d9c25b83bea0570f3498f93129f9b3f343284fdf848643527eec29324fd3f56015801902353f3e7da8338956b004400e8ab49f9b525c12586569f935ffcb8e4fbb82a25c8c9824fb98e820de2552caa5020e2dca7dacac9020e2fea55bcaa7156d2ad608d8148800b05dc0024aa7956a2a9c56b4fa9a48e286a553c3a3154d3e8e0ed98089f432f9c2d58aba9f270e441bf4ab5872a0e4455a4f8f83c65efa7c6d1f92a4d3e2e5f1855d17cd3dfe1698f7daa9220227b0cc9315de3bbc6404dd39ba6527a7aec2eb05ce44327a1d1eb04ee0c0428e4345868a2b5279fc1732f7d0cdeabd83369e730de44964935872a54ba466c8cd1269303e5fa8c0515863bbc6074f2d81ea074a791cd110b393c7e1d187749e370e8c46c4f0f821e045c017415b835e056a6f2c0d71bc91bfe0d786fe998f00e46634d0783ae341a786c7292d2d3c2e34b92589e130a148634c678416319a77bcef710753c1e2d6948e800b06e40024edd84fe54c2722c4831db939062da8e40909f15ac72244e189c2213a498c37512613c1616392849e0718a48904ca9817632a20d1c31503453c062b892a48ccf05cc33348af86e222ba77fc5b129292a460338a9082df07340b74efd81a651a22bdc7590af5304eb038c128cd71c8c3354efb8b5a597a207c721081d3be62db97fa85771ac415d4ef7ab825d3277ac3872f9927de2d989f69de7169499d4ef1865a5b02777c5ad2cd93b7625b8dac98cb31942e28c629daf1a9c35684c51fa93b2e06794689d8b11fc9e6477b8b261dea761c04d2511056e05e815a9d730a9c7bf4e9d80960ff42164e93839e54321e9c3d30ed10b2e22a82ca8f871c2c74e41c183821dbc3e14e8d89b61b2c22196789cf3571c8c642ff85fe09d2682d57f1a0a20ea698cd3105b139de2e294ec9ce715b48c080be9cdb20dc1a14e6b8b8a391a734c72f220d399e6b586809ccb0c649554e63a62a4132730c3151a625f3272ec7352bbe56dcb0b83011ee9396604180da9c9f12449dd848e9c9313e47ff4e4783c62782722c1170846149a720c5650a4919de2db838929ea19da71fc41b0a45255e4ab87429c4f159c94c4e2181fe5d0a708c5b7278537de1c796589bcb12ec16f4ddb8e3653926e9d31f2f7d19ce1c386728a17142c22f4dd1836a06cc48446d9986a041c56b45d5816e175436c8d9c9b7f513c2cd4db79b6602dc2eb8fdc9b67) (q (ReplayFast.packedGroup 6 0x27200eca4114ca00443b1808706d60dc402f8053019a008400e801f0b7a10e43c185030e460e3c19887470e2a23ac30b80ab0eae046c190857a8157264c52489c309d6356a02fc36b0022299404383710b4228c402f899314921c942ae87472e0e23ac26488292dca246c4b5405f86d6004453285bb03fa014c0438371019a1d8c3b380af0156017c010801d003e1d5c2ed850314ea1c8c3c18747071e0f5419888eb22da3a9438a883f027e185c868903f02360c841be984321d1046e4de897b09d6526a043c01114ca021c52040ad89d6041cb47408786d6014c06685a11462017c39180870e8e23cc45a80ad0ad6046c0ed85f7125a16f41ec878282371c8c3a388eb1122017455a81430b6603fc4eb8eb2815b0dac02f805d0296099c8ae408780c2153421c854300fb1484246401180be004400f808700fa094c59c407d80fa108451d8656813b0dac05780ab00ba0514a6183d72ba9021e03e871b06d6017c51d884a80fb2994055805f14a629d40568087013a0a2c141811b00fa050488e411b80be5dcc6c68a8c813b021c1b5811b07ae0dc404e411b9476021c1b5805f00ba49d41ec8365013b2994043809d14a602b453a8a31089e033402987830b7a1e5204ec36b00be004400f838707ba0f7c5154087815a299453a8a531462113c1b580ab013a017c00e80111a1e046c09f80cd00a628ec19f8925070e614c1ed808714422c945018a7f0751249651d80ad00be249414182891ae21da2492ca651462294c0568d0f06d603340298a3b067e0dc453a844f0f2b0ea43ca8a55134a245e08394628f2b1e544c6964d0486582452747958b5659aa1d4c36b078e253c49f87230e9213ac7b388eb11d2224444d91470a9200d4703433f86d6017c2de8b970f05046e5298a82815b28ec50f83a914a60dac6c28371027e1e5408d80cb00be0cfc51080ad0ed233a4678827919d902b61b580ad0156027400e8011003e0e1cc298924867f0dac030805f00ba50bc1ea8cf519be33b46708cf9037a0bac19f80df0946245c3c94925810e0a846ef897f1249361650f8d0f94a62ad602e801d002257c250fc3a90282287a546d44106d5287e02f8a3b16710ea65328a7514a602ac02e8a8314762ad4738807d143d046e5298a65015e02ac54685e1003a004408d836b03b6017c02e8143019a28ec1d48ced109750bc40443a986d61dac02f83a910120f5436f878087530dac1e3805d1c1638a473781b101be09e475083d51d7a0bac19f945310960ea2546c1db14ca0dac02f805d151a050c06680530f0628ec5cbc3d510112a365298fb09507017400e80111a1d29fe0bc81731fee09fc78e4a5386d607f45208a651476294c21c8a7f027e2a34541805f10112a361b58389207e06aa541c31506d529fe1b5838914fe1da251dc011003e28ec1264a1f943e3a8a53fc05f0022007ca308cff1b2609ec6c24a5386d60e2402f8011003e1da4a308d77172e33ca510c05f1442294c70082791c05294e13d82851f5528ee1b583870022007ca308768945709345264a2180be3e946ff827f1f4d27a62b989e8943329cc04549e986d60174105814a93af461451549d38b5e1da24e6c5b1297926de7ca85650e16388a3cac05f0f2a427472f827b215d26163fc8179132d21de2bc849c8f8715e40ac47538a82400a0d2c1a5227a06821b5c9e9143226141b5875306ea274c1b5875306ea28643e1856b10ee2a0c52a89d70c3213ac39687591c620c849d9487794321f0c2b5857100a60334842872111d623a441f89b7149e2734275875906421e6430b839f10ee52024dbc7210d2226da4f4ca19130a0dac3a9837513d2274e53f8a8d0d2e274a4f4ca1906d61d4c1ba89e90d221a345414a1f80be28ea4f4c72d0ea60dac50f89e9146228641ba805f00ba288454189cd1a92155c47a962521d2217407f814503b60f3c51dc28504f23a12510c75306d60dd452089b7946e26da50fcff50f85274e50c898506d61d4c1ba8a7f151a1c8c3a288eb1fbe274a50cc7c3143229940664a1d87160b4250cc75314320dac1ba8a40943326143a9805f00ba28641c7836f063a1c443298235066620c447a908513a61d643e18e37130a294c391855309d61d1c8ff88ea94331f0c71b898500be28647848a3b210a23ac4149303136d28664f489850f860f2c42b88ed210a294c937904c930b1f0c03095c11242014a3e1c36b0ea60dd4b2287c30126090c50c823513d2017c02e8f090ca6585c3888709143a0dbc34887212dad1f0e1b5875306ea591404987c3143a42144758829260626c23e1c06100be18a4c0047538f86024c3a98a1f0022427c4c28243143248448b0498581261f0c4c28753143e017c84f8809060a27a4b52828d1441427e0498985063e27a4008801f046a094cb3e95f9104e2874419872f04c25dfc1a18a21071e1ccc9d297592e3d42468d39020a037155c7314e3780c215ac71b4fb9863e42426dac61910dd343e08d81448f870dac03083790aea49ec24784df01991d4e7dc836a8c6f18dcaa6436b8f8627a43a98d0f1b6a1c8c21c805d06d6050c07f8eb3ac4a26f21b5c1db1462352447a885d0872017c1e780cd060a0dac4c6927d2c9936d650680ab013a01742b58543029604541074d0f941a29962b8901a8ea71d4c52047c3941a1d4c4f4805d1a1e) (ReplayFast.packedGroup 6 0x34bc2944fcd83ae02da7e4c72328fa18fc3f7440f8b46103a31ac759064218d27ddc5b90e26287c21194989f63169c7dd40ab8b5e02aa26cc5af0c2a183c2e784d89f57169c8f84fa7883634927d2c5ad29493d9e98194f926593cbe82c8d4e8b97172c24c85968dbb09acc00416382c6441236dc6dd0db602da738c3b11ce136de0888db69e3b0ebc05b433789d6041c19b850e84c717142ab82629e1f171480d4f09863e5ba277cc8332e093af675e8c569daf4d3c7d192249d87159c2da860e98bb154c62e4ebd98b22f747858c529d6717246324c5980c23162750c5c113c13a567ee8f7a9c232814b584c1f840a05725ccc2931aa919de1028e8f0cee384236bc6d7016d2dfe5cc8b7f1732307c5e546d58daa569c25e945e9733422c1c888811731024e5348db680c30184b9880928d931b0c3649480810f1ccc36194812d0e075c36190712902021c17d85d080c3018462b496b911e1b0c4418fd7290901866298ea100c225aa52ac9a5164901864bd806092cb1c6cc2d49378e76561c1b88db30bae25fc52a406180c2315a1fcc96b18a5018660c809318a63a84030896b17ba24dc3af8c5103c61b0c1fc85b1129e16f480d43f998a2078c74a8c4f0f6e05441fc4937a3362b62207c557126d01866298ea10126159c0308bdd081e0d6c62a440f86421a24390840f2c5a13a44b24ea1a2f2314a74acc4f18a22f748498b9098d71a446354e938d861b82742d58b0b091b2636480869ce31cec1b88b8c9b0b36143bf40618b6a13e40304e6f9bf605ecac84e63957216ac5ef4e5f8142484a71bc5b92986149427e81a89c4f005c1504961876225845244e0b8ba61e0a701d76f02b938069548e3a87f30e3c1fc41ef829a05240f7812c9bff073c8d741a58b723be471381150ace07fc91386150c1e012c2c881a49bcb1c8c98d4ddf81a202321afcf2f21410046008835e9b6f00448d44daf80223f6a6cec01123f9335e0088cd69b2700448dd44ff802213fa6c2c01122a934ee00891d29a5f00447614d2580223c3a689c0111f99343e00890d899e300448594ced80223b5a63ac0111f9131b60088de498c300447494677802219da5cbc0111b6d2e360088d12964b00446d74ab5802234ba546c0111a491f5e00887d68c5700443154a83802234ea2c0c0110b01240e008890294ff004496f400d80220032426c01110990b7e00882de8f8300443e04a7580222e32532c011292d1446008851094ab004485d4a5380223a5248cc0111231293e00892ce861b00441864a4980226072520c011304928ee008982894630044a494a2b8022457a0fdc01103f5289600890e29443004463a4a1f802247ea508c0112db9283e0089554941b0044ac24a0380224de24f4c0112a41275e008950c9387004491f49c180224dda4dec01128dd26c60089472934b00449b04993802248824c6c01127f525fe0089254927f004491140b7802202da26cc01109b100be008802e927300448f949258d62249249bc5bf1cc52496123910e81270a3404948e7912e2a3a1efc2fb2901024e626893f127224dc1ef90710126249462d8c5312f625ac62b88e70d123bdc62a497b8d866102492c01120e217344419831124924fe1ef893700220e242d986c320e21da438087031b6652043bf86a7303a164c18c8201202648dc71d90190dc907ce1c485b303e61da249bc937127e315c6288eef15b1024e00880b5014602cc049496b8d622cd24a7c6c311061dfc38587090e761664a7e839e927f18dc1ef49398b5a2b620f9c0111f1217343828701169a07ca49bc3df0b6610a45ee8637300a316c2bb8c53126e37143b4838b166a1ac402f84eb2a9924de62d980500be0f54ba483210f2a41aa31bc6c30b9a02741b588830e161cec1cf94fd13d918d631b86350c7e2642492c20b3035239e02f92f0913b090c30c831f2d265722425c5732ec91e56321863f2c3115ee3149816881f1c8419092eb0c86103a1efc3df189a314c62785a509da0d6c62a86190e661b0cb4394810b7a0e3c1ad8c5517ba313c02f872d064215ea2e8c0110ba251ccb1b46c985f608c421c8db8810f5064043839e87bf31346278bdd07be0d6e008957f1076075c36487390c5240547e89141241e10e424e950d2c62605c1ad8019062e239c3b2936b0dc90f7e02f8c5718a613b462a83df1722283c2eac6c30a0710fc28186e08af72354a1d884109260df4149941887bf1c8430c832707bd150e00886c30dc210fc8388d9d0d4e4fec38494808a07004439d87b727f61dfa21cc70b2f8641e4a0f43df8f3223a4b2d43dd870e0faa1edd1cf238615f484143d598c25d5463643a9802213fc44e802e86d716bc2e6870f0e12165c34f809c867f02b438a43318422541a133d2793032046e1c785bd11050336311839e815f15b492f40ad80224e82055c0110b9a3e248aa809d8b9a1dfa049c4990ba9021e317892880fb31340838ad880c317344f689c116f9017e3ac8bdc80bb1cf4226405381b24dd2008c36b00220ddc1b5801100ba27a451880cd01261d4494f8575142226c412b80ff126e07f40a1402189d6528200fc38925c900460088a0c803b1324b83401194ca004400e85b114ea1684043836b06e216cc00f89a514aa02b44a7401f944a59ac49c401d94ca014c04380cd00220074030856b00fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x118c8c650d9838a5fe2859c5a71739424e2d38c849fb71c7c3b94e8d847a5932733ca630855385e41388332499352e73386e0995b0f141f348e7b05a041c473882e9633035c6ce4a118d66598cbae498795163112490cc07163118ae315867e8fdf081c5084011a12600422c0c64f0e7616d470585670b0109c6aa482708f6f012402681aa8da31884adb83fb2de1140e00d85028c9f0edc36887b680a7107c0294163824e04340b144e18b6e494a1e8c4ff0b2d0d3e3848d4a84e309c417982d084db0f443b440538c42109c1364011869e014c00887ef0036193c68996730056135c490434f80a600443f7864f09be006c6899673151a3a341a7812b09be13842b881d72166123a327c05300221fbc26f939b130e5f7c61b86230ae2193a61bc4df1229261e02980110fde137c7328987016630da4c3d347003602dc0fc94872f724abc24e85af19591fbe008805300361fbc2da86251706261cbff8ced92723494c114cad8b9e18425c1c015084e2e0c86c4c7d8b4e321a4c3c0530fde261c8744b838c4a1c6400d86510e1e1c247ed49878c4a1cf4ab796170c42261a3f7d0e900a655bc31090fd07f61b0470b467989ca1374a18464f8036393c24780a319d9189eaa486788023189c00880530c9e1084b7c464fa2c2189c8a080530022506c212840d0c46006c3278d132496546c9a5829d17060d8437386c503f5193eb5a915f0c9e1d1c4758891105208d49a486a90d661fbc92497a28fdf193c3f782631959193e327869118f9193e3488c8e8c4f0044029864f084215ac313464fa282193c8afc5530aae32b2327d15f00a64584327823522825ad43a388f3116a23ac414840d2cd245b465697a304c6171435985f50d521324a8d86e6a2db60fc3a35161a90e014a8afd41b00a532b63488caca2bb136c8aac9030dc145261b883af02520d92658c557196130c62ab85531861450602980112ade006c546873d0e32188421291412ffe364c4e5514180a60044b0b956f084a44169a48fd095e3154c57850fd8ca24fc432950edae564a5269dd3b705a9189e312801b0ca21c3c3138d3a80230044874c69b21c71a4462a50d98036195c329842714c942be2df8cd298db610448d8c6d0ce50d362e2981884d7189c69240118e82014c03f956f2c2e0144310873d0036004431296f104d609b2008c0510c421cf438c801b2a0610aca59857707f656dca44921b00220d340a44e0b8e760ee47054c07a93e23d442e88eb107e0e546a78c07265931f62d48c7ca127006c2ea4fa78ad6530c7d394daa0b3106c510501989fe167a676c9fd19d93f263488cc094031a445004fb58d22310a61bc4df04163cbc61b9459098e424a7a3c0150115374e34b8dd29e5f082cbad4e6187125a7a029c05318d71a5c6354e59a20232f26e9c69119b131ae3488c9493eb1a5c34d8c6a846308c4355405380a61cf44fa4ca189ce212406c83e8986f006c4bf86e8981f508471d4bfd89f216c479180ed0b3927d67e886c1123a6104806493f8ece3c8a36bc09f2e211b56754828921e11b2e1c38e608cfb0ee41db83608c6b27d429485b10bb10f0638d84f90e29014e36086e10e7a569480c80530ad61cf423f94db13950d3e00d89c10dd109b638d893914e9014e00d901921d209b41a780531dee006c0eb83610c6a028c49f40538d8240641a7801b00a6028c05984db127d014e370883b20320d3c26f86d7003643a413686350396075402985bd0e7a18a433e848320b20f0231ac5e10bc602dc2b8820909b10d8626d84e3016d0d3e31a90192afe0d3c27086c121b21b9a1a7d0e90c6a0d841a7826d203255fc39e97950c521b0433e8483029519c6c1e890c8c6b55fc80c863509c243a4135826d0d961c8c39e801b0e8e23ac4488ca10c521b547e886c10cfa0a843738435060a270461b966917fa438c3388a8f0eb23ed25fed6690e8e23d442e874124821d543a084eb1f923d1c60785c5265a30fa338c7230e8e23ac44890af0ce22ff4924947d03c618fc5864c37825230da650c73d13952ff69a290ae83f707ec05b89c11cb118d680c84df09b643a4136801b09c602dc094833b0d9613245fe8c372cd255fc391874711d623cc44888b5194242bc8718671151e13ac2fd81e31f6a18d45864ca1a0321c8c36584df0e8e23cc45a84db21d209b400d84e3016e04a419d873d09922ff461b96690c521b0480a867d00a6120c23f90ed22f60d3438a859503b2076c2fd93190c7e30fc6e98c04986f0584bd24bfdaafe06b4391874711d623a447988a5113622d45fe867121fa322a5fec7230e821d1c47a885d11d2226c47588912d36328488285c90b8a2ff47978c3699431c8c3a388e923f23284b79826309d62ff431a8cbca20b490454784eb249213cc2a38549024648cc16546cb8dae137c270c4e10d961b82874c73d123943661c787230dae1d1c47a885d060a4364b428c46a1c71a5c65b50d9879642ba650cca12c0d1b5e3a092410d2e5952270c01b09be15c427086e114b21b5a1e0c435078213a47a350bbab2e122a859c79b250d42be34b8c44a13f263437050938bfa1b82845c3fb2ddd420e2f081d10b3941ae55c81e317bd41661a6814aa07f0b448a482d480a71b8400d86e300a640be02297dea0331a5c34d8c52a02740bc2924ff58e3e168c2e097069fb7) (ReplayFast.packedGroup 6 0x512377c1070dde4d543a14cad870e0c5477a81a3053a51a477e8ecb013e552c6565321a5825b92759c1f91d654c7e1c78f7aa62f2dfc21d876ca62b074405b530b83ee082448152ff829a05240e3812ca56f157c3424e878d622c52530cbe917424c4c475883f228a40141498fd119290a26530828904fa3a1a3c3c6c11fa21e1c80a511d850644725f9c29f17e5255e39189568c5f18bc36192b728314bee25d84b90f094be69cb8144981330242a78bf8967b16a459e43b3876660ca97bc725064e55a2600c26118014bce050830f05f64582976caed0b4e3222973cb530a9e2d7a972c23f245d3d2eb298cb48e231c443868f4b053a0e7a4b5c96b0d860ecc1da92a786c2521266bcaa9254e2de23f7cb8d076a36cc3f78cd6a417482c139422d84e62814116839ea5bf1b0ca0c86a70e120f7a96dc0d909cd4b4e87f8b24a59f04b40a252bb8eae1d64591527f8282261290dcb070a9e2bda85bc3b502cd36de6db921a8ba71b4c93f957f2e4e0a742e94d059a0a3c0a844c7390c5255fc85b908897b32b1c5ec81e318110f7e1ef8f4aa52b0c0c95d44d98ae24a5426c52ad8e121c2c95692ba87ab494c1ea4f4b8d863d2ca4052c98e1e18bc2168528a4df0a7c9374f9b8a861b247cd8709073d174e2e983baa58f5dbc95481d10f093d7e21189cc8d571aa4355862f09393d2ea02877e9be73d7c6f9827f1e954b1648186a8a57f2dec64c52bbac82601c2cc52b7925212743c280b31a29136605b81f709b14ab618182fb0d514a6eabc929aa54f437c5db4f9b8d8610fc37097e3181700b466646c98d861b243bf4517864e0e447cd44459816145c22252a58d622d02951d6bb17f933263aa875719914a6e05683c0969b2d3405b51cbaa3a3fb43704e6da9ae472c0168e6c81fb059407e52958ae21d9c95143bf877e112a944d5e11d214a1e94383a307362f32943cb71072a2e02942c4ff0b3144d6330865f2269102e38587090815302e6058c4107222f02736c62f238d1dce39587731cda243a93ec7552e1d49d663d86b1167949bea9e82d0a4a749bc93a8cb4979f494c65385a715ed200e4018bcf072a0e6c5b94963aaa6258a93ac413192d49be2098c7ea4ab1c3c40b8938a3c3240c87451cb888e56a4a6b80b50461471ebbe86a69e4700ac2d8849b1e4546f63ab875917fd331699a8cc4a32f5bfc2cc5157999a483c2434fd98eb230427c0d3b511ad3b362098b3c9d93104c63c4ec7813e0f12238cecd1d9211dc23584711d8d396ebdb91bd232e396a002d175211e455c8db8fd9000a3e024c2c98504553b9ea6b95a9295d3b8e25784a51d9d3b367648ecd08da11947714ecd9d9a11cc8e34edfa1a20f9a764cec91dbe119c2348ee69dbf3b7c23791e09c231b0480a8e111fa145ce360857aa2970a2c1419173263a452a8e2c061270d31b66369600a327464c73d51958b6a48e2745ce8b0cc2198c8ca4e8ba24e197c89949d593aa3a0432f8e8aa327449c22e912aa2d317bc71450e98d521aac03a80ac9a975bbc6a54ec9a396471423a8ec89d6708345184c6d9e4231b24eac66113a931967598c650b7e31a275bc0350066001a0f6c0c303d9396e8de8e5a9d5743a475b4e799cf23aac8b48eb09d6f3adc8cc845d2325494e2d685a516013aaeaff84511d55490605a92eca47f16ccb0440ab8e7602aa91bcc870b46323a8b3c5b509be25cc8b391a5254d48ce2a98c7aa44f2f942d38abaa4471cec04e4f3faf923cfc98252218abe27228ead761173519163a288eb11da22f432246f98df2144a16bc07300de0b5a0fdc36103f528be51789c123aa02da90dccbd0b4e2c0a909c55718f131762779692985f156462e4ab7956e1c522fac4eb185d11e647988b511e221d42fa853b08f146ce121967c94cb04640888a64a1670c845b84fa7a1662aa2796c449080a148a32ec0bb0cb931c61c3923693eb27d46384f25818246ca75cc0bb1d7123be37588ee834f08840d341eb819607aa55bc70d156d351eabc8fa682d7073c0b5484b8b6e212a4f8c0691e490d761ae8f2c8ef31ca43bc40e981d227c25f9cbf30d51250e3aa89428013073c0044d2381ce351a43fc4c710fd197601f865c91df1d6c4774b7d8192348a052c1b50149069e00b81a68eef1ddc5be41eb836a07aa8fec7592ab9294e8238a5295e3155c57851fbad8e32328f9c38f2b212ade3898ab713d947c61cd917e9b6f168c2d58afc9707006c21085b90c4a2e0c6db802e9c7708142db945d01da38ea438c1150b7221c28c2c9391ffd3bce8c294c727463bca849d09315d12eae2ab85531755474e0838a8ea39f0534075814aa38726343bf5037884601342954ff783ea223a71fc56b0a4a15ac71f8d249f0f240475f4e598b8a39620afc15f024a5e9269dd3032cfa2de2658c3871a76068a56fc55319611db63b68ade81b7138c103831901b527467c38ff713a240da8ddd6a118f545ee8bd8c7a8f7f17243df51afaea232327dac6971f69280634b8741140107be08a856b1ffe13f40f751a9985a0e445f74a83973e16a45cd42018142027c0518201078a2a0a8d3caa90b562e7a8c6caef0b5a32028becc210b5a2b2a8bdc5ad15d1070625981c0a2db082c54051619a760b428afc0cf05a92ff65fe94c2a2830544a9c4ab78b9a2adc3c150fd81a60b52874d7851d62)) (q (ReplayFast.packedGroup 6 0x1c8c6a4901b2c5a23ac0b990068477004400f8acb15ce2bbc39d86c329021dfc0f0c38f0b7a1d7c39185570f3a4a44b834105871a2dec39d8e8e820307740558b4d003e2adc008931311ea217447588a5107e20a408081e11e7e309486f8c228203004498988eb1052040447a885d11d247e441f871f0ebe078479f929726063fcc4f38c2501fe041431d86430476530cc23854d0ad630644bb8f0d0b8a13c423c83a520361e3c6c041e18ebe2f347878be683bb02ac0ee9179169a004400f81e10e461d1447588e9105212b42e88bee895b141c98241e1871a376a0eecb4d002231ac0558ab70ebe2d34008931311ea217447491f90b6a0cec00f94870a16159c7a389bb03ba15645ee8a8103b64c2cb1f86e283bb4c4c4758829020216d447a885d11d247e42b38f47137222943ae81db03c20774540860f254616f45f29443121215fc27782ef095a1e4c4ab475d8b6a4c4c47a885d11d247e42b38f470e3e4d14182875d01fe553a3aec5670b6a4454c11852b17ca1c3cbe996f30d661a9a285d31311d620a4474871f179a4a5c283d30301fe18ecc2384e9304502ae28380ab2cd22d34008801f0a163d8439d86c30efe16f43ae8c2118f2078c80d475d8aa61bba322c1e323e65202285c01115ce2aec5178ae28a0f02ac5a68011003e4c4c47a885d11d620fc4148ab726c63cfc5f18eef17cd02ae5a68011003e19148be8507231a142c2d385ad18ee2f8c85580ab071e1534737450b8ebe004455d8ae31c9a488c05586d30a9a2bac2858dfa8a0f4c4c47a885d11d620fc41485070b5a3cfc5f14507a62623a48fc871f0eba2aec5718321252e2e6428387988c8b2d34a4393650022239c322893d207a041c5f187591bc924f655d8ae30eb240f428492f091cf1ac449e88e716d2174639d8e0b0d8641c42e848e7963e239c93a493d927a2bbc54d873b1c164d2a9a8c1070672190c9a85365969a004498988f510ba23ac41f8829281a007c55b936326ca3cfc44888292cae2f8a9b2d31311ea2174475883f1052190c79f95cf17c54d8e610963517992ade7858aba86d71c6c27c836b156d29d63148a74973358cc1ca8b98a6971b0c2e8c64f0ba21dfa747c71b215a1b225a6c69726963a3c5a6535b91d6422641491b2969b007c3a083790d2e090c8bc8d77169a1c463888b7121120c8468d8ba2a6ab15e4907534b8d2e4d2c7478ba6a6971a5c98988eb105246cc7858b70a6830a4cbce462f8c5e0e7a990cb9f17022aa4787c1e31e1d099e2ab82668ddb2aa40838b9a8c8b191437686eb2ae14b865d38c2d15de2fbc392831f07224d0440281732c594a063878598a43f02c417d92c4a2830c7c78b834701fe4b823cfc4130f3d40f6af686eb0dee58b2791c4f91e453e6e90f874c9daf1d5476b4ef5872a40f2074c05701d13b361c28c5a9d0b169c74241c185de0702694c0cb1a5119ee1f8867a856b1d7c15a4cb1862a32c2473c5ad11cd0cde2d683368753166c1d44e778e5239da22fcecd08bd38060418e00803f007c1dac543087e1b0c18a831106321b8453f83b50f02220c38085d71f353ace00d86c31dee59cc4fa4e8f848651e266bd3031f151b3e79098410d9e3acc4478a4909ca246a5a6d34b26423a1a530d0711ded007e530801f00220c540d18a0510110ebe9ad984101131b044fa401f811229841c38b4d003e0ebc656871b288932b66498bef190228be121977a875f007c0448b4d14c2068c1498f6118be2bbc5f78c8b0486450200fca61195a5db43818205070e0c540d1888f003e22cc14e83af145d32b60448a61232a2da68c68aef17de239c6404b4d81124d522e5ce8f0b6e172c5a6408994c2022418a81fd25010226044931311d620a45308f0b18da46cc1b88b7081134d8c98988eb114a20fca438a611dea068c149829d18da0dc40448b69195a4d944e68cd7200a2fa29b2cb6926ca3bbc561900515514d965fa900517594d8e530831504164a06447838f250223fa9abcdd31d8f1b04c2040898112500c763888ea32b1c6c8ca4c1f81423b1c1f3401faeda16dc1c3801f183e0b4417d9301078a522c9ab5361a14e5a047fa535b862a4e6a97ec3150fa530161b88c6c94530e1c18a8a2896d32ef48028c0494c3521c5b48a61257e45e2530cb6914c2004485e8f0b163d2da6a438b69193145ce914917296d3521c5308b43290e004498988eb10525e0c5f44a61a90e2da4530865b0d2e4bf45d08c8d0aae3a3297ecc371c21298653092fd26b54c8639292c0a5fb1a1c5a44c6baa8250325b4cb69290e31aa5b4d703290e298495f932104864bf43438b68a6432f149908b66a6b729849aad4871931459ea6d916694c3298498988eb10524d2c8bc4a61a90e29829a7c1fd02b91fee3fd8906a69b55048d7534ba3663a1a764cec91919166e03880750b354cee6ef8e7f0dd14ce664286b1167d4a969528c8c8f3f157c3cf523f871648fa1e8ca2507a14cd62ab8c8ea6631c6438a826b0a49484e31186ad17a614727d1c55324253d1eafe8fa32f7d39862759846887310e435347d387120dc43e94a658e1e299480b4e3b86e219ca634c5570ab231a20d4c5b9002a04640d44e018b7239825c6cf471719303e10285b70712303a5c6c2050b6e38ec7004a2986e228a21d8c3b10e762e32994cb8116e258cc5d35327821a) (q (ReplayFast.packedGroup 6 0x10c47c843d0fa10d7e1af8e309bcb1a3430c866c9b0318a435482bf049d233e47588e9114a47e41d3469da172118c00894870c4618cc6c090b1119e1a7414186591472428a467d0b908c6521c46787ad27f232a47984db38cc639526c0c28b2171346e250890a99db114414b4cd390be351251ac06b1469331601c806326ba030c8544cad9cb23312635d01d21210b4e5028f2905a531a68c08526988f5cac0b394490b3d31064c28aa6986b0284a074c0f80aa016c7564bf38b66465a5cfc01111fd2e66a4e933305a92e4e2d6902894cb10845328650971b3cdc8208f372aa23e425bdd15f22c10436086820e96d316d42b38ced1272107c2914b4d8b5a474a59ecfd5275d2b9e11e833693033994a438623147210dc8a4826b86c24552090d4a902421894135458f8b1e176a368c73d2ade585c368805113012b8e28f814a9597546496240d781ae050a55bc72729dd2aa627c871b2d4e5b9a54dc4f929b6404c20f8a1f266128e6110862693c32c340838cb691ab137c4f048c3918619322e3c3210e5216ac3aa815109de4c4486f86b3114e22ac46a88470c2e171a2d1c5ab0b46056251bcb53020e2a824f0c9e1150128be39e8fd1201a24721d8c387076128462e287290eaa2684a3b922484bb334c0f18b0e843f097410f4a018232108c80b457b8c5248c4907857a93cf04647af49e1964a25ca4eec755250519c63388f0c932313ac39689908ab7156c393843b0b8a40a24bdcb3d1681255e39d86c8927b05cc99b4919a2e64052484d6f91c923ffc211870f17e624e20d4c0850351239e48192a68cf3139490f867891bb416448c47c18ad6045471b47939c2227d21efc70b0e1e0f7a1d7c37925fd0ea634a868685bf16ccbba83a884030b7c3a0863304020ebc321420185be006c1b586330c860ed48cd984104021acc360890303e2223c1c78a01188e4d5a3aec6b304c51c467858f8a8ddb00b4ad046d9a60a388454446cf981e2e3495442df8c660b7c33ec97b0c5d0b7e1b586330cfa007c3178f132ad60c5462f934f1c024904bb7984105be21c233ec63306d60e243218f3d062a007c9a7838f0cfa08048b286cf0d6623fc65646cf9e260e2418a94852222136c129903f010a01345068ede8cfb3c4c1c48f3d062a16dc1028a730f6e1c1438194610d9622cc0169111053e020c3638ab50b961272321c6330c5f093c00f43df87be0e7a2e9c6b125c914ae20686488a173d343348f768a0f46ac334913a89e347745028f02895b310461a86d9228d103e12392ba874f429c1d3955a86d718cc1b543b988264ada1d2c56322cd0dae0558235081e0e941dc801b0d1212b4b3e88272c9a0c7c2788ef70a0e142c2d5836b1fa21b0486382bf0dc5142e6128c93073608ea283c55715cd13c60558235266a5932256d1a717464c8477b8ba6877302ac11a9479015608d43438b9f15522e0458a8eef17361c6c1dc8ba31fa20a4c3888b712c664b82207c697081e10e63928f090155103e1d280ab173e2aa42078fd1202a1b041278f05290a3bbc3658b9b00325a9c666440f846a2e8c39090b325d50e9634b83a5015608d4a3c80ab046a2774743840f17463f442e982932651103e0558235077342cc68d43a581560e947e890150d82093c7828387062a1b3ca42829d0d96450c53f801903f2333444785af13a6173c980966e874b02ac11a89dd015608d4a3c80ab046a2e8c743965b232a23ac376960c86d708d437889dd00363f4477b822306d631a456f8d470f0d0dae80a86f10a9a1d5487788dd0ec22304418833306721bec07f864b081a2e4c5d594c32b56455a08dc6c32ce502ae00f94870156309c574836b191a078cb55811b00220e9464c8557203656442de8df6874b046c008801f290e02ac6138ae906d632340f1902b17d1046ea4380ab003e309c574836b191a2e841d28c9903c65aac2ab901b0236515a1d2ceef18f6078cb098e472c8603fc2e0854d298632121b5c0ab290e0e948bd909307720dac05594870772004400f8c2708722ba21dcc0ab290e0e94849801f184e0ee45d043a5874a521c055840f193200445748a390b0231ec91986ee874b103ca4380ab15d22e8464c8fa518f61d047598fb901fe608c88a86c30749103e00f94870156309c574840f1742004421cd31303ba2fa2207c40f073603fc0838c7b222a32142e4974702e62782207cf17104e20a48fc8855142258f21b5cc990e760daa1dcc3b90c6e32621dcd4870156424c8bd831f0736445407f94a31e2e08ec41343a58e1e10e21adcd41158508ee8fc88330ef107864bb8bbc83bb23ac47a8829107e217479f4105884614aa080c7551fb102ae8bc8101003e07740558b4d020a08ec0f085b1074a1cec1dc840f0e76193c1ad94810c5e0e3c1498f7b108220fc47688552cb649e4647440f97ce0d6ca408beb071e52fcb2d43b9979a308c1ad948102a230a41c78a8924c6596a1d2cc2d1926322c0f1840e83c31d7c055871b169a007c1d284ad03c21cec32790710d861da4a40862f0efe0ee4160923d0f8107865a6873b003e02ac00881e12af21cec00894870c9e1b0ca408db3071e0ee44e080b70dca034c33e82d325460a4c2a68e9883c32f9c361948103c2253a256cbef169a004423cc723146d0e960088c25185a2f3439d83210d8652043bf838f0b7a) (ReplayFast.packedGroup 6 0x1e9417c8e4f02723da2115ca1b089e10347f18143028a1d2c2a69113219a079c7998b8d1bc227444d78eb705d6128c95e41e783ce08ac5778395068b2af43388ac084572b3456b8671159d079e0f38ad515ae25dc56741e78796214c5758f8d15dd04ae00286e0825341e42c49487000a294c38c86e12c121a7c16486a31fa2550c09481d5025650bc1b2841d0e2a1cfcb90821882571624a438005268e582416492cb025312fc03c8a530bc101e600286e10d3e294c26086512b4601e4a6880750e3233c44e940798dc213049a386e900ea01e406a8b251b3a0e7203cc6e90ca601d446a86e10e32274c16485af098218442e7807912fe01fc1c64005896a188ca0d84ad2b46001426f85af09ca38cc21b839d21b229fa002d41b290e12d4ad184ad0c4601d41ab81e702521cf4002884d025603ac076843706c2076409d894d06c90596b858c7e82571c2c3118a8d02560d84bf48164825704ac07e416589c60594c07812b12061b8a0b2c4e30c46506ca43805102ca0d8448192c52ace4d22002c1e7096a506cad18357290e12b427181290e1601d431194a9090a00a411082230a3a4b1436f836914360d6471a807514a612b41ab941b290e12d4ad184e31be6079c31181290e7a1cdc3858223258a0da4110851d0dbe52a40148a1b068a12141158997186605dc1d7800520de0a0482b43afa83611fc29889b0868b521ca0d8623295200a450d82230a3a1b7c110848508fe38044d88c330a62188ca54941b081a00140088ac7162226041a2435986b224b2094d41b290e014438c80750c462a3427187151b26088411190d702524b120f3c075096a188ca43941b2b460ff402888af0ee20d5c242925f09c652a423f844f095a1c640f393f301d604c4058802f18ea34bc50d82210b1608a449641e7a836521c02886230e320ebc6d88d9304460f1ca7f941b290e37cc3118fd10a3a4b1436386df035a071c50a87f903ce26c42988c3283cf2a4448f8a870456265c4d88c33017a00ec02d84af03ce61c43f88b7d1d450ebe6d887190e2a03dc1d74db1844a36c23b8c35728361214457925f290e12b425a95a309c637cc31194a900a201d438c8e0b09fe364c3b885991c6e521c3b3851d0dbe0b5420e4e378d463886a8d86e29c17506ca438e0b0c4601d438c922b0446165496281d9029207d41bc4e0b80a20ff431180750e3258ec0178d2f1436088c2ca97a525893806a4382210446304c36f851c9be70144a2693b704920b7a48fcebf236e0a2c8b148af86ae138c31194a92836121423f948700a212d4ad184ad14a601d438588af123e00a411182490a3a4b1404586c70dbe0da450d8df3038a07340a24df38e160da403a85990ece31044d88c330a6215040028e2b0516403a620d38f07ce310248fc47f123e121425a95a300ea21346f9843706c204947004c419882304a700c1d9301e1cfc09d92169be7059421b8360915f4ad411090491e850d5ea0d9487096a568c25686230e3238cc61a884909f20e743b888af0442213407680f31eea0d5c0a148afa90e12b425a941b2b46188c71988af0e3213e41ce87710e6e294c03f84e701b2034c2d888492e5637ccb048737073a24b41ac87f9036a16c44968371132e1fe419d877729be0e3493f822b0546430c01d9465002240448b849858ff22614115899700764f849004df3896a12b427380d9186522bea0d83fd096a1c6431194872b4638cc27c84ad073a1dc491a891f09ce0364529873f115e30ce7528ee9229e09fc8bb48af8ada0e74a7f88af136326c46198ed505023a02619c28b22dd26c68b58e9f0506446a457c5310a82400c715827f201d1dc638a922b01f22132256c0750c4612b45299449086e26c2256c4b52836568c2c9948700a208d46f3840d0c4641e42de8a5300ea1c6405881cb03aa173cb9584852952380437186b30d82582489e84ad142a1dc44578c132e42200c2a784449827447c609828b05064462609ce9b050239f2457c8af03420e2407f913717b3200c22285a9279122be6f9844f2cd25c840a2838d01fe0a8c4578f6d2792200a457caa71f0d1dc639f922b109a58ec0a244adac1252a40588719151a1c5438e8737095a22bca9d8235071a068407f8bd92c5244dc00891532f161dc4a748c3297b3382c19c882723f2304c64f44ad8e322a3438a87372c1252a411a8c750492223c91f894d01fa59a407f8bd90ff2382c8618339104e20bc8fc8897182612b40f18cd49c170044a218ade97b358a489b80110ff22f64bc58345872a0d146194e01a836521c02886230e321b7c3b486a9049b0b14b13824c94a7220c36184bf28361b8437195a30bae294a6fdc88f070e2dea48cc0cb09a918d602d806d09524b8a2bdc243047a2cba203c23d169d044627c8a0111ba00bc16f8481022218d21e0cdfb0e7a1b0480a871b0782101c24d919b0af50f0639e8629102e24647dd83c1129d24668cd873d123137ee7088e490f0d37de7578eb50afa38e24a7c9cb0e7a1e1a3e8c471287e396a148c2230542546c14845f78d8641c42a1843f1d26036425a85f70fa20e7c38491c329011f461788a030bae253c2d99519015517de2a18e93096a10fc3618ccd0d5600b4bf145478df64d046aa443d89d61c9c2d485c50a9e3c343389307121a243c4888891113e22d48a385470bee)))) (q (q (ReplayFast.packedGroup 6 0x44bc4e3912b094a119444288890f52260488b80d1157b27447a2488588ca271c89580b9099d000602a8889110a1ea4052800100c5119e02a8e7a88cb271c89580a3089e119c896846508b244949e3912695673eb4185912888cf271c89580a3156644c4233946b22492ace4e39192955f118c8984a8788de44c2541c47722610c2e0b8817520a203b41854a7993b60a9c351910c94b306d40d9912f1a0e448a51ac54102663fea50ad531222d27466548e7a938f03644d8d11713033b7473d48bf910a37f2457cd350ed1213645f8f34904b08f48d1431b863620948a9823d13622a0c0088980904b0c6c11e831b104a22bc18489b115061cdc4268f6728aa520c53c49b186362094457830927aa21324c0c31b0e821a1c4d891af11d6521c414823526062132412c825063659a42d097c5235e25ee100891f80221a1a406c80d1e6920962d0966907124f048a9431b904a25ec2d096690866454c48f8011136223ac414884d06364c0a48fd6690b420804be291ae904b2134412891f1362260447549b1a2a63e8c3a449819052454c9818235290e4d3248fd153115e00445418697235e521c11a884d2cfa4f541c8882705023be247cc0112c55236639b978e915f5fb4612484d97ce16a45f1482592f659a4407c5a108651ffe2a896028fb316d484646f9a426506a34ec7590ec2211c8fe8235240e3dec339c30505262872270c8970df10f8638c84e085230a447e843c381864b32104c60d041216dc1e180ab0c26506cab5930a8413184c30685b7078602ac104925900a210ac013930a8787082434e86730c260f0c37483e1242d19ce9d48f8108e10f0e9d48613268e497c90b91e5026a1cdc8e58a59078619ca3b8cab3020e2ec234ec613148a4c2a339cb7f090f31ac80f42098c260824105869d0c2618342db84871d962964339876705ae0b6496889c0890f184c52c860d0b6e19cc3b38487041213143b882d7138202dc17e8b7a8ee30824105869da82a4e6a339c60d0b5e12445e98613041612449cd805105ee4ff4930461187e21bccba5807a8b9f12e47e6458980d6504228ac5790bb112be1488652895b093c6c4843d848608f45b2441d846a521a1d7d48d1e0d0e360eb89d686cb1d848f7931a86b31cac1a1979911b10d5e31087352de23dd405a8301246a577a147c2612dca0c24147426584ca35021a2c89110523e7419bc5ad26a10cbe3489478863708d400f40f181e219ca175c3a31cd10a6e475823521a908ae00890bc845314c42a09030825715b49d441299c1a4824306410390ba20c44238f3e81fb4c0c5f040f186f2081c447405d80ea0014b17805d093a028c059915480bb001437497e701e201742c680050e3203f4081891b1f5e50bca208d9128b6050a081c0fd01e2550c9fc805d0b1a165403c8a5319d658bc00280750e320a6cbba83692a360b9c20e972f0c46506cbf497dd0d524b1438a8051144a498435987690172563c09581030e7e15d4727410384221c6438a871d089e08d4319833b0e6e27f408181290f4a1eb440787cf0ffe22341148c7f193e326c21e8c9084530cec22780110e8a23ac4148339260608ac11442e784960924017429b81e201742c6871905360b243b4429b81e20174bef946d02cd08ae06f822b11f2048c0de90be845308a4175890720164084173829a85d740b480490271b664002114cff11fce3fa46d98fea820708a408182eb1c5a45a470a42eb85d63b047698ee11d2e128c4e342eb9dc608ac3ec8825111a0bac74189071c950bae2a08f53237e3aea114cdf91c1e1504704410384522224442882502064334771822b1c2a386c70c81b5146908ae06f90ea845308a477184d51c52150476742299da63b8425184d48257506c2278e4f222604e4a7f8c0f025604a43d6888d045208ac483869d216908ae8978283234108a68958283233104ae7288ea91d6a37ac7588f5d00ce34a2094ceb700c503f6078805d0b1a165452980050e3203f4370869f0ca252a40948faf285e5104a2d8ae3028504a6164838d017e01fa07ec05d0b1a5822078c0050ca61a7c370405d8c46194c311865100f2001452980750e3201743b386e1025213041ce859929a21c2c3898501122a14544fe80f121ae312409c848e81e31b84359934705921d9c9fc8235081a03f407880b712fe0354247838d0a9a068407f8bd881e31c2c9fc840d013e5f7c114942f288203c43a78b6103b204ac5578ac107462c22095d66902562bba0eccaf1243504ae1a283a30ce22aaa07ec7130e16145407e97df285e079a07ec97f24f60de40f3405d800a294c03a8719025613043b48129215a162c48a94d100ba25fc07e972103ea1cfc0ec8db10e29079e7549123050645fa07ec91513010176002812b09822454aa190ad29a21c643b4858b2ba604a432893f914a601d402e82a318ea2704092823503b203f40f38aa7065e04f472741e7889e4eec24781411d5224047b140fd83b203f49dd848f028204f47de40fd83b24eec247854d028204f41b280fd10060c7419b405d800a04acb1784c1122a550c85694d10e321da42c595d300f259a409482f70d664fe4328951b15220c14529831b24c25f7c05c946d00a2103403a8719005e286c915822b05d604b402e8737091e15340f342eb9e662e346f089d11d6e0bac02a844f00c6) (q (ReplayFast.packedGroup 6 0x119217cd4031e890a5e6548f45125a09569fc8b38833b19bc0ce819f827a428a0cec19d001219bc1178fd502663fec0cf93d70886449a0cfce7b04aa449489582f9224a44ac9ae87ad111a030c14b912724521b4a0cece7b0ea209548928171033e44ac0ce8ed91e89067e3a88e7b01861fc40cec19d033e4f023f8c255224a39ec01c817100123d1403d87b30f5232a49e690e08f731ea49a991308ea319bc11785768e270c7c70b8f168cdf44b41178c5b04aa449490a866f0a3244ac2ec85791cf64d743d2885f1a8a44a425f93252bc21782337d12f225a135c29893a9224e112c3a880b30e6e3a4226bc12f0a6a3fea12ac255224e135c896866f0a6244ba337c4d7045e44b462d8255224e14e47fd812f12464a2228cd2150972512499295e089af08bc0998ffb0aee09548938541043244ba221d1df309110062308e7a84ab08bc02793c4845f095489684430802449c26b8ffb045e0fec20bc53527ba44ba117ce7b045e44ac12a912d08861004893912529b6105c281d35d0f5a223468d835c89af0954896822f2256135c2398e7a89af0954896822f2256110c20091270a0644bc2f581152452135a281d3df29b648ea26bd129225e3bfc63196210f99100612a912d045e44ac22c844301fe14c429c852d225e3fec08b8115025e07549f990a30be6285c56e84d729b6140c2f084bf098e1002281c5b100c21cec54d44d798c63ec45ef444384aa08bc2478255045e124408a9131089e0954117912b00121464290841b28d23d1473d80c119521eb4446844309ae119697a9132888739ec019801b1c7e44b40048d8d08863bc42328d0d225d119694481cb264a02dc1d9820e882f17cc2f590a3248644ba1aed22922510be62348e7a84ab15ac28f9125045e44ac2828255224e48a473d912908d200e49ae83f12921095628f9125045e44ac282845107de39ec01c949126b908be004822f279a477c893912f146a44bc8938531225908be117912504aa44a41f885050012113c08a94031e8a00fc20b88670f5a274212ac009096a139cc2e8009096a139c117854d29b6483c2a6848c845f002428f8ec5225a449c898801b001214e42988ffb225e07549f994491206140a0f5c6df222d03d66b5912681df270c37340b9826e3fea01ec4a7094a44cc515912e80132214004912f1362428c0da89c7225617bc25284650172133c44587f703d203bc7d689b1214600f404f817102ea2852077c9c72256002489789b1214617bc2528465017200ec0bc87b900f500f601e80f520a207ac7a2817502ee428c7d680d501de013452640ef8cde00f407a905103d63d140bb8fad01de00241ce93bc83d7002433780f5073a414401e8171019e428c0b98fad01de2b8207ac03d02e219bc04f8254807b03d47a2803d2146035488b8e7b08ca2b8c480403d801244bc0da89c7225617bc05c803d03d103d64e3912b001244bc252866f08ca02e406880cf1cf6445c85180550bde03d41ae912307d20f2417081eb0fe2279417c945913f103d64e3912b001244bc06790a30bde02e47fd8d2b007b1fd43d48ad6801319bc23289c7225602e401e90a3065a00248928e7b198a00e43d287a70f561f6c3d887f70e264144117924530e207a47a285e501a248f488b85790792056489180e701e908be11788848e2700248928465138e00f473d8cc50f4a217c389866f2256027c07c816923822baa117c009224a11944e3803d1cf633143d2885f0e26428c337912b013e05d41179051225203e40b485791a891c4e0b88009224a271c8958e7b1db22212004c0091cf50cb60d981b1224603d61ae8ffa801300f407a8009029508be0bc8ad4844b1bfc8284009807a428c07a8ffb0362015433789c7225602e47e9912709462acc068911715ae1ea4865910d045e002403680692252414407c800c801319bc01e90a31fa6449c55980d1222e015407a8ffb0362271c89584a301722b5c3d490cb221a08bc389809f044a448c0e1913310fe03e4ac98008844b00f48518fd3224e2acc0689117138e44ac251805516fa1e9456b40f580aa00f4851866f08ca271c89580b9013e0d7407a812d22460cb41128fad029a00d47e98063224e1e942518ab301a2003488b912900da2df2112c66f013e03d4096832d06ba448c01e90a308ca271c895809b009e04ccace8a1f225a44a403684a1044a05c450d841b083e2ff48e242258366271c8958a13117e1fd488b8ac101a23d1201ec09b014602844f49117013e26f47a28e7b08ca32a43d387b10cde02844ed803d05460a9c869910d044a0a82575c57915d52b8e337870d0e2602846c682a3054e2b8a575cd4522512b8e70e910c95af39ec2328ca9110922fe02a8b7d117d2b561858fac959f05d42bc8a15983a4142337ca151e8a19bc8938e7b138e44ac251846501724d7c6544ab39e8a39ec01989c72256128c23280b915821ecc43e8889099e179491e85790172027c7e5807b120a2aca4f2c38f07922df41f489e4942b39ec0688a148cdf19bc442cf4501a224b2337c465138e44ac05c8e7b159e4bd4899866f13fa1b4e4d191288cdf271c895888508ca02e46c6866f20f244a425084cf0bca1b4c36b4acf95822222442c9c7225644bc44285ef214626c606a89b0959b04bc7fd4ac188ca1ea465449819a36221c43d8d32910b) (ReplayFast.packedGroup 6 0x11cc65487ad111a1eac3fb80bb007e000c2f284cf094a129c250912f226644a48e0807514f2414488b815b007a428a011c03f00120be40758ffb01da41440db806900ae008c1fd8033225a00246c68095089e11fc73d9131225602ec654810d0f4a05d48518535225e072c2618675016e44cc16d9406812b03ac7fd8033082e44b2019c189012a00cc9ac91248067000c73d818b1e8a00cc05d819d2256182c30090a3225e067c89484ab07e208bc82882a70f7221f2153c0ed225200fc24b82558af205b2117c1750c21067e0c480952451067604a81891cf6011c250835c8317002401f9402831339ec89381892256464c2518047224a031c01f80030bca0024a348f45284e32a20c4c0030c0244bc51a9126812b15c40014047800617941cb403f9b1a000c01f8f450012011c50c403f800605c401f91251cf6067485180952256067c0c44095845e41440c5819d214639ec01f9125000616dc12a912d0a3e121404a425580e202ec0b885e5001235ac893846119521e9c3d587b10fee07a430e81b3225e448c25c8c61131a09468868eb9222d08be0ce90a31cf600fc89280030bca056c3fa87a91952113c0cf822f150644b2117c0030a3e1804c15912f02660fec7fd81eb8a82449a0cfc5b70c2a56247e99192833b05c40018acd0306181430583f3225d060e73d912b22620436019847502190256b048428807f00fc05d8e7a807f000c01f912d012a3fec0b885e51cf63b64895860b214634ac3dc87f4812b067c01fc19d1ff600fc73d807ba0a2000c2f2846d19521eac3fb815b025e428a01fc17100f6449c229803f021a39ea03dc183214600fc0b880030bca01ec3d787b510be1fdc0f48095036a44bcacd849522510676001803f02e2179403d87b50fee34ac0cbc1ff214504f626f9228821b32a405d93d88007043400190a3032e0654002cd8d0ed1000e0029125033a04340018f45017a00fc0b8844f282639ea001c10d03d6000a086c009280639ec7a2819d089e32a43d2913110d2000c0868005224a24b459c941b0dbe44cc6c082cb13fa449a086c10d027a067e099912c827b04f47a2822f021a067c001813d1e8a07ae8128d8d2795067e0758ae0827b44c400d810d000a15340ce848d1cf6449489483f10006113c32e8ca901761e944ed960510be0a8c319864121a601340978251214644340ba82a71a12414488b9133039a0bdc47b410d9ff644a409e810d225904f6001819d0906449c2548e7b2262015c0368005224a113c2a0912f027a05c40cf8193897200e4893801b00ae002406181b11c0e4d4cafd87a51d161f6c45b8d0705b6448c05b839303a2544c828413d800606742419127095244c4036844f014a1e944348d3d1d16341c891813d21462df40f5410da262006c7fd800500060674117854d0a6a44bc25c810d0296269487f932507662cf2086ce7b0a9a001489281710cba3d140c9814a814b39ec654892d16724ba47a2400580060674242847f225a449c00280978a723fea002c0032262006c027822f001203ac04b83fd096a02b42188005243e50c204bc009033a000c898801b08fe449c242912d012e0734298912f097202dc2f0864f29fd025e117819d000604bc851847f224e12148969051012e3bf47a281750a62076489789312511025e004819d000644c400d812f08fe449c242912d0a6244bc25c81d5016e4a242ed85e1076e16cc624859c8007000c00d91308007025c001848f0339000e8958255224a000c04b912d0be6428c183912f0396013c00484c3016e4c949dd87390149000e001812f1ff60c1c897800303960954892804f012e44b40048539224e0fec26193e722624c9439c801b016e029636d83b3021a18aa001d12b2146032c183912f012e06742278e7b000602947a28ca90312052c3d681d5111a0c2c6b69128800739ec89590a3012e0674227817103123d14001814a8313032c65487a70f625452001c1711cf60c1c8978097225a44ac0ce844f031241440d78a130fea1fcc3d487dd1ace000c0ac85792476123a183c097225a44ac0ce830702e239ec1fa844321450fd61fa8acc8887113c3fd861c87eb025c1f9c53522590c1e04b912d060e135c8514307a256025c89685eb033a113c0f6ce7b0003241c0da80cb1112222c00087a90fee32a47cc81ed1e8a0c1c86992e9222d0e5e9ae87ad111a242a19ece7b0f524d7212ac40d012e12440ce40a58012500a04bd12b033a113c2a6813d0266428c73d8ffb04aa449c240912522624d743d2885f067a44bc0529051012e24b219ed35d0f5a22342f784a512150296261877b03a233948944097a6ba1e9c43187a50f9e006c01c91270362015406580091b1a363c03480e725aa1cc404b80a5116e44bc25384a1226644a44c986750806448c19e83970f1a0844017804d1a2e434a1cbc3f307ea4df204bd35d0f4a1f3c96a87ad111a00e400482db012e0e5c89189190bde44bc2618fcc872f00241cb8f5d1c0e05c40ba8f4505865b6a12ac13d214604cc7fd81b11cf6015489580cb033a113c2518541225e44c400d844320a201a414b87b325c6119488b8255284a3d12232c00903860b84899899322450a5e73d87a9052d110e8988e7b033a113c3bd81d12252110c3d48ca91e8a24b459c818925d1110e00d8009111218d416d80b7098e))) (q (ReplayFast.packedGroup 6 0x60c06081710a82129489384bd2452367422782db25ba0292002c03b00063eb40028f450296449c006818302f205dc8519051026e3fec2a08349225d003601d814b096a12140a3400587fa00ec025807b000a15ac21840058096002496b944d2ffe003404595a30b660012045c08b007601ec22784852256052c893829711a6128c898804b00124b5c25f84c1225e5dd48998e8b0d021efc35c400580125134025800525ad022e025800925ae51346c68a7280f7012c00492d7289a0ff48cd842a807701ec897803b1e8a124c0c5813c80f712fc0018fad012e4144070803b1e8a44b400480c5224a01ec046808b02e2006473d93bf0bba12743e3808f0af24f6a03dc0031f5a03148928043097e025c828803b1e8a44b400482a300f60064024849d1cf6434c2bc846d0dfe428c3eb82db053a443410a829910261ea40c5806280f70314892803b1e8a002496b817100f6428c0cd800480f7000c7d6912d012e414407093bf0f9606bc655912b023a075403d400587160012062c03b1e8a00246c6944d1bce4814a344097a25a025c8978593018a3fec29c812e818b025c0ab912e812f124c04b912b1cf6031c09e409780763d1424980091b1a025c89780eb0b1a056c0b88e7f1cf604f406280c3222e428ca2082cd241a4e5a0adc0eb0b2a00ec7a28097225e44b40ad8369038a3bf48518e7b198e44920adc00900763d140ad92d7002a059a0adc03b1e8a025c8978493030a428c73d80c3027903ae04b912f225a483c0ad40978b260744400802b255100ee89680031f5a00ec07590a3017a05e40cf8183225e025c82885932412449428481571ff6414c2f2877a82af164c0b7409781d6428c0cf912f00063eb40bc8183225a03840d7807b03aa04743e593bf012e44943f992090fba1f0a08ec7f5023903ae896807500063eb473d80bb02ae449c2308ca9033a41440bb85dd01d6060c04a9124833b124c0ce912f0b263f5c249819d225e055c893818302e217e40dc8ffa82af124c0ce912f1cf6100c1aa8156837315048978593238200ac494419f8926067673d80bb0279062e8988e7b0313031488b93f9152504f6896912900063eb473d8035027a3434895414d80063eb40e381cd044a428a09ed12d00063eb473d8035001212d409e84e7089e018c3d288790a6a05347fd415b8a62449a0a6c4b5225a000c2989127029a01d4004938f05b61b1c89984b31aa21aea09ed12d0a6204f4893415780ea32a490788010af203ac828414b890248a20a3c0471b5a428a075c0031f5a05dc07087a50f4e1f6c3d880eb02b104360018fad20a205dc73d80bb006a01540708069224a3b642ee912b225a03ec89390e107de240465491310f4a1e9c43487db0f121ec422d821101d644cc0ab869f052a10dc150910c81d7000c7d68177001206ec0dc912f224612fc50689c304a1011e73d8147224e000c7d680c302961e943d588690fee011c0b881791e8a152c2c9912f0a82516c7fd40478012056c8929131059644cc36f8a5901d6445c53f80470219056e25a800907fa121440084e7225e179470f414b8186000c7d68035224e2abc031414780063eb482880e102e606bc73d80350186051c3fa87f30f521f740318159012a43820a3ce7b0186000c7d69051035e05cc2a684b50992124c00481e90bca139c2278fc10dfd025e0018fad02e644b404b8e7a823b002453f84b500063eb43ef93a3023a445c50182f51ad104760018fad01c206bc3ef81590af2002453f80eb22660474097d20f224d04760d7806900b612c40e140eb85ee0c0c88b80472245025e0018fad035e284c89580c30c3a177489791250d5e4824893857908c21bfa04ac579241101ee0ed80030a9a051a023c0c9270100ce01983fb0bca44ac0018fad1cf600d40638047246a127c89884752851011e8958e7b018e000c7d680350bca0024227848100c644c43d587ad00361fdc446804709aa127c25393bb016e1b348994047a25a179401f912f0c2614d40e38ffa807f000c7d681d5039607447fd90a320a205cc6954033806644942f2912b1cf626048948571245100ce892912b0bca39ec248850280470534001c003007e00cc0238ffb01d6008c895807b1cf6025404b407b8b6a04bc30a402380f6449c25b811d246a01ec8938023006600fc001840529c63f5208ec4df0005011e019912d007e000c2f28009023a03b4828814b008e44ac05287ab0fee14d489786052806428c0ad8f44808f39ec08e807b224e008c8928d8d008e129c33a91328297008c8928033225a11b473d411d823a0624019814a831300fc0018009031244bc302912b1cf6025417c418980660fca04bcae11e8900e601c8d6680f700cc8968023224a114c01f800928063d1403d9129012e3fec73d865d19521e94298885f025e44bc48290a303aa2b3a04bc0330a7244b203dc009007e500c7a28033225a025c019912d0046449401f8e7b0a6244bc2fc807a821b073c8914023806644b401f80030bca008c893810d22563bf47a281891cf632a43d585310a721fdc8978ffb0c0a0754851815b29be41420c4c023224e00cc200912c821b008c8938033225a00fc0048459021a22243d49403157904360119127006644b422c84a31cf6000c2f280c7099d008e73d80231ad644aa011c18b1e8a008c04ac033225a) (q (ReplayFast.packedGroup 6 0xca011c00d2146180c0e59127000244a40048fd7289215e48988905003621f4518886d1d1634f2006c467001a008c89585ef0196000489484ab036a01b49ce8023011e3d1401e91250072003489585ef0196000489484ab036a010c023908b22660b8c1749117221a236c0b884d2808f008c8c987a9004644ac06580031f5a5e1c73d40438046003489585ef019600048948889243900e601e8039224900f60009129001a008c89585ef00f500e62278023011e3d14006912b0bde032c0da8009052e1fd401c81e8804700340da80012252000c7d6803d224a010c02380230116113c2418e7b224e030c03187a90c69022e023800d000244a40018fad01163d1405e8fcb0f5e119c1d5408b807a024489390e1008e000c7d6803d224a010c00681b5000244a404586350f52018c73d4091801236349eb8019279a4b5c89e977080af015c0854023a25a0004894806d007a449400684ab036a011c01140579332199a023ce7b01220b6c01e9125000244a400684ab012e015c023912680af113c0048483096e44b4898853500363fec02b80b6812f00f48928a87007a0b6c0019125001a076c0048097224e12dc9eb8027016e015c0a140978122000489484ab086a011eafd85411ff6011c88b86df1d1644c202bc001225207343e6814c808f002417082dd05c6448c886913300e64e9a01ec03d1cf644c423180f4807b00f4023905100e2015c0e68e7b000244a400684ab036a000c7d6800900aa00d406180630f4a1eac42f83ab0fee0b6c0f480b7096e449c1fb85bf092d015e0068ffb0a8203d2023c00d000244a40018fad0afa015a01ec0031f5a05c40bc8efd1e8900e60b89468804739ec02a846d01864b7401c400d801a076c011400da25e00340239193225e00f400485c2808f44bc01e80090b86000c7d6912f1cf600d406180630f4a1f6c3e787a9008e0004894800d224e12a402d806d011e3d1402580b91ff6037c0d88123116e025c0e881d720a2448c1d093a2817344bc023808f1e8a012c037800d224e000489484a907ee000c7d68e7b006a030c03187a510d2110439687a900b6153403680091b1a363c0ea8097035e0cb40d99051224603cca7f899306c644cc99e8665005e08443c480e301ca4dcc279409780de000489484a900b601b400488b705b6119405b9117098e44cc2c4952b2219023e0018fad02f2060a045c0c31cf5011e0048047097200f404584e6808f0004894800d224e0fdc01e91250116011c443912b0196268a045d125000244a42f28601225601ee4c08e7a808f000c7d68043000244a4004803f23be44aa01fc86310f6351420c85790c6601842ec403d807e15c401e403f889e0004894800d224e0fdc254805b00da000c7d68009090a44ac73d9131019600d4031801b052e1e943ef88690f9e11047458993224606cc5be8d1d221a36bc0e881d520a23fec07081732746381c7f28122807b113c0009129001a449c254805b00da000c7d68009224a00f425c8e7b2262030cafd935300363a2c3d28a59116e0b6c05b81d103aa41447fd8173032500f60069125000244a489580cb089e449c898803d20a207446768889110e21b443d86bf1a8a3a2c2bc9728807b0004894912b0196000c7d68d8f19da05cc0d780e10196010c1fb805b00da2224443888b10da21943c787dd0fee1afc20c83230c360564277872d0c7e07a42f89202801b076c000912900123f4c89280052256032c006844f1cf64d74019c7ad111a268a006c009000a00cc9f2898b001900ee84185d8801b130c91a84050032002400180051fa615dc4e690170bb64b5c0e88f4516c2060a002c4c30c024d9a000c00d21460014892803b2256032c00084bd097e449c897804708a206d42f781e902e207b2000c001007644ac00690a300063eb401e803f224e483cacd857920a2015e37f8e7a807f39ec01d912b0946001489283ef00b600042de800d2146032c0018fad0086124c6c7935d2bf61e943ed872d007e17942f8877b20a201a407081af02e605649d187890afe13bc190861f24b500fe01d912b000a44949ae87ab0fee128c02d8001001a428c065807500063eb4004803f016e0b6c02b90510b2620042f1802b14624b1a02bc069035e05cc1e14001801a428c01d912b01960014892912f036a17bc02381e902e239ec2348000808f0014892833d0fe900f60029125089e1144914912680770034851803b01f6011a006c005224a00ec004800d1e8a00f425a8e451b5a449c02d8e7b2262015c05882db011644cc9dc8e8b059612c451e95fb011e01ea045c075120501ee73d886d03124b8a02bc03b007a12d4722912700ea00243eb938f225e15047fd403d800a449403a8009225639ec02a80c726ba1e9402b9127097a00f405b87d71b3a072489790512246129456482ef1eba1a8c899403d80ea00ec8958057224e12f44fe81371ff600148928e7b26ba1ea4058912b1cf6031c02a800900f6448c0de9811007a280c68e910c80f70c0c0774057807602e4251803b000a449473d935d0f52031c02a80090a8244bc301877b0fae414416d8069036e4b8a006c005001a113c91490e0801b000c0028fad001a41440bb8e7b00ea2404151810c801b00ec09b8ffb069244bc00681eb01f600ea006c03b026e3fec1a4912f037e015c03380092256) (ReplayFast.packedGroup 6 0x2cc565414d8d860334a578293263e294a0a5c7190c4612bc7d786f8828f2e2c63880ff029e305209ed7e92ce904be0838c78824f08d405541239fc231e208ec6c116ee29f4371410daade397424083fb06ae585a04ec50b1f05010e6e684571b8d000e31b8f890b9a010c00181f914820834c1080b68007606c2728043000625842e688828087000c2e695870b5e02d405180b30416606c25a92fb0976010c6df40038b9a16bc08681f3023a165c24c85af0b9a04340f9811d0b2e3e241c387690e021e0c001809d172e2904351831321fa606a08ec70b0a0242dc3c1410d8b5e27b438292388217090c66140f7848e47f207ad22d0d4d03ce210941a81df0b2437140eb82061d82072c4f92965038e552833881c34c0c5f140cb820e1bd2063c7092e350316beb86528183180437440bdacea1b8205ccac52f022c3a03cc5df0172411c37484e50c4619449cd80790ece16dc2d785b50c0e18242fe9469017a3ea40a286790c4610dca4390492a761b8c8238903087e22ccbd38c40817b188c328924702d901e631194870e321da403c824d0d5901e605c86e3208e1ba427289030c4610dc328939b00f238ccbe985cf039e37ba05cc623208e1c64bf48e13017259cc32886c517a613644e940b99c26188c82394870ca201e47198ddb2086147436286df13862a52052ce210a39025ebf390488123090c11e8b66811f180c107408b887a35da03dca9d288e078c2bd40478b5a1bba010c7290b8a13ac2a78755134200844ee88e524fa48940d980cb1142129c17783510a91010e69b86cf0e16172a01fc1e507325fba01ec4ed119d00e61308000806b014421685691a4100ceb9797df1405009e90c90dc80470e545cf400d8736579a004c5b701550016c1f8d488007173404e83030f05000673d8005089e000c7d6803500460024892847f2256031c03187ad111a00043694009800a113c73d800d2146363400487a7008d00260018fad001244b42848e7b000244a41f88005006a113cae14009800a113c73d8023000244a42418481225600cc8924005804600348518003001200f491a80270056101401f912b0072010c89781cb0c0a00147eb94490116083c49b92fe807300fc89580230072449473d800d214611b4722912c808739ec00690a31b1a010c023cca91e8a06640524043800244a42558023007a48d40158039224a0fc40018fad1cf600d400690a30f4a1e9c42f88630832125c37986330af2414403081c502d207fc632403f800244a401c912507e2000c7d68e7b006a11a49ae89810f4a1e9c2f2885f007e35142df912e807b00e48928e7b0046000489484b7098644ac897935d13021e942df8cd28073000c7d68e7b006a008c1fd8d6b246a44ac24f84c3225e00e4685912c8073008c1fd92352dde4ac400690a3026e008c261912f1ad644ac24f86591ff600f401c892c807b39ec0639133000244a4036910d05d231bcacf4039a266008c261912f1cf6031c32c8055001a428c000912900da00e40e09122807302cc1ec943905820b0cabf8b98804700348518023038e449c0008003001200f4021912d0a6244bc03d820f007244ac25c8fd72892530c90a8e5303b2292402381271ce2312449f4047801a428c0e380031f5a002409694ff002a41440bb92d71e8900e68938043225a008c00690a3007a39ec23080031f5a00d401c80c7224a018c3d387b1011e53fc8288f25008d023e8938043225a008c00690a3007a39ec23080031f5a00d406380630f4a1e9c3d8885f007244940938047001a428c01181c7224e000489480031f5a3c948288ded120901ee8938043225a14c4897800d2146000489484a90bca181489584591cf6000c7d6803528cd011e7658f44808700348518137004500f600690a3004604dc73d8171001a428c8938003225a1184298912f007a005497f81ff03fa011c6248042808f004c00690a30046071c023807b1e8a44ac0258039224900f6893912d0a6244bc73d800d214600f40ff9127225a118400690a30046071c0459595004603dc0018fad006a05c400690a3038e0004894912707ee016c0368c49008e3d14037818500f6414489580e1018e00e403191250f4a0ffc3c48211005d022e8968171001a428c76692150a3217640c18bf3030a3d1201ec00d214607f4893803d02e200348518023038e00040459595025a53fc06e808f0b661672047d12d0a6244bc29685371cf611840018fad006a000489483f700b60034851806d1b1e17647eb92152256031c03187a50f4e21a43c492c31a7a187c191810b0f32237c2a78553104e20d48a08bbe811700348518023038e449c8968531225e00f473d846100063eb401a8171000244a41fb805b00da049c0218c49008e3d14037818520a2038403d912b0912031c1ff8063066200ba03dd449076e2692023c00d21460004894912707ee12a40c18ca91fae1e942bc885f092d010e893912d0a6244bc0b8800d2146008c0e380431e8a060c7eb94490b66605432789a48087000c00690a3224e44b4298912f1cf611847d6803502e2000489484a9030a17fc828859d01c23f5c89580c700c61e9c3d692c3111a042c2a784ce807b00340cb40239cf63fec89385410a7244bc8968aaf00063eb401a80012252449c25480232256031c7174039800244a4019d35d018e))))) (q (q (q (ReplayFast.packedGroup 6 0x26e2188c1d70a21029e523808d1096137c05341c38ade4c2426f8b250385029e2b980a72f2d0b6e03c89ce814f5b8c0d292b30b7a0b6c17289bf136615449d480a685b701a4036806b12ba259c4ad89591fe61cc44228cdb115225e4a38800312d908fe4ac872b19b5085e4d6897d2e26277a053c9b300d2019c51e83bf08763dcc0c79086811b023405382058ae65b4a0b6c07914a1029e0538975011a019c03589d91fe6210c40f82bb047d051ea3888a31e0d029e046919514ae029c4228ff313b1029e053895100d2019c3f58f06814f085c046976d0e0605b41c785b7040a0e24032831511662764158814701fe029c6ff80b6847f01e4542421792ea02341f08a85047e01a4035953913b105b64ec8ff31082495c0b6978312e905b60468205111d0236046816d042e290a158d4b11fe5085e51683772da615d42b681cd1156211c7f981cd114e227c4df89b30b7e1ffc4c58a3c839b01b48f4416d811a01a40368a7714ba5b4c277856d0636161445588471fe62f9a046c16d14865b4c2ba87171f5e0734af9821713161d3c0468a3d1cda1c2421b82750562126451e806900ce01ac18882db1e323d0498086a319421b8210bd5f30e2e3ebcb69806900ce01ac3a58e11243228f4736933b05620c4416d8f191e82165410b4311947a0ac4033806b1eb61a8c04e42db80ce19843318f790d463d4a158c06d00ce3dc47a442179c3a0c4461a82da811b33f46ef832d011905b65198a4302da0ac419a85ab066a0b94399929f00d2019c4df81071e0e49ac10b4335925e0b967f983211082495cb7a42b18e2e3eba0b6c7330e2e01947d7816d0562249a0b6d2a10b5601a403382e502fe05b43f442e58e660194083896705630ddc1c387ee82db224c92b96d30a9a019478b83350dfa143c4c7816d12cd085eb69857513660ac44df41e58b6610ca0d7c9f31412000c4fc40f78d622d12073c36b01ee08040b88355036e2cd458a8b410cb61c943a288eb107e23a441985610e4a257c5958b1f151661147c996490a2e085c89082e5035e0794073881510224b6469184cb0b465c1a1aac36b23360d220d4c4fd09f213ec17781a9005d06de10081b706aa30c418d8723209a23ac1ab820118422e042758005179a356c31e863923f90d5e0db820118490d5610081b706d603dc8cd8b2a836f0dac1a480f706aa06dc4dd8909163d06deb2d88e9106623ac34486190e420dac0b880f7036e466c58a41b7907e0e448f68f93308a356c97b912109de1f840db435586920dac07b83c1168a28fc48443498d2e0d247d1874911d6224418d8b9b16e24924ab083210f290d267d1935b0e910cf6a60864886631a543cf40f7866203dc19e8355193a0f041a443558d625a5207bc97b04560d5c5e6834906ae03dcb5f84f906aa091c1c28d4e81ef0d5c35880f70eaa5b0c5b643578d620d5c98c835d0aae2f9a1aec6b101ed0d5e1a48355217a0044344835706ba530c1e0923686bb0d2408a835486af1534a4f8c0711d22f9c8fc92870ee90d56115836a86a317a42f395fc86930cf418d86b106922b7cba743498eaa0c6c358822b2d862eac98c433d867a3374100433d854617da198c91f06d50cb695c83e886170eb478e42e7a08e0b9c937802e860f0bbc12942f987f65ada17acc5f062a0bd217bc31516f6580217acc4b1c050bbe016863105dd089e129822705df0a7c16e42e1862a37ea16ec6a920aa1ab204dc09f0142026c18c83612a950b6e17e86e482bb07c40ae4283a67e0faa114c2db05ba0a0c11491e285bb456c715428385061d4c8a542dba3ae44fc1418ed085a7130c47e42cd847a090ca23903b04ae2d3a165c75718b907ae20981ea8587235c958847085831bb469093ae852f0a5c01c42b38712555a158c5512cf50a9e5e38cb9161e31cc27585ad0aa25a3a150cb0f020e32e2097c12f16090a5e17f8f2907c50a560838ab084a301e4127424d8ab2314a125d30517cd08be18f973d073657a413c8358844b1d849c2883127a108469818be6841f18642e9420d927a26aa105c0110e89082630c91b304861a3479d41f38d1a0c2411f880c83db213465741eb820e07a6121833910de138441741d9a40e47f43b08305046a211cbea82d0839b57cc0bb41c9917a090c7b74117822e043c7918a1f253504f6360813c811f072c04741c79d4e0b4a0d4c38b0351029e053921e838b205c96240878006021a0e1c2090dc107062d29436837b18b436e41b7836e3baa0dcc75923fd06c631192c8833f0e2476f419d8b360f420cdc3770ae619da0cbc5ab05620acc0c041938e5213ac1ca8d41244a250c48686393079062eb53842c83130e542a34185883a5a920c1c83f1d290296052948682df05bc3119487046a2f9c981882725de060c2a186ad088a5f520c1d487046a2f9c981882725de01740a683bc82f333445df416f82ee0486636837702420c54955816e82ef610448d84bb186a5cac424888f0d860f120b7c177269e05ba0bbd841123631b418a8f21274e0f5ca0d916502de344c242932682df246cc209487049612ecbff8f21070e32c417e80b70d4607d4b04888f0b76173c63090188243610418a8f210242459407886c3257105b61b983b082d305445f3413d8c52245409e86e282cf299403f415b81e601fa0abc6232f76102424e80b50146) (q (ReplayFast.packedGroup 6 0x5f40b68123011a051c083806d056227120a3ca4b18f227bc0e688a328f501b6034806d00ce051a0bec123014e01a40368945128251c445588471fe624ba0b6c123014e05b40be817f128a16944a0417f8b4e16b4525417d80ca290c0b0873302da16842b28d850b7a048c053817d125e169c4e2417d9486029c046806900da3fcc158884501fe22a472084e90b0e25144f9817b107a070a0b6ca4302c21ccc09180a700ca01a4036806702da16d42b28d850b7a05fc4558583128a27147f982b1108a03fc3f5817d03b6034a0bfc16d0246029c3f688471fe601a4033892f02fa05fc0ed819082db01a4036816d0fd21f9c92b92670332290c09180a7128a292c0838f1703875b8c4ca416d8246029c034806702da25147838a4a82db290c053806900da5b8c0b68941125651c44539257236607920b6c06900da05b40ccc4ef0b0905b652196e3114e495c0cc898f236605b20ccc06900ce3c1a0b0c123014e01a4036806702c229ac4aa8199028e296a0ccc19902c229ec0538955024629ac2d3806900da019c27785851d0a22ac0ed87ed02fe064607f80d282c30664519819102c202344f585a71486023403481c3115224442e497472dc6467415d41e580f2252a0b0c1e5115205820f2c123014e070c4a24161908a05820e1c06900da47da0ccc18f011a048c034806d00ce06645358a0903c613bc742419980d201b409e947b0fce499c8e88191945a048e0c8808d135a063c0cc8a430386048c0c8947b03c61fa43f687eb24ae22e442d8f1719c60f3407f838f274a16f4c0c854d298626fa0ccc1c3000628ca091c123033206444ef41c38322048c4ef41998322000c5f38a43032206647f0897c8333063c0c8808d135a26fca3d81070fd2224c8a341918246029c3ac819112aa000c4a38ff31082211c92b819912820c6c3b081af125659f411a889309d6153cba292490c2e18ec2068655129506beb468a4283330ac407f96cf1485064652181912da20ac20c8c19900d2019c0d78003032231e20d7c12300d2019c0c88a5a8333048c0cc947b0fce4bbc7f941998af2290c053808d00d2019c0d789330b563fcc42287eb1e0e05fcb6889ee83230ebc7f94123827a048c034806b031e51ec3f392ef0659063e053893a824702344f589b900d201aca5d88450fd6210492b80a71276290c03480671e0e063c03c812302dd063e52180a700ca38c45388a510b5e070c2b992a282c3029c046806900d624bca5d8932827b02344f540d38b6a2a542b387d930463bf4904860f206627c2053ca43011a029c09e80d306ea01a403680671eca064483b413d937208c4069813d077a1c5c034806d00ce05844d4839120f6063c7b541618462034c09e83bd00d201b4033839520f606447b5413d80d226b450489f91306238442389131e3d034e03480d30b7a058409e8199135a260c470932b1e3506660f280d30b7a058409e81990462085c034806b19b654e4393872b046a091c51e9617133d0666034806b047e256a09ec23101a616f40f28199027a0d5a0ccc1e512ba0b944d6413d82c2079409e900d0462034c25f819910aa084c65741998d4601a4033806b103620fca5d950f014a273a0b0c1e5027a403411880d3097e28244bc89df03320584109c38f1a86084a0b0c06900d605841c0419993be25e4504806913520e441bf8161907e2154657413d846207940cc81e500d201ac09e895d21ce26b209ec23101a633ac034806b027a05841de897d0736417a0b0c06900d60bea09ec5bd00d201ac1aa40d380d6058409e80d300ce06447ac435780d201ac4ae895b12f20d563948cda827b058409e8fd114790aee4c1839512f906664bc82e513bd04f632c816101a608c40f2806700d627f40cc813d0b8a06447a9853108763d5c2ba8a228333058406982310cb227f40c8806700d63d4c3348f4103324c8c7a8419986aa1dbc50489df072226a20b0c0d30332079435186e3096a5f8c06c802d1406058466641998d461b82069c0d30d46034c0f2806900ce1a940cc8f2b05761a949b684371c4d066606981e503321b8c17896748333034c35281e500d2019c0cc8f2705771b94bde93428333034c35281e50462066405282ba833301a403385ef0dca5ef49a192611e29034e034806b20d2034c1ab90650a3a08c40f2871703320aea1abc4b50d561aa42d9928083332a44034806b03310aee034806700d627e453d8be712de29c4a5d8843103e0aea0ccc5ef033240e2069c06900d641a426086b3152208c40f2871700d201ac0cc9039027a17bc2f6906520ce034c2ba84e6827b01a403589f914f62f9c9b48727027a28f2118c2310d865a1a118c7330462520217dc37520b908c611881e505f60d5c3be806b00d241b4354806900d618a43188a3d13fa4184334919f209d0d5eb8087330e2e1a8c93481d70b1e36e217dc2310e66079438b82fb0d465a1c93485911b710bee11881910ef64e94c1a81cf06aa0eea118c1e50e2e0d5c0c7835d03ca01a4036806b20c60bec361823086bb1ccca4041918e2e063e0c781910ed10d5e399871700da019c0358f5513e20d5c9d292690b221a8491843578e66019c036806b1eaa27c438b8db905f6073c2c886c31a290d56033806b06ea3d3a0f2c1e52336289c516806900da51c44558847066b3fcc4dc432da976) (ReplayFast.packedGroup 6 0x16dc902811b166e0ea40304175985e046e08d80f582ea029c0b780f50e7630841a48199175a1c241cf829315162fd207ac4eb063605d4053873b069203d438e819d0e8e23ac4148199190a34ec11a80ab0e761c241cf82930e02574c1c581fb047a2c9a0fdca8b1741067682d873b02de1c0441488910a1e041c0cc8c3915a216cc902857b1a7503d60cc871d0e8e23ac4528c8d0e121b0c07a40a78332029c3998c96814f029c39987391936062c2758c7e831722743ad8208814f1ccc05341758e6605967d1816482df066433e416da4a21d220b0cf13003d057ea238210821b4c0cb268b7881f3530c2b5818b139903b6348869b167503963aa966081bb27540b040c7877a0174bdd408d811a03741bb96d52e42031c3a740dd811a0664b4680af877a0cb2046c6232ffe048438c86530ca203140468767059202bc06e807101ca067427f80f90b2e364c39992ad00b9039637480e50ca503760578653011a0b2432886e90ece0314bff80dd01cb4824a6c40dd8b364a12057c2190ca6023416486e90dc612ec359865107161d9c090840d02de5ffc03c8f9b090a4aac18d93a923ca497c4a690470e161cdc68983bd01da01742ce803b02d90236b4680dd015e043409086530ca20394b9683bd00ba057c0908651021a02bc06e80e524f60db468997ff0e6a2534b9683bd00ba1c2c0b78079090a138c77e80ed0b3e4b4c04683bd0ff2304c4cb8aa7100605d42a7906f20ae0a0484740eda8b603b497c40e5818a194c03c871901ca5344923842b14c61ccc623815f9bea1ba206ec0af021a01e42dd93c0815f0374acc80ae81bb194428d93a9021a194c0628f9b0a425ffc4a68121215a1894282807905460b9c90980dd2a360b1c37490ed1309043606286510e325a341b9810d0e665cb4733410d80f219441b9968d04be04842ec83bd021a057c114416d877a304c401854f0ce205b476d8c8b1dca15f4721415fa08e10dc05286c503f6057c6894229affe4ea44a68121077a01e42ec80c50ca2194c0b79247278a492ca8d86e92e5604b424388030a9e08a2086d68d0ca20dcc32980c52ffe1c642ba810d08562534531874b070b492ca8d892c86e75bdc05f43698e5a39820b7c0792d1a05ba1b2c6e30f02427c3bf43638aaa4a4a1a6cfa1069a2f8483594b8869b158455d834d17dd0d8698182de82ef4c0c7e74121980a048403c8176824301e4090435d9e42246cb9582b884bb1cec0088644819b2e8c61482352cfa209c41491f925de21545f591ed07220a4c1e680790c460334354924b0d6658f412e435787360c7c42e88310f420f2cb3e82792499073612383751fc235e418d81cc854f1d5ca0b42a185420a9a1aad1350a0d073612381cc866b46e42f690c0865b0174bdc40fb8c52405436093a92b9603ec48a40bd817a1b8a17dd51122c90b9604f97df22c903469fc80d1289a195a16fcbe3008e2aea16dc06911d60044468940d18050af62b08c788577093c05542b9923628ecc2041b38ebe0f3c1e582bd03663f1a158c3650dd61bdc9754065845e1f5429e889c8043019401040e980ca03a2147c0652b3d08fe0328790801f0194007423180ca1f1204cc0650131086e03287bc842f0194971421380ca13da105c06509e9079607e97811639077e7e8948713e9073635886468387338c083961a835f1a4c147418f8aca5b4a0a6cc8b029a063c030972d1911063e627970d031e150a0a6cc4f029a2f920ccc6c3014905360cc814d00f232120a6c199029a08d4a438c84829b0664981882725de06bc0a68cbc835f4c0c41888f51a9106665f284790022046c0db41918e8a23ac4149303157e05fc5f8418fab46506a0bfc10706721c8c960417d80f22b7a0b6c16d04fe0a2c8a6416da23a45d20b0ce891daa19a477641478bae1e1209ecccb04c22ef2069c21b0671029e39d8ba4811b121436f8d9b24bd01b625c931480d71a34b2e406781fe202a032c067014e23ac03280698e46082a032c0a711d6215441a806700da019403489df12fa0c7c842930f14da28f2034c0a711d620d4033806d00d6262439298451fca0a043a2406580ca01a4035806d00ce1c7c9b486b3014e2154b31932c80cb023442287eb014e2434036897d233a16f4b1e86b300ce034c5f380e728f6273c032892e81a7029c486806d12fa46742de963d0d6623ac033931301a6019434b89ce80cb188ca57851d28360314b17962700c9034e033836b05b50236053806d12fa24348ce85bd2c7a1acc42a80d3011a188ca57851d28360314b17962700ca24bcb54812380f22f9a032c0a711d6019c8fa854d00ca288416f89bf24125a242ae89b311322f9a069c0a711d6019c34b931280db019c4f5806d003e421451e8ec70521029e41f8334811b3fcc4e7406d937223ac41f8ff280cf04f40c7806d00ce02344b7947b0fd2224c52180a712b23f84a738966814f01b4033818f011a25bca3d87e924ae290cb3e8ce3236608d44b3921112e10236033806d148601e44b896e30ae625649d4831f147a46cc34682610e5e1864416882711822324419965d0cda0d1c3ad853f1139019e11e8309035e063c053806900ce01ac15c881d1042495c3f5947b0246076c783808d0672266c4c780ff222a034a091c81f10b24cba046c31f00ce01ac184823d03bd01b60b08a432e62))) (q (ReplayFast.packedGroup 6 0x3f46ea82b7014e02446dd91072a6a0c6c30a8d6f0bca153409f8dd1047222ba03bc0050e321c5c48a89f480e7001491490151fd901be00287190e3610a403780050e0601dc03992290d5901de002803108ae33bc1558ce880e735fc1558d9880df35f41558d96800b0014012c06f002601cc0129573239a0abc1b8801300e600940379573239a1c64ab5801f011500763c58f4a800b113c0478005003a035406c848f0632073419d80450e321c5c127843d011633a46af813f027201da00ec005011e1c6438187010e2e00740518045049e10f41058d7f045229f434180d28147001405140d38e2e326c90c8d188147011407e4005814600140088227003b40bc38197e904d5001604780050ae2293a002c71b0e461c64073878b0e8e23ac4148005177a5b940228b5a800b0014206801d09161c6c391871901ce1e2c3a388eb11220c6c54780ff0e36029c391871901ce1e2c3a388f510ba23cc45a88eb107e20a418d87630eca1324b8385fb0b8a076c4f08bc503565b94a788c1116ce476c00f8c2c803b1c6c38c80e70f160c6c05387230039001638d80a70e461c64073878b0e8e23ac448831b02f2001400eccb701a6171400e40058e361c64073878b0e461d1c475889102f20c6c00240d38e36029c38c80e7196e5a1413140a38e321c6c053808f01aa036478086d7091e122c18d854d081a034c39180e70e8e23ac44880a302f2001465b82630d221accb4c8cb282f31c6c18d924918f1028e06c80d50146027c38c8de327220c4c0fd94471b11034e38d831b002201a49c888eb307a31e2047c7032fd2023c81780d311ee1c0c3808707008a245437081a313fa1134727879b0d5a00b44308366811f1d8c79787630e321c0438b8705043e0114105897f049e10f411481f51abe29f448e8d71011e27f40bc8e931b0600ec2f78d8684531d941b8808b06260c3418581f507c9089e1b88dba843f1c64022862e81a740bc05a80d2841702cc051915c83db1c6438b81ed1b5507ee38c956b061a093a045c7190e2e093c04541ed8d7a039c46641cd808a068e817871706f21c6438d824f1aee15ec7d980a72ebe02441cd8daa81fb1c6438b84ac81a723dc72b408f8e32011412787170dbe18bc64d843d1ae236243308d8a80fb11a46e340779a72096c69340659ece4c34b114031806203ec07e406186ae1d82018c03118a9017e32c8296806307b462c80fd039a019402f80610062314462780fd039a08d438b8c5f1f5e313403e80d2806315e4018405f862a0e1cb69871710d500c607e808d18a6018403286ed039a0c541c382350c321c9c02f8bdd14160bbc1138321260640fc018882d104e0a4c46087992142087c105406580c201dc60c406180c2073432c8c19062a3df40d1406180c203f40468c5300be090c03280fd251e2e42030c0fd011a314c34681cd00c21c5c02f824300ca023c1c595d303f62e42047c22904b20f1c07e808f06ea22041de90fa811f0f1c87a928d0dae023c8789097072a41aa12cc5c518a108a62b980fc80ef03f40468c5300be08d478986ed0452019403b422981fa023462981cd0cb21d9c1c582cf058a11245ee8395046a186439388e3064238c41af9623029e20ac413840d0d66076c8fc984706d243a493b84e9009a14ec29489af15b501de5c880fd011a314c30c8727039a01dc8cd8a4704be31346288c4f09da17045ee83950642250a03bcad901fa08d49e0807704523f846264229989e03f4b71822880ef16bc2d88c5100fa078c03b8bdc845313b410c81070672209cc238be68433078c08391e6839b03f404681cd18a6017c34683f91ab907ee07e873706ea26742ec8c6521e907ce121806483db023407e406181fa023403041e58c320e8c193872704c21a341758359106a20e46ad88c90a7619b20e6c75f01fa0734046820918a507360e680fd03da07945b781f32dc6398a0f9c80f01f9079607e808d18a60c843af81e483db03f40468c530ebe431458e41e5848657d403541cd83ca03f40468c531e6a2314418868d05465e0c1278b6f0e6e07b45e5929d039907b679a88c510625bd418e80fd03da07cc1c7825911b1079607e81e5011a314a0f2c75f0411070681581db038103f607e8ebc83830e5436c40fd98ae070403488eb105203f4bc18bdc81fb066462b81c100d223ac414801101fa521c11a81e481fb066403f807918ae070403488eb1052188c0908653046a4c0c5e580fd04222ae483585c50b56406a0e0cc571722521c11a94791c22438a065c5ad019506765618175824e4c0a053c0a70d8641c41b2411b8abe0af207bc06911d6004446882b1081e46f207ac06911d620a40088360814f029c08d85530332029c07a873b0e3a1c0407b8a7306d602ac11a8f971a7503de0cc80a70e7603dc0ba964d174105d639d80f50006029c07b964d1d0e05d207bc7090d861a9c1cf8199014e046c07a80030e761ce438e8701046a00243b4819d046a02ac24980030e8e23ac45280f7190a07042de88832d3a302c5e440f78e8e23a412392bb28fa3a1c31d80f705962cfa0cec243237505d6378964d23a9046e07a807901ea000c399873b0e72046c64d97b51762062c65a411b98f61cec38e81750e8e23ac07a87390e020dac08d85b7240a018493a86951aae117c5a841758e7603d4380817506d6) (q (ReplayFast.packedGroup 6 0x320c5f2808f046a3224981882910aa20c447a882723f201a404481991916353cbdf85ed2bf9023e05580c1260620a442a83211602078c7c7882b19160e3c1c8808f29010306055810b160203040cc8c8a8183078c132408f8e762eea02fc08f00be320a045c07917fd017e069808b1912017c0b78c8b00f2030403488eb105208ac06ad78317fd034e0458c8901a602ac11a816f19161c7c02f8011232a0642069c08f00be022c644816f191600445f381272f01023e0458c8902de322c2e2808f00be022c644816f191623e41c78e3a811f022c644808f208e055c055408f811632240b78c8b011e03065ab80a39e162c8a047c5e500be022c644806911e622d4475883f02de322c008822b1b6e2ffc57e82db06424a5cbc085572a5a05cc1568382811757cc02f407d8d663f7202fc07d00be02261b58bb708721e1c7e4407d80fa017e02f8c8880fb048405590cf02ad017eb698573011a01f402f8089176e245c57e4089adaa0234651405fadaa0c6c1bb9721006202245d4828d19161d544c58ca50d16083c5a5838700bd022603e828d19165b5418d83772e4200c4b69854d082602241218cfa8113156c4c58afe80fb5b5418d972100622bec5da81c318f101b60468bb6808b0e8c1938841108e23b441b89130ef2527a006c33b06d6309c00680ab0d8641c41b2843f0e125f92006c045001a02ac11a86591ba651e2022c33b06d6003464c833b001a10e4682801b06760dac66c86c306ca10fc3848305073e0a4c7f28c0c801b01b41cd833b06d61d0403e8089001a0c140228e4701164e6c3c9408ba092332a022c06d00fa003418286e306760dac1cd806d00fa022402296a9001a0c143a086c113ea4e6c665404587361c94429972500890036392975d2bd20034359804586760e6c044836b0e82022c4fa96730089022e19d8e1110ae23b48fa876b06760dac3a08fd12ce632b400e8d47044602aa044c36b1616384461b8977160501f6036839b0e4a1d1447f962b11d223d4419885d07960b8c259839b27ee06d403bc0c90d76016642888ad04620a3c02c834080db1a44036406f863e0e6c3928d6106b25c142f687a12db101b6392874511d220cc47888c9073658ac130977f06821bec2a0866c808b39ac6654043ae0a1dcc41a86b3030500ee38f95e71ece3f94af484b3042a2062012d24f1c7a17ea002c7010076520438387650076010c04484df011e12e401280050e02512499281d507ce0dbc022806d19e900ee04780430112138c25c870303ae275c0e240258086022427180050076009440386e2804b01bc03b80050086022426f808f0eca075c0e58cf507ce0094022403b80ee010c04484df011e12e43b18705007501de38d80a680df1c6c0538025011201b602184df011e12e422780050eca51242ec932507da07442bc83e7008a35946ac80d30dfe36f4696813f03d9011638c87170d7a06dc4664025800a1b8c01286c12a9100963b1808f011212e402184df09c601bc18086b30b7a001438c87650e2e009416880450036004452a806d087a0a0c6af8d531aea35cc6bd83c906f501166c487190e2e1c6c21e80a7008901be3be830306210116a2180908087010c0378031008a11b403e404380de01140218088808b01bc2a68031172a33dc0228d0280df01bc67f808f000a03043cb406f81121c6c053808f00de01dc26187630e0a48a4300803a80df00c404785bd0e321c5c38d842900de372c03e846908ae494c6e48601063605b4764407d80621c6438d84291b96023c38b808b0c0215da03bc7190e3610a4018807d00ed023e05187190e3610a4051808f01aa00c42378457000a03f43718dcd04fe0a146ca94cd1b1103f60028da881ab00146d0828b1b8d028e051808f0112001407e80d5090604e40b2828b1b9a15046a64165800a368c2a08d3e81a71c6c06940fd8112137c38b871b01fa05946eb40fd8112137c00287170e3603f40b28da481fb0a2c04740d59b4e0a2c6ec40d38e2e0592051c08f000a367c1458dba811f34040478ce1014614d467f40a39a02023c67080890146120c2a08cf881471c5c38d857701461c6c38b857709ba3e7ca1e40a38e321c6c26f8031085201bc681408f99e6340404487630e2e1c6c09c8135026233fc673860f19be17b463c85310a12316c67c847f19ed022e6e08dc308ba33da044c0050dd101ce14a8bac804b001438c876504420092022c46b08de33fa021c4b700624f1c03e4033a9fe2c640a24025a07e093a002c0250066001438c8717011100960128d028067009400287190e2e01cc4fa8d02804b010c01280050e321c0c380803327ae3fb425b802d008a1b7c33f82f3263a59d43178228806700140219229006600c438c87170e3610a423885770bca022c022865a8117373c6ea89811b8d010e00280310e321c6c214806f008500ce38c82a3049e00ca03ec47708da371a03bcdc508de375a037c06f099a33e2037c4551c4900ce0378033000a00c403b8dd51a3e53ac6818baf00f900ce15180050e2e00cc0ef82a3000a01bc0188d1f2c3a340c6e384571b9a4f5c00c936c8067001406c87190e2e00cc04786df00e700143818de92d3101be15180050e321c5c03782f1011601ccb3a86df2d32023e4fa862f01f9022e151806f00ee0bc400280310ec61c643b2871b1b12) (ReplayFast.packedGroup 6 0x3265d0824d011e0d5c47a40c1810e00c4060800d15622f145bc81dd0ab2527a060d19b0133021c0188099001a2ac49108bac8133309c0028099014e028c2a6855f02362eb465b8b4f17ea16dc0ff80c11dea1da2060c5b7105220fc69d91ed054a254c30740a3814e233404788eb11d223d4414883310ba34ec0518bc512422de2051c3cb04f25c1204cc0a70716233404c808f11d623d4414883f10ba34ec1e58235060a0b441498f7b16f20d5c6084099800a29cc08d408fa93e1342044c20d02d1021e31782010062022404380ab046a023c2b08bbd00da51e2047c0ab046a05bc100808f2c9a2f12047c0ab046a0804a4f88eb105234ea043c201011e00c404481610132046c043409983fa0bd443840878112527c47491f90402021c6464089800a5db4044408f82de3262044c20115d200141c38769001208d48ca82010e8200c40448bad0f2651e2044c55f1df5021e0028389062a4d84ae9800a80db1a6c018405980f227d2021c623086e506c82392ab0dd250c4242814880470fb40e785988017002c0218c228017002c02c819b0045016e73c8030804701b418d800b004600c46418c77011a3214146841319160ddc2ad805a80db002cba0805880b7262c64340238046002cb90806d00b6010c5c2844f029a1d5400580590aea49ec9d4870b187602fc2fa889c80db24c4005405b8086002cb908c388087010c005828d1916016c036806f8eaa07ca036c00b01f6321a02dc00b2d1a2e7202bc31f073620aa022c39503b1010e6428023811a002e00280590016322c05381992336008c0218957176d010e021800b029a322434780591916029c8cd8687167d010e02c800b19163224053919b029a010c34a83c10d0e2d62021c02300b2002c6458c89014e466c0cc806d18722edc5ab8cc100d220ec47588f5071e20a441f885d07965f3c5ff40238016322c0cc90710046010c77b8cc08087008c02c800b19163224053919b029a1a541e096c928f1008e02c800b19163224053833b029a1a3c01181a501cd008e02c800b19163224053806d0e4a466c282819902e230e45ab8bff064251e41c892f72c5a0914402820301be015a005cc890016008c02182a329562edc5ff8045228a3302022cc89004601b40058043054652ac5db8bff064e30e41cd8fd1052601141be4043800a008c644806d0016016402d8a73008630e45db8cbd073625da021c04300b601b400580590c46492cb138379012e2dd43138c010001010e02d804300463224036800b18722e1404b91451875016e01194ab16ad010e1ca8c890e3e016402197812c661e7411a8672808701b4005876b077a010c02d86911911016e0028023191201b4005805916b233045dc8a73030a32fc1bc806f050247c2021c3950642008c644800b1fa20a4cbce9273107e08d442a9487265a2edc13c804280470014644800b00b2039c53980a3000a008c0058c890c6601b402c80e714e64ce438f8687048e5a5434a8065006230dc61d4023991201b4005805901ce16dc5ba8bd12d1659fc2a6805e8017322403488f510ba23a48fc88f1119223ac41f801106761c7c036805902e2021c0448b2d12d22c8c815932d004657f40da82e3019212cc02d821b10221f74005821d02b25fc2044cc8900d2021ca55822b11d620a406a8b56810f2f94644806911ea217447491f911e22324475883f1052004419d871f00b205c4043902b265a008cafe80c9036a0c1417184b300b60a4c50e82352605021e0368c2280b70e54bce83810df60cac19481590fc64b64456821301321aec02d866c80fb4c4c47a885d11d247e4475883f2f9258cc81595fd265a008c0dd82e9019212cc408406d80fa3224036820125fa016203ecc890c8601b6642948702425f6a030d31311d620fc788807d2009017e1cd8827105247e442a94c92339016602c8079018202240308cc32dc615cc03693a91982017c645814d035e021c5ab405f80b201e4044806119865b8c0368573275233043978261063e2bf4060805f011e0e6c38985b51ac205ec76b406180be0224121806101fa326c10486190d1a2eec085814d0eaa4bb491740fd80b203f40858c370061042e030808914ce017c02c86990216160466492ed1ab9042e34c808916022f3c0f58ca681fb018412180891776299c02f80fd21de3bdc64540fd81124bb2030c0c100be0164b718573051a4ea4645875501fa2ee457f8c7d00c103f61468c8b0eaa0164b71805f04121a347d38d5c811f2bf45db8ca31982041c130871280bf022402f80fd187a2f44047805f00b2022461e96e3170a15cc1468c8b2752079461d40fd81fa022464440fd811a01642b980fd2752321a07ec10b00b25b8c3ad812701fa2bf40f98aac824f1d6c5ba81f317fd042e1468c8a81fb0164b718b9d0e4e0e541908fef04c21c4c0b98d608117104c018408995ca0224008808b015608d40bf8c768113016403c808881170164045836b00d2004447580d3815608d441488bd2c1a0ccc07f86fb0a561f62045c05900f2022403488eb1052016405582352606022a047c08d187101660478059011a321202cc08f2d1a034c4148855104e20cc8fc808f051a322c3aa80c1173a0c7c1cd919d2c7a52d492683cd079612cc0df82ed019201640f986ba81a746cc5ce408f811e030602f8c22811f)))) (q (q (ReplayFast.packedGroup 6 0x5bc311874100f2008c01e80510ca2103421297b900ba4d241c7851d0d6602bc41391f91fb610bc5518cfb16a902beb3e9303162500f60b7862300d223ac4149303067208440bb803d1641008e03c80ab003a03cc07680228147007403c80af00221a4407680f316a22a7c051817d139102be0558079015e008c18d40af80f202ac11a801d03325acc475882911220ccc37e8023015e066431187410ca2103421297b92692017428e838f0d6623fc217850d16a902beb8c80aa804708d400e81992d6623ac414833901fe51b49578623208e03cc01880511dce5f6c55484f90b625a9c9a48ab500ba147424c802306a6056448180d71d55028e58d8a9f16622d745a8839b294d00760048097015e026461b8097001202bc04c801d014602ac724894e8147034c148401d81a6025c12780970012034c0578741003a007c0518c2681a73b1c4a786c1012e002406980af119a439404c862922221aa43538293140a126c0708681186e039c0068111023e1e2c4bb89871821039e00481e11789038631480af0d52281433f40d3815e13c201fc009196e308401f8af28193101c0838a9c815f28bc7e880af0e7a049c360809713961b8c2d98d81015502be162838b0155022646792be80c31f44018403f83ba2fd2012c0090ebe32645f48351184d003e0cc80ae801300240ca919b06d602ac11a806911d623cc45a88a500120654012800f007e317c005806115762fbc913960d0b9246544ff8be70aae022201fc0ab046a0044bd78c2c804b003c004819502de466c0308bcc801f00fc0078009004a065201fc00f007e00240ca80e717ce466c2ab825d1575003e01f800f17dd00fe01f806186d602ac14d8068807f06548cd8008804b17448cd836a801f3c2c007931311d600240ca802502d2034a012cbe7001e00242ab931311e622d42e2981915760f045f588eb117a009420690a0804b2f9c0078009032a155c98988f3116a1714c0c8abb137606a47db400f801218cc00d801100c223540734009832a0324070800f001206540b4801100d223ac11a88ef10520d149818aba801f01a44758009046a077c41497ad001208d403488eb014e20a4be3800901c20c6c31980252ad6003a012c009046a038403488eb105208442ae80f4801f1c7c008806911d622f411a88f510ba23cc45a88a5112220a40ca838b0422157401f81d526060ccca62960d136a0c741928323082a104407f800f047e223496c80251de6076c00585b302c627dc0d587b717160b1c8f040e1801208d403488eb10520382004c1df00d223ac44880a7039200c40b9800b07723084004811b18f2320449a8be28013077c03488eb11220724018817300160ee461080a7032a02ac1c5883f105200440048c8103822f8a0e4c0ab1bba05cc053844f00d223ac414800b039238c45f741c980d2077c47a885d11e622d447580111e162f8c5f38bcd1f1649940e4803f039905ce0ca80ab071605ca0efc01f00d223ac414823501c208d40ca801100d223ac18a8829117a3b1c0eb94f300d223ac448882926060cdc3e98aba83af4c0c5f541d588260cf201ec107007a2a640c1800a83a3165c00541cf873a002a0cac1cf032a00440e88d571fbe2c7a0cac6330329074631988eb00d206560308ddd01cd04a62db812709be0e942b18a8112e646940ca94c31c4604a438793710d4d073e31982ba839b19ec7fa41cb86764a1c8d4417b834a072c005875701e615ac8fd87fd02f64a920e5c5b90ad606a41779013230905ee00580f3121e229c94c890909d21c2c38783a702f64afa0bec0a702f9071620f8d4a838715bcb6941bf846a007c1218c96836f1544018419781fe06da0c0c1972a7e06020cdc1710335024e0148092832f1d7c15a95d90fd21fac92b885b0672065c1e741b7982a4c140a788270f4616620d7c389024d068e0838c148337430c0b94191a30e460c2be907282cf06640b34005800a48120c2c00514e9060e0028fae82ff001419f417b800a1b220bcc00513a505ce00295d282db00141364169800a29ca0b2c0051b25056600293e8829b00146874149800a0f4a09fc0051f0904e6002922a824f00143b4410b800a1c5207ec3bd090e037e222876d0b7e454206ac321182d031684d90350afa4262060c06911d620a40609487046a335a060c0a70e822b7c388801c80a3018431187410182521c0628051085638cca5793e3202a269c9578121057e3ce2062d41b00c1030603080c1290e00140cc80790c46506cbdc80c500ba4d2490985b101aa0f4c95c916481ab5ee402e80792ece0bea060c0610e8204841bc8199290e384490583bd00ba4f8c15f892c80c30304030803101320354064c0050191035634a80df01fa157c34a80d52c1d03f60538bb3217a2c5a06fc6950e4a1d1447a88eb014e355c1ab8b4881ab355c58a40c981920daa043d32d054a5e72030c09901ce0dac06a9709006202640438c210826157c07380d50006037c34a874311d62e0461688bd06621d7ca048c2900c22f3206fc71f0e4a2e3a06ac03101321a54043800b0182029c610855f0772225c47995812a2e2e3a064ca7301cd030604c80e7034a0daa04cc087184e2e843928087001a030404c8115049a1d1c475883f25be0f7c7db8e9d17d20e44b2491c906fd030601880c1174203245b385591d19) (q (ReplayFast.packedGroup 6 0x36c1c38083019e02041ee83e706a60d2c085816524aa16ea091c0b9070e3c8462f919b22da002c05180a509de048c738806d0b8e010a091c00b0eae048400480af113a1e1c080411f8e4e42540dc890c8237078c0c040098012325a08cc0090335035600480d4822b0024973411180121dc2086c009146d04060048c9a81f3002421e40f78012302207ac00925d903b600483d481cf002489c40e38012436a070c0092191035e00490c281a7002435e40cd80125aba063c009148903060048a968173002463f40af80122e92055c009168d029e0048c2a814b002464840a380122bb204cc009160d024e0048aa0811f00245a9408980122d7a042c009166501f60048b6a80db002464f40698012305a028c00919a9011e0048cba808700245f6403f80122ca201dc00917f100960048ac680470024588401f80122bda00ec68b0061004684091b90afa46b2007c4f90015003602b85ed2e790026004800d00461d040ad803b0012521c11a800f2f02048c01d8023003a003cb5988eb10520024a4382352f020094b3e804316e5003e004800f00221a44090801e80770094004800d290e08d4011874100764c0c41888f5004a0024007800d290e0924011801d2d6642140368b83197100ee0ad8bfa804b002403c802500d223ac4488829001e0024311800d290e08d482380230e8208442ae807f0ca22a34689840d0d0a058c00540258012003c090801d001e0024311800d290e28e43a083790709007e00780090c460074006948714721d041bc80010046492c15f83bd0eda4564140917e80130034007838b00123c8418a8183003e05841778307207e0214026829d033e07c415c4009808e00740048025001600ec01f85c100a200443488fb5045e2f0a028c025001600ec023803f0012309c00495b1072a2fa2023c00f02d2003201fc00f054600740048ccb14de2f9c61f8691228a58ccbc08bbd042a01f201dc00900463262012c009004632640048be90012309c00685b3072a0c84012883510aa23ac034930f014500961ca800d001e0e2c151801d001220a441f930303820a1c008869100762f0a007c03f001a052c0078023001a01a447588291122009401f86230ca652ac0a580790ca212bc35686a900ba08d42d9831b081a1acc1c79295173e13a456f850d2f4500fe01180090c5e32645f48b43104a309a012c00d007e01a402381a5002e00743a0800d0046056c4a68031049e00242dc81af0202046447491f911d620a40af82e5004a234495f80510016530c59c880902825cbc96d85e10a8901462b088f510ba23a48fc800926c20c145f4932d184d011e00687410046056c004803f00d223ac41489e7140204a400591fb01ee13a4387808902bd00fe00687410046056c03488eb105223b401f800b008e04a40af82a712c60034004817a808f00fc00687410046056c03488eb1052004400e8009006239b40d2815f23f61764b5a824d195a4764ae29706807f00343a0802302b616e4abc84f9007e04547db81b10126463c51291c6807f39240064023804600f683885d48047029c028816f001a0f7c7ff400d801a066402380ab046a00f401f805100d223ac414930311e622d4474889b004600c400682492ffa411c19986fd16d22f9c1a6812117b617141b14047815608d401e803f00a201a44758829260623cc45a8023001a0924bfe9047003a2da45f3819902420d345eb403f807e00f4028403f807a00c434d800d015608d403488eb10524c0c018807902360b7a01ec00d015608d403c80f3007e011c34890852f0223ac5f38829007a010e021875d295d011e01f800d01e6008c05580790332007411a808f0022030405c9781008e2fda047c121019900fe00680f3033201e47b0400d801a01a447a885d11e622d44758829007e023c0b78009015608d4108930317aa099c561400d811e00fc0b7800d003a00245c48ab117862ef484288f311ea22d442e8266811f00fc05380230012000c2da808f0132158c0559037060d023e01185d1007f00240528099003a1c8c01f80ab011e1534160408f815608d4004964d00e6592a01fc0a5007e008c00e8009232a02ac11a808f0aae2ef41978cca811f0024052808f11d620a405582350219029601f802300d223ac4798829114a22d40529195015e02ac11a83390422317c2ab820d001502be004819c814b01a44758829001200fc3a080a5158606fc98140a580d223ac448882900122d340ba8bf4807f0294057806911d62244004803f018e2d3456140c780d200fc475882900124c14c1689e101a62b42057c0a500d223ac4148009015e031c0ba8bd4818f01a447588290046031c06981dd17ce16d405582350dda0ce407f8127058a03e4c11870f05b9034e03488eb1052004401182a3001225245619303046e01f2063c8e923f200241ad88f3116a16ac0f194b8815f00240ba8c10814b00240068b8915622f1405181dd16f1028e00e8009210a2f0a021c05d071e2e7c35980a480470aec011823d208e00740558157008603ccb53803100a24d24034851d11d61acc41483330df619ac0eb4043815601e4011823d1b22010c03488eb10524c0c7c580f48087411c0ab97bb0932188c00e946d03321d04028873f0ca2017450780c70272162c0b68149008500f6b3e930301c5008e05582350146) (ReplayFast.packedGroup 6 0x8c1c580930636039c03680450085024e03c80091bba022a011c01f081a038c011941b0012022c6ee80e3063602da011c03901ce16a4468890d081a008c822802101a9008e11a865701f1007e206803901c6000c00f80b9019a026404980eb004608f440540238eaa1bdc011854f15cd03ae001803901c603b43aa88d1121a03aa049c03900fa043404991e681d7000c08d802300435b1401040cd803e01e407c8003013f027c07180cd1015026601c80510eaa026404480e3124a443c00482350cad007e001803901c6039c0888047007603ac00f41118072039c00180e302221ff444980d702c6451a06bc0e3000649c401c80e70006038c06b41118072039c00180e3023e044406bc0ed020e0e5406b81d8823f00e4073800301c6058c5f387fd00f2495c0048243067103d6130877281c7038c0708623007201b405580f50296194c02180a7046a05aa07ac0e301c201e405280b9013e095c02140e3808603d401c875b01c6047ca438009017201b4121812a823f038c07a80390eb608d408f8009017201b4095c39506420ccc1a29273104e24341498fd11aaa0da4080411f846a038c07a80390ebe01e4a0d840d06420ccc4178829112e215408f80471f1e31e208fc107025503d605180f50242001207ac007008600e403680b901ea029c052839502d205b405140f58b821d7c190811f001203d4053411f823e0e54053411f89da047c04b810082db05440d1416ba4e60aa47b3411b820e046a005cd110015059e8c890750afa462a0b2c5c9215d027e04f80b881db03b4023407b8af6511c0488fb300f63a820b1c025020e00ea032c039014e01b40b18043072a04842dc80b909da16dc052811f0202585c11a872900c9058e2db8121001200e40528043014e01b40ad8e3124e60e54413829323f23f4484a810082c3010c0ad91fc80eb01d4005404d809a0cca09ec4c110ed04ae27585128223000c93840ed820e008a04dc0ed0386026c05c8107025603b40e180a281db026c095820500f2001c00480f9021a093c3588139085203b432690f3118a0dc4418967d022104ae2db81ae813703fc633401badaa43b2006c01b0256003202cc1f71d85014e08c81d080371034006805300b21214211841b08fe137c00480390136056c00d80e101ce000c112401b8036012409e81bd127206120adc243001104f600d8379027a00bc1298b3904de397c8e7413d86f200e406983bd0daa08840f3409b801a0164242842308fe006c46e81bd01360de40f7409b800e0e24b0e87c080b3014c09c800880a701e40069839186a585c02c8053038a1a0436f809a80a7003400d822100a63dd204dc62130023ce202cc00d2c2e109c0039104801b00340808141001a0404210809a801b01640b08163090a003409e815b0b8a08bcb69868d1851056e3468c8e827b003401c868d193900360b184850e9a1c74b6996f7011a058402c84c91ce6003401c833b188a33646678b0d04c20c7c0f188cd1ac1003601c833b001a30fc09e822f0e26440407f815a801b5aac06785c5073657a473b82870019058e0b08059011a00e40a0813919b2332c2e296d5188639acb898b0b23362d8a0b0cfe102c202343468ba082c33f845d1415f801e056e08c852480b3137c02c8d63031e3e544db873702763b0c0ad807902bb050409c8bc282b716f4ba98079028204e4621822f19b105662e281233031018e2278062806311ec018415788fa00c20a6c457006105262308030828f118c01841418d2600c209cc699006104a621d803082471554018400b8b3a002a090c5b3001504662d8800a822f16bc00540a98152082a089c72f24d903c628280f0821702340b340f58a9e064a010c5a9004103c6001831b0b4a0e24078407f807201fa078c1790015038e00380a6819b1d5401ec03900d9000e07a80e309f20334c11803d00061cf407180f52af2045a001c0030e52038c07a84f9019a168405780430746065c88a403d807a0402001c0cd01ea000c036403d819a1d7c03c803d0011024e04981e30109036e8db85392045033e053808d184d00f68628042807300f401c40b797ce511c8fe40a1858600c204dc68d001100e6146803881074ebc030403994c20404057808300720de400380ab2dca20b44608f3503320022041ca610459020660a8be6809b091c0554007870e01340bc800b02d20124003803102420024790831512366104b3284dd09ca03b421482fd016e07e41f3816b071a1a8c36081010d160f6a026c3150dd2001c61a8387062a31b48b2835d087e0dc460f4049980a0e1c6ed83150dd201248cd8007070e4bccb9583b5078901264478007040e5f2a003c08100920a740418ff71d8e0204024829d010602cc790830b23d6001c18a8808800f0204024829d0106033c18a82c7013601340508006819f02cc790896b0d8629240a340a182260572041cf2111cd001e11a809b00920b1c0368293009a113c15181230146041c003808313b60dc4702409f820e028a04dc049058e048436540838672209c97780af200a010a024c081070e0c5409082d505a201248b08119060d020604d8083062a0e1c16a80812ed60bdc17082d1024e3c84090903f0dda0c1c78992b90c6205342c58ab48107028404f809b01060f140784083862a0e1c0938f2109c61b94350829f1452))) (q (ReplayFast.packedGroup 6 0x106c0af8091049e00641ba813b26124ea400b97df2e5e23f42f0802f1c9d005e00193a902324c2400785231012005c09f800d004200f484e401f849e02440328119001e148c0af82f9003e019e8848e750292440a032c56d00050186001800f017d017e2b98002803f003400f405d80124ac47964023804638fa005d6b90015016e8c0800280630134018805b18f201146108e6b03c609945b9405b8072000c0228c21006231e40f1804d17660c7c0468c7b0486200c41540318006011402697530062200c00197531766016c08997571971016e0018835105246cc0468c7a8063000c02d805d011a01140018c21045e172408b85bd063e0e6c39485730c1a017c30784c92cfa076c9fb8d610062215c429826104f620dc439823b196652d4b41854102ad017602d80450006308411791b30b92045c2b9805e80b72e6c026d68d0005011600183770006023400182052e42011c026804500ba57cc636806100b605040ae8b0b1966245c66540618006081402282cd008a032202ec0032e4204e4121805b98da093c87b4059811607a2029ce051f7e051c7e24051811655f2027c44700b5013600195f3056631b4046898b05fe01261278b38802f000c04686e706021e6c13b848f0916005c01685690861011e4c58002808b5b54001401180220642019c44900b500c6395831f0736015c13e8d60805309d413980b1005204b2012c26102c9006e39684450246196498b861902720c6c401808b09d6143444a88c110ea2324324803104f6379200ac803154e4c5c0db8b92802337dc0a681668013000c023925f0e16009400a85210ece023400492170e6e1cd490c81190b6a479428a85b92da6011477e84db001a02546b58d31061e1b7c01980490036051478981d301be0042024c00323ca1454b69813501f9011e001925f0e1600940048015011a16e42da96d3231e094c00f90ed00350116001925f0e6a011a012c003004a497c39b8735243204642dc85b5008a011e370848f098a393a022c00324be1cdcb6991e5242e0234127807b0a2a1cd426d802f26aa35ac47e8c69005604ec12a80c5007a0a241de8165008a412c2be90f8808b1a34466403d80065b4c8f283bd2212442c87d85ed088900be246800d2212442c2989102804b000c92f87372da6023412785b50e6a486400f8c352cea202200dc0150012006c77e95370dd1006e0018fe1011a005429085b5003629a40a2801f2e5604b200dc015083602a43b382d900120b5c00a8521138237c401781250289005629194e30a4e56b400480150006001c60d81190ece4ea469886df01b2497c041870900363fb4c01840a803712349aa86a68033485c00140158006497c39a849101410026001801900124ea421193ae801300540048526802b000c80985b90b6a0054290801f00365cac92f8737259d007e001925f0e6a0282004c0030032013c9d48060800f0234001c00900f2031c004801f01e6002400f810b290e000c04b82350202001c051803d0252011441482110666048c0f185c50dfa009455b4045807a007c458890d02b22f9c1ca93ef029e00fa021c07100e900961ca872917ce048ca92815880130094004919b003d0026021803d008a0022003c007014d01160038825014d00fe39492770b7a17240e74009800e009401c8009003e021401f807d008a069404440458642350448688290099009600380a70146010c01c806d003e040c1ca89130e5235047d59277014a04642de8567039e01643bb40078072001a011c56b09f624e46928104800f001c012802300060582012c965003d001e003801f009260e4368807f0006039c0128023803e012400397f501c1002e08c800a800f001c022948700450116011801f0072506c210807f084e189403c946d26925ee428e86c500ba04f41f69529039d00ee00780528047040400f804901f2002430c868d003e01240708965000600e4073922f00110086058928a803f00e401080e7003e0c6c011800701c60dc4012c0ab0f7602ba011c03b004a008c11a809e807700940118235003e001c01c80e30712093ca3680e703fa0f941f580d100ce4342012c023003e001c128831a80470084011823d003e001c044803900fa0c6c071811501c9008e0128d7900420c6c071802310150096010831b003e00e4071838923fa01a45f380f71421008e18d80e323fa058a010c0b900f2056c07180790012007c04d8339105a23040358101186e03c409c808b1185007e05380230042009400f80e306361d6447d92ef2ac22154190803923fa00ec0238087011d00ee18d80e323fa1d64472889711f64bbcab08855064200e4924854f022a021c0284021814e008c18d803901c6039c010803a804b029c011831b01c602e4012803901ce0086468890d00d200845f3402581c6029c011831b0072039c190802507160114060904503b208d41c780d302b65ffc03f86532c2e2a34138834f1a2501161ca869c804b02e406b80a6804702e4053801f01c6008c4168827106223048fc92ef008601e400487590ec2000c0b4803d0156091c0c4864a804701e40048e31014e01e4004801f0072038c034802300ca001401f8247004a0ccc46294d4804b208c42e807902e21d5400485e5048e59dc1128109061206ca011c01f01c6032c012401f814e02e401c801f01c6) (q (ReplayFast.packedGroup 6 0x2c00287270486588c5f1400b8012000401c8c808013013401c8009174e00143938243001201b4b118b70801313ac0c540018072013400880950016006400480790086179428a815f0002006c00c800900f2007c056848e801300640058043012a01e4503800900fa005c385800d0a450066032807d00f6028403e807b00ba00243858523001617940218269001a005c051812323ad005e19a91b680170254021800b002e01e4004801b0002006200dc079001201f4385852308fe003400d40178016010c032800900fa1c2c03d85230a4a017400680168037036c8d54017a356000406d400b80160046032801080172a545f380430a0a5e340058065002e006c00e815102a6055464985c9007e46d485f91b1121a20a4108824b00825fdc509401da0fa41fc54485c90a6614d4420925d1781006e0048a95029e006c07f8018802f2a540e7815f029e03fc00d400b8a2a16f4005872924ee2434414824b01fe005a00dca070101005612180152e75003e04b800f000a3252007c00500c2003c00ac39b000a46cc121822f104e015cb5284b3106606d417180768027025c5e1400f800a025c5d14005809a001c00786590d66004c330865f02ba008c00a80070cb2057434680a90dc24864b398005227e2ef42a78bac802b006c8e54013801e1ad435b86590ed61acc00a8013003727f46cd80888027022438580230cb21acc00980090a4a000400d801d2212440c29c8ff8803b001c12780ef024d006e011800901121c2c29280270836001c85d80112eb6026c60d810f109e000411a8fb31efe00840e385150149004e044870900461acc0038659003600740128fb3091a037401b801308620ff4353401380aa1b8426d86e30026012c4e0809d035a02ec031401d8046001c3768d210105006e0118273005a069c0414015800e003c32c876b2396010c0148015049e3ecc88180a321f500563b580430cb2472c003801d0e4e48641aa87e50ede023400d8169002900a63b580430d6619648e58007003a003c032809b001201f4385852301423bf40148127038e1b8c164835500ce090c3f24029849e3ecc033402780f2021c0049768800b01e40228004804b43743349102803b0134007806c802f01940af400f84c2005c0128017063e1c9c3aa800f004e01ac045801d0c3206dc27589910ebe22ea013c017001e007430c831f0e4e19643aa81290cda231c46588df0f4213a42778347023214bc053806523ad003e00b8619063e009c00783a300e1003e3938755068620d441c87a111be2324489866d0eea14fc27784eb0a5a003c03590310002057a013c68d002f1acc00b82a30052001c371833b0cb2093c047809f2fd20984384802701120502014c39b002e0c7c5c34017863e1ad435b86b3002e0e6cbbf883710ae598c1e54017800e00a419d8261063e1c9c32c876b0eaa00ec8888273005e02447348835105220fcb3e8241002e401411b829305321aa4409861701d2237a00bc33b063e1dacb3e8237008600bc80280910f9200ac7fe8017102242940618e7c805706ec470802e8053001c0344025863e0e6c3938343211220d2008c0110012006602d8524800304c40004017826a0002008c13b0001003e03f807918f10016006848c8003013400c8023008e004400c80290266017c0328017000e00040298073024200140244001808e004400c8029000253fc09b813300be019400380390a2a00ac0d080731f860094007402b9672502c49640178892112c01580b30259004602380190046026400b8007006200f412786ed000a24b40908019000e00d418b8033287e600c8ef8011030e06340a1403d8132001c59c803184ea09cc05a8c35005a463c02740178032019400380990636011c05b8075001e00e401e806b0062005c57a806f15f100f600c854d063e518c02880b0801f0c6c00c854d001e057402c803d00722f1201ec059015e02c410c803c80eb02dc023809901fe024c039c001010a01d4007807302ba022c8c494d3167101d6130812f0542171411780748127026413a8093028502de011801881635a445de40af9562518c581406380c61ea410b40a7a4524f940e8407580d6041c03a4095814e02545d3408d811a022c04840ad89860116004844d277613ec291401b808a006a00ac045002902ae02280ce814f01140e540a5808a03f2051c045262d027e02280bc800703ec001409b9ce6000a04cd4f70005025e08e8002806b00d40014095808a4a1a049c0451cbd024602288cc811f01142bd408d808a200a044d27b0005021e3a68002810b297c001407f8ade000a03ed25f000501ee39a800280f315a40014075808a2b4a038c045179901b60228b8080d701146104069808a27ea030c0451851010e02283bc807b01145c4403b808a2cba017c04517a9008e2ba8002803f4eac001401780622bca007c0311555002e28a8119001e018400b800700ca057c00f8523021e002a00fc003000e019408c800f0086008c01791111fc2000c08c800f0a46057c07f93a9003e278c02283bd081a123c609800d119a36d43b6402f82be043c08c800f202600860018119001e010c01180210e1a1d32010c003053e02b40bf87350e6e3ca411982c92781007e0018119001e148c20d93a905a627f401d40178006023400f80450006046400780650a46) (ReplayFast.packedGroup 2 0x1c0018039000232740268005001e002c004831f2dda5cec13c984c80170134002801500022e8a004c00100250016000800300c10006002800101550016003804d0002002c00280091741002e00080391931002618f839b01e90006000800900d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40470 : (runProg 6 (evenMask 217) (s40470,get4 s40470 0) p40470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h43 h64 h68 h76 h84 h90 h93 h102 h107 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40470 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,Z7222,(R u1 Z4 1)⟩,⟨Z798,Z4450,Z798,Z798⟩,⟨(R u65 Z1695 65),(R Z5561 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2485,(R Z6735 u68 68),Z2485,Z2485⟩⟩,⟨⟨Z285,Z3668,(R Z7368 u116 116),Z285⟩,⟨(R u20 Z977 20),Z4676,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1846,(R (R Z5716 u38 38) u102 102),Z1846,Z1846⟩,⟨(R Z2662 u116 116),(R Z6811 u68 68),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u26 Z446 26),Z3876,Z7549,(R u26 Z446 26)⟩,⟨(R u71 Z1174 71),Z5034,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R Z6018 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2949 121),Z6893,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z678 u30 30),Z4318,(R Z7741 u28 28),(R Z678 u30 30)⟩,⟨(R Z1471 u30 30),(R (R Z5432 u38 38) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2318,Z6378,Z2318,Z2318⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7032 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3533,Z7262,(R u65 Z27 65)⟩,⟨(R u65 Z840 65),Z4510,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1752,(R (R Z5598 u38 38) u102 102),Z1752,Z1752⟩,⟨(R u121 Z2535 121),(R Z6755 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3722,Z7412,(R u71 Z321 71)⟩,⟨(R Z1070 u93 93),Z4935,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1981 7),Z5761,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2758 117),(R Z6834 u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u43 Z512 43),Z3955,(R Z7586 u116 116),(R u43 Z512 43)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5225 u93 93),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2180,Z6098,Z2180,Z2180⟩,⟨(R u57 Z3020 57),Z6923,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z699,Z4348,(R (R Z7766 u28 28) u116 116),Z699⟩,⟨Z1564,(R (R Z5458 u38 38) u102 102),Z1564,Z1564⟩,⟨Z2348,Z6502,Z2348,Z2348⟩,⟨Z3339,Z7078,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,Z7302,(R u1 Z43 1)⟩,⟨(R u26 (R u20 Z878 20) 26),(R (R Z4546 u38 38) u102 102),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨Z1788,Z5637,Z1788,Z1788⟩,⟨Z2576,(R Z6774 u68 68),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z338 7),Z3780,(R Z7459 u116 116),(R u7 Z338 7)⟩,⟨Z1104,(R Z4972 u93 93),Z1104,Z1104⟩,⟨(R u71 Z2019 71),Z5823,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z6853 u68 68),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u76 Z591 76),Z4083,Z7615,(R u76 Z591 76)⟩,⟨(R Z1362 u28 28),(R (R Z5261 u38 38) u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u43 Z2207 43),(R Z6194 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3071,Z6959,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z725 7),(R Z4384 u93 93),(R Z7801 u116 116),(R u7 Z725 7)⟩,⟨(R Z1603 u93 93),Z5493,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2404,Z6602,Z2404,Z2404⟩,⟨Z3386,(R Z7132 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3632,Z7336,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z926 20),Z4626,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1827,Z5670,Z1827,Z1827⟩,⟨Z2620,(R Z6793 u68 68),Z2620,Z2620⟩⟩,⟨⟨(R u1 Z392 1),Z3837,Z7503,(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),Z5000,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2074,(R Z5962 u68 68),Z2074,Z2074⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z6875 u68 68),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z629,(R (R Z4210 u38 38) u102 102),(R (R Z7695 u28 28) u116 116),Z629⟩,⟨Z1384,Z5297,Z1384,Z1384⟩,⟨Z2259,Z6298,Z2259,Z2259⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6990 u116 116),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z772,(R Z4420 u93 93),(R Z7844 u116 116),Z772⟩,⟨Z1649,(R Z5531 u93 93),Z1649,Z1649⟩,⟨(R Z2452 u107 107),(R Z6716 u68 68),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3446,(R Z7178 u28 28),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3508,Z7233,(R u1 Z12 1)⟩,⟨(R u76 Z802 76),Z4467,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1704 65),(R Z5570 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2495,(R Z6741 u68 68),Z2495,Z2495⟩⟩,⟨⟨(R Z295 u102 102),Z3691,(R Z7381 u116 116),(R Z295 u102 102)⟩,⟨(R u20 Z986 20),Z4690,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1866 u68 68),(R (R Z5730 u38 38) u102 102),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2668,(R (R Z6816 u68 68) u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u26 Z460 26),Z3880,(R Z7562 u116 116),(R u26 Z460 26)⟩,⟨(R u20 Z1193 20),Z5041,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2151,Z6030,Z2151,Z2151⟩,⟨(R u121 Z2955 121),Z6897,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z683,(R (R Z4327 u38 38) u102 102),(R (R Z7746 u28 28) u116 116),Z683⟩,⟨(R u126 Z1542 126),Z5437,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2323,(R Z6394 u116 116),Z2323,Z2323⟩,⟨Z3317,Z7056,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,Z7275,(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R (R Z4516 u38 38) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1759 u102 102),(R (R Z5603 u38 38) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6759 u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3739,Z7418,(R u71 Z326 71)⟩,⟨Z1080,(R (R Z4955 u38 38) u102 102),Z1080,Z1080⟩,⟨(R u7 Z1990 7),Z5767,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z6839 u28 28) u68 68),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z525 76),Z4062,(R Z7591 u28 28),(R u76 Z525 76)⟩,⟨(R u57 Z1253 57),(R Z5233 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2187,Z6118,Z2187,Z2187⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6928,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z703,Z4367,Z7779,Z703⟩,⟨Z1578,Z5465,Z1578,Z1578⟩,⟨(R u62 Z2360 62),(R Z6526 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3353,Z7095,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3608,Z7309,(R u65 Z67 65)⟩,⟨Z897,Z4558,Z897,Z897⟩,⟨(R Z1815 u107 107),Z5646,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2584 u58 58),(R Z6779 u68 68),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z342 7),Z3789,(R Z7472 u116 116),(R u7 Z342 7)⟩,⟨Z1113,(R Z4978 u93 93),Z1113,Z1113⟩,⟨Z2030,Z5837,Z2030,Z2030⟩,⟨(R u120 Z2856 120),(R Z6859 u68 68),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4097,(R Z7625 u116 116),(R u76 (R Z596 u68 68) 76)⟩,⟨(R Z1366 u28 28),(R (R Z5267 u38 38) u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u43 Z2212 43),Z6218,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6965,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4394 u93 93),Z7812,(R u71 Z739 71)⟩,⟨Z1614,Z5508,Z1614,Z1614⟩,⟨(R u43 Z2413 43),Z6634,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3413,Z7148,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3642,Z7340,(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,Z4646,Z943,Z943⟩,⟨Z1831,Z5692,Z1831,Z1831⟩,⟨Z2632,(R Z6797 u68 68),Z2632,Z2632⟩⟩,⟨⟨(R u1 Z402 1),Z3858,Z7513,(R u1 Z402 1)⟩,⟨(R u7 Z1145 7),(R (R Z5006 u38 38) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R Z5974 u68 68),Z2083,Z2083⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R Z6881 u68 68) u116 116),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z647,Z4221,Z7715,Z647⟩,⟨Z1390,Z5306,Z1390,Z1390⟩,⟨Z2282,Z6330,Z2282,Z2282⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z6998 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4426 u38 38) u102 102),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1657 u128 128),(R (R (R Z5536 u38 38) u93 93) u102 102),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2458,(R Z6720 u68 68),Z2458,Z2458⟩,⟨Z3454,Z7190,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R Z7246 u116 116),(R u65 Z19 65)⟩,⟨Z811,Z4474,Z811,Z811⟩,⟨Z1720,(R Z5576 u93 93),Z1720,Z1720⟩,⟨(R Z2504 u128 128),(R (R Z6746 u68 68) u116 116),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z3708,Z7398,(R u7 Z305 7)⟩,⟨(R (R u20 Z996 20) u28 28),Z4706,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R (R Z1870 u68 68) u116 116),(R (R Z5736 u38 38) u102 102),(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨(R u20 Z2675 20),(R Z6821 u68 68),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z473,Z3885,Z7572,Z473⟩,⟨(R u120 Z1217 120),Z5056,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2160 u58 58),(R Z6062 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2962 121),Z6901,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z687,Z4332,(R Z7751 u28 28),Z687⟩,⟨Z1554,(R (R Z5443 u38 38) u102 102),Z1554,Z1554⟩,⟨Z2334,Z6422,Z2334,Z2334⟩,⟨Z3323,Z7063,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3570,(R Z7288 u116 116),Z35⟩,⟨(R u65 Z856 65),(R (R Z4526 u38 38) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1763 u102 102),Z5610,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6764 u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3759,(R Z7434 u28 28),(R u71 Z330 71)⟩,⟨Z1088,Z4960,Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z5773,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2790 62),(R (R Z6843 u28 28) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4068 u93 93),(R (R Z7595 u28 28) u116 116),(R u76 Z575 76)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5242,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u43 Z2194 43),Z6150,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z6936 u28 28),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4374 u93 93),Z7788,(R u7 Z710 7)⟩,⟨Z1586,Z5471,Z1586,Z1586⟩,⟨(R u126 Z2380 126),(R Z6550 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3373,Z7103,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R Z7322 u28 28),(R u65 Z71 65)⟩,⟨(R Z913 u84 84),Z4567,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1819,(R (R Z5656 u38 38) u102 102),Z1819,Z1819⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z6783 u28 28) u68 68),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z363 71),Z3818,Z7490,(R u71 Z363 71)⟩,⟨(R Z1124 u118 118),Z4985,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2053 u38 38) u56 56),Z5845,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u120 Z2860 120),(R Z6865 u68 68),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z609,Z4115,Z7631,Z609⟩,⟨Z1373,Z5272,Z1373,Z1373⟩,⟨(R u43 Z2244 43),Z6234,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3120 u128 128),Z6973,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4400 u93 93),Z7823,(R u71 Z746 71)⟩,⟨Z1633,(R Z5513 u93 93),Z1633,Z1633⟩,⟨Z2435,Z6674,Z2435,Z2435⟩,⟨Z3424,Z7155,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3651,(R Z7353 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z966 u84 84),Z4651,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1835,Z5700,Z1835,Z1835⟩,⟨Z2652,(R Z6802 u68 68),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z422 65),Z3862,(R Z7522 u28 28),(R u65 Z422 65)⟩,⟨(R u71 Z1158 71),Z5014,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z5986 u68 68),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u57 Z2941 57),Z6885,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z652,Z4231,(R Z7725 u116 116),Z652⟩,⟨(R u76 Z1426 76),(R (R (R Z5420 u38 38) u93 93) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2286 76),Z6350,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3232 u64 64),Z7016,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z787,Z4438,Z787,Z787⟩,⟨(R u1 Z1666 1),(R Z5543 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2469,(R Z6726 u68 68),Z2469,Z2469⟩,⟨Z3469,(R Z7200 u116 116),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R Z7254 u28 28),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),Z4490,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1735 u38 38),(R (R Z5587 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2509 57),(R Z6751 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3715,Z7405,(R u7 Z317 7)⟩,⟨(R Z1046 u53 53),(R Z4923 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1911 117),(R (R Z5742 u38 38) u102 102),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u20 Z2682 20),(R (R Z6829 u28 28) u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z484,(R Z3919 u93 93),Z7579,Z484⟩,⟨(R u120 Z1228 120),Z5216,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2171,Z6078,Z2171,Z2171⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6919,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z692,Z4342,(R (R Z7761 u28 28) u116 116),Z692⟩,⟨Z1559,Z5453,Z1559,Z1559⟩,⟨(R Z2344 u125 125),Z6466,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3327,(R Z7072 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3577,Z7295,(R u1 Z39 1)⟩,⟨(R u26 Z869 26),(R (R Z4532 u38 38) u102 102),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u43 Z1770 43),Z5626,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2566,(R (R Z6769 u28 28) u68 68),Z2566,Z2566⟩⟩,⟨⟨Z334,Z3764,(R (R Z7451 u28 28) u116 116),Z334⟩,⟨(R Z1097 u30 30),(R Z4967 u93 93),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2012 71),Z5782,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2846 u53 53) u56 56),(R Z6848 u68 68),(R (R Z2846 u53 53) u56 56),(R (R Z2846 u53 53) u56 56)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4078 u38 38) u102 102),Z7602,(R u76 Z582 76)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5252,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u43 Z2198 43),Z6178,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u121 Z3055 121),Z6942,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4379 u38 38) u93 93) u102 102),(R Z7794 u116 116),(R u7 Z719 7)⟩,⟨Z1598,Z5483,Z1598,Z1598⟩,⟨(R u126 Z2393 126),(R Z6559 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3380,Z7124,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3617,Z7329,(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,Z4586,Z917,Z917⟩,⟨Z1823,(R (R Z5662 u38 38) u102 102),Z1823,Z1823⟩,⟨Z2613,(R Z6788 u68 68),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z370 71),Z3825,Z7496,(R u71 Z370 71)⟩,⟨(R Z1128 u118 118),(R (R Z4991 u38 38) u102 102),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2061,Z5856,Z2061,Z2061⟩,⟨(R u117 Z2865 117),(R Z6869 u68 68),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z621,Z4195,(R Z7688 u28 28),Z621⟩,⟨Z1377,Z5287,Z1377,Z1377⟩,⟨(R u43 Z2250 43),Z6258,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6979,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z754,(R Z4415 u93 93),(R Z7830 u116 116),Z754⟩,⟨Z1640,(R Z5519 u93 93),Z1640,Z1640⟩,⟨(R Z2448 u107 107),(R Z6702 u116 116),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3430,(R Z7168 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z268,Z3661,(R Z7359 u28 28),Z268⟩,⟨(R u20 Z971 20),Z4670,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1839,(R (R Z5710 u38 38) u102 102),Z1839,Z1839⟩,⟨Z2658,(R Z6807 u68 68),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z430 65),Z3868,Z7533,(R u65 Z430 65)⟩,⟨(R u71 Z1167 71),Z5020,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),(R Z6002 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2945 57),Z6889,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z663,Z4251,(R Z7734 u28 28),Z663⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5425 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2295,(R Z6363 u28 28),Z2295,Z2295⟩,⟨Z3254,Z7021,Z3254,Z3254⟩⟩,⟨⟨Z794,Z4443,Z794,Z794⟩,⟨(R u1 Z1675 1),(R Z5549 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2479 u64 64),(R Z6731 u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3473,(R Z7213 u116 116),Z3473,Z3473⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,Z7223,(R u1 Z5 1)⟩,⟨Z799,Z4452,Z799,Z799⟩,⟨(R u65 Z1698 65),(R Z5565 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2487,(R Z6737 u68 68),Z2487,Z2487⟩⟩,⟨⟨Z287,Z3670,(R Z7375 u116 116),Z287⟩,⟨(R u20 Z980 20),Z4686,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1849,(R (R Z5725 u38 38) u102 102),Z1849,Z1849⟩,⟨(R Z2663 u116 116),(R Z6813 u68 68),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u26 Z450 26),Z3877,(R Z7550 u116 116),(R u26 Z450 26)⟩,⟨(R u71 Z1175 71),Z5036,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2131 u107 107),(R (R Z6022 u68 68) u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2951 121),Z6894,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z679,Z4319,(R Z7742 u28 28),Z679⟩,⟨(R Z1472 u30 30),Z5433,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2319,Z6382,Z2319,Z2319⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7036 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3534,(R Z7263 u116 116),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),Z4511,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1753,(R (R Z5600 u38 38) u102 102),Z1753,Z1753⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6756 u68 68),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3733,(R Z7413 u28 28),(R u71 Z322 71)⟩,⟨Z1076,Z4936,Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z5762,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2761 117),(R Z6835 u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z514 u12 12),Z3967,(R Z7588 u28 28),(R Z514 u12 12)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5227 u93 93),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2183,Z6102,Z2183,Z2183⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6925,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z700,Z4350,Z7772,Z700⟩,⟨Z1566,(R (R Z5459 u38 38) u102 102),Z1566,Z1566⟩,⟨(R u62 Z2351 62),Z6506,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3341,Z7079,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,Z7303,(R u1 Z44 1)⟩,⟨(R u26 (R u20 Z879 20) 26),(R (R Z4547 u38 38) u102 102),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1797,Z5638,Z1797,Z1797⟩,⟨Z2579,(R Z6775 u68 68),Z2579,Z2579⟩⟩,⟨⟨(R u7 Z339 7),Z3782,Z7469,(R u7 Z339 7)⟩,⟨Z1105,(R Z4973 u93 93),Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z5826,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R (R Z6854 u68 68) u116 116),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4084,(R Z7616 u116 116),(R u76 (R Z593 u68 68) 76)⟩,⟨(R Z1363 u28 28),(R (R Z5262 u38 38) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u43 Z2208 43),Z6198,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6960,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z728,(R Z4390 u93 93),(R Z7806 u116 116),Z728⟩,⟨Z1604,Z5494,Z1604,Z1604⟩,⟨(R u43 Z2406 43),Z6610,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3388,(R Z7134 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3633,Z7337,(R Z163 u12 12)⟩,⟨Z928,Z4630,Z928,Z928⟩,⟨Z1828,Z5680,Z1828,Z1828⟩,⟨Z2623,(R Z6794 u68 68),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z395 1),Z3840,Z7508,(R u1 Z395 1)⟩,⟨(R u7 Z1139 7),(R (R Z5002 u38 38) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2075 120),(R Z5963 u68 68),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R Z6876 u68 68) u116 116),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z632,(R (R Z4212 u38 38) u102 102),Z7701,Z632⟩,⟨Z1386,Z5298,Z1386,Z1386⟩,⟨Z2279,(R Z6310 u28 28),Z2279,Z2279⟩,⟨(R u126 Z3205 126),(R Z6992 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z774,Z4422,(R Z7849 u116 116),Z774⟩,⟨(R Z1654 u128 128),(R (R (R Z5532 u38 38) u93 93) u102 102),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2453 u107 107),(R Z6717 u68 68),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3447,Z7179,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3512,Z7235,(R u1 Z15 1)⟩,⟨(R u76 Z803 76),(R (R Z4469 u38 38) u102 102),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1706,(R Z5571 u93 93),Z1706,Z1706⟩,⟨Z2498,(R Z6743 u68 68),Z2498,Z2498⟩⟩,⟨⟨(R Z296 u102 102),Z3692,(R Z7390 u116 116),(R Z296 u102 102)⟩,⟨(R u20 Z989 20),Z4692,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z1867 u68 68) u116 116),(R (R Z5731 u38 38) u102 102),(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨Z2669,(R Z6817 u68 68),Z2669,Z2669⟩⟩,⟨⟨(R Z462 u12 12),Z3881,(R Z7564 u116 116),(R Z462 u12 12)⟩,⟨(R Z1206 u56 56),Z5042,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2154,Z6038,Z2154,Z2154⟩,⟨(R u121 Z2956 121),Z6898,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z684,(R (R Z4328 u38 38) u102 102),(R Z7748 u28 28),Z684⟩,⟨(R u126 Z1546 126),Z5438,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2326,Z6398,Z2326,Z2326⟩,⟨Z3318,(R Z7058 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R Z7276 u116 116),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R (R Z4522 u38 38) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u102 102),(R (R Z5606 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2547 121),(R Z6760 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3741,Z7419,(R u71 Z327 71)⟩,⟨Z1082,Z4956,Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z5768,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z6840 u28 28) u68 68),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z531,Z4063,(R Z7592 u28 28),Z531⟩,⟨(R u57 Z1254 57),(R (R Z5236 u38 38) u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2188,Z6122,Z2188,Z2188⟩,⟨(R u57 Z3031 57),Z6929,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z704,(R Z4370 u93 93),(R Z7780 u116 116),Z704⟩,⟨Z1579,Z5466,Z1579,Z1579⟩,⟨(R u62 Z2364 62),(R Z6534 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3355,Z7096,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3609,Z7311,(R u65 Z68 65)⟩,⟨Z909,Z4559,Z909,Z909⟩,⟨(R Z1816 u107 107),Z5652,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2585 u58 58),(R Z6780 u68 68),(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u7 Z343 7),Z3792,(R Z7481 u116 116),(R u7 Z343 7)⟩,⟨Z1114,(R (R Z4980 u38 38) u102 102),Z1114,Z1114⟩,⟨Z2035,Z5838,Z2035,Z2035⟩,⟨(R u120 Z2857 120),(R Z6860 u68 68),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4099,Z7627,(R u76 (R Z597 u68 68) 76)⟩,⟨Z1368,Z5269,Z1368,Z1368⟩,⟨(R u43 Z2213 43),Z6222,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3107,Z6967,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z740 71),(R Z4396 u93 93),(R Z7813 u116 116),(R u71 Z740 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5509 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2429,Z6638,Z2429,Z2429⟩,⟨Z3415,(R Z7150 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3644,(R Z7341 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,Z4647,Z958,Z958⟩,⟨Z1832,Z5693,Z1832,Z1832⟩,⟨Z2634,(R Z6798 u68 68),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z415 65),Z3859,Z7515,(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),(R (R Z5007 u38 38) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z5975 u68 68),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 Z2938 57),(R Z6882 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z649 u93 93),Z4222,(R Z7716 u116 116),(R Z649 u93 93)⟩,⟨Z1391,Z5312,Z1391,Z1391⟩,⟨(R u76 Z2283 76),Z6335,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3211,Z7003,Z3211,Z3211⟩⟩,⟨⟨Z782,(R (R Z4427 u38 38) u102 102),Z782,Z782⟩,⟨(R Z1658 u128 128),(R (R (R Z5537 u38 38) u93 93) u102 102),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2459,(R (R Z6721 u28 28) u68 68),Z2459,Z2459⟩,⟨Z3456,Z7195,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R Z7248 u28 28),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),Z4482,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,(R Z5579 u93 93),Z1726,Z1726⟩,⟨(R Z2505 u128 128),(R Z6748 u68 68),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z3710,Z7399,(R u7 Z306 7)⟩,⟨Z1023,Z4708,Z1023,Z1023⟩,⟨Z1871,(R (R Z5737 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u20 Z2676 20),(R Z6822 u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u76 Z477 76),Z3886,Z7575,(R u76 Z477 76)⟩,⟨Z1222,(R Z5208 u93 93),Z1222,Z1222⟩,⟨(R Z2161 u58 58),Z6070,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z2963 121),Z6909,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z689,Z4338,(R (R Z7752 u28 28) u116 116),Z689⟩,⟨Z1555,Z5447,Z1555,Z1555⟩,⟨Z2336,Z6434,Z2336,Z2336⟩,⟨Z3324,Z7064,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R Z7290 u116 116),(R u1 Z36 1)⟩,⟨Z859,(R (R Z4527 u38 38) u102 102),Z859,Z859⟩,⟨(R Z1764 u102 102),Z5615,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2560,(R Z6765 u68 68),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z331 71),Z3760,(R Z7442 u116 116),(R u71 Z331 71)⟩,⟨Z1089,Z4964,Z1089,Z1089⟩,⟨(R u7 Z1997 7),Z5774,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2825,(R (R Z6844 u28 28) u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z576 76),Z4071,(R Z7596 u28 28),(R u76 Z576 76)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5245,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u43 Z2195 43),Z6154,(R u43 Z2195 43),(R u43 Z2195 43)⟩,⟨(R u121 Z3045 121),Z6937,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4375 u93 93),(R Z7789 u116 116),(R u7 Z713 7)⟩,⟨Z1588,Z5472,Z1588,Z1588⟩,⟨(R u126 Z2384 126),(R Z6554 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3375,Z7104,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z7323,Z88⟩,⟨(R (R Z914 u84 84) u90 90),Z4570,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1820,(R (R Z5657 u38 38) u102 102),Z1820,Z1820⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6784 u68 68),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z364 71),Z3821,(R Z7491 u28 28),(R u71 Z364 71)⟩,⟨(R Z1125 u118 118),Z4986,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2054 u38 38) u56 56),Z5846,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u117 Z2862 117),(R Z6866 u68 68),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z615,Z4118,Z7639,Z615⟩,⟨Z1374,Z5275,Z1374,Z1374⟩,⟨(R u43 Z2245 43),Z6238,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6975,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4402 u93 93),(R Z7825 u116 116),(R u71 Z748 71)⟩,⟨Z1634,(R Z5514 u93 93),Z1634,Z1634⟩,⟨Z2437,Z6678,Z2437,Z2437⟩,⟨Z3425,(R Z7156 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3654,(R Z7354 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z967 u84 84),Z4654,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1836,Z5701,Z1836,Z1836⟩,⟨Z2655,(R Z6803 u68 68),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z424 65),Z3863,(R Z7523 u28 28),(R u65 Z424 65)⟩,⟨(R u71 Z1161 71),Z5015,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R (R Z5990 u28 28) u68 68),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u57 Z2942 57),Z6886,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z653,Z4234,Z7727,Z653⟩,⟨Z1427,(R Z5421 u93 93),Z1427,Z1427⟩,⟨(R u76 Z2287 76),Z6354,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3233 u64 64),Z7018,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z788,Z4439,Z788,Z788⟩,⟨(R u1 Z1668 1),(R Z5544 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2472,(R Z6727 u68 68),Z2472,Z2472⟩,⟨Z3470,Z7202,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,(R (R Z7255 u28 28) u116 116),(R u65 Z24 65)⟩,⟨(R u1 Z827 1),Z4491,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1740,Z5592,Z1740,Z1740⟩,⟨(R u57 Z2516 57),(R Z6752 u68 68),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3716,Z7408,(R u71 Z318 71)⟩,⟨(R Z1049 u53 53),(R (R Z4926 u38 38) u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1914 117),(R (R Z5745 u38 38) u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u20 Z2686 20),(R Z6830 u68 68),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R Z491 u90 90),Z3923,Z7581,(R Z491 u90 90)⟩,⟨(R Z1229 u84 84),Z5217,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2173,Z6082,Z2173,Z2173⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6920,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z693,Z4343,(R Z7763 u28 28),Z693⟩,⟨Z1560,(R (R Z5454 u38 38) u102 102),Z1560,Z1560⟩,⟨(R Z2345 u125 125),Z6478,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3328,Z7073,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3579,(R Z7297 u28 28),(R u1 Z40 1)⟩,⟨(R u26 Z873 26),(R (R Z4534 u38 38) u102 102),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u43 Z1773 43),Z5627,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2567,(R Z6770 u68 68),Z2567,Z2567⟩⟩,⟨⟨(R u7 Z335 7),Z3775,Z7456,(R u7 Z335 7)⟩,⟨(R Z1101 u30 30),(R (R (R Z4968 u38 38) u93 93) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2013 71),Z5788,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6849 u68 68),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4079 u38 38) u102 102),(R Z7603 u116 116),(R u76 Z584 76)⟩,⟨Z1341,Z5253,Z1341,Z1341⟩,⟨(R u43 Z2200 43),Z6182,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u121 Z3057 121),Z6947,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4380 u38 38) u93 93) u102 102),Z7798,(R u7 Z720 7)⟩,⟨(R Z1600 u93 93),Z5486,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2396 u102 102),(R (R Z6562 u28 28) u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3382,(R Z7126 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3618,Z7332,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z919 20),Z4587,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1824,Z5665,Z1824,Z1824⟩,⟨Z2614,(R Z6789 u68 68),Z2614,Z2614⟩⟩,⟨⟨(R Z386 u68 68),Z3830,Z7498,(R Z386 u68 68)⟩,⟨Z1129,Z4992,Z1129,Z1129⟩,⟨(R u120 Z2062 120),Z5868,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z2868,(R Z6870 u68 68),Z2868,Z2868⟩⟩,⟨⟨Z623,(R Z4199 u93 93),(R Z7690 u28 28),Z623⟩,⟨Z1378,Z5292,Z1378,Z1378⟩,⟨Z2253,Z6278,Z2253,Z2253⟩,⟨(R u62 Z3181 62),(R Z6980 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z758,(R Z4416 u93 93),Z7831,Z758⟩,⟨Z1643,(R Z5520 u93 93),Z1643,Z1643⟩,⟨(R Z2449 u107 107),(R Z6713 u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3441,(R Z7170 u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3663,Z7364,(R Z269 u38 38)⟩,⟨(R u20 Z973 20),Z4671,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1842,(R (R Z5711 u38 38) u102 102),Z1842,Z1842⟩,⟨Z2659,(R (R Z6808 u28 28) u68 68),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z431 65),Z3873,(R Z7537 u116 116),(R u65 Z431 65)⟩,⟨(R u71 Z1169 71),Z5029,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),(R Z6006 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2946 57),Z6890,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z665,(R Z4314 u93 93),(R Z7737 u28 28),Z665⟩,⟨Z1461,(R Z5426 u93 93),Z1461,Z1461⟩,⟨Z2308,Z6366,Z2308,Z2308⟩,⟨Z3255,(R Z7025 u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u76 Z795 76),Z4445,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1689 65),(R Z5550 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2480 u64 64),(R Z6732 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3475,(R Z7217 u28 28),Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3503,Z7224,(R u1 Z6 1)⟩,⟨Z800,Z4462,Z800,Z800⟩,⟨(R u65 Z1700 65),(R Z5566 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,(R (R Z6738 u28 28) u68 68),Z2489,Z2489⟩⟩,⟨⟨Z290,Z3689,Z7378,Z290⟩,⟨(R u20 Z982 20),Z4687,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1855,(R (R Z5726 u38 38) u102 102),Z1855,Z1855⟩,⟨(R Z2664 u116 116),(R Z6814 u68 68),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u26 Z457 26),Z3878,(R Z7559 u116 116),(R u26 Z457 26)⟩,⟨Z1182,Z5037,Z1182,Z1182⟩,⟨Z2136,(R (R Z6023 u68 68) u116 116),Z2136,Z2136⟩,⟨(R u121 Z2952 121),Z6895,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z680,Z4322,(R Z7743 u28 28),Z680⟩,⟨Z1473,Z5435,Z1473,Z1473⟩,⟨Z2320,Z6386,Z2320,Z2320⟩,⟨(R (R Z3261 u125 125) u128 128),Z7050,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,Z7267,(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R (R Z4514 u38 38) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1754,(R (R Z5601 u38 38) u102 102),Z1754,Z1754⟩,⟨(R u121 Z2541 121),(R Z6757 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3735,Z7414,(R u71 Z324 71)⟩,⟨Z1077,(R Z4952 u93 93),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z5763,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2764 117),(R Z6836 u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u76 Z520 76),Z4054,(R Z7589 u28 28),(R u76 Z520 76)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5228 u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2185,Z6106,Z2185,Z2185⟩,⟨(R u57 Z3022 57),Z6926,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z701,Z4362,Z7777,Z701⟩,⟨Z1569,(R (R Z5462 u38 38) u102 102),Z1569,Z1569⟩,⟨(R u62 Z2354 62),Z6518,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3351,Z7082,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,Z7307,(R u1 Z45 1)⟩,⟨(R u26 Z881 26),(R (R Z4548 u38 38) u102 102),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R Z1813 u107 107),Z5642,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2581 u58 58),(R Z6776 u68 68),(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u7 Z340 7),Z3783,Z7470,(R u7 Z340 7)⟩,⟨Z1107,(R Z4974 u93 93),Z1107,Z1107⟩,⟨(R u71 Z2022 71),Z5827,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6856 u68 68),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4091,Z7619,(R u76 (R Z594 u68 68) 76)⟩,⟨(R Z1364 u28 28),(R (R Z5263 u38 38) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u43 Z2209 43),Z6202,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6961 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4391 u93 93),Z7808,(R u71 Z733 71)⟩,⟨(R Z1605 u93 93),Z5498,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u43 Z2407 43),Z6614,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3390,(R (R Z7135 u28 28) u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z194,Z3635,Z7338,Z194⟩,⟨Z932,Z4642,Z932,Z932⟩,⟨Z1829,Z5686,Z1829,Z1829⟩,⟨Z2625,(R Z6795 u68 68),Z2625,Z2625⟩⟩,⟨⟨(R u1 Z396 1),Z3841,(R Z7510 u116 116),(R u1 Z396 1)⟩,⟨(R u7 Z1141 7),(R (R Z5004 u38 38) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2076 120),(R Z5966 u68 68),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z6878 u68 68),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨Z638,Z4214,(R Z7703 u116 116),Z638⟩,⟨Z1388,Z5301,Z1388,Z1388⟩,⟨Z2280,Z6314,Z2280,Z2280⟩,⟨(R u126 Z3206 126),(R Z6995 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z778,Z4423,(R Z7852 u116 116),Z778⟩,⟨(R Z1655 u128 128),(R (R (R Z5534 u38 38) u93 93) u102 102),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2454,(R Z6718 u68 68),Z2454,Z2454⟩,⟨Z3449,Z7185,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3515,Z7240,(R u1 Z16 1)⟩,⟨Z804,(R (R Z4470 u38 38) u102 102),Z804,Z804⟩,⟨Z1712,(R Z5572 u93 93),Z1712,Z1712⟩,⟨(R Z2501 u128 128),(R Z6744 u68 68),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R Z297 u102 102),Z3696,Z7392,(R Z297 u102 102)⟩,⟨(R (R u20 Z991 20) u28 28),Z4702,(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R Z5732 u38 38) u102 102),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u20 Z2670 20),(R Z6818 u68 68),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u76 Z467 76),Z3882,(R Z7568 u28 28),(R u76 Z467 76)⟩,⟨Z1210,Z5046,Z1210,Z1210⟩,⟨(R Z2157 u58 58),Z6042,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z2957 121),(R Z6899 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z685,Z4330,(R Z7749 u28 28),Z685⟩,⟨(R (R Z1547 u90 90) u93 93),Z5441,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2330,(R Z6410 u28 28),Z2330,Z2330⟩,⟨Z3319,Z7059,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3568,(R Z7285 u116 116),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R (R Z4523 u38 38) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u102 102),(R (R Z5607 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2548 121),(R Z6761 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3756,Z7420,(R u71 Z328 71)⟩,⟨Z1083,Z4958,Z1083,Z1083⟩,⟨(R u7 Z1993 7),Z5769,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z6841 u28 28) u68 68),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z545 u107 107),Z4064,(R Z7593 u28 28),(R Z545 u107 107)⟩,⟨(R u121 Z1276 121),Z5239,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u43 Z2191 43),Z6134,(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6933,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z705,(R Z4371 u93 93),(R Z7785 u116 116),Z705⟩,⟨Z1584,Z5467,Z1584,Z1584⟩,⟨(R u62 Z2367 62),(R Z6538 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3359,(R Z7097 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3610,(R Z7318 u116 116),(R u65 Z69 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4562,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),(R (R Z5653 u38 38) u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2586 u58 58),(R Z6781 u68 68),(R Z2586 u58 58),(R Z2586 u58 58)⟩⟩,⟨⟨(R u7 Z344 7),Z3799,Z7483,(R u7 Z344 7)⟩,⟨Z1116,Z4981,Z1116,Z1116⟩,⟨Z2048,Z5841,Z2048,Z2048⟩,⟨(R u120 Z2858 120),(R (R Z6861 u68 68) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4102,(R Z7628 u116 116),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1369,Z5270,Z1369,Z1369⟩,⟨Z2242,(R Z6226 u116 116),Z2242,Z2242⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6969 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4398 u93 93),Z7814,(R u71 Z742 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5510 u38 38) u93 93) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2430,(R Z6646 u116 116),Z2430,Z2430⟩,⟨Z3417,Z7153,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3645,Z7342,(R u7 (R u1 Z207 1) 7)⟩,⟨Z961,Z4648,Z961,Z961⟩,⟨Z1833,Z5696,Z1833,Z1833⟩,⟨Z2637,(R Z6799 u68 68),Z2637,Z2637⟩⟩,⟨⟨(R u65 Z418 65),Z3860,Z7518,(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),(R (R Z5010 u38 38) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),(R Z5978 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),(R (R Z6883 u68 68) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z650 u93 93),Z4223,Z7719,(R Z650 u93 93)⟩,⟨Z1392,(R Z5418 u93 93),Z1392,Z1392⟩,⟨(R u76 Z2284 76),Z6338,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3228,Z7005,Z3228,Z3228⟩⟩,⟨⟨(R Z783 u12 12),Z4430,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1659,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1659,Z1659⟩,⟨Z2461,(R Z6723 u68 68),Z2461,Z2461⟩,⟨Z3458,Z7198,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,(R Z7250 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z4486,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1732,(R Z5580 u93 93),Z1732,Z1732⟩,⟨(R Z2506 u128 128),(R Z6749 u68 68),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z3712,Z7400,(R u7 Z315 7)⟩,⟨Z1028,Z4730,Z1028,Z1028⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z5738 u38 38) u102 102),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨Z2680,(R Z6824 u68 68),Z2680,Z2680⟩⟩,⟨⟨(R u76 Z479 76),Z3899,(R Z7576 u116 116),(R u76 Z479 76)⟩,⟨(R u120 Z1223 120),(R (R Z5211 u38 38) u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2162 u58 58),Z6074,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6917,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z690,Z4339,(R Z7753 u28 28),Z690⟩,⟨Z1557,Z5448,Z1557,Z1557⟩,⟨Z2339,(R Z6442 u116 116),Z2339,Z2339⟩,⟨Z3325,Z7069,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3574,Z7293,(R u1 Z37 1)⟩,⟨Z864,(R (R Z4528 u38 38) u102 102),Z864,Z864⟩,⟨Z1765,Z5616,Z1765,Z1765⟩,⟨Z2561,(R Z6766 u68 68),Z2561,Z2561⟩⟩,⟨⟨(R u71 Z332 71),Z3762,(R Z7446 u28 28),(R u71 Z332 71)⟩,⟨Z1092,Z4965,Z1092,Z1092⟩,⟨(R u71 Z2007 71),Z5777,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2842,(R (R Z6845 u28 28) u68 68),Z2842,Z2842⟩⟩,⟨⟨(R u76 Z578 76),Z4072,Z7598,(R u76 Z578 76)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5247 u38 38) u102 102),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u43 Z2196 43),(R Z6162 u116 116),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u121 Z3046 121),Z6939,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4377 u38 38) u93 93) u102 102),Z7791,(R u7 Z714 7)⟩,⟨Z1589,Z5481,Z1589,Z1589⟩,⟨(R u126 Z2386 126),(R Z6555 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3376,(R Z7105 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3615,Z7325,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z915 u90 90),Z4582,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1821,(R (R Z5658 u38 38) u102 102),Z1821,Z1821⟩,⟨(R Z2611 u118 118),(R Z6785 u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z368 71),Z3823,Z7492,(R u71 Z368 71)⟩,⟨(R Z1126 u118 118),Z4989,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2055 u56 56),Z5852,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2863 117),(R (R Z6867 u68 68) u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z618,Z4119,Z7668,Z618⟩,⟨Z1375,Z5276,Z1375,Z1375⟩,⟨(R u43 Z2247 43),Z6242,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6976,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4404 u93 93),Z7827,(R u71 Z749 71)⟩,⟨Z1637,(R Z5515 u93 93),Z1637,Z1637⟩,⟨Z2441,(R Z6682 u116 116),Z2441,Z2441⟩,⟨Z3427,(R Z7165 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3656,(R Z7355 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z968 u84 84),Z4666,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1837,Z5707,Z1837,Z1837⟩,⟨Z2656,(R (R Z6804 u68 68) u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z427 65),Z3864,(R Z7528 u28 28),(R u65 Z427 65)⟩,⟨(R u71 Z1163 71),Z5016,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),(R Z5994 u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2943 57),Z6887,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z654,Z4247,(R Z7728 u116 116),Z654⟩,⟨(R u76 Z1430 76),(R Z5423 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2288 76),Z6358,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R Z3234 u64 64),Z7019,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z790 76),Z4440,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u1 Z1669 1),(R Z5545 u93 93),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2475 u64 64),(R Z6728 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3471,Z7203,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3530,Z7258,(R u65 Z25 65)⟩,⟨(R u1 Z828 1),Z4494,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1741,Z5593,Z1741,Z1741⟩,⟨(R u57 Z2521 57),(R Z6753 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3718,(R Z7409 u116 116),(R u71 Z319 71)⟩,⟨(R u117 Z1053 117),Z4931,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1919 u102 102),(R (R Z5746 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2687 u56 56),(R Z6831 u68 68),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨Z493,Z3927,Z7584,Z493⟩,⟨Z1235,(R Z5223 u93 93),Z1235,Z1235⟩,⟨Z2175,Z6090,Z2175,Z2175⟩,⟨Z3018,Z6921,Z3018,Z3018⟩⟩,⟨⟨Z695,Z4344,(R (R Z7764 u28 28) u116 116),Z695⟩,⟨Z1562,(R (R Z5456 u38 38) u102 102),Z1562,Z1562⟩,⟨(R Z2346 u125 125),(R Z6486 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3333,Z7075,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,Z7298,(R u1 Z41 1)⟩,⟨(R u26 (R u20 Z875 20) 26),(R (R Z4535 u38 38) u102 102),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u43 Z1779 43),Z5630,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2570,(R Z6771 u68 68),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z336 7),Z3776,Z7457,(R u7 Z336 7)⟩,⟨(R Z1102 u30 30),(R Z4969 u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2016 71),Z5817,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6851 u68 68),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4080 u38 38) u102 102),Z7613,(R u76 Z585 76)⟩,⟨Z1353,(R (R Z5258 u38 38) u102 102),Z1353,Z1353⟩,⟨(R u43 Z2202 43),Z6183,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R u121 Z3059 121),Z6950,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4382 u93 93),Z7799,(R u7 Z722 7)⟩,⟨(R Z1601 u93 93),Z5488,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2401,Z6586,Z2401,Z2401⟩,⟨Z3384,(R Z7128 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3619,(R Z7333 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z921 20),Z4623,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1825,Z5666,Z1825,Z1825⟩,⟨Z2616,(R Z6790 u68 68),Z2616,Z2616⟩⟩,⟨⟨Z387,Z3833,(R Z7499 u116 116),Z387⟩,⟨(R u7 Z1132 7),Z4995,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2064 120),(R Z5954 u68 68),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z2869,(R Z6871 u68 68),Z2869,Z2869⟩⟩,⟨⟨Z625,Z4203,(R Z7693 u28 28),Z625⟩,⟨Z1379,Z5293,Z1379,Z1379⟩,⟨Z2254,(R Z6286 u116 116),Z2254,Z2254⟩,⟨(R u62 Z3182 62),Z6983,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z761,(R Z4418 u93 93),Z7837,Z761⟩,⟨Z1644,(R (R (R Z5521 u38 38) u93 93) u102 102),Z1644,Z1644⟩,⟨(R Z2450 u107 107),(R Z6714 u68 68),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3443,Z7174,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3665,Z7366,(R Z270 u38 38)⟩,⟨(R u20 Z974 20),Z4672,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1843,(R (R Z5712 u38 38) u102 102),Z1843,Z1843⟩,⟨(R Z2660 u116 116),(R Z6809 u68 68),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z436,Z3874,Z7547,Z436⟩,⟨(R u71 Z1171 71),Z5030,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R Z6010 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2947 57),(R Z6891 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4315 u93 93),(R Z7738 u28 28),(R Z676 u30 30)⟩,⟨(R Z1469 u30 30),(R Z5429 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2310,Z6370,Z2310,Z2310⟩,⟨Z3257,(R Z7029 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u76 Z796 76),Z4446,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1692 65),(R Z5559 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2482,(R Z6733 u68 68),Z2482,Z2482⟩,⟨Z3477,Z7218,Z3477,Z3477⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,(R Z7225 u116 116),(R u1 Z7 1)⟩,⟨(R u76 Z801 76),Z4466,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1703 65),(R Z5567 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2491,(R Z6740 u68 68),Z2491,Z2491⟩⟩,⟨⟨Z294,Z3690,Z7379,Z294⟩,⟨(R u20 Z983 20),Z4688,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1865 u116 116),(R (R Z5727 u38 38) u102 102),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2665,(R Z6815 u68 68),Z2665,Z2665⟩⟩,⟨⟨(R u26 Z459 26),Z3879,Z7561,(R u26 Z459 26)⟩,⟨(R u20 Z1187 20),Z5040,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2143,(R Z6026 u68 68),Z2143,Z2143⟩,⟨(R u121 Z2953 121),Z6896,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z682,(R (R Z4326 u38 38) u102 102),(R Z7745 u28 28),Z682⟩,⟨(R u126 Z1541 126),Z5436,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2321,Z6390,Z2321,Z2321⟩,⟨(R Z3263 u125 125),Z7055,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,Z7273,(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R (R Z4515 u38 38) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,(R (R Z5602 u38 38) u102 102),Z1758,Z1758⟩,⟨(R u121 Z2542 121),(R Z6758 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3737,Z7416,(R u71 Z325 71)⟩,⟨Z1079,Z4953,Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z5766,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z6837 u68 68) u116 116),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z522 76),Z4055,(R Z7590 u28 28),(R u76 Z522 76)⟩,⟨(R u57 Z1248 57),(R Z5229 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2186,Z6114,Z2186,Z2186⟩,⟨(R u57 Z3029 57),Z6927,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z702,Z4366,Z7778,Z702⟩,⟨Z1577,(R (R Z5463 u38 38) u102 102),Z1577,Z1577⟩,⟨(R u62 Z2358 62),Z6522,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3352,Z7084,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,Z7308,(R u65 Z66 65)⟩,⟨(R u26 Z882 26),(R (R Z4550 u38 38) u102 102),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1814,Z5645,Z1814,Z1814⟩,⟨(R Z2582 u58 58),(R (R Z6777 u68 68) u116 116),(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u7 Z341 7),Z3786,Z7471,(R u7 Z341 7)⟩,⟨Z1108,(R Z4977 u93 93),Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z5831,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6858 u68 68),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u76 Z595 76),Z4095,Z7623,(R u76 Z595 76)⟩,⟨(R Z1365 u28 28),(R (R Z5266 u38 38) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u43 Z2210 43),Z6214,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6964,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4392 u93 93),(R Z7810 u116 116),(R u71 Z736 71)⟩,⟨Z1606,Z5502,Z1606,Z1606⟩,⟨(R u43 Z2408 43),(R Z6622 u116 116),(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3412,Z7145,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3641,Z7339,(R u7 (R u1 Z195 1) 7)⟩,⟨Z935,Z4644,Z935,Z935⟩,⟨Z1830,Z5691,Z1830,Z1830⟩,⟨Z2629,(R (R Z6796 u28 28) u68 68),Z2629,Z2629⟩⟩,⟨⟨(R u1 Z398 1),Z3854,(R Z7512 u28 28),(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),(R (R Z5005 u38 38) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2078 u102 102),(R Z5970 u68 68),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R Z6879 u68 68) u116 116),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z646 u93 93),Z4215,Z7714,(R Z646 u93 93)⟩,⟨Z1389,Z5302,Z1389,Z1389⟩,⟨(R u76 Z2281 76),Z6318,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3209 126),(R Z6997 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4425 u38 38) u102 102),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1656 u128 128),(R (R (R Z5535 u38 38) u93 93) u102 102),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2455,(R Z6719 u68 68),Z2455,Z2455⟩,⟨Z3451,Z7189,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,Z7244,(R u1 Z18 1)⟩,⟨Z808,(R (R Z4472 u38 38) u102 102),Z808,Z808⟩,⟨Z1714,(R Z5575 u93 93),Z1714,Z1714⟩,⟨(R Z2503 u128 128),(R Z6745 u68 68),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z3707,(R Z7393 u116 116),(R u7 Z304 7)⟩,⟨(R (R u20 Z992 20) u28 28),Z4704,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R Z1869 u68 68) u116 116),(R (R Z5733 u38 38) u102 102),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨Z2674,(R Z6820 u68 68),Z2674,Z2674⟩⟩,⟨⟨(R u76 Z470 76),Z3883,Z7569,(R u76 Z470 76)⟩,⟨(R u120 Z1212 120),Z5050,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2159 u58 58),Z6046,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z2961 121),Z6900,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z686,Z4331,(R Z7750 u28 28),Z686⟩,⟨Z1553,Z5442,Z1553,Z1553⟩,⟨Z2332,(R Z6411 u28 28),Z2332,Z2332⟩,⟨Z3321,Z7061,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3569,Z7287,(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R (R Z4524 u38 38) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1762,Z5609,Z1762,Z1762⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6762 u68 68) u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3758,(R Z7421 u116 116),(R u71 Z329 71)⟩,⟨Z1086,Z4959,Z1086,Z1086⟩,⟨(R u7 Z1995 7),Z5772,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6842 u28 28) u68 68),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4067 u93 93),(R Z7594 u28 28),(R u76 Z573 76)⟩,⟨(R u121 Z1277 121),Z5241,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u43 Z2193 43),Z6138,(R u43 Z2193 43),(R u43 Z2193 43)⟩,⟨(R u57 Z3033 57),Z6934,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4372 u93 93),Z7787,(R u7 Z707 7)⟩,⟨Z1585,Z5468,Z1585,Z1585⟩,⟨(R u126 Z2377 126),(R Z6542 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3372,Z7100,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3611,Z7320,(R u65 Z70 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4566,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1818,(R (R Z5655 u38 38) u102 102),Z1818,Z1818⟩,⟨Z2596,(R Z6782 u68 68),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z362 71),Z3800,Z7489,(R u71 Z362 71)⟩,⟨Z1119,Z4984,Z1119,Z1119⟩,⟨(R Z2052 u38 38),Z5842,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u120 Z2859 120),(R Z6864 u68 68),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z599,Z4114,(R Z7630 u116 116),Z599⟩,⟨Z1372,Z5271,Z1372,Z1372⟩,⟨(R u43 Z2243 43),Z6230,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6972 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4399 u93 93),(R Z7815 u116 116),(R u71 Z745 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5511 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2431,(R Z6666 u116 116),Z2431,Z2431⟩,⟨Z3422,Z7154,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3647,Z7349,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z964 u84 84),Z4649,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1834,Z5697,Z1834,Z1834⟩,⟨Z2651,(R Z6801 u68 68),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z421 65),Z3861,(R Z7520 u116 116),(R u65 Z421 65)⟩,⟨(R u7 Z1149 7),(R (R Z5011 u38 38) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z5982 u68 68),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 Z2940 57),Z6884,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z651 u93 93),Z4227,Z7723,(R Z651 u93 93)⟩,⟨Z1393,(R Z5419 u93 93),Z1393,Z1393⟩,⟨Z2285,(R Z6342 u116 116),Z2285,Z2285⟩,⟨Z3231,(R Z7007 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u76 Z785 76),Z4431,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1663 1),(R (R (R Z5541 u38 38) u93 93) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,(R Z6724 u68 68),Z2463,Z2463⟩,⟨Z3465,Z7199,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R Z7253 u28 28),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z4488,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1734 u38 38),(R Z5586 u93 93),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2507,(R Z6750 u68 68),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z316 7),Z3713,(R Z7401 u28 28),(R u7 Z316 7)⟩,⟨Z1044,Z4732,Z1044,Z1044⟩,⟨(R Z1897 u53 53),(R (R Z5741 u38 38) u102 102),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u20 Z2681 20),(R Z6826 u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u76 Z481 76),Z3915,(R Z7578 u28 28),(R u76 Z481 76)⟩,⟨(R u120 Z1224 120),Z5212,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2164,Z6075,Z2164,Z2164⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6918,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z691,Z4340,(R Z7759 u28 28),Z691⟩,⟨Z1558,Z5449,Z1558,Z1558⟩,⟨(R Z2342 u125 125),Z6462,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3326,Z7070,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,Z7294,(R u1 Z38 1)⟩,⟨(R u26 (R u20 Z866 20) 26),(R (R Z4530 u38 38) u102 102),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u43 Z1767 43),Z5625,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z2563,(R Z6767 u68 68),Z2563,Z2563⟩⟩,⟨⟨(R u71 Z333 71),Z3763,(R Z7450 u28 28),(R u71 Z333 71)⟩,⟨Z1095,(R Z4966 u93 93),Z1095,Z1095⟩,⟨(R u71 Z2010 71),Z5778,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2843,(R (R (R Z6846 u28 28) u68 68) u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u76 Z579 76),Z4074,Z7601,(R u76 Z579 76)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5248,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u43 Z2197 43),Z6174,(R u43 Z2197 43),(R u43 Z2197 43)⟩,⟨(R u121 Z3048 121),Z6941,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4378 u38 38) u93 93) u102 102),(R Z7792 u116 116),(R u7 Z716 7)⟩,⟨Z1597,Z5482,Z1597,Z1597⟩,⟨(R u126 Z2390 126),(R Z6558 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3378,Z7121,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3616,Z7328,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),Z4583,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1822,(R (R Z5661 u38 38) u102 102),Z1822,Z1822⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6786 u68 68),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z369 71),Z3824,Z7494,(R u71 Z369 71)⟩,⟨(R Z1127 u118 118),Z4990,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2056 u38 38) u56 56),Z5855,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u117 Z2864 117),(R Z6868 u68 68),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z620,Z4120,(R Z7683 u116 116),Z620⟩,⟨Z1376,Z5286,Z1376,Z1376⟩,⟨(R u43 Z2248 43),(R Z6254 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6978,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4414 u93 93),(R Z7828 u116 116),(R u71 Z751 71)⟩,⟨Z1638,(R Z5516 u93 93),Z1638,Z1638⟩,⟨Z2443,(R Z6694 u116 116),Z2443,Z2443⟩,⟨Z3428,Z7167,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z261,Z3658,(R Z7356 u28 28),Z261⟩,⟨Z969,Z4667,Z969,Z969⟩,⟨Z1838,(R (R Z5709 u38 38) u102 102),Z1838,Z1838⟩,⟨Z2657,(R Z6806 u68 68),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z428 65),Z3866,(R (R Z7529 u28 28) u116 116),(R u65 Z428 65)⟩,⟨(R u71 Z1165 71),Z5019,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),(R Z5998 u68 68),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2944 57),Z6888,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z657,Z4250,(R Z7730 u116 116),Z657⟩,⟨(R u76 Z1439 76),(R Z5424 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2289 u107 107),(R Z6362 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R Z3235 u64 64),(R Z7020 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 Z791 76),Z4442,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u1 Z1672 1),(R Z5546 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2477 u64 64),(R (R Z6729 u68 68) u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3472,Z7206,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,Z7261,(R u65 Z26 65)⟩,⟨Z833,Z4506,Z833,Z833⟩,⟨Z1746,Z5597,Z1746,Z1746⟩,⟨(R u57 Z2522 57),(R (R Z6754 u28 28) u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3719,Z7411,(R u71 Z320 71)⟩,⟨(R u117 Z1056 117),Z4932,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1977,(R (R Z5752 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u117 Z2757 117),(R Z6832 u68 68),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u43 Z509 43),(R (R Z3931 u38 38) u102 102),Z7585,(R u43 Z509 43)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2177,(R Z6094 u116 116),Z2177,Z2177⟩,⟨(R u57 Z3019 57),(R Z6922 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z696,Z4347,(R Z7765 u28 28),Z696⟩,⟨Z1563,(R (R Z5457 u38 38) u102 102),Z1563,Z1563⟩,⟨(R Z2347 u125 125),(R Z6494 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3337,Z7077,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,Z7300,(R u1 Z42 1)⟩,⟨(R u20 Z877 20),(R (R Z4536 u38 38) u102 102),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u43 Z1782 43),Z5632,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2572,(R Z6772 u68 68),Z2572,Z2572⟩⟩,⟨⟨(R u7 Z337 7),Z3778,Z7458,(R u7 Z337 7)⟩,⟨Z1103,(R Z4971 u93 93),Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z5818,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2850 u56 56),(R Z6852 u68 68),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u76 Z588 76),Z4082,Z7614,(R u76 Z588 76)⟩,⟨Z1358,(R (R Z5260 u38 38) u102 102),Z1358,Z1358⟩,⟨(R u43 Z2204 43),Z6190,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R Z3069 u107 107),Z6955,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4383 u93 93),Z7800,(R u7 Z723 7)⟩,⟨(R Z1602 u93 93),Z5492,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u43 Z2402 43),(R Z6594 u116 116),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3385,(R Z7130 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3620,Z7334,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z922 20),Z4624,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1826,Z5667,Z1826,Z1826⟩,⟨Z2619,(R (R Z6791 u68 68) u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u1 Z389 1),Z3835,Z7501,(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),Z4996,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2073 120),(R Z5958 u68 68),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2914 120),(R Z6874 u68 68),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z626,(R (R Z4209 u38 38) u102 102),(R Z7694 u28 28),Z626⟩,⟨Z1381,Z5296,Z1381,Z1381⟩,⟨Z2256,Z6294,Z2256,Z2256⟩,⟨(R u62 Z3191 62),Z6988,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z768,(R Z4419 u93 93),(R Z7838 u116 116),Z768⟩,⟨Z1646,(R Z5525 u93 93),Z1646,Z1646⟩,⟨Z2451,(R Z6715 u68 68),Z2451,Z2451⟩,⟨Z3445,Z7175,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),Z3666,Z7367,(R Z271 u38 38)⟩,⟨(R u20 Z976 20),Z4674,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1845,(R (R Z5715 u38 38) u102 102),Z1845,Z1845⟩,⟨(R Z2661 u116 116),(R Z6810 u68 68),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z440,Z3875,Z7548,Z440⟩,⟨(R u71 Z1172 71),Z5031,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R Z6014 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6892,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4316 u93 93),(R (R Z7739 u28 28) u116 116),(R Z677 u30 30)⟩,⟨(R Z1470 u30 30),Z5431,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2316,Z6374,Z2316,Z2316⟩,⟨(R (R Z3258 u125 125) u128 128),Z7031,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z797 76),Z4448,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1694 65),(R Z5560 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2484,(R Z6734 u68 68),Z2484,Z2484⟩,⟨Z3498,Z7220,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40470 ok40470)
