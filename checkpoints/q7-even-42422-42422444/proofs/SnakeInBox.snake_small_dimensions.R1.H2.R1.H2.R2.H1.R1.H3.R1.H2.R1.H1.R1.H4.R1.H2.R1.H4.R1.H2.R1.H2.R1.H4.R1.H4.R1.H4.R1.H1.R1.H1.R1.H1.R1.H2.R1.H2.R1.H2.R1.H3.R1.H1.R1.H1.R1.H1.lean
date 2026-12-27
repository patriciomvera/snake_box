import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s22529 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136354743484440) (lf 90117) (lf 90117)) (node (lf 87045020344130017658339344) (lf 1117018066946654304) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 129207314784459) (lf 1044942876024799258) (lf 129207314784459) (lf 129207314784459)) (lf 1818814)) (node (node (lf 79791760605864921497911300) (lf 4295393320) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129204361732267) (lf 6051207670890045292552) (lf 129204361732267) (lf 129204361732267)) (node (lf 1728659) (lf 127558248497246) (lf 1728659) (lf 1728659)) (lf 3162439)) (node (node (lf 936836693155217544) (lf 8412724198492798189612) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 100617327796375) (lf 828750301761896460) (lf 100617327796375) (lf 100617327796375)) (lf 15101321435) (lf 1026915279751708683)) (node (node (lf 6862900449933387776138) (lf 1117018064396517434) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55530505150531) (lf 1044946174157078548) (lf 55530505150531) (lf 55530505150531)) (lf 127558852821190) (lf 1008892084880637976))) (node (node (node (lf 1204359) (lf 8264916049926136627228) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 134702523645972) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301387) (lf 7305766425083811184672) (lf 121510062301387) (lf 121510062301387)) (lf 3293449)) (node (node (lf 1155085) (lf 128649974513704) (lf 1155085) (lf 1155085)) (node (lf 3020201997) (lf 936836692550352904) (lf 3020201997) (lf 3020201997)) (lf 1728711) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 954873077803057204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34088820228122) (lf 936857583540027404) (lf 34088820228122) (lf 34088820228122)) (lf 17248821471) (lf 981886979388424203)) (node (node (lf 88521223397517) (lf 1008926169741606976) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182341) (lf 7305631311597431685142) (lf 125908377182341) (lf 125908377182341)) (lf 129207851638955) (lf 954857684640038936))) (node (node (node (lf 2483134469) (lf 1116994972638724124) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 134705745018918) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854109071898083468) (lf 936857585150640164) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3277079)) (node (node (lf 253969) (lf 136354072313896) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 127557308579848) (lf 12819226791) (lf 12819226791)) (lf 136354475966664) (lf 123151744958475)) (node (node (lf 954848892909928580) (lf 1116994974383554614) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916332482716) (lf 1044919785877618708) (lf 103916332482716) (lf 103916332482716)) (lf 15369789635) (lf 136352864206859)) (node (node (lf 8117414155484147122316) (lf 1117004871196311624) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8486430125394151096454) (lf 114361558548502) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 679987) (lf 136351656099864))) (node (node (node (lf 73735) (lf 8265123215508996046876) (lf 73735) (lf 73735)) (node (lf 819750800901554310) (lf 5682227753418909384712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8265082710607389065360) (lf 127555698245674) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3227943)) (node (node (lf 1695903) (lf 981879282807078956) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 5903633720499123699724) (lf 12550824083) (lf 12550824083)) (lf 999919527894007962) (lf 9060220968)) (node (node (lf 18143619751945) (lf 1008908577555349562) (lf 18143619751945) (lf 18143619751945)) (node (lf 4765294659) (lf 8191102047635353419796) (lf 4765294659) (lf 4765294659)) (lf 128108474179749) (lf 136354475016203)) (node (node (lf 14966595743) (lf 1117009269511323724) (lf 14966595743) (lf 14966595743)) (node (lf 15638077641) (lf 936836693758312474) (lf 15638077641) (lf 15638077641)) (lf 1153058410180968632) (lf 1035937872303685656)))) (node (node (node (node (lf 155659) (lf 837755296490520604) (lf 155659) (lf 155659)) (node (lf 1008894837821505680) (lf 1103464381204840456) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 129207314768067) (lf 1044925284241145888) (lf 129207314768067) (lf 129207314768067)) (lf 3162371)) (node (node (lf 900799099506311300) (lf 16643424296) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816082649251) (lf 7231799291609604079624) (lf 102816082649251) (lf 102816082649251)) (node (lf 5704925252) (lf 936859786455629894) (lf 5704925252) (lf 5704925252)) (lf 3293511)) (node (node (lf 1812127763) (lf 1117021361991925804) (lf 1812127763) (lf 1812127763)) (node (lf 828762948696850582) (lf 1044923083875680268) (lf 828762948696850582) (lf 828762948696850582)) (lf 1827035) (lf 112155286732811)) (node (node (lf 8043618172539877081226) (lf 981894675969933376) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042086981) (lf 5903651740395191353366) (lf 55531042086981) (lf 55531042086981)) (lf 127008761233574) (lf 3489988632))) (node (node (node (lf 1335435) (lf 900805692213329948) (lf 1335435) (lf 1335435)) (node (lf 15235080355) (lf 1103489670912180246) (lf 15235080355) (lf 15235080355)) (node (lf 121510062301381) (lf 7453376406470775062560) (lf 121510062301381) (lf 121510062301381)) (lf 3244301)) (node (node (lf 81000834017453136196747268) (lf 1008916274136809512) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915460059277) (lf 828753600028393480) (lf 103915460059277) (lf 103915460059277)) (lf 1630359) (lf 9059893259)) (node (node (lf 46731190542357) (lf 1035937872303685684) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399583387) (lf 6124994653782087483412) (lf 103916399583387) (lf 103916399583387)) (lf 15101305041) (lf 109955995140107)) (node (node (lf 103914386186381) (lf 136354072313920) (lf 103914386186381) (lf 103914386186381)) (node (lf 8412670170696942895236) (lf 6125057705276382412822) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1062978719843958954) (lf 1053936877918584856))) (node (node (node (lf 4630814725) (lf 1008892084880932892) (lf 4630814725) (lf 4630814725)) (node (lf 1026915284114751620) (lf 16443572408) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 647243) (lf 855785095410728998) (lf 647243) (lf 647243)) (lf 3244315)) (node (node (lf 1187979) (lf 136354877718568) (lf 1187979) (lf 1187979)) (node (lf 532521) (lf 5903624713299868942348) (lf 532521) (lf 532521)) (lf 51683154083914) (lf 85766202163211)) (node (node (lf 84022336846697872777953286) (lf 8486403093894271664182) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1432179320012849182) (lf 7231844334202947633172) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 15504007331) (lf 136353132675083)) (node (node (lf 2214846487) (lf 8634031099575349706824) (lf 2214846487) (lf 2214846487)) (node (lf 4899504136) (lf 8191210135125922136086) (lf 4899504136) (lf 4899504136)) (lf 2007219) (lf 1008908577555300376))) (node (node (node (lf 1122439) (lf 1117018062383251484) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 936825697433911304) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1008921229187940496) (lf 909834889216999492) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3162411)) (node (node (lf 1140957193) (lf 1053936877918748716) (lf 1140957193) (lf 1140957193)) (node (lf 29140413874196) (lf 7231799293808627335180) (lf 29140413874196) (lf 29140413874196)) (lf 14832853149) (lf 116553870016523)) (node (node (lf 50031738724379) (lf 7822320309438543102010) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 909828289731313684) (lf 13624713411) (lf 13624713411)) (lf 9003056068993060733092) (lf 1053968763756265483)) (node (node (lf 12819095703) (lf 1117018065604477004) (lf 12819095703) (lf 12819095703)) (node (lf 8560226109437932765320) (lf 828753601236353050) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 2105533) (lf 1026932871938015256)))) (node (node (node (node (lf 548883) (lf 981870486713860124) (lf 548883) (lf 548883)) (node (lf 123156108116112) (lf 1103489669972656136) (lf 123156108116112) (lf 123156108116112)) (node (lf 8634058123378647646346) (lf 7305676353091263610912) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3252619)) (node (node (lf 106507) (lf 1008908577555300392) (lf 106507) (lf 106507)) (node (lf 8633859947400709554314) (lf 8191029983444245594120) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14295916741) (lf 3244363)) (node (node (lf 10403094675) (lf 109955995140148) (lf 10403094675) (lf 10403094675)) (node (lf 16644513974) (lf 1044926382410612748) (lf 16644513974) (lf 16644513974)) (lf 1827023) (lf 16643424267)) (node (node (lf 15944730714125) (lf 1053952271081603136) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289283) (lf 7453178242589612261398) (lf 117111747289283) (lf 117111747289283)) (lf 136355080093924) (lf 116553870016536))) (node (node (node (lf 1597603) (lf 1026906483658752028) (lf 1597603) (lf 1597603)) (node (lf 29139809902627) (lf 134705744969760) (lf 29139809902627) (lf 29139809902627)) (node (lf 130306155323533) (lf 828753601907441700) (lf 130306155323533) (lf 130306155323533)) (lf 3244303)) (node (node (lf 95118293049477) (lf 954875276826345512) (lf 95118293049477) (lf 95118293049477)) (node (lf 846771849111306380) (lf 909828288926007304) (lf 846771849111306380) (lf 846771849111306380)) (lf 122059885166742) (lf 85763786211339)) (node (node (lf 83417800140907063963435012) (lf 1026937269984591924) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 855787295844221098) (lf 936831195797438484) (lf 855787295844221098) (lf 855787295844221098)) (lf 17248821409) (lf 125351036977163)) (node (node (lf 121506840682645) (lf 136354743484480) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630151028807) (lf 828753600967917590) (lf 56630151028807) (lf 56630151028807)) (lf 15906726061) (lf 112155286732824))) (node (node (node (lf 13221568645) (lf 8412616103305648078876) (lf 13221568645) (lf 13221568645)) (node (lf 56628540153895) (lf 134704134668358) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448523) (lf 114361558679590) (lf 14027448523) (lf 14027448523)) (lf 3211553)) (node (node (lf 1695889) (lf 954857684640104492) (lf 1695889) (lf 1695889)) (node (lf 3691421747) (lf 828743704692031500) (lf 3691421747) (lf 3691421747)) (lf 122610379350171) (lf 1035913683047514123)) (node (node (lf 10256632915856606773254) (lf 1117012566569861174) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819325103) (lf 1044923084412551188) (lf 12819325103) (lf 12819325103)) (lf 1876069) (lf 1008926169741606923)) (node (node (lf 4228112411) (lf 8634058121173113978952) (lf 4228112411) (lf 4228112411)) (node (lf 128107132035271) (lf 8191246163922941165590) (lf 128107132035271) (lf 128107132035271)) (lf 134155586912434) (lf 119852807749656))) (node (node (node (lf 1122313) (lf 900814488306286632) (lf 1122313) (lf 1122313)) (node (lf 2751766537) (lf 828743704423596040) (lf 2751766537) (lf 2751766537)) (node (lf 5704933395) (lf 909835988728627270) (lf 5704933395) (lf 5704933395)) (lf 3178801)) (node (node (lf 139273) (lf 8043681230626878980140) (lf 139273) (lf 139273)) (node (lf 105015777091763) (lf 6125012663782550487052) (lf 105015777091763) (lf 105015777091763)) (lf 14832804045) (lf 16644104232)) (node (node (lf 85232590831888008332066826) (lf 1117002671233499194) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161600707) (lf 936856484565254164) (lf 14161600707) (lf 14161600707)) (lf 56631493189671) (lf 85764591550488)) (node (node (lf 1318945) (lf 1117012568583127124) (lf 1318945) (lf 1318945)) (node (lf 99739700883462732043010058) (lf 7305676349792728727578) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1941725) (lf 1026937269984591896)))) (node (node (node (node (lf 1138821) (lf 136349911154716) (lf 1138821) (lf 1138821)) (node (lf 3422855203) (lf 1103463281961631756) (lf 3422855203) (lf 3422855203)) (node (lf 5167988804) (lf 909828290536620064) (lf 5167988804) (lf 5167988804)) (lf 3178761)) (node (node (lf 1155211) (lf 119852807749672) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 7453178234893030866952) (lf 1417261) (lf 1417261)) (lf 14832803989) (lf 3244383)) (node (node (lf 12013723795) (lf 125351036977204) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 114361558466572) (lf 1531963) (lf 1531963)) (lf 6510329888) (lf 136351656099851)) (node (node (lf 17594132414476) (lf 981901273039798336) (lf 17594132414476) (lf 17594132414476)) (node (lf 117111478853765) (lf 6125039690877872898070) (lf 117111478853765) (lf 117111478853765)) (lf 136355080077512) (lf 16643325976))) (node (node (node (lf 1409359877) (lf 7379535384781250838556) (lf 1409359877) (lf 1409359877)) (node (lf 55528894308389) (lf 134704134389796) (lf 55528894308389) (lf 55528894308389)) (node (lf 8117504253868195217548) (lf 882806693040783396) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3195157)) (node (node (lf 6346382602072256233604) (lf 1008922871206674472) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 7305766411889671651336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1843401) (lf 4295163915)) (node (node (lf 85771907383428) (lf 1053965465221333044) (lf 85771907383428) (lf 85771907383428)) (node (lf 855786745484361882) (lf 7305604288900155785236) (lf 855786745484361882) (lf 855786745484361882)) (lf 7181475939) (lf 954873077803057159)) (node (node (lf 6936696433977169445004) (lf 8043699260418551283784) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027736546106338197510) (lf 8191102048734865047574) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 876647) (lf 125351036878872))) (node (node (node (lf 11074183301) (lf 8043735265026314502172) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912192706764806) (lf 16443572432) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14966972619) (lf 936857585284857894) (lf 14966972619) (lf 14966972619)) (lf 3227941)) (node (node (lf 1302663) (lf 136350984994860) (lf 1302663) (lf 1302663)) (node (lf 12550856883) (lf 7453151215494289850380) (lf 12550856883) (lf 12550856883)) (lf 999920078253867210) (lf 9060122664)) (node (node (lf 819742003734659206) (lf 1117021362663014454) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 860289795624386718) (lf 1044925283435839508) (lf 860289795624386718) (lf 860289795624386718)) (lf 6778552356) (lf 136354072313863)) (node (node (lf 6375858207) (lf 1117015866312753224) (lf 6375858207) (lf 6375858207)) (node (lf 128107132035269) (lf 127557308694550) (lf 128107132035269) (lf 128107132035269)) (lf 7986798647) (lf 918844280247222296))) (node (node (node (lf 40134926016521) (lf 1026915279751708712) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994520700901422022666) (lf 8191020976244990836744) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14295916739) (lf 114362766786634) (lf 14295916739) (lf 14295916739)) (lf 3309887)) (node (node (lf 14026940557) (lf 1117004869317263404) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 7453178237092054122508) (lf 105015777091735) (lf 105015777091735)) (lf 1826911) (lf 94562295316491)) (node (node (lf 120407194837147) (lf 1117009268303364154) (lf 120407194837147) (lf 120407194837147)) (node (lf 8338874188302428700867) (lf 8191246162823429537812) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 128108608643271) (lf 85766202163224)) (node (node (lf 53328528777241) (lf 8412724223781565628506) (lf 53328528777241) (lf 53328528777241)) (node (lf 120410416455883) (lf 909828290133966874) (lf 120410416455883) (lf 120410416455883)) (lf 17248805055) (lf 1053962166686400536))))) (node (node (node (node (node (lf 155653) (lf 136355146186776) (lf 155653) (lf 155653)) (node (lf 87046200935750735069642768) (lf 1117019166458298464) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 120410416439491) (lf 7453376403172240179226) (lf 120410416439491) (lf 120410416439491)) (lf 2105593)) (node (node (lf 79791760605869319544422404) (lf 116553870114856) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 102815948431523) (lf 6124994647185017716744) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569923) (lf 1044946177378304068) (lf 14698569923) (lf 14698569923)) (lf 3211591)) (node (node (lf 1204243) (lf 8634085127377715462188) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 7305631306099873546252) (lf 105015642742935) (lf 105015642742935)) (lf 15101321435) (lf 1053936877918584843)) (node (node (lf 8043492070650799079562) (lf 1117021362931449914) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 46734412161093) (lf 999913476418420756) (lf 46734412161093) (lf 46734412161093)) (lf 127558852821158) (lf 1026906483658555416))) (node (node (node (lf 1335431) (lf 8412490002516081475612) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 1103489670777962516) (lf 15235063971) (lf 15235063971)) (node (lf 130306155323595) (lf 7305793446681575456800) (lf 130306155323595) (lf 130306155323595)) (lf 3326217)) (node (node (lf 80999653353768227677749252) (lf 16643522600) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741830492172) (lf 1044923083607244808) (lf 24741830492172) (lf 24741830492172)) (lf 1728663) (lf 3252619)) (node (node (lf 1220629) (lf 981894675969933364) (lf 1220629) (lf 1220629)) (node (lf 32438948806682) (lf 1044943974596919308) (lf 32438948806682) (lf 32438948806682)) (lf 15101321377) (lf 1035930175722176523)) (node (node (lf 103914654638235) (lf 1026940568519524416) (lf 103914654638235) (lf 103914654638235)) (node (lf 8412670172896167502018) (lf 936836693489877014) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 129758144512202) (lf 981879282806915096))) (node (node (node (lf 4630618117) (lf 900805692213428252) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 134705745051690) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 1044943976207532068) (lf 1695823) (lf 1695823)) (lf 3293463)) (node (node (lf 253963) (lf 1026943867054456872) (lf 253963) (lf 253963)) (node (lf 4362444841) (lf 1044957168468213768) (lf 4362444841) (lf 4362444841)) (lf 1794139) (lf 16644104216)) (node (node (lf 116558702747780) (lf 900819985864589366) (lf 116558702747780) (lf 116558702747780)) (node (lf 1564735) (lf 6051252713483388846100) (lf 1564735) (lf 1564735)) (lf 15369789603) (lf 1026932871938015243)) (node (node (lf 8117414157133615890572) (lf 8043735289215570313288) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1646665) (lf 999900282413105174) (lf 1646665) (lf 1646665)) (lf 64877763379250) (lf 102258876825624))) (node (node (node (lf 188423) (lf 1117012564825030684) (lf 188423) (lf 188423)) (node (lf 1035923583015338118) (lf 6272523563778688778248) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 941365585509941392) (lf 936857585553293354) (lf 941365585509941392) (lf 941365585509941392)) (lf 3260711)) (node (node (lf 1695919) (lf 1008900880973955116) (lf 1695919) (lf 1695919)) (node (lf 837769598262853778) (lf 6124994649384040972300) (lf 837769598262853778) (lf 837769598262853778)) (lf 15101305051) (lf 4295294987)) (node (node (lf 17593863946260) (lf 1026922976333267002) (lf 17593863946260) (lf 17593863946260)) (node (lf 5033730115) (lf 1044926382947483668) (lf 5033730115) (lf 5033730115)) (lf 130307497435301) (lf 1035953265466703883)) (node (node (lf 10671579287) (lf 8265123241897275113548) (lf 10671579287) (lf 10671579287)) (node (lf 14027399305) (lf 1044923084815204378) (lf 14027399305) (lf 14027399305)) (lf 2105589) (lf 1053952271081603096)))) (node (node (node (node (lf 286731) (lf 85766202261532) (lf 286731) (lf 286731)) (node (lf 123156108132508) (lf 1103472077786349576) (lf 123156108132508) (lf 123156108132508)) (node (lf 8043708269824413548682) (lf 828753601639006240) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3187075)) (node (node (lf 109960357789828) (lf 136351656099880) (lf 109960357789828) (lf 109960357789828)) (node (lf 129205167055019) (lf 7305586267904576503816) (lf 129205167055019) (lf 129205167055019)) (node (lf 5704925204) (lf 127557309087814) (lf 5704925204) (lf 5704925204)) (lf 3342663)) (node (node (lf 3422740499) (lf 102258876825652) (lf 3422740499) (lf 3422740499)) (node (lf 855785096552431766) (lf 828752500785184780) (lf 855785096552431766) (lf 855785096552431766)) (lf 14967070879) (lf 116553870114827)) (node (node (lf 1286173) (lf 1008916274136809536) (lf 1286173) (lf 1286173)) (node (lf 55530505150469) (lf 828747003898052630) (lf 55530505150469) (lf 55530505150469)) (lf 136904835916005) (lf 102258474024984))) (node (node (node (lf 1597579) (lf 918820090991247388) (lf 1597579) (lf 1597579)) (node (lf 12013887651) (lf 134704134275094) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323589) (lf 936857584882204704) (lf 130306155323589) (lf 130306155323589)) (lf 3293453)) (node (node (lf 95118293082253) (lf 1026930672914726952) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 7305658325498614562824) (lf 130303739125901) (lf 130303739125901)) (lf 14967005383) (lf 9060024331)) (node (node (lf 46732801155093) (lf 136352864206900) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911276699) (lf 828744804740546580) (lf 105015911276699) (lf 105015911276699)) (lf 15101304993) (lf 112155286831115)) (node (node (lf 121506572230797) (lf 1026943867054456896) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412670172895966150788) (lf 936838892513165334) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 129207784521898) (lf 136350984929304))) (node (node (node (lf 9463472261) (lf 1026906483658850332) (lf 9463472261) (lf 9463472261)) (node (lf 125355399856260) (lf 134704134602814) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989319) (lf 882806693175001126) (lf 6375989319) (lf 6375989319)) (lf 3277083)) (node (node (lf 1187975) (lf 136355146186792) (lf 1187975) (lf 1187975)) (node (lf 532497) (lf 6051198665889813790732) (lf 532497) (lf 532497)) (lf 51683154083866) (lf 954848888546885643)) (node (node (lf 10256524826167014998022) (lf 1117002670965063734) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911309487) (lf 7305631310497920057364) (lf 105015911309487) (lf 105015911309487)) (lf 15772442819) (lf 1035944469373550603)) (node (node (lf 4228128799) (lf 1117009269242888264) (lf 4228128799) (lf 4228128799)) (node (lf 114912455614661) (lf 936856484699471894) (lf 114912455614661) (lf 114912455614661)) (lf 1859795) (lf 136351924568088))) (node (node (node (lf 1237127) (lf 1117021360918183964) (lf 1237127) (lf 1237127)) (node (lf 2751782949) (lf 1044912088490803208) (lf 2751782949) (lf 2751782949)) (node (lf 1728595) (lf 114362364133444) (lf 1728595) (lf 1728595)) (lf 3195179)) (node (node (lf 2214731789) (lf 136350985093164) (lf 2214731789) (lf 2214731789)) (node (lf 3557064724) (lf 7453160222693544607756) (lf 3557064724) (lf 3557064724)) (lf 15101305045) (lf 123154362794024)) (node (node (lf 50031738740763) (lf 8412616119798322495546) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 114361558532116) (lf 14161584323) (lf 14161584323)) (lf 9003074083391570215076) (lf 136354877718535)) (node (node (lf 14966579351) (lf 1117019165116121164) (lf 14966579351) (lf 14966579351)) (node (lf 1663051) (lf 7305658335394219212826) (lf 1663051) (lf 1663051)) (lf 2007277) (lf 136353132675096)))) (node (node (node (node (lf 548899) (lf 1008892084880736284) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 1103490769484300296) (lf 1335331) (lf 1335331)) (node (lf 8634058124478159274122) (lf 855785095008075808) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3260675)) (node (node (lf 221195) (lf 136351924568104) (lf 221195) (lf 221195)) (node (lf 8633913991695816810634) (lf 1044917586049024008) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 14295916693) (lf 3260747)) (node (node (lf 12013707411) (lf 116553870213172) (lf 12013707411) (lf 12013707411)) (node (lf 16644513974) (lf 828755799320117260) (lf 16644513974) (lf 16644513974)) (lf 1826975) (lf 918834384642424843)) (node (node (lf 18143888187405) (lf 136352864206912) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311491) (lf 936833394954944534) (lf 125907840311491) (lf 125907840311491)) (lf 128108541542600) (lf 119852807553048))) (node (node (node (lf 7158066364012550996100) (lf 136349911253020) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078338083) (lf 1103473179177041956) (lf 29140078338083) (lf 29140078338083)) (node (lf 121509793800333) (lf 7305658340891777351716) (lf 121509793800333) (lf 121509793800333)) (lf 3260687)) (node (node (lf 112710479093893) (lf 1026932871938015272) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062952877763674276) (lf 114361558433800) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1843413) (lf 9060024344)) (node (node (lf 83418980732527781374738436) (lf 136353669611572) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 855787295844221082) (lf 8191029990041315360788) (lf 855787295844221082) (lf 855787295844221082)) (lf 9445746397716005126304) (lf 126450682822667)) (node (node (lf 103914654638221) (lf 136354877718592) (lf 103914654638221) (lf 103914654638221)) (node (lf 12027628456416746422278) (lf 7231871356900223533078) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 15906676941) (lf 116553870114840))) (node (node (node (lf 10000375941) (lf 8486403079600620503068) (lf 10000375941) (lf 10000375941)) (node (lf 56628540137507) (lf 134705745281094) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027448519) (lf 999900283486847014) (lf 14027448519) (lf 14027448519)) (lf 3244321)) (node (node (lf 1302667) (lf 1008900880973856812) (lf 1302667) (lf 1302667)) (node (lf 3959857203) (lf 7010429357724455305228) (lf 3959857203) (lf 3959857203)) (lf 122610245066955) (lf 136349911056395)) (node (node (lf 100615985488019) (lf 8412724203990356328502) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819325087) (lf 6125057704176870785044) (lf 12819325087) (lf 12819325087)) (lf 6778798148) (lf 1026940568519524363)) (node (node (lf 6375596059) (lf 1117012567777820744) (lf 6375596059) (lf 6375596059)) (node (lf 15638012103) (lf 1044943975268007958) (lf 15638012103) (lf 15638012103)) (lf 2040053) (lf 123151745286168))) (node (node (node (lf 22541666164741) (lf 954857684640038952) (lf 22541666164741) (lf 22541666164741)) (node (lf 1400875) (lf 7305577260705321746440) (lf 1400875) (lf 1400875)) (node (lf 6107586627) (lf 114362498351174) (lf 6107586627) (lf 6107586627)) (lf 3309873)) (node (node (lf 270353) (lf 8412616112101741101100) (lf 270353) (lf 270353)) (node (lf 101717107957927) (lf 6272586616372495335436) (lf 101717107957927) (lf 101717107957927)) (lf 14832803997) (lf 16643325963)) (node (node (lf 85232590957989897410068490) (lf 1117004870256787514) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 8191237155624174780436) (lf 15235342531) (lf 15235342531)) (lf 7986798663) (lf 774704900767711256)) (node (node (lf 35736342749213) (lf 1117015867118059604) (lf 35736342749213) (lf 35736342749213)) (node (lf 99740291179273090748661770) (lf 7453250302382673575962) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1941693) (lf 136353669611544)))) (node (node (node (node (lf 1204357) (lf 774704901304713244) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 1103490769752735756) (lf 2886000675) (lf 2886000675)) (node (lf 5167988748) (lf 114361558630432) (lf 5167988748) (lf 5167988748)) (lf 3211529)) (node (node (lf 1269899) (lf 123151745286184) (lf 1269899) (lf 1269899)) (node (lf 3020251173) (lf 1044919785072312328) (lf 3020251173) (lf 3020251173)) (lf 14295802005) (lf 3277151)) (node (node (lf 14161207443) (lf 128649974513716) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 127555697999884) (lf 34638576050203) (lf 34638576050203)) (lf 794656) (lf 102258876825607)) (node (node (lf 15944663597068) (lf 1008922871206674496) (lf 15944663597068) (lf 15944663597068)) (node (lf 125908377247941) (lf 828750302432985110) (lf 125908377247941) (lf 125908377247941)) (lf 1925227) (lf 94561490010136))) (node (node (node (lf 2483101701) (lf 7527109337371195686940) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 134705745002532) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707800064226900869260) (lf 891813892295540772) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3162391)) (node (node (lf 7526974222789667537028) (lf 1026937269984591912) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062952877763625100) (lf 1044939576281907208) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 2040033) (lf 119855827861528)) (node (node (lf 954848892909928580) (lf 136354475016244) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685107373) (lf 7453178241490100633620) (lf 12685107373) (lf 12685107373)) (lf 7181492323) (lf 954873077803057163)) (node (node (lf 8117288054694580748428) (lf 8412634141893413404744) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13490512067) (lf 1044926383081701398) (lf 13490512067) (lf 13490512067)) (lf 876623) (lf 128649974415384))) (node (node (node (lf 13221666949) (lf 8265096193911231774748) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 134705745477726) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912858317001) (lf 127557308825638) (lf 114912858317001) (lf 114912858317001)) (lf 3309861)) (node (node (lf 1433735) (lf 7379517379178834346028) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 936830095748923404) (lf 12282388643) (lf 12282388643)) (lf 999920078253867162) (lf 3489988619)) (node (node (lf 18143619768341) (lf 900822184887844922) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362592289) (lf 828753600833699860) (lf 4362592289) (lf 4362592289)) (lf 128108474425541) (lf 136354072313867)) (node (node (lf 10805829787) (lf 8634103157169387765832) (lf 10805829787) (lf 10805829787)) (node (lf 114912455598217) (lf 1044957169407737878) (lf 114912455598217) (lf 114912455598217)) (lf 17249018089) (lf 954873077803057176))) (node (node (node (lf 40134926082057) (lf 1035922479140667432) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736873683535806474) (lf 1044916486537379848) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14295916691) (lf 127556906319946) (lf 14295916691) (lf 14295916691)) (lf 3350935)) (node (node (lf 10805715081) (lf 1117009267363840044) (lf 10805715081) (lf 10805715081)) (node (lf 101717107859607) (lf 936833394283855884) (lf 101717107859607) (lf 101717107859607)) (lf 53332690034719) (lf 900814488306286603)) (node (node (lf 102814874558611) (lf 8265123232001670463546) (lf 102814874558611) (lf 102814874558611)) (node (lf 1613893) (lf 1044943975133790228) (lf 1613893) (lf 1613893)) (lf 128108608643239) (lf 918820090991050776)) (node (node (lf 53328528777233) (lf 1117015867520712794) (lf 53328528777233) (lf 53328528777233)) (node (lf 129206509478091) (lf 114361558581274) (lf 129206509478091) (lf 129206509478091)) (lf 2097374) (lf 136354072313880))))) (node (node (node (node (node (lf 286725) (lf 774704900767809564) (lf 286725) (lf 286725)) (node (lf 87046201075363972919787536) (lf 1117021365481586784) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 129206509461699) (lf 1044946174559731738) (lf 129206509461699) (lf 129206509461699)) (lf 2105569)) (node (node (lf 79174032212100) (lf 119852807651368) (lf 79174032212100) (lf 79174032212100)) (node (lf 129204227498147) (lf 6272568599774962565128) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569875) (lf 127557309071428) (lf 14698569875) (lf 14698569875)) (lf 3227975)) (node (node (lf 1543675923) (lf 1117015864433705004) (lf 1543675923) (lf 1543675923)) (node (lf 855785096552530086) (lf 7453205258689818394636) (lf 855785096552530086) (lf 855785096552530086)) (lf 1843423) (lf 136350984929291)) (node (node (lf 8043618172539944263818) (lf 918844280247222336) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 55530505183301) (lf 127557308678164) (lf 55530505183301) (lf 55530505183301)) (lf 1044962122311188646) (lf 136349911056408))) (node (node (node (lf 1597575) (lf 1116987276057215004) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 134704134258708) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082829) (lf 936856485370560544) (lf 114912724082829) (lf 114912724082829)) (lf 3178765)) (node (node (lf 81000833945388945089052676) (lf 918844280247222312) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 828752500516749320) (lf 95119232770189) (lf 95119232770189)) (lf 1827015) (lf 3187075)) (node (node (lf 46732801122323) (lf 1008916274136809524) (lf 46732801122323) (lf 46732801122323)) (node (lf 105016045559979) (lf 5903633724897170210836) (lf 105016045559979) (lf 105016045559979)) (lf 141302345490641) (lf 136351924568075)) (node (node (lf 86322065875085) (lf 1035947767908483136) (lf 86322065875085) (lf 86322065875085)) (node (lf 7822338331541218279556) (lf 8191075027137100775446) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 129758144512170) (lf 1008900880973791256))) (node (node (node (lf 2483200005) (lf 954848888547180572) (lf 2483200005) (lf 2483200005)) (node (lf 94569074278532) (lf 134703463465030) (lf 94569074278532) (lf 94569074278532)) (node (lf 5302214727) (lf 127557308809252) (lf 5302214727) (lf 5302214727)) (lf 3326231)) (node (node (lf 647199) (lf 136354475016232) (lf 647199) (lf 647199)) (node (lf 368681) (lf 5534689831825006821388) (lf 368681) (lf 368681)) (lf 52232909840411) (lf 774704907143184412)) (node (node (lf 1237015) (lf 1026920777310011446) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 6125039689778361270292) (lf 35738356244535) (lf 35738356244535)) (lf 15772475619) (lf 1035940071326973963)) (node (node (lf 1302559) (lf 8412670170690432434248) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 127555698081814) (lf 40136939708425) (lf 40136939708425)) (lf 2007267) (lf 954865381221548056))) (node (node (node (lf 319495) (lf 8412724189696705167388) (lf 319495) (lf 319495)) (node (lf 1035927981061849222) (lf 828739306377019400) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1008921229322190992) (lf 1044943976610185258) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3309863)) (node (node (lf 7600842271574581133446) (lf 1026915279751872556) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3557179428) (lf 6272568601973985820684) (lf 3557179428) (lf 3557179428)) (lf 14832853205) (lf 109960223064104)) (node (node (lf 17593863929864) (lf 136351924617274) (lf 17593863929864) (lf 17593863929864)) (node (lf 5033746499) (lf 882806691967041556) (lf 5033746499) (lf 5033746499)) (lf 9003074085041039229124) (lf 1053967664244621323)) (node (node (lf 12819095707) (lf 1117012568046256204) (lf 12819095707) (lf 12819095707)) (node (lf 128107132035209) (lf 7305649328194964455450) (lf 128107132035209) (lf 128107132035209)) (lf 2105581) (lf 136352864206872)))) (node (node (node (node (lf 548875) (lf 900805692213231644) (lf 548875) (lf 548875)) (node (lf 1008894837821505680) (lf 1103473177297993736) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8634004080183119200394) (lf 7305658338692754096160) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3195139)) (node (node (lf 109960827576454) (lf 900822184887795752) (lf 109960827576454) (lf 109960827576454)) (node (lf 129205167022243) (lf 7453160220494521352200) (lf 129205167022243) (lf 129205167022243)) (node (lf 46734747664404) (lf 999913480042299466) (lf 46734747664404) (lf 46734747664404)) (lf 3162443)) (node (node (lf 5570224147) (lf 900822184887795764) (lf 5570224147) (lf 5570224147)) (node (lf 855784546461073558) (lf 828753600296828940) (lf 855784546461073558) (lf 855784546461073558)) (lf 14967070927) (lf 119852807651339)) (node (node (lf 18143888236565) (lf 1026930672914726976) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926090784102505085681668) (lf 7231817313704694988822) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 128108608659657) (lf 4295295000))) (node (node (node (lf 1335443) (lf 981870486713958428) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 134705744887830) (lf 15235113123) (lf 15235113123)) (node (lf 114912724033677) (lf 1044943975939096608) (lf 114912724033677) (lf 114912724033677)) (lf 3162383)) (node (node (lf 112710479126669) (lf 1053952271081603112) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915460010125) (lf 1044926382142177288) (lf 103915460010125) (lf 103915460010125)) (lf 14967005335) (lf 112159246352395)) (node (node (lf 46732801187861) (lf 136353132675124) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 7231799298206673846292) (lf 105015911211163) (lf 105015911211163)) (lf 17248821457) (lf 116553870213131)) (node (node (lf 88521223348365) (lf 1053965465221333056) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412670172896167501956) (lf 8191093041535610290198) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 15906726117) (lf 4295393304))) (node (node (node (lf 10000343173) (lf 136349911351324) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284114751620) (lf 134704134651972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 647239) (lf 891813892429758502) (lf 647239) (lf 647239)) (lf 3293467)) (node (node (lf 1302673) (lf 94562295382060) (lf 1302673) (lf 1302673)) (node (lf 1369129474045837328) (lf 6124985642184786214924) (lf 1369129474045837328) (lf 1369129474045837328)) (lf 51683154018330) (lf 981870486713761803)) (node (node (lf 10256632912558071889926) (lf 1117004869988352054) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015911309471) (lf 936836693355659284) (lf 105015911309471) (lf 105015911309471)) (lf 15772442787) (lf 1053958868151468043)) (node (node (lf 6375612447) (lf 8412697192288196706376) (lf 6375612447) (lf 6375612447)) (node (lf 128106595147973) (lf 8191237156723686408214) (lf 128106595147973) (lf 128106595147973)) (lf 1859763) (lf 109955995140120))) (node (node (node (lf 1368199) (lf 94561490010152) (lf 1368199) (lf 1368199)) (node (lf 22542605918217) (lf 5534689829625983565832) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107603027) (lf 999906881764573252) (lf 6107603027) (lf 6107603027)) (lf 3244331)) (node (node (lf 139277) (lf 7527172396562072010796) (lf 139277) (lf 139277)) (node (lf 1499191) (lf 936831195260567564) (lf 1499191) (lf 1499191)) (lf 15101305037) (lf 125351036780555)) (node (node (lf 50031738707987) (lf 8486403096093294919738) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235326147) (lf 127555698065428) (lf 15235326147) (lf 15235326147)) (lf 9003074085041038983332) (lf 136354877718539)) (node (node (lf 14966841503) (lf 1117021364139409484) (lf 14966841503) (lf 14966841503)) (node (lf 58829174317131) (lf 7453232287984164061210) (lf 58829174317131) (lf 58829174317131)) (lf 2007261) (lf 981901273039798296)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026906483658653724) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 134704134160392) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 882806692772347936) (lf 1679437) (lf 1679437)) (lf 3318163)) (node (node (lf 352267) (lf 109955995140136) (lf 352267) (lf 352267)) (node (lf 8633913990596238000266) (lf 828747002958528520) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 117112149942421) (lf 3342667)) (node (node (lf 14161191059) (lf 119852807749684) (lf 14161191059) (lf 14161191059)) (node (lf 16644513974) (lf 7453250294686092181516) (lf 16644513974) (lf 16644513974)) (lf 1843297) (lf 954863182198259723)) (node (node (lf 144131132739452940) (lf 981896874993221696) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 125908377182403) (lf 8191048005539336503318) (lf 125908377182403) (lf 125908377182403)) (lf 1117020816129425608) (lf 123151745089560))) (node (node (node (lf 1089541) (lf 1116992773615435804) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 1103489671851704356) (lf 29140078370853) (lf 29140078370853)) (node (lf 130305886822541) (lf 1044926384021225508) (lf 130305886822541) (lf 130305886822541)) (lf 3293455)) (node (node (lf 112711552835717) (lf 136353132675112) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 999900281473581064) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1745097) (lf 94560952975371)) (node (node (lf 117108525670547) (lf 136354072313908) (lf 117108525670547) (lf 117108525670547)) (node (lf 855787295844155546) (lf 1044917586854330388) (lf 855787295844155546) (lf 855787295844155546)) (lf 1859683) (lf 16644104256)) (node (node (lf 121506840682637) (lf 136355146186816) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217785703672605851654) (lf 7305658333195195957270) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906676909) (lf 119852807651352))) (node (node (node (lf 11074117765) (lf 1117002669220233244) (lf 11074117765) (lf 11074117765)) (node (lf 10846928731713944436742) (lf 134704134701130) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14966989007) (lf 127555698212902) (lf 14966989007) (lf 14966989007)) (lf 3277089)) (node (node (lf 1433739) (lf 1026915279751774252) (lf 1433739) (lf 1433739)) (node (lf 3557187619) (lf 7231790286609372577804) (lf 3557187619) (lf 3557187619)) (lf 122610245066907) (lf 136349911965724)) (node (node (lf 12282159251) (lf 1117015865104793654) (lf 12282159251) (lf 12282159251)) (node (lf 12819292335) (lf 936838892378947604) (lf 12819292335) (lf 12819292335)) (lf 6778798116) (lf 1035947767908483083)) (node (node (lf 4228112407) (lf 8412724213885960978504) (lf 4228112407) (lf 4228112407)) (node (lf 128106595147913) (lf 936859783234404374) (lf 128106595147913) (lf 128106595147913)) (lf 2007269) (lf 125351036977176))) (node (node (node (lf 40133852209157) (lf 981879282806915112) (lf 40133852209157) (lf 40133852209157)) (node (lf 58827831877675) (lf 7453151213295266594824) (lf 58827831877675) (lf 58827831877675)) (node (lf 1745107) (lf 999907981276201030) (lf 1745107) (lf 1745107)) (lf 3162431)) (node (node (lf 9731940489) (lf 8486403088396713525292) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 828747003226963980) (lf 101717107957911) (lf 101717107957911)) (lf 14832738461) (lf 94561490010123)) (node (node (lf 87421711769747) (lf 8043735281518988918842) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161633475) (lf 7453376399873705295892) (lf 14161633475) (lf 14161633475)) (lf 6912794663) (lf 85765396856856)) (node (node (lf 53328528793629) (lf 1117018066141347924) (lf 53328528793629) (lf 53328528793629)) (node (lf 99740291233317385855918090) (lf 882806692369694746) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1810621) (lf 1008926169741606936)))) (node (node (node (node (lf 1335429) (lf 774704902110019612) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 134704134193164) (lf 11208532131) (lf 11208532131)) (node (lf 5167939596) (lf 999900283084193824) (lf 5167939596) (lf 5167939596)) (lf 3227913)) (node (node (lf 1400971) (lf 125351036977192) (lf 1400971) (lf 1400971)) (node (lf 3020251149) (lf 828750301493461000) (lf 3020251149) (lf 3020251149)) (lf 9003002017000365523092) (lf 3318163)) (node (node (lf 12013756563) (lf 16643522612) (lf 12013756563) (lf 12013756563)) (node (lf 34088820293674) (lf 7305766414088694906892) (lf 34088820293674) (lf 34088820293674)) (lf 123710025212113) (lf 102258876825611)) (node (node (lf 17594132365324) (lf 1026937269984591936) (lf 17594132365324) (lf 17594132365324)) (node (lf 117111747289221) (lf 7010483406417541988374) (lf 117111747289221) (lf 117111747289221)) (lf 7181262891) (lf 94562295316504))) (node (node (node (lf 4630585349) (lf 7822257242551085383708) (lf 4630585349) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 134702523793446) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8707854109071898132620) (lf 114361558663204) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3211543)) (node (node (lf 7527046280383705464964) (lf 136353669611560) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 936857583271591944) (lf 11745452199) (lf 11745452199)) (lf 2040009) (lf 119852807421963)) (node (node (lf 116558702747794) (lf 136354743484468) (lf 116558702747794) (lf 116558702747794)) (node (lf 12685107357) (lf 936833394820726804) (lf 12685107357) (lf 12685107357)) (lf 15504023779) (lf 136352864206855)) (node (node (lf 8117414157133615939732) (lf 8486421118188385828936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15503777987) (lf 882806692101259286) (lf 15503777987) (lf 15503777987)) (lf 811091) (lf 16643424280))) (node (node (node (lf 13221798021) (lf 8412670146501176623132) (lf 13221798021) (lf 13221798021)) (node (lf 127005338427555) (lf 5460866824533992112136) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724066449) (lf 891813892698193962) (lf 114912724066449) (lf 114912724066449)) (lf 3162407)) (node (node (lf 1695879) (lf 900814488306450476) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 8191020978444014092300) (lf 12282388627) (lf 12282388627)) (lf 999920078253801626) (lf 100059182333963)) (node (node (lf 13745439023113) (lf 954865381221597242) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362584096) (lf 7305658332095684329492) (lf 4362584096) (lf 4362584096)) (lf 125909316706469) (lf 1035951066443415563)) (node (node (lf 10805829783) (lf 1117018065336041544) (lf 10805829783) (lf 10805829783)) (node (lf 15638012101) (lf 828750302701420570) (lf 15638012101) (lf 15638012101)) (lf 17249018041) (lf 981894675969933336))) (node (node (node (lf 79790579942186610048679940) (lf 1053936877918584872) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736881380117200906) (lf 5682272789415183171592) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1794259) (lf 122059750834270) (lf 1794259) (lf 1794259)) (lf 3195205)) (node (node (lf 14026940553) (lf 8265123224305089069100) (lf 14026940553) (lf 14026940553)) (node (lf 105015642841255) (lf 1044919785340747788) (lf 105015642841255) (lf 105015642841255)) (lf 1576312652513787934) (lf 918828887084204043)) (node (node (lf 120407060603027) (lf 1117012566838296634) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734143692867) (lf 936859783100186644) (lf 46734143692867) (lf 46734143692867)) (lf 128108608413863) (lf 954848888546885656)) (node (node (lf 53330676293661) (lf 1117018066544001114) (lf 53330676293661) (lf 53330676293661)) (node (lf 120410282221763) (lf 127555698114586) (lf 120410282221763) (lf 120410282221763)) (lf 2097342) (lf 1026943867054456856))))) (node (node (node (node (node (lf 548869) (lf 85765396955164) (lf 548869) (lf 548869)) (node (lf 88521290514576) (lf 1117021365750022244) (lf 88521290514576) (lf 88521290514576)) (node (lf 129207314800843) (lf 7305649331493499338784) (lf 129207314800843) (lf 129207314800843)) (lf 17249018081)) (node (node (lf 900799099506311300) (lf 123151745187880) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129205167038635) (lf 828744803935240200) (lf 129205167038635) (lf 129205167038635)) (node (lf 1744981) (lf 1044957172494745668) (lf 1744981) (lf 1744981)) (lf 3260743)) (node (node (lf 1812111379) (lf 1117018063456993324) (lf 1812111379) (lf 1812111379)) (node (lf 855785096552530070) (lf 936836692818788364) (lf 855785096552530070) (lf 855785096552530070)) (lf 14967070927) (lf 4295393291)) (node (node (lf 8043618171440365453450) (lf 954873077803057216) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55531042054213) (lf 1044957169273520148) (lf 55531042054213) (lf 55531042054213)) (lf 127558852591782) (lf 94560953106456))) (node (node (node (lf 1204363) (lf 85766202359836) (lf 1204363) (lf 1204363)) (node (lf 12013854883) (lf 134705744871444) (lf 12013854883) (lf 12013854883)) (node (lf 112713566560397) (lf 1044942876427452448) (lf 112713566560397) (lf 112713566560397)) (lf 3195149)) (node (node (lf 81000834017446539126980612) (lf 954873077803057192) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 1044925282630533128) (lf 130303739125925) (lf 130303739125925)) (lf 1826967) (lf 3219847)) (node (node (lf 29139004497941) (lf 1026930672914726964) (lf 29139004497941) (lf 29139004497941)) (node (lf 105016045559963) (lf 6051207677487115059220) (lf 105016045559963) (lf 105016045559963)) (lf 123710025113761) (lf 109960223064128)) (node (node (lf 103914386186389) (lf 1053962166686400576) (lf 103914386186389) (lf 103914386186389)) (node (lf 8412634141899923931268) (lf 1044923084546768918) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 129758144315562) (lf 1026915279751708696))) (node (node (node (lf 4630683653) (lf 981870486714056732) (lf 4630683653) (lf 4630683653)) (node (lf 125355869642914) (lf 16443375800) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989323) (lf 828755801064947750) (lf 6375989323) (lf 6375989323)) (lf 3195163)) (node (node (lf 9961593097067841011718) (lf 136354743484456) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 532525) (lf 5682263784414951669772) (lf 532525) (lf 532525)) (lf 50033349713947) (lf 85765396856843)) (node (node (lf 30238650343447) (lf 136351656181814) (lf 30238650343447) (lf 30238650343447)) (node (lf 11732417495893935570974) (lf 828750302298767380) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 15504007363) (lf 1053954470104891403)) (node (node (lf 2214846491) (lf 8486457146985404858440) (lf 2214846491) (lf 2214846491)) (node (lf 4899520580) (lf 936853186164539414) (lf 4899520580) (lf 4899520580)) (lf 2007251) (lf 981886979388424216))) (node (node (node (lf 581639) (lf 1117015863359963164) (lf 581639) (lf 581639)) (node (lf 1035927981531652230) (lf 7305541231908302716936) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1008921229322158224) (lf 127557308858410) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3326247)) (node (node (lf 1187857) (lf 1035922479140831276) (lf 1187857) (lf 1187857)) (node (lf 3557179412) (lf 828744804203675660) (lf 3557179412) (lf 3557179412)) (lf 14832853197) (lf 116557292929064)) (node (node (lf 1269787) (lf 7527172404258653405242) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 891813891221798932) (lf 13356277955) (lf 13356277955)) (lf 9003074085041039229092) (lf 136354743484427)) (node (node (lf 14966579355) (lf 1117015866581188684) (lf 14966579355) (lf 14966579355)) (node (lf 15638012041) (lf 7453223280784909303834) (lf 15638012041) (lf 15638012041)) (lf 2105565) (lf 954875276826345496)))) (node (node (node (node (lf 286739) (lf 954848888546983964) (lf 286739) (lf 286739)) (node (lf 123156108132496) (lf 134702523547656) (lf 123156108132496) (lf 123156108132496)) (node (lf 8634058124478226456714) (lf 1044926383752790048) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3227907)) (node (node (lf 1138699) (lf 981886979388424232) (lf 1138699) (lf 1138699)) (node (lf 6862972516324592599178) (lf 936831194992132104) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 5704810516) (lf 3195211)) (node (node (lf 10134659219) (lf 136351924568116) (lf 10134659219) (lf 10134659219)) (node (lf 1515702) (lf 7305658327697637818380) (lf 1515702) (lf 1515702)) (lf 14967070879) (lf 126450682724363)) (node (node (lf 18143888236557) (lf 1035937872303685696) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853827) (lf 7305604289999667413014) (lf 117111478853827) (lf 117111478853827)) (lf 1117020816129425608) (lf 109955994943512))) (node (node (node (lf 1597587) (lf 1008892084880834588) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 1103490770692259866) (lf 1351717) (lf 1351717)) (node (lf 121510062301325) (lf 127557308776480) (lf 121510062301325) (lf 121510062301325)) (lf 3211535)) (node (node (lf 112711552868493) (lf 136352864206888) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 891813890416492552) (lf 130303739076749) (lf 130303739076749)) (lf 14966907031) (lf 85770966892568)) (node (node (lf 46732801122309) (lf 981901273039798324) (lf 46732801122309) (lf 46732801122309)) (node (lf 102816351084699) (lf 7305586274501646270484) (lf 102816351084699) (lf 102816351084699)) (lf 15101206689) (lf 119852807749643)) (node (node (lf 103914654638229) (lf 136354475016256) (lf 103914654638229) (lf 103914654638229)) (node (lf 56629748359235) (lf 1044925283570057238) (lf 56629748359235) (lf 56629748359235)) (lf 15906726093) (lf 109955995041816))) (node (node (node (lf 11074084997) (lf 8043681221830785957916) (lf 11074084997) (lf 11074084997)) (node (lf 125355869642884) (lf 134705745264708) (lf 125355869642884) (lf 125355869642884)) (node (lf 778319) (lf 909828290939273254) (lf 778319) (lf 778319)) (lf 3178785)) (node (node (lf 1433745) (lf 900814488306352172) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 6272559594774731063308) (lf 1466419) (lf 1466419)) (lf 50033282596890) (lf 1008892084880637963)) (node (node (lf 10256632915856673923078) (lf 1117009268034928694) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819325111) (lf 8191075026037589147668) (lf 12819325111) (lf 12819325111)) (lf 8634112179769926238370) (lf 136353669611531)) (node (node (lf 2080595991) (lf 8486484168583169130568) (lf 2080595991) (lf 2080595991)) (node (lf 14027399367) (lf 936857584211116054) (lf 14027399367) (lf 14027399367)) (lf 1728691) (lf 116553870213144))) (node (node (node (lf 1630343) (lf 94562295316520) (lf 1630343) (lf 1630343)) (node (lf 2751782921) (lf 5903624711100845686792) (lf 2751782921) (lf 2751782921)) (node (lf 5704933443) (lf 127556503666756) (lf 5704933443) (lf 5704933443)) (lf 3309867)) (node (node (lf 2214731785) (lf 7822320301741961707564) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 8191029985643268849676) (lf 34638307581975) (lf 34638307581975)) (lf 15101304989) (lf 128652189450280)) (node (node (lf 85231410240267290920763402) (lf 8633977048683239768122) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624729795) (lf 7305766418486741418004) (lf 13624729795) (lf 13624729795)) (lf 1892455) (lf 136355146186763)) (node (node (lf 8191210140627843104918) (lf 8265123246295321624660) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 58829979623499) (lf 1044926383350136858) (lf 58829979623499) (lf 58829979623499)) (lf 2007229) (lf 1008922871206674456)))) (node (node (node (node (lf 1106053) (lf 1035913683047612444) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 134705744773128) (lf 2885984291) (lf 2885984291)) (node (lf 42336231399437) (lf 891813892027105312) (lf 42336231399437) (lf 42336231399437)) (lf 3350935)) (node (node (lf 614411) (lf 116553870213160) (lf 614411) (lf 614411)) (node (lf 8633913991695749628042) (lf 7305604282303086018568) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14832804037) (lf 3211615)) (node (node (lf 10403111059) (lf 123151745286196) (lf 10403111059) (lf 10403111059)) (node (lf 2031801) (lf 891813890684928012) (lf 2031801) (lf 2031801)) (lf 794718) (lf 1008906378532012043)) (node (node (lf 17594132414484) (lf 136353132675136) (lf 17594132414484) (lf 17594132414484)) (node (lf 125907840344261) (lf 6051252714582900473878) (lf 125907840344261) (lf 125907840344261)) (lf 136355080093896) (lf 125351036780568))) (node (node (node (lf 872488965) (lf 837755296893321244) (lf 872488965) (lf 872488965)) (node (lf 55528357437477) (lf 1103490771363348516) (lf 55528357437477) (lf 55528357437477)) (node (lf 8707854109071898132676) (lf 828755800930730020) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3326223)) (node (node (lf 112711552966797) (lf 981901273039798312) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062952877763674252) (lf 127555697967112) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 2040021) (lf 102258473893899)) (node (node (lf 117108525670533) (lf 1026943867054456884) (lf 117108525670533) (lf 117108525670533)) (node (lf 846779546229620890) (lf 828747003763834900) (lf 846779546229620890) (lf 846779546229620890)) (lf 6913040483) (lf 16643522571)) (node (node (lf 103914386137229) (lf 7822338331533634011208) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027736546106405347334) (lf 936839992024809494) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 15906480301) (lf 123151745187864))) (node (node (node (lf 13221601413) (lf 1117004868243521564) (lf 13221601413) (lf 13221601413)) (node (lf 10847144904496058220550) (lf 134705745313866) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893198023) (lf 1044939578295173158) (lf 13893198023) (lf 13893198023)) (lf 3195173)) (node (node (lf 1695883) (lf 1053936877918650412) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 7305577262904345001996) (lf 3959873587) (lf 3959873587)) (lf 122610245001371) (lf 94560953106443)) (node (node (lf 12282224791) (lf 1117018064128081974) (lf 12282224791) (lf 12282224791)) (node (lf 12819292319) (lf 8191093040436098662420) (lf 12819292319) (lf 12819292319)) (lf 55531914428452) (lf 1053962166686400523)) (node (node (lf 6375596055) (lf 8486511190180933402696) (lf 6375596055) (lf 6375596055)) (node (lf 14027399365) (lf 999913476552638486) (lf 14027399365) (lf 14027399365)) (lf 2007253) (lf 16643522584))) (node (node (node (lf 40133852274697) (lf 1008900880973791272) (lf 40133852274697) (lf 40133852274697)) (node (lf 58827831861283) (lf 936830095480487944) (lf 58827831861283) (lf 58827831861283)) (node (lf 14698586323) (lf 127556637884486) (lf 14698586323) (lf 14698586323)) (lf 3244351)) (node (node (lf 10805715085) (lf 1117002670293975084) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091751) (lf 7305604284502109274124) (lf 105015777091751) (lf 105015777091751)) (lf 8265136760400524181660) (lf 837764092583575563)) (node (node (lf 102815008792731) (lf 8265096210403906191418) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235375299) (lf 936857584076898324) (lf 15235375299) (lf 15235375299)) (lf 65427854647335) (lf 837755296490422296)) (node (node (lf 35736342732825) (lf 1117021364676280404) (lf 35736342732825) (lf 35736342732825)) (node (lf 99740291233317385788735498) (lf 891813891624452122) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1153055660864929980) (lf 1026940568519524376)))) (node (node (node (node (lf 1597573) (lf 7822194192156302082076) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 134705744805900) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082885) (lf 127555698163744) (lf 114912724082885) (lf 114912724082885)) (lf 3260681)) (node (node (lf 1663115) (lf 126450682822696) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 7305631303900850290696) (lf 24741897609229) (lf 24741897609229)) (lf 1827027) (lf 3342687)) (node (node (lf 14161240211) (lf 918844280247222324) (lf 14161240211) (lf 14161240211)) (node (lf 34088820293658) (lf 7453340366678639755276) (lf 34088820293658) (lf 34088820293658)) (lf 15101321425) (lf 954865381221548043)) (node (node (lf 88521223397525) (lf 136353669611584) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840311429) (lf 7231844335302459260950) (lf 125907840311429) (lf 125907840311429)) (lf 58830449360938) (lf 900814488306286616))) (node (node (node (lf 1409392645) (lf 8264979100320919928860) (lf 1409392645) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 134704134406182) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8707854107422429315212) (lf 127555698196516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3227927)) (node (node (lf 139275) (lf 1008926169741606952) (lf 139275) (lf 139275)) (node (lf 12819226795) (lf 1044946173351772168) (lf 12819226795) (lf 12819226795)) (lf 16711950549) (lf 123154362794008)) (node (node (lf 116558232961156) (lf 136355146186804) (lf 116558232961156) (lf 116558232961156)) (node (lf 12684992669) (lf 8191048004439824875540) (lf 12684992669) (lf 12684992669)) (lf 15772459235) (lf 136352864723016)) (node (node (lf 8117414157133615939724) (lf 8633995070778330677320) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15503843527) (lf 891813891356016662) (lf 15503843527) (lf 15503843527)) (lf 811059) (lf 954863182198259736))) (node (node (node (lf 1105927) (lf 1117009266290098204) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 5534653800828964536328) (lf 127005875298467) (lf 127005875298467)) (node (lf 1008921229322191048) (lf 114361558712362) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3211559)) (node (node (lf 1433759) (lf 954857684640202796) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 1044916486805815308) (lf 12550824099) (lf 12550824099)) (lf 990912328639266970) (lf 102263909990440)) (node (node (lf 18143619768329) (lf 981886979388473402) (lf 18143619768329) (lf 18143619768329)) (node (lf 1597507) (lf 936839991890591764) (lf 1597507) (lf 1597507)) (lf 130307766132933) (lf 136354475016199)) (node (node (lf 12819112095) (lf 1117021363870974024) (lf 12819112095) (lf 12819112095)) (node (lf 13490495625) (lf 7305631313796454940698) (lf 13490495625) (lf 13490495625)) (lf 16712016057) (lf 1026930672914726936))) (node (node (node (lf 79791760533807327459983364) (lf 136350984929320) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 5903633718300100444168) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728707) (lf 15570960568) (lf 1728707) (lf 1728707)) (lf 3342661)) (node (node (lf 14027071633) (lf 1117012565898772524) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841239) (lf 6272613637970259607564) (lf 105015642841239) (lf 105015642841239)) (lf 1576312102422429726) (lf 954857684640038923)) (node (node (lf 120409073885339) (lf 1117015865373229114) (lf 120409073885339) (lf 120409073885339)) (node (lf 46734412128323) (lf 8191264177221939052564) (lf 46734412128323) (lf 46734412128323)) (lf 127008828350631) (lf 981870486713761816)) (node (node (lf 53330676293657) (lf 1117021365078933594) (lf 53330676293657) (lf 53330676293657)) (node (lf 129206375243971) (lf 7305793443383040573466) (lf 129206375243971) (lf 129206375243971)) (lf 17181687998) (lf 136354475016216))))))
set_option maxRecDepth 524288 in
private def p22529 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x952053c091014d02a604880a884f7025413d4171812605c20b9c09302e50ed603383b48147024405143f3812e0fca1d9c06707650ee603383b8876f019c1db425b80ca096a12bc06504ad0966032825882a3018c0a8414d80c605320a7c063029d0526031814887e3025c1f843f5812e0fd2052c091014909f604a827c87ef025c1fb408580d60212307c6a30c1d196635186588c5b1a9431646098d4a1822346c6a50d1919ee33d869e8cff19ec33f465b8d3a196a33ec6a10d35195635086548c1b1a9c30646578d4e19f2309c6a70cad005630980148c1f183c00a460d8c1a0052304c6090029350607780611a8135ee18d81d1068d338e0328ce29a0304240318d009aeb071c6ba4cc5813a3312663c09d198d330e2e98cc29977016465d4c9f81fe327a205c09f081502f604c80bc8acf17542b3426180da0982206c09f0819104604f841084cb01b4132426380da098a133c06d04cd0a5e04e8296851f02741474291813a0a42149c09d0525324604e8c90852b027414a43c180de0f020acc06b02b10236034808c8177026405d40b9813202e22b2c5d50ac915b62ea856c8ad317542b4456b8baa15aa24ec5d70939022603480888bc3174c2f041838136060a0c0c09b0301061e04d8186994303f46504ca580a23292134c06d04d135e630285f68cd319a413d4d778b6617da6a0cd4100f933be0358cee9aeb024c083818d02dd35ce2a580329ae310b42314d2381e2348a6aec0f7040d06ee03581dd02b106e60dd85f5037119be079835b059918ae13d866f0d3a18ac6ae80a29adf012c07a8ca69adb0f0c6a842098a4608226b5c33b066935a607f84628cf31a7433c46958cf61a526b3c09101da0a8402080a29acb04140ad81489a770874125463380d2013c04444c7898e170a063c633018d18fe22a80e48c2f185c053463180c2031c03086310d4618fc69d81489ac70d6c1004d618d0218626afc6470d0535760c582069ab710542314d0f9a1e031a6acc6830d1f1a9c347440f813e103a209c09f0825355e1778cec9aab00dc0534d53818e18c430e80809aa314bc23346378c6e031a0a5c06102be052a69dc2ed04c1184603086109a6f057c69d462d8c5a031a672cce504ad199669b86649a9f0184136803b00f9345e0af80ef04de33b60308d170d3a199412a800f000a33b268bc0610c42190c68b4d0f9a1e096267bc015018e33dc3064d4d8d3a19ba6a5c0e308cd352610f82b69a8f043c698468b8cf61a2a326c6790d3a193230bc617018d351602a82a51a87087c122462f8c5e031a67cc31b018e33e40b74d419a5a0802681c21d1a0534fe30e862884f30c6c13c4d3d812a09e269dc06101de072410081491a22194a69cc5df062d34de34e862a9a6b0f4423146358c6a031a65ac2d305cd19a63348cb5059934ce16982e49a6301ac0f482f902b134be3528668997b013c65e46618d461982696c6530c3b1a8c30e4d2380ca09bc6914d2b80c6052a694c15f0401342e0318d0a9a4f03fc297820e9a4b01340434d23807201f2313c6a70c4d19ae353866a9a1f343c3304d1b80ca346a684c1c7031e197606380a50c2f18b435286248c2b1a2c06386170c6d182e32e86650c16185430c86891a111a1631880c68c23031c31686310c16184430c86851a1334240404d21818e0ed43188d1f8d461a1268ec6650d3a1a2268dc21b04ad34661b283b89a2f01f400181489943013c6504085809a021268ac09f1a2711440724d0d9a1a031a688c6a30c7d343e35186309a1b18cc32081489a17031c31886110c7e0542339c6150ce5342600383b48c771a9431d4cf380c633ca683c063007603bc0af8d0580fa337e0638cdf0c31340e160806d05ee0982325c6a10c9533a6674865c9a03073c0a44cff85820c2267ec6a50cb9191e35386468d031a943404cfb818e18c43088685076533e63238cf78d4e18ba349c64b0d421a4a67ac64f0405061604d818499e70424678c0c70c62184431f814a99df043c0ac4ced829201f4675c63b19d31a9430c46398d4e18e2127c09d049d32ae04f8caa99cf18543324ce58cca031c30a8634849f0afc1494247848e0074127418981360622671c21b04a9062608b818899c30b34063867119bf1a94316408b80d2022a66ec49b027d336e00f803104890f6e02883da99b3026c0c44cd7844e08a42e84cd5815a1102669c169032d33466568032999f01541244ccd83fe0d72665c11d0ba1332602c8248998f0afc1474cc5857a0a42234c4f10b660e6c21b445f88be03442344cc38c061782660c01b005e0e92110c221043e0cda65fc333066e027410f82bf052132f603483e7011532ee08981388a4b0dbc2924cb9813e115c1b78412996f043c09c4cb58d4a19c2659c33b066d19d63528674810f01a407d808699631a1c320c6a10c8132be1e085790ba132b611082230ba132ae22c8412995301a407f83e3010d329e0348084994b03ec03483df010d084606580d90419082e10880cd0415328e475833b12c9328603483e50111327e2938c9d88aa119a292c09f08ae102a28ec5250a3a17da64cc09f06d2326264dc45300de0f2c1b383c087b701a407e83db010d326620f84510815325e27a833f0bed325627a85f699270fbc2644c91844a0a3a647c3ef099d11ee23c847b006509a611282bd04d1) (ReplayFast.packedGroup 6 0x3afe29e85849d7b01bc0348aaf04da30ea75dc0170046092a75cc0dd0196119a1a3c1cb068d33ae675814e8c17182c12b4eb785b23ad619d83329263012c4984da980a236a2759c5450b553ac62be8e5a981f09bc6074eaf81c203441074ead81da1a1226ac4d519b13aae66b8260992b0cf464a4ea9898a05ca684c1cf1a113a9e23f83770ba13a9626b8524828706940a14ea383aa05421fcc4e707f2141a498c0f5011121764988ea30f0604ac42e4ea3824e04b43f849318f7220c409489309d4311d42e84e9f809a022a74ec3871d3714e42a94e9988fa13641d684b09d2f077c71f4e8f8a7a3a3a74ac33f0b6e02dc15b4e939552312c1e28c4c9d23311c2ce8c4e9d1f16342b24e8d8bb214ec2e14e8b868617f2589c2a116253a2629b85c29d0f027c04d84e909b93a1627a843c9d072d1c59b818f15a13a061688e7f824e0b9a73ec2d105cd39ee09582e69cf304ac73bc46d091539d62ef8b509b9f026401380190136373c0dc4e73806e01f2738c4a70bfd39be29e85d09cdb0064014824a9ccb027c04d8e649cd714e42aa4e6988ce10f2733c09f013611f426f4afb8326063457d4e6588fa14242704e63857a08941314e6199d6052245dc057017922c645d88b1070a229a72fc27506393976115822d0ba1396e10e82629ab3388c19f80ba87ef11141b283b91ab20fda304c065042a18221e6c3670799396622483650aea0ee272bc575076d395604b84470c59394e0f2832d0301394622984629c9f11b42654e4d9c7e039404d83369c9716ac2d7840a9c9303fc07b8ada9c8f12942fd4e45898a0fc2721c059027d390669f80a29c7f027415f80e49c7b32e429285af0b4938ee0828109158d38e608e8cd899e3018c6784e37853a086c69e4e3580ba15841254e3380ba00ca718c6050bf538be2a385d084f7085c14d827a9c5b038c0688263003a02221d6c457075938ae0f2832d057e0d6225cc4b309720e92714c4f5016e070a713c5370aa9050e0888180827b050c00d813c9c4b03e423243ad86de0f021d1c3a3003e0eb2711c0f90179388616882e49c3f11dc24e4e1d8736127270dc39b0ad538661438cb29c2f14fc2d1440189ce100426c4e0d89d205fc26d476d8a8600ca3b4c093012e38223b1c1ff0a351d7609b849c8eab150c2a0803286430c84301876c8e9705fc3a2c47d09b51c8e19d85f686431c8c19087548e6704b40cd432186421d7428185fa8e470c843ae8093012e3824259874a8e1f0d0c1ae46d1850e1692190c7450ec60c843aa87330e1e1c8c70685f70b8e383c368817f0a12136a387c093012a0c8c387432186421da436843218ec61d1404980971c1213343a584f90bae17fc2fb83430641385614383308643024c04a833d06421c8a3b1c7690ec61b423b4ce0f0e651d8e049809709e613a43a58e090ea90c8e16983228e8b384c3a285af0b661da470887629c27025c048841a9c23025c04a8e0a9c1f024c04881989c1b024c048833d0da206660fe81989c1714e42cf4e0988da133a344c0650d12347c67386850016095a703c097089218b2702c09901ee0392701c01b0489380602b80ba86930c6c1a44dff80b2092a6fec3b51ac2020231fc1e101fe18fa6fdc0630d4632c40a84df9807e018c0758df70d4218ec3124df78326028a1a3c35b068d37d62ea824a9be715142d14df186b618d433c83469bdf03b420b80430c2d37b627781c29bd700f41e283b51ac201fa6f4c04b017506ee08b81ba8a0f141c6f3c47d09b137960f181170301378e2db843e9b67028c6d982029bc3075417781489bbf11f4271850109b136b62d68dac9bbb06040c2811f09b135ce2a68d72991b32342258c889bb7153c2e84dd989e617da6ebc3e3011937561b983710ba133e604a8cf89ba714bc22f4dd188a60f026e7c13f09e606fa6e6c46d0991372e24d83a899d308546a78ce904a937261f3808c879b0f341e045278a4e083a6e3c6050a0a17fa6e2cd3f0149370e2d785a899eb18ec67a4dc18a7e15926dfc0e308c136f627885f69b770c6c0e8816e9b73088c29f824a8cdb085c13d866d047d36de1b083b29b6b080c0528db38c4e19426d8c36b075136be17f85d09b5b14fc2d44d2d9a5a080a6d5c2d3063936a61ef808a9b4f00c41254da5995a092a00acd2b0c8200526d1c5df0b310b5e16b831e9b07360c30c42b5856a0c4a6d0c3670749367e01883a69953012c6544d9d8c5a33d26cdc51f08cd088611082449b33008c1224d97853202f233ec0c70cfa13f2315c0f1012a0a7401b862a9b2b32b41264d9381c60d626c8c5b10565363e0e781091a550ad6176825485630ad42f982b09b1b16bc2fb4d8b805a09326c4c5610751361e08a85d09b0b0c641ac4d838c76052a6c0c0f9085a02f26bfc2ed061d35f62d882b68cd3025414d82170cd135966888d2a86d70db41b585d09abb181428285fa8cdb19643364d5581f601346534d1981fe118268bc6630c820542680c15f1a01343e0d68d5c9a1304240a8463180da18c230bc0910c2d33960328ce49a0f01946874caf81d63422353c06f195d182e033860a8d4b07246834279812a09e2351c4471a311a860e48d64829707240a5469f8392345a34ec0911aa91a6e02c824481030184040407d80c201f2041c061010501fe030807e82df024c0b7425580ca)) (q (ReplayFast.packedGroup 6 0x17c0118ef5177e2ccc76e81d708c631c460b84150b6e16bc218844701de0a4458b8c5d053a185a2e1c491078601bc03585c317a6322c76e8c2d02be3b0a2e1c4910a0213e41e180dd00de01ac01285df14462f3c33e81d701e209bc2e186ab0b3215bc67285b30b5a111c2068c8c944703740658a228cfb17c42f284f900de01ac29982528cbb0a8405345c381ba036c06c80cb00de009400b80230b1e16cc2d685b508c6103414880bd1912318c2e18b208c570a9c34d45c38b3a18aa290c53d0ac90f1e1e384918b860f1408585210b8612441e2810b00d614bc32e8b2d02be2d2232eca790b8712441e2810b078601ac77e815f1d722f2a290ca7916e112461e1810b078a0374065849108ce170c5b8449389f20ec2248c4bb0d850ec6037806b0962124c76b42538982124c258410b802e0f0c012810b074a124428084f900de01ac258410b8042005c66e810a849301ac03481cd03ae29fa085c5010a42112c036805f04a609240eb810b1dc62e145b1841f0a5e2e045368b508217140429082530a2a112c034810b14ee29d4216852f14ba29bc075867c82171974280852104a609240eb844b00da0ec4556842d084e042c5af4aad80da017c56d8acd083e14bc56c8ac914db025c0af8ce88763112c20a824903ae177c59c852f01d200dc04881d708960f0c036805f0b321584536807b02be2d141d88b4294db01b402f8ce916a609c43594249882a112c0358b31085a14bc5628b25039a01ac0348a6d01d200dc59a806d1652017c00b802304de0ec430b8249164d094e280852108960f0c036806b155a2cdc75c8b3116be075c5aa8adb084e042e5be8365012e09bc078805f19d21a1403a8d1f02160ee400782531a152d561e18eb9082a2ce6074803700da2d7c02f8017004609bc1d8861716aa092614c856104912cde06e80cb1df12ab603480dd01963bfa53ac091012e29742138a748cfb01a40358a6d03ae017c33e452180de14845568b76965f085412a4a7380de01ac2e584b08a43197428083c31de22ab4294806f16ae2d3c29685f70a5e009400b8b4b0a420e9435dc4bf062d19ee06c802119b20cf40c1452180d201bc539806b165e057c07781d70a2a13e406c805f082a107c2168b7515ae025c22380370a422ce433d8ddd031636d233dc06900de29cc077806b165e01b45ae805f06320c9c5b782ef1be1148607785208cbb19747688ed68cbb19ec1e18025002e3b441d2841f0a0203740658b6908ce14bc76c8ddf0cba1aec2628b369da319ec1e18ed09dbb14bc75c4ed181ba032c25984668cf72ab45b544fd8cf613f26f6c5cf096133a6078826f0c5a33c430c800300f92e0e10d8ce4969f03740658b4e96ff09b467446e784de1b9a5bcca9716e70cec0c043b1842a0a8430b80a7076218a4330825696c309ac6724b57804a005c2eb85d507512d3e2158462967f05fc16c833296670374065842308c5140628085c394f2170a556c49b1dad29e62598ed69447118c2d985988dd709b461e450580de01a41e180dd0196119c55e45018a0a140403780691dee29ca282c50100de14145bc46a98a3e3bc2280c3c301ba032c2808b851b362e1a280ca79155a0f0c2808eb9078a2dc43548ebb16a91aa60368b5f04da1baa280c3c314f20f14280465d81ba0364065802119b2060c19e8d711bd914860c7865c8a03288c036806b00be009400b84b30a022e0c5b08b3316e614bc29684b91b123b745a78ed1083e2d5c0778d4f0d52377c5bf803b042a186c7738365167e042430645018966288c036806b004a005c280851f16622d7c5b88d891dba0e94291852116aa3b9c5a68b3d01de3b040848d831a9d3c0625d86e09dff119c53b4a7980d229e428280691de229da556c5150b87170c37083168b87037406583c300d23bdc2338ab28aef14f42b3457184d62ab2086c5990b2e14f42b5410b80be18bc672860d0aee15c4085810d0b853bf606e80cb08ce3b4c6124ef78dc20c5c77b4efb8a6e154a77cc4671709288e01280170bae17541d48a229def0f0c06e80cb1dee119c5b54ef787861b8406e80cb00de130424d84671de931de63783c518ed3bd66398ef3878a31aa778c3c31d71362601280171b113b1e1378ec69d77158475d465d812200dc32e4bdf9de22f7c0c88b029de3064c0c68af69ddf01bc0358ba102ba2d2a70ec47509e23872776c5b7016e1102775c61507713ba61b283f099e7073c6794ee781b200840c18c9519b13b9611c8d329dc701a453d4ee1802600146fe4edf80d601a45494ed980d601a476c4edd804a005c2af83a89bd716d42fb4b5984722d62619c3611bd51b9e037806d00d22aac1388c328db31b6409586e69db32cac76c8a7100d601a476dc15b150d3b660358b2b00d22a72595ced902be05845954ed9968e05745cd4d179a2e096a76bc021002e04fa76ac15d17813b4e06c80cb041d3b460ae815f169d3b3e00b80230b6616dc1264e29867e38a2760c15f02c22cc2370cec10bbe12f406e80cb0dc2119c0368ecd04de316a766c06915811b8606c80cb041e1acc37586e103fe3ae46174ecb89d217da760c4bd1d813b2603d8a9c9d8f01b40348aa904e230c2760c0dd0196119c7604ec580260ee2760c069156601b462880d90196083c7608ec384de1aca760c06b00d22f04559815f1835) (q (ReplayFast.packedGroup 6 0x1aa45308a6306520a3c19f81808d53024c04b80cb00d2005c2718d59084a2a6230bc2ed1c55148e0798cf08423042c09182111db201a41e1806b0a462a1c76e8ed48a4701a4108810b02ba048c76c83c31dba2aca108c06904222acc034806b04222a1c29186450d5a2a740e48ef10a2a147c30b8ab48a470f0c76e80690422042c0358a87020a2a740e48d2a8a0303740658d708423084403c86b28867009400b84330d5108460858211055a0f1403685011a46312a280c10b0072084403e85011d763b1a280c211021601b46918c5484230ab408580390786037406d80cb00de01b4035805f0046186430d868d0c4e084463b8c55178a31fc35d852f020a118420a841f085a31ec58d844506ca0fcc05386a10b360a641488c608423186431d861b021601ac28086bb14462f0408286ab0422148c3738c7c8423042c0358bc1020a0f0c31c86270072009400b8a2f074a121c1088132945f10542138b19014a08460c582108d57042c156806b178204140368c510c3618e430c80390786017c012801718f2025c1b286090d4230f462f8d890ac2121c24b83a70266062c3558ecf0879288e28086ad0d771aec085806b0c3218ec60d8bc114370724509c1051a551aee1e18b5701ba032c5a784670c3e1954085806b0a2a14b4294851f0bee1aec5cd8bc3039a080c0c9818d15ce138c5c546bb8216186431d81050d763074373c1d71a551aee35d810a8a03186431d82ad078a042c0358c6b177a0414280852f02963052280c2ad078a3bc463542ad80de140415683c31dba31ca15ac2150d5e18a433082b48d5f0a840514501855a01bc1e185011dba322a129c4f304a51406280810b055a1ab42ef86af02ba1b0a357c06f00d62f3a356c3c31db914ae06c80cb1da6081c2958531036706cc2fb42ad821601bc03582ad174204140368c0d0246140477780d90042348c30c8d2f0c76378461086ad03161abc5818bdf1ca6060460883191c6d1abe0858501055a01bc356818b00d62e8408281231dde01b46068d230c3218ec6f086210ce609bc07880cb002e02e414c835d05991ab6037806b174204140918eef00da303469186190c3618e431380f100720f0c02f8133090e30ac3578c2307060df405286a1160630446a28c070c12025c356842518511abe0378025002e0e9420a842d014a2c0a156c2ad0a02042c0b0806f00da01ac62c8bcf020a1aba35dc1051b051abe6c18d228d53125c1d2450599be348a271c0d90196008400b81a916e602e2156c2ad039201ac03781cd0d522f42156c3c301ba032c1568466878f34fc69142ad8a02042c0b080ef0072048c0658017078e194c30e807d09c60ab42828d590d5e005c0118e29048a1b9a282c61d02c201bc036806b0a0a2ed40828d648a0b058407783c31a9e14142e1c5290b8514160378017004637d451b44e38a02042c0b080ef0072194c30e86510c4e0f0c06e80cb0a0a138c6ad80a48c57005c6cc44e380de01b4271450582c201bc036819309c7348c58743c78a2a1404085816101de03640378021040608140c58193055a2f7c0c083c7064e0d6c58e43c781b2062c010806f021614041568bdf0306138c0c98b1707861414591851f0bbe0f1a282c06f143613b629685f6855b06340c580d90196008400b80bb09da10b421282ad0a0a377c0c1450580de0f0c51785c2855b032c0c58017017206340b080ef00720364037806d00d6017c01082a9055a0cec0c08c0317ca2fc45ff8beb171e0d8c6a781050d42186a280c06f00d2042c1e1806b151604143158a9f02b607246958d110ca6141455e80f30a521454034806f00d62a2c0e4815b1426080c28081930b86299a33ec1930cf91aae0658017054a02e2350c0950436183233ec0eb014918ae769852f00d201bc55e450180d201bc0358a8b039204140368aab01b6036402f85010406194c3288d110c8e1a846f082ed15720d6418c83271aea2a5a280c06f00d2064c53380d9019601bc0348021002e062c0c68b79017113f60c98db48763172c24e410b8786037406583b108ce042a249c4c1092313c4129c4750939042e08580691566042c76684910762140427c83c300de01ac2ef82528763042c280806f00d20ec42498a9f0a5e2af2249c06909fa14bc2498a6e89fb112c28a80d900d2017c24885331542075c6878a6909fa02440768636876314540858501078601bc03481cd0762283c5388aaf08962acc29486170c5629942e181b70cf918ae02f809101d618da30bc06900de2abc22584fc8b8714b42fb80dd019610c4231453380d601a454743b182160ec2248c06914ed0f1e2f285f1144614ca153c3c300d601a45048a8f152614a429685df054d0ec60348d3914f229ea085c50109f201bc036849102160ec45ae42a7944617da085c3c7007a124428084f900de042c2e18ef70a2a14a4297852d0c2e07343158b67148a17dc153867d8042005c09c42a780d601bc5df80ef002e008c0c5833f054e091475e462b80de34e45bd86bb1dad185e03783b11695170e248850109f201bc1d88b76854f057c696807c821712441e1806f0046042c33e85c304360854153861718c618ac62042a781b601bc00b802318ca310c15382910b5a093233ec06f16ee2dec30bc5df1445042e1e3803d0922042c28083c301ba036c065806f00d6) (ReplayFast.packedGroup 6 0x7f40fb87fc95c704d40194ae1882611442204abd83f2146a517ca2f10952ae601784128ebb13c41ce875c955f180c2ff473f802e1cfa393c0170e4d2ab6086856c955703840ac4a9f805a00bc14b80e308252a1e06f80e1150d2a5e07e80889523059c1914a8f805e007c09f4025804a2a3a303c5d30c0e17da547c0dd08252a361a78600951714f42c444cf899e167a544c22d043e159a543c2970062104a542c1e3022e060a541c5c109152a0607f846694ff3a9c20945218b16148253ec5df153929e60ac84b094ef12042e84a75822e12c2537c12d02561de2536c15509020482534c01f0495299e06f820e94cb087c2b54a63873e2986121856a94bf0e7c2204a458472156251bc12b025a1e02517c1f90fa928a60fe81968eeb07fc3ba4a098b820b9a418c1fd0a35208e0e88cf8842303cc108480581223ab232ec1d71bf501ae2d8806a8083010432e46a180ca1a823a5c1d31d511d0e2eb8ea08e63113472b472b807e37da351c0670d4514b6113852c8d5b079c356467d807e19f2384c4f51dd91c0e07c8d588e0313a43a5469d81d21a7237ec57506411b662d68e168653079c19446bf8c0617f2359c2bd19211abe207840d08ee0da424e46a98aea1352267c5bd099d1a4e0bf84db0b9e0cda332c093012a0c8a305c60b1c26199233dc58b094a1602337c21d04c1199633285b50b661bf4163872a8ccb19943a185b70e020b1c39846658cde19942d885b71c221d1a337c09501220a8e11d82a28ccb1bf42d78e110e0518ae16c83048c2708e42aa460b9c261c242db86f5058a1b6a304c2371c4d170e016801b049514ce01683390662335c19e847d030514b617982648a57087413245058a7e16b42b345019c96169227ec5cf0611138e14d866e89ab3b8430544b98a121d12219c059028110be29e858087e3249c4e2812d10a10f1e5518a6b152637e453d43af87120e1c4524329823e1352193c3e3126103d607a8de8856b11dc26d42ad8ba20dac153c549006509261128cc4847b03ec6e442078b5e152c1ff85a28217042c103881b0472208a103c235046e20c2085c805102a08ec403406b850e0aca02fc57504ad005e35f8207002e0f0c06e80cb08ce01ac7698ba2802f08f4103806b0d7e0ab408583c300da092401c8161002e105402f8eb9176e2bb41e3867c80bf005c1e1805f086610bc517405f87860374065846707860f14153816101de01ac036805f145e2edc21a84270bee2f5404b84451a46186431681cb039a2f1c2fc8bd6802f0f0c0b080ef007201ac06e80cb00da009400b8461145e2edc5ec83a70aa215845d5826d042a353c30d86270c26084411f8d9715d90aa627a81c2849301a435f806b040e3bc4547423d840e1afc15683c301ba032c11e83c508ce14ca11ec2071da601ac03486bf055a042c1e180dd0196017c11e8a7f05522a2454784610a02105420f8a5f151a00fc22283650cfa189434683f1098619ec6578a7c847b3b4c035812300da00e47788a2f17b22edc75d8bab04da2e8c76080ef1a9e186430d862719fa01ac0368bb7042a095c1d7821115da138c5c98093020e1822108c1930d5d081e35f8211055a042c1e1820704920f1411e82a7007214a428f852d0a5e145403580dd019617dc2e18b4f173e2f3457480ef02c207346ad84fc854f01ac5ab8a28847b0f1401c851f0a5e0f0c06d80d900da01ac11e80c1054e05840e381cb039a2f6c5e68b9517922ee475d832706b22eb41768b7e854f030403580d900da00845cf8b99174e2e9428085df1d76074c0ec8ae1172e2e245ce826f064e06040c582b4847b0f1401c851f0a5e01ac1e1806d00be0a9c5cf8b99174e2e94280844b15c20244074826f0c5e18b431386130c3201f475d8b97042a0a84357812704790a9e1e2851f078601b4035805f01de0584153832909722f345d98ae90896138c5c68d230126337a25cc06b00da017c280841f15c62bbc575844b012e1412194c0cb00d6009400b8d5909722ba2153c16101de00e428a806b00da064c1018db30ca60a6430e807d0c5609bc1388ba88493081c28f852f00d601a435f8211055a042c1e18a0914fe2a4412482a709da14ac354832914bd14ae225806b00d2032c00b85011ab2138c5448415084a29f41b08a8d020e063426283f10d2605c2194c06b00d21afc10382ad0a5e147c5488249089629fc085803f01d6064c034806b00be18bc31386af01462a0414c862a854f17cc15342a981b601ac0348023012a02440498a8514be29f41548329051d081e35f820700d601a476f82ad145e14ac75d8a808a5701ac35f8069040e042c0368a8304d61acc25986d8840f0f0c15686bf145e01ac108810b024600e45ec820717463b0435f806b00da3b0c5db42078bbe01ac0368bb716ae009400b8ebb175609b410a80f1040e157c1d3858f082a10d42b78aed04ae199432e420781e201ac0368bb704da036406582070a56062c15a8aec945f01ac29983c51795288e278849c8dc3068405d46bf842234e435f46c388da122235fc3c302161afc361815d00d22b0476e8aa28d873c0436146bf8216056c36186bf0a2a1b8235fc10b02b61afc25d810b02b61b0a373c21516c11aee25b83168d5b135c0c144ed8a5213b2291c1c90a451aae122856a8d53024c048809501b6036403480210046)))) (q (q (ReplayFast.packedGroup 6 0x1a3431248778a2217ea3cfc4f90c011d6630988fb13ee2cc4499461382de184c3cf802512a6184c3cf8025120224dc4618e208c271e7c30989ad058e240a309c79f0a721d64469861310ed1d66598875891bf059c0de48db80b2362a46ac12b0fab2a0c173455786f6155a3d4c2370f111e7e25e816f004a23543ea879f058e1d8c3d3479f896e0b1c3cf87630f423a743d4479f91de1e7c3b588da8fab235425e816f004a237c3ea894505a239ec4a848df93ca12dc47489ff11bd279611d88d785ca16fc2aa48d5896e12f401289e513d60b1c46b88cf1d3a23524ffc8dd1d3a239207dc0fb038527ae3b187b293cb244448d89191d3a244a4cec46d167212224cac23b05c9254625b899c8f771d8c3dd48f98c061c3e0ff851909f21c3c2ff48e781f60232450c3890d85227e1c48e9a90f7014c09f48758256123a3b5c2d11cf51d7e07084608eb30b1c48b4741932a2da233dc53d0cf51cfe236829f19251cf616488dc877711fc1dd83788e030b1c16288988d571164207469988fe174227dc01d005a04fa238c343155d116e1648874881b015c0e0437f87de133414fc4f916d10096012816f053e0cde1878cc2853f162c14f83370b72239c162889e866f16e416382c910f50a7e14f88e9058a228214fc2c7059221f20b7c34f0d7d049609288e3059221da092c2c7058a226a05ec4590819009606d810d004a0cdc05e88ff058e26a205ec29f08da1b0c245812302560494097845b0d3211c43d5846d06f602f40c583190f823a343558c8f06fe324c04984f909f605bc32487011d1e17942fd47018ed62e22355c9eb0a7a163457540bd859e0b4405e8b8d12991a661bd846d0e7e062c18c89e70ec21d7c482870106fe324c0b381d3017a05bc16782e51686192222dc29f121211c45bb429f8e7e116c14f45698a7a15a2238c33d16f6059c72784f9151902f619e80bc866f009419b873f125a24ac499847112690cde5458025066d11c6236846f8706122219bc3370d561cf44e9895113fe1d643ad88ff13ca0e0c244848f0a36145c20c846f08e204bc0e683ed09fe2e2434c473d831623e4236831909161b0c092812f07060dfc4a587410e7a23dc4ef8c93191e13ec0b786491713183c1198e2091f323e41638996968708cc30743378e7e0a7e4f988fb13e227844fb83ef083602844a782d10a3607c471082e7053e048c2678167037102f65dc8cbf066e15ac00e85f101792a2e012873f067a2dec0b38701151a265627c85168e03279c53289fb191e281205ec1bd038203dc05e46ab93ce27645028383172d116e19e89f113ee27841f78b7b077f2e2c5bc433193120e0c4ca42218baa39ba012c02501b7142438040258b6600941cb86ab17120cf427a873f177e2b8404c80ad01b62de4198856b045e08841228bbd02ce05dc011835101ca116c21b83eb077e29ce44482c912390efe1df8b4286630cf42e6854306622e8c2fc8a72804b0094086c91d058e2362012c10d09ea009425c8b8f06f62a2a5c7c33d177216cc5c9856a804b05fc012837b021a2a2c36189349517122436185c111822e3c47f410d8e7e2d0a012c17f0b6613d4012810c877f38247108950821b05fc5df85b3021a15942b68543048904360bf8bbf02ee0cf427a85b30b2e04341228bbd00620b7c10e835115c22a2c05683bf1c99297e27a85b30166297a5dfc4f50b66007c059839f15c12ef66a1824505be0cc25dcc5cd0a860cda5a1c99f117a0b0c47d4a6593f611b44f942898132027c06480d71cd103765d08330819703fc5a14025819603740128467086d036e53280db05122e8a355c031003e1504355473f896e1cfa5dbc40f176b11645b4473f8e7e24ec5d9c7bd0ec624725d6c33d173e0ccc5d5c1df03792ea61998335013a2e825b9c09b013a0cd239fc73f07420e541cd833d09e62e9423a8b731746032c06c88bb041e126c0e14ba58192034c1078dce97470cf45d0803302f60cda5cbcb9713f52e8616f82e100652b8e10781be8e7f13cc23a849d026e048c25a8b73096e0cf42ea82e7059e174419b809b0e7e2b8a555ccb9081e2aac2584b9f837a070407b820e95c32b8421f4b9d887e03e4233424985b20d3c124830c973717942fe4b9986d210325b9c5d516e52e5e4f38b9587de10625c9c22f197e0b3c1724ae389e6172c2a1854115c612725c7c23505c92e360b38c8e95d72bac2b44b8b82ce09cc2674b898baa16cc64a4b7d995a09125bdc2d9069e0cca5bcc2d9069e0cc25bbc95911962dd611a8e2096e70b7c2a185d096e30a841754b6f86d210425b4c6030bf52d860fc819696bf08ec11c8876964723fc591895096bb08ec11c887e849309241984337866e0ccc15f829096af31441378ab296ab17341984b5380b60e9a0b1c1ff02c5230e11a88c2969f139423b8b4b80ba016424e4b498ba60b642e84a6594ca0a425a2c2d9067121be11d823910dd2d0e27a8cd496730e241c389be966f04ac2454a658a862992599c38909112cc611d8e6a965b17142c04b2986a617fa3b6c56d0ace0e7c3b64b2792aa2c8c4824b2583fa07dc3db4b2384763882349c4e9067a1a4a590c05501752c761688aea961f07f41ae4b03825a2822577c0a105712bb61bb854e95d708bc1724ae9869e17fa504ca090919115e1b7845708192b9e22884668ffb) (q (ReplayFast.packedGroup 6 0x226c0fb88129bf31e543c681fd0ee12d8e53d826f16c52eee6fc8bba9dab04740c04ed381fa304244ec88110de2272768c609114d3b3e00e803107513b362d984f107362f92763c2d31cf53b0e04c809d1af9325e2db8c969d83027c04e8eb29d7b092c1584ebb9a3e323275cc5b305120e5c5f24d6b813a026c1a78b449abf063c101474b813a026c6b546a38d46357c3a54ead8a8a16023b6c5b30ed93aa6018802f05c53a862d985649c2b14f470a43b189e20e6c1d88bd29b4f16dc15d4d3f813a027c6d64a618b6a0e845304b5f8a8609045e949378a1217ea34ecd3f0d390536082814c91a7221c49b823711a5240602e8da70751230e5af88c312013a362ea85d30b3139be21280f908a2118a10ac21504ad39a600982569caf35840414e4b884e0eaa700c42d1c0138de0ea8a129c4f04b442a49f390ce04b44f94e2590be04ac4194e238a8a169270dc5d7067e376270bc2391cd5385668e85889c232a0c0194e038ba2162461accd7186937ee1418cb29b3f00746cf49eb93d632126fbc599190930d616082fd04c11f4e3e982c90f292f5e2da85668cf719ec5b448bb97ae00ca21ac5130bfd06ce2ea81b3086a16d445d4571986a15c45534c3584de09c461a45dd8bba0c5a6f8c06101e2031a6f4c4a31d55008e01880290046007419e80dc9bc708746ff4de18bae13942fb4ddf8be217d415b4dd780aa388a6ddc3890aa536d66eb8db51b753776279849c9baf064c6dd46a9889a1aa26e7c0e9010136ee580818d15e936d60c88bdc9b672d4456f818f168136660c9819117c5365e4638889047621fa6cac235046e24f26c5c26f1621359601d8d649b1309bc3314d8799ae098a6c1c0370145360654181389af339741474d758986060a6b8ce5d198d3596138807c9ab30d9422283b49aa700dc03f4d4f819a03842314b9988a22e626a1c1811a5b006c6964af3812a024c5794669959619a45674d2d805e0e9a555c031005e2aaa695c0fd1bad348e027824b048a16d42b24607867e16c43034d1d844a0af41304d13973e07740de4cb7809a32da687c04d027d3436006801319c902f61b480bc99f3113c28b4c658b5a3192679c4e5097133a622c840a99bf01745df4cdd884a38925c5c509171511c628c84f908e20d72145c28b04fe00920dac1db013603fc68941b3836a06ca66ac4ab1cb933160d28182997f01846a943cd8afa0f32657c1d71425324604e82bd01c93236222836507650a4e08381c702e108b6149828f045a168a644c1170d592dfe1f180fd0a3e2dfa63bc0f908a2109405d801f0815319629f85a4856b139415a4c6381e20202630c5450da1317619e833298b304b473e4c5785a60c7a621c3c51909310623e8509096130de0ae815b154530a62e6830898470cec70a4b558da20a1c5aa4211807e084250dc15b1435280e05b8a0294c716dc5314bd38b66386a035c33b00d5010607680408e5703ac395495389d2254a299c5b517a50b7e16f85329843018c686443b839637c221cc43b0be210e212cc5751cb2347412c46638cc6187c03e800504ad30760498cf2982301340444c0d825a32d2603c05b0749300e236812909152ffe028808a97e3015c02d81b897d71acc2c44ae3813602645714be58132027c21f4437875a374421b4bdf82aa0c225edc447098a3ba25ebcb8914ed27f604d80990192034c4fe4bd58b9e0c1a283c4e91402137c28381e701c92eb65d084f3175a00ca5e9c5430482159a533c0cf14cd2f460ed8cd8975300cc0bd8ba8979f09d41914b2b96562a7476d8a70979b0e5423c849c979709cc6d54bc98bd2070a589cb13186d2b8e06480d315c52efe04f8bbe92a705f44a9475f819a1d7a5e3c1e3022e05625e2c1e519b12f0e0168e02977f0da40194bbd857e0a5a5dcc3750815193616082628693041c6dd864d069105d60ba81bd03ba04820bcc17909b52eb609a817b17592e8e5c485d0972f00e403f4b4396862a941378c30972708d46994b8985b62e225c7c0571b012e3625185d0971711f45004b8985ba00ca5bfc45508c12aee55d826f18ad2dde0328ce894cb29945cf4b4384e209ac5544b39956e2cc61378c54964f120416e85d0964702dc7424aeb8b9e0c12555c2e306d52a2e02d813e8c0f13bc3034a838226361a532c1e10379280e27a8de2940313a426c49ff88fe0de24fec20f037107be0ab81ee93d7177c63549ad918a09445014953890a136a4a8c1570961251629f86d18b621b42400c4ef1af1108e21185f68b3f09cc1f5859e8c2705745bf45bf869e371a2abc389070e2702086c389070e26e2012c10d004a155c3098a008aaf0094086861313621d8c40041458d562aaa086c5bf021a184c48285570289240e2e882a78a8e0a9a47fc391093916fe08686131275155e23a84f30476155a086c14509e6184c2df810c8f5713e42fd45bf88ea155c11d88eb0ec61eaa2abc2eb05ca048c2df855709391e7e163891c8eb301746ca424988fe38ba0a2c1450c2600944fa80250c2624f406d89fd02c739e4400414581b6051430989fb14ca058c309833d12762c9c5bd81670f3e132a0b1c1450c260d3c593893a828b1d6406d8613028a236447f8e790f5505163ac82c7028a184c48e8e790fad051630980db067a24d44d4890304921fec0a2812b02c5240e591893491d3) (ReplayFast.packedGroup 6 0x97c0848065158a0b0456981d5057a2b3c04a826484bf046c563811f005e006c0108027005a2864130826304be2e8a322c021004e0034073864501c91406032815109f2046c563811f0961073e2ba8ee102e71a2468683b88237046c5668065158a073c049815115ae15d4226817302121b9c6108a5d05de3074569417382a22b5c08d8acd0aea019456281030042009c00685010cba039c0b980e515b60bbc22a845115a62b7456c8d850d4519760a88ad7089a046c566857500ca2b140e7809300c618d431b8ce70d163b843c5450182a22b5c226811b159a15d40328ac5039e024c08182ed1a1605ce0a88ad700ca2b140818021004e003407380e515b611542288add0cba2b6208dc10902e63284016811b0a0132860a88c33889a2b5a0b9c02d02e60b04771826082e704242b78ad315be15ec0b98c2182a22b5c226850180ca2b1404981cf0206342a0b9c15115ae11340328ac5039e024c0318103005e00b4176810904c23474317863701c62b3c323868b063605cc261850108262b641b283b8983b0afc567810904de2e0a54bc57d15bd1cc65698e3f159d05460a88d7f15a105460a8845315b5054600d8f0b15b6054454b8a5c82a32b6c0178f0b09020f040328ac50206129456e81d702a21904398815f159239246a84731821215bc0328ac5143236245668f09023a2b1c2278c1c84cb040c0168d0b02370bb4132406580ca2b345688119023600b417d833904c901967708109094e2b7422780648dcf04242ba86e71596328456d40658e62019408b8ac701261a1468f863519ce12a456b85750f173b1402f4731822e2b1c0e986628d4b34ac56d4663894e2b72322c45515b50a4614b8eb505210ce650c85d104bf15ec56f423d8bf62a342f385e9038606020a9c15f0392040c0018e3b1dfe3502041c26f18c5001e3338cfd0d1618641da80070105003656d8adf001a29741f280cd011900360a98ad303be07a40f28ac9158a38ec00682058c82052a006c15315a607b456e81e503be2b24077844f158e024c0068acd00ca071406341538d4a08f456281dd159203bc56f800d159a071407080cd04de0d6c0a982050a2a0f8423341538d4a08f456281dd159203bc0f18ac7012607ac56e800d159a01940e2864f0caa18b4331844b0ade054c56b423d95be0384066823d02be0f846a88ac8847b0034566826f001a2b340e280f11aad08a672e8296844f107c2314153888e2b640a7c3cf0759042607980f1159208f452e407981e23592006c00d01be28646f48ad0801b01e400640d98afa098a006cac514ba1a9406c8ac903c22b740ed8ac7001a113c0788108801b2b240ef8ad303b62b1c0068227044a2b3c19c831b0f15036652e815f1e32036401d8d17159503660af800d045203bc0e280d900fa002473040d98d4a018400681c501de3412006c07914ba1a940064079819a372456f400d81be29740068e5b1dad003656f8a5d00c2071406f856f0afa2b5c226800d158a07a40f181dd15a62b1c564809301de30cc3178ad50cd601e41308d1d04262b3c162827880f303640698a1904be3bdc18081531c662b2a006cadf0afa2b5c2268a5d001a297406f8261043a3b5a006cad70ade0714176814f0c8a1a2c1db83b900f200340088c208d4b1cc43528ac88e63037c50c815f158a2b443988acd1bd30bec6f447319e32057c56284a915ae03bc0e2806103c62b1c04986850cc2347c78d8731077201ec7344f1b8aea3bba352c1dd0d4a2b1278cc44d1e2f113c56b84a515b93bbe2548ad68d4b057c5648adf01c2033456d83e11aa108a61768d1d159e025406f8261043a2b2c114801d04ce033435280891dde2b6c1f285808d4b29743528adf089a15f456b4d1795be297407780df043a3ac472d8ad70ade11346198e3515a918c668e8095159d04260848093038a037c318423d847a2b7a12dc1d500c60bbc68b86851a161984007825a9a2f00240058d1699cb025410d86e719ca2b2c137863314b93c56158829b04e221c2789c35b0c5a193c31a867905da0bec1a38d7b158a0c64563815f184223440818efe839707240e58f11958a0c0c5694f0f82be3c360ac8ac49a7b0a6c6c28d3c8377075c0e981cd158a2b1c0dd8ac89e170f3c56d4f098afe1742783c00f04ad3c161ea857d1c5a0f02781c51f15b53c0618c8eff8316060277ec1cb0c593be604a86849def09b456882fb159938ce1b58e329deb01b450c8d6500fa2b2c01a821d007a00cc1b58ad49de32b4417d8ac49ddf286411482271a513bb617d8ad09dcf19bc5654ee385ee2b425c1c095170532866508ade9dc309ac1378adf159629746508ada9733107c5cc4edf883e2b5276ec4d719713b6e0ec81d115ba135c5634ed9958a12bc56e4ed784e22b2a741c57506c211341dc4325864a0cfc6634db59b6a3a0a694c4a10ba123460778d28903f267c426812d1239206e5c483068f431e84468881f0256206a468c127025223423d0c7a10ee604b43cd417989d205e269dc5d51a75392e00f83c0987f015c2ea85d7187d362e02d8140987f0da47254a218ba60c5c5104c0f8f121e44096877097770c5c1834a0f8ba60c5c5074b11987e31541368ab694d7362c53543c796c6303c1e3826f17762c42607cc0f154537e64058df8913708bc035480b913607fc0fc880a9137))) (q (ReplayFast.packedGroup 6 0x1bc56281c9028d04260378ac50d4a2ddc52e402180de2b1403680e70d4a297404a809301862b3c563861719d9002e0a486a514ba002c138826f02a62b2c10e8acc801701b407386a514ba01840378ac515a6075400586850cc234440108acd05de05cc0078ea2804305243528a5d004200ec565821d00da033c1304021829201bc5628ad303aa1a9452e806100da039c0058021001a34147878108829f1a9452e803d02a1002e0a48ad300de2b1403680cf012a00040058acf029e2b2c10f815302a2186467e81730cde2b320b9c2ef04a9054e03680cf0d4a297413782611599054603680e70d4a2974010800d00fa39241f2414f829201bc5628ad30d4a2974138814f159a0bbc36e414f8c620526569814f01262b1c00482ed00de2b140ea806d0d4a2974010800d1c922b240af835b029234dc321818b0cf20d1a0a7c2ed00de2b140ea806d01ce1a9452e80610c5a1a143278d1100de2b140ea806d01ce1a9452e8061004200347248ac91a020d6c21d8ac71e022342084cac91c9201b2037ceef00de2b3433186a514ba09bc036844b021207340a3ce491591042603680e70aea05ca037c021001a3bb40ac406d95b6054c56b845300de1a9452e806d159a09bc084800d039e072c71f8acf02a215bc64d8ad5007a053c348861d0cc201f40a38ce2829f06ec0a98ad708a605442b783c106be053c56c800d00de073c0e58e3f159e167478c8d5b07e505460a78ad902a62b5c229800d00de06ec0e781cb1c7e2b3c2ce806d159a086c78c86a514ba09bc0108d1b0cbe19ac347827d0632118c20a83f5098605ac0a841cf829e2b6404b815315ae114c78c806f00da2b343528a5d04de042400681d91706073c39841d980da2b34084814f15b2025c3528a5d00c23c6431b869502a62b5c229826f037615bc64d83c115aa0d7c01e84a91a0a2b140af86111591073e78c806d159a1a9452e826f021200840068d0705da110a0e5cad303aa076476c41bb82a6019456b414f82a62b5c0a7856f00da054c56b81bb15a63c64566810904b62b1425786008377054c56b84531e3201bc0368acd0212003471f8acf15be0f441d6856f19ca12a42528ac503ae2b720a9c1bb004200340e582ed1e1a054c00681d703922b745648f03041d051e1768021001a051c78641cb95b61a9452e810900da2b34137857509aa0f1456a8adf04b22b6422883d8837711142258ad915ba2b6c22a86a514ba06ec1e183c51e063b7c23041bb80da2b343528a5d04de0424354415380da2b34084844d039d01b656d806d07c22b7a036cadf143201b456b857d1ba20dcc34c852d15a101b603682bd159e02541608ad302121a9452e8061089a054c0dd8ad917320da420f8c990b3631941d38edb00ba18d45658d4d04f506ee03682bd159e16740a982c115a6038c08486a514ba072c0dd8acb0cd20ce41ad8d6d1591072e3528a5d04e22b2c0ddc21d1c69054e3528a5d15aa0f140dd806d057a2b3c0a9852b1e2a2b2a0a9c6a514ba01b415e8acf05822b4c071815315922b442ef852f092611820ddc06d089a0af4567809505822b4c07181090d4a29742b7857b04ba072c56c83d915aa00f41b083c5037637f20e5cacf012a1a9452e83eb0b3a0d942d581bb115a0f1456a8e3515960ac414d887c837715bc22681090d4a29740308021001a28641388acb15a238d456a83c5076a347c132868503aa2b12036c06d02121a9452e8061001a2b6c68a8ad9012e072c56b81bb088a0d941388acb15a2396c681866f05f615bc5698ac503aa3baa0e5cadb00da003422980e500562b7c2be83d11ba106ee56d806d0d4a297400681bb15ba115464880e5159e16740e583c306722b2c72d8ec10ddd072e22a8f0308cd06ee56d8021001a06ec1e181cb06ca111404b81090d4a297403086851a3e0ee408480970d4a297403086370d2a381c30c8021001a15bc72d8acb1aca184456485011e1d184629785b908be10541f941bb888a025c08486a514ba06ec3088cbf0ade00ec72d8aca8397072c0eb8f0c88870bbc78643d987b2089a1f2cf0f15910f3611f865b0c4102260448e2d1c950d1e1a3818086370f9407e808c837706ec0e5c1d703b23c420a9c273012a14040e580ef05da01b40308021001a054c1388ad115be2b2c17d8f13043a2b14221831b0c8a01fc31f8ad500ba0f32322c44300da008401a803d15aa0f365df83cd15b2111456b431b86b6186418d8675068f0c641a3463f878a3c5a18dc021001a186430f86750caa35ec4688eff158d054e28081cb05da0424010800d1dc62b4c1ad831b0c7e2b4417d82f3158a3bd40a98e6086372b4c567809b158e2d1418d86de8c7f1404176810900420c6416c83470cee187477a450182be3bc21fbc53f0ad50ce601d81090d520204566861900da34bc006827b0d522b3c6488acc84cb056417a8b8c84bf16c415d415199b22b1a08dc1cd1ca901961e88ade8043054456b844d02a22b5c12f8acd0aea140456e811b0c8a01945628021004e3b840b981c9159218fc56d411b84be2b340a88ad700ca2b1408d81090aea096c56982bf159e3b8468d8adb0cce1a2c72c8e8315b2326456a411b8212046c563850115ba135c56c84c304be2b340a88ad700ca2b142ba825b07ee2b4c2ce82bf159d097e12f811b158e047c08e833884bf) (q (ReplayFast.packedGroup 6 0x30344cd41f583ea1cc419d833f12be211c3c9819883eb07d4377833f0a422af43eb46ef86760cfc0fa8521096e25740b4819918ae0d0c35f4521908a21320fac199067e39e43778e7683331cc419f8199096e07d44898915107a209a0fac199096e1cc40fa82c90a411b860b482d68a4322144418c030f1107d619f8836830f061c0c28a85023e00bc07083c1096106663ea833f033207d441941998faa13e42f4893b0bfe0d0c19f8833161e24720b2c165033229ca0fdc1e7030907d648e893b037707f428c419982ca0a640cc8ca303761cc44d4816905a617a4745831e833306640b2833b196a0b2444941998376049c39881650ff60cec3e581690faa06643ff416583ea05940dd81fb196a04b409384b70f9d07ee0fa8165196a06ec0b287d5025a049c25b87ef106206ea0fac16503761f5419f833b0be60a640fa8831096e1b844bb41f58f86258438d871d0a42258c1f2851b03ea07ec67c8ce08a43148425b837b091e25720b2c1bb0e62059425b887c82cb06ec0b282c90f8d197632e820b17ba177c5f147c78f12300c25b888282cb06ec398833b02ca257c48a87938fa21e060938cb482cb06ec398833b0ef21e040fb812702ca1f1c11c82ea82cb1e4c0b287c7996a223a3c9c4bd0be6273429084b706f6123c4e1416580f605923c0c7d5067e1cc40dd877904161fd43c981fd0f021fdc2c584b7027a05cc5a8478186763b943e34779859222120ddc7d5067e0cec2f98779107e20bc433878110263b944328521096e0dec42d81bb091d1de619d833f0ef21d0445648378592201a3bcc837104e213416988270ef239ec422c4b7108923fe1b388df90ee0f023a2c3eb1be519760c3811f005e19740c28a8501c2079c4a881e50e8a0f0246bcd991612063457e45778b1a15da468c53d028d06666998323045e09cc15880a103311f0e41b890b024e1f0a456c2c9103120b673182b0828300bc00f8140903705a42cd40d581aa2e2467f881a8fe703a4739417382e61fb409687b48fab20b425984bb0e620cec3ea88ad0fe604b4398833b116232d44be48b382ca01ec46048b1825a39da3f9c7f303ee049c4bc8cd313e122b6499893518061ef23eac4bb067e12cc398885f0faa218a416c731067e20b243ec915122620f660187ac905b12cc25d89a9133e1f5673b87bb8f763894094812712651eee3f98785025a1ef23d5c34506b91e2e18b8bdc85af0d1416b46e18dc21f523bbcb51186e2e9a3a2c5ef1e120c32398c5e9126d1bbe09687788dcf39d45a346e18dc220f409587768dc304b409387c48dbf3a642e4c4a71bca1d12114c5c90b9e08a236ec2fd0bf91a961ce84de8cbb04740c3463f838e1972280c5450a011006200863e8d4702546f8452783c2149a34fc4451dd11a560ee8d268d1313c447f46798a8a160a33bc0e91aa519d601b8dce8cdf114466e4293831a0a4a134c1ad04d109f61f18ed2833f067c13e466b8b5a3702334c09115e506260f181888a0f03e47004349867a2ea216fc47d0a0d089611282de83a307441a446678a1e2ca21b8c36706e21272331c0f70dc1197e02c8cd08cbb03ac6af465b853a360a322c05706d2109c1d3422788a2089a133c2c104cd16762ce89390f76246a2dec4890b7a154a31fc63f0049190e27384b88c7f16dc64a46378f56145a318cc2f0bbe306a265c1690995185e09188de8c2317546f5459d897624fa2cdc12d032d152627385b307fa0e4c21f452d860a0562203c507080e03940bcc50b02f114066f985ab0b621aca271c5450a920a5a26ac49b06e512be02d8dca8927016c24d8cc1027d110e18383090582361a21dcc0b1762057c55444018b5e32521fbc3430c010fd62d683f687cb08e446b43d98a1211f420043d18392080a1d7c127025621121cec181030e079c26c432986520ce4459437380b62a3c1d4434781420a74589433991620ca41c188aa86530ebc45842ef88a2102a15ec4471c890836030826f1a09034e06480d3041909f608881db030509a607b825d80a602ea103c031040e0a5212dc32d06510966027808a84ab16c4143833b0571086e1ce8a22840b07dc1ae41d9867e06f20e7c547077a16020e5c02f003e04e20ddc129025620ba0b9c17310b2049c4974173825204ac416415397822dac0ae8ab282a3079c66c414f8a8a14fc2c741498a961a620a3c5b50ad50426019847b07223772080c33d0bae3762037c5b7164501b609e8b2a80cb0444662402181e61a12006c5e71791002e02b8bbe800701b40058e490005002e3528a5d04de0084566400380161a94036810108922b64564844d15ae01bc5628a5d001a2b3400186190c7633f403283ad0ade3c1c0a5400395920034566806f158a1a9452e815f00da04040a3800b089a2b5c073807d029e000c56a8c9b0ade08146c4400d828e01b40678ee700de2b143528a5d02be051c03680e7019e00346b286190c4234bc3398149159e138c0848ad28293051c005844d15ae2a5c134402180161a9452e80211dad051e00582ed028e2b340378ac500da1a9452e8e490d3e2b220a3c2ed018a01bc562806d01ce1a9452e802115963924564815f19d63592010c06d019e2b7c7588c3280170084566800b15a20bdc1874109842e34f2010c06f158a01b43528a5d0042057c0a340219dc2002c010810900da) (ReplayFast.packedGroup 6 0xe062e98c9706ff20a41f2880c86ef263449388510fbe07dc40d432584e616bc2d342cb92d624341f2888c851f0f9445742779396274c495846d166e1f920b6c5b7016e0ae20b5c2c911550436147810d137e26ec4528e6b0472247a086c28f091a05ac4e1810d06ed05ae246828f064a0e04266889f130e227c39c873b07de382c2dd827706fe2da40b5816d09f21324239841907160b2c3078ef8899b1234147899d139112361478325138a276c39f89cc870325bc4b5889f12d10c964e0828f064a270c4b4873b13921ce44e2898707de3a6c7058381071609dc2dd82cb091a323c26685c109f20fdc18f448d82d605b467b43779d362742192c28f064a0ddc1c48e9b13bd0dde4ed89cd07de11b46478c9302ce05a427c88511c62275473b851b0836048c0f880a103710c964b7889f12d50a3e2a983f1064a0e8c147838909190a3e147832502ce273414f8e4e864b14044e089cb13ba0e2477d86c3139d0a3e14785c70b56180c304832516d237cc4618eb3108a16c466a8cc6864b154c1f8828f064a11ac5998376864b25ac19289688a03166475686790a4a14022d5c9c10b56272a304c4d30bf516ae147846b16662772147c28f0aa726ec45283e5123d0a3e14783f1938a229c1f28920851f0a3c1f883890746123625d845f13d50fc64b583778fbe3b1c493428f851e17b42f385f106ee15146f985fd0a4a380a1bbc9c1051e272c2c783a313ba0e2460083f107120c940b48efb06ed0fc677d89ce86ef214c277845f19090a3e14783eb0a4a154c5da840b06ee12341f889b9136e11b429ac29f099112362e985d10b1230d435f43f18c060fc429a88ef058e261a1f8c3f1115a27321f8c3f1071211b430187930ba616c42fb833f09190fc6236860307e223cc163898c87e3174c2d885f7067e0fc4245455393820a3c29285530b323ab22a9c8bb139622844ee432587123bec4b6428f851e3acc19286030a6a154c4dc89b711da26f436189bb0c120ca22a9ceb30c0614d445d8eb30aa622844778ed1138d154e4e2892708da2cdc3ef45358ba616c4447448d9df624a4429812d09190c9614789c113ba272c1c485ab0a6a154a147c28f0d7e270414783251072230e5cd8df2907327744e583890f273bec2ac88f5047624a2192c9c113ba272c2d885a30a6a36ea147c27306860c9414785d31ae216c46f988391372259c3c9891e907320e44e688c3138520e641c88c312d21e4c49048c387123bec4b68dab125120e64b58793124d0a3e41c82bf051e153411585a30bd6174241cc165107122c61c48efa907316c445885b10bee17e42d18df3029e20e445dc9cd138622b645689ce90730e8c2ab8838864b0afc19285eb0b6235e2456c10d1df520e66438c83098a3002192c2bf045a0d0c1398285115a174c30185f7064a20e46d58828916317142d148ad868609cc4958dab12e1223e0b285f6910b0cf476545579396155c4ee487f8ba221f600b8d7290c3389c4e545038a0638c242dc509155d21662d885f68d27005c3498e0d05060f52424cbd1038521162a285b117d616aa41fc361071920f61358a0c906f0f14615472789ca387a00bc01705921c9a378c33d167d1b962da8e1a802f005c37284bd0de1204e0de87030371202619f80b71b4d0306060807e8e6b126c54547278e4e12f439a47ed8a8a1622206c05b08191f5670c85cd0da11f265608c4319151f1e4ed8e5f11e51f16731862a85530aa427a85f308811f0e46188d28f7f1efc0c8818f16991efe001818d160d1e4e0b483228f170a6c585478982ca0aea044c08904b11e06048809715f1134e269845917711dc623d849c89070d8424146998d3222ea241c067089a34821eac485090600ca044c3d501121dc21eac04f194e033c72d821d07aa092a3b8c04f194e033c72d83df043a15fc691473190fe0b1c45144338866362c2b5471b80aa092a377c49b02791b9e2d8854d050a169233ac0810cea00e4001442f86760a1c6be43d58b1a10ba044c3d51e0a15f40188089019e098a32ec0cd01c2119a290c5d71b7910d60e681d7174d01a6034804d1c2107d60f4815880fb00e4077816100f9059619f87d503ea14840b288670ec61e120ccc37b0d8505963ea852103320cec0b2897f196a049c3ff41658e6214840cc833b02ca10d40cc88b102c910d6606897c82cb07d40fe87d5067e14840cc8165067617bc32e843504161f2c18b8127168e0b9c3e5889308ea0b3c1688941088632dc54e807b096a25c221ac52103ea1cc421a86e18592230221ac1f502d207f43ea833f0e62148419d85e906ba0d0c21a818504161e2a32ec1f50a420b2445e452183ea06643ea8731067e0cec25b85210dce1c6c377877103fa12f43e286e102d219743df4771825a07f4105813d168e04b40fe8e748ddf07f409386ee8dc322c437087c48e370cec19f819903ea12dc16488090ee23b1c40746e783ea148439887d5067e12dc0cc871b10b2082c09e877f03fe04ac373471b867612dc0cc87310e3625d43c087ec8e3714840fa87d5067e066409681fd096e1bbe105813d0dcd148639887d5067e0cec25b81f5033214844bd8861181a27ba290c4b70a4220fc4bb812d041604f43e481f70dcd1486290885b146e39da290cc0d196a049c3f741f583321f5419f833b03ea258442489af096e))))) (q (q (q (ReplayFast.packedGroup 6 0x307a00bc845002d1a966048baf02be2a9a0f7c0e50a260d5c0f745578d4a155a22bc5cb0a960e9c24e432588ae0c9243ecd9f06d6153a127c24f0bf91f063e087d68f9716942d3854b081512b624084ad1a6217fa3e0c7cb068a1f02103c87d040e00ca410c1ff104112e673284b88b83139425a85c0904307dc41048e391c623b40ff886691db1f5c471884c906f2a8441b8c24913f277c4e083ef13a51ffe1d685a28fb71ffc3c247778eee227c53d42058fb608143ef473b95ce10fa357cb6f017a1cec35748dd953a237460a43798b9e0de2469c54b040f081c46746a58d4a27d41c1838713d11a961c2838713c1100e23c84e511a61a9420186ae91c707e40fb89ae8fff1ffc0fe87d691bb0f1460b422d87820eb4071822c91a700bc27284090d49233e1ff8dc2919b173c1e984b09037026404f80c901ae206a460c5af051221f245dc58f18fd0a9e1538588828b0514017841090c3218446548ad898a2afa455c427056e168454f47778eee05840af8b348b0b34a42c2447f94ee11fc01948a78a8a1d0a452c02f075122862298466913f30dc549489780ba0e9a447c05b075122361d1886490e303a40778b0090df00e401b800290cb31cc7798ab286f317341bc4861916a0fbc46048538c9a0c22136cc3d156609b4628476b870e16f21d8ca7d154502e6238876a802f0ec4766839b09e216cc5e68ae100aa005c5af80b901a203e4209846889731f6425c83fd02fa00ca428c09d01320ada427c5d50b6a2002425c09d01320ae2424c93115510a460678290908b0e6c39347fd83f2238a3f1c53d0e851e0e1f0859881f702344988e9f01f50ebe53783af0f9d16ee384838b00dd08de437889d046e2332289c5130b751dd659287748d271e0c3fe8a2f1355196e7438692892b03a432d43778f020dda08ac4950229149e07f85268f0315043f1468981261e0223cc4790d1106c60d88499027920e60308d04841b03c4106482f87061062203c47d080d0ce620a8338836703cc77e40f781ee06ca06ecb7301b9167e0b6859f14051e0e425878303fe21923bac775105d20a600f80b500b62b823f3c387070a1f9a39dc0e10e75132673384c89037119c21c42cb86a60d44165473f90e60b1c44b45319ac235621a4c1eb03d217fa192c73f08fa254c53c41bd867e05ec1a481c1196606f405585311d5e0c923b6c76d0565203607b82b68fbb14f43ee428f8bae0a3a285c47509ca136426f83550a163b52264c47d09911f9619f86108fc70e4c75047e19cc60aca09dca8302751f761cd8ea08fb314246f34115822a2a2a3e3c55d09991e4e06780e308c91dc62ea853f164d1db659082b68ed70e043a1456d84b22ffc2b6475588ea12c239fc47d02f108b611685a68e771c9c6a182b48e73129c18643558bae11dc2e8434d86aa03921a5c34b069a0392180c5cf060212c238dc16505711bc65e0815f15651b7e159871b056d15fe2e5857f09611b461a786f08d330e04266465f86762d5223fc47f0991190e19f8609816e13d40df42959cba0a522e3cdd50d4d14862d78520851f11d4264410d821a12dc14745c18a121b7a2ddc51101c916ae58c8c79082e31aa2a9c849038114d655583a682db0cfc0b64503978e344a280c1e517550a3e4ee828f1255005e00b877087ab005c1ea44cd802e1a62265c0170cbd035600b80d4880f005c20342a7802e0a9a264c0171205123600b8d148017005c005448b802e38ca23dc01719bd042600b810888e7005c5d14471802e1d5206ec01701b90d2600b834885bf005c16f43f1802e2eb21c5c017177d0e0600b8b8886ff005c5d04377802e1db2156c01705590c9600b8e96863f005c71f42cb802e393214fc0171c09039600b80e48067005c01941b5802e11ea0b5c167145104361f8810d036a05ac14f898b0596210c30187cd03f224443b58519128613e457442cb82d60a7c4c681b50c06174c0868401130a0e244888a45112905ae0b5829f036a0b2c1bf831f03fa11c218fc92507ca22a2165c7df11aa249a0b5c1b50ba60434301829f080205ac165831f01b60e2419286c310ea1f72192c9250ec61eba18fc2c711d90b2e0da85d3021a180c14f840102d60cf4165891f11aa1f62165c10d11620c7c19288d505950c9644f859c863f0a1c6308b7912921f843b589288597227c3f1429f897606d2102c3890fb106d64c9829f036a08144ec885503fa24ac430859b1cee059c32189d2853f0a7c102c1b51326371c1a18855040a1f920dac9931aba0b2c4ec810d01b6274c23681b48597357414fc3a308be0c9213ac87d0da106d6245812307020b1c47b410d821a14245b482cb021a277414f89930a0614244ec85fb0bd206d447b84e708fa0f6426c89df07d609d470541b593960ddc4a584e70972059c3008343063e1704244848b06f606d21c0ce2903e2146a0dac12306860d540da8b0f10a906d600b80b71c521c2450181b503810dde27382d702ce12e2192c5571bed0a7e14f8993021a27042ab89d908320fac5c5883110a90a7e281810c84ef0a5c15f85fc821b0fc413b810d05960a7c1928989058e23c2192c46d064a0ddc46e89e512210dde16388cf1dca21c2192c9270a6a0b4c1f586bf06861f1c1928daa853f174c3018c97053e248c606884e853f174c3018c9706ee0e04236829f0995) (ReplayFast.packedGroup 6 0x33406780c906fe0e041ac40a7814e314207fc7351d25029e07e8aa901f22c3401b80ff01ce0f5408b8c5303e63a4c053807f053b129c21d40a783e63134226811718a603f4554806101f22c3404880ff1816039c30c80a70c5a071c5f441f3822e06ce2528c52822f0f5407e8aa900c203e45868037012203fc60580e7089e0734402862f0c5a347c30e86270c9e045c74981b3107207cc5ad81930e560b0c10041f381fe302c0e680f9161a024407e8aa9089e039c1ea8c4b00c2201430e8d1f022e3a4c0d984af019228f402c84a9176212842918cad020600cc1b78c4f1bde0a6466d41b381fa03fc254843a822f2aa433b843b09520edc62640a78c36189c30c83d5189603f4554806101f22c3401b809101fe302c07381f3036618b462481c91762045c0538417189e135c6448189031612541968c46814f029c052829d0316394c62341f381ce03f407c8b0d01fe302c1ea8c4b03e6186c31380c9147a11342248c4d189e0dbc7528edd082a117433e83ad16b612ac33c85791506132a0f9c6210ce6186c313861d155201845a18c31042201046b382a116b6105c0c5818f059a313c5f481f302222014356844f18a512be0488aa900c218b4338862f0c4e00dc5a18c3111ca20e21eac0ff18160f540e681c918a60ffe2538bb087ab0f54626844d01fa2aa403080f9161a00dc04880ff1816039c06688050c5e187431383ff107201f421d839716b6055439a43ff87ae03f455480f9161a03fc60580c916622d0c2b0805d07fe00bc153859287ff0e9c25784150cfa2d6a1eac0fd155203e45868037012203fc60580e7019228f41b384a5095212846298bb10876113c0e688390a462d0c0818cad12d90e5e6058aa9087605846778b5a87271fbc0fe877c86ef289c2fb43058ba6180c20042918baa25aa139c1c104e62a4208fc80f1106049c3c840cb87020c12037ce9500de38a419f86090222047c04d80b70baa202448c83930a92280c753832f150e38e2037c06f0196047c0bec5d50a7e2a0a08fc11f0a7e298c69f8919124a00ca08fc39307fd032e42780cb067e13d405b81c100de34fc2ea853f1366047c6654179936a25641a2898280df16d448980b709ea0cfc2ea8eb91d5e01bc4b580cb08260e5c52f85270a660ddc1ea817d12a605e40e085f9041e044c1488e948a4f1c242b08808872f13d475c852712a626ca065c0b709ea16d4018802f003e1e041c985bb019616bc39d406f80de03fc1cb49b3923220221cbc06f14060e5c23347d582fe1f52474c35d03e20fea464c9b3059223222bac5e5067e02ac15d43b581de367215ec5610745048641a812d129d004e01b80e90025017e1b1841700270af447480a4800f172c2e68120800b11342ba800700be004c0028e5707690ede6db83b70aea312a46cc18f1635231e1238a3b118e365a0dac1370369231e4638d9516ba2362463c8c71b2a241a4e1c20b168d270609381f919a50d060d7834085eb173c43282f5096124661218241006521be437807e8d0b019c04b84450d0909ae1358b2e91cb03cc1508d6703ee0b3244ec1c3037e044468742378f8607fc11b889d123208d447249bf897a023404580cd003605624dec58b17ad1c0e02e80570575167e5588ab5098a2a5228ece9b1cd60dec117859e855f01543818dd7055e14724ddc0cf019a0d62211c22f1a651086210842293730b14164879c936f077c0f08aae85730a0415c48a5803622924d5cea7081526766b782ba931b3abc540498b819e36fa133c2670d7d261e2c78c1e92ff2d9c53883c516c925f6626844b18a51e362c585e08f0f1e1c163878c8f7f1efc5f087bf15f62cf24bdc64d0d7d0dde299803304860dda221c381088600ca4bbc5b504860e84556480d8b6a150c120856a8edb20343b649758ba6180c64b496f85ba29b24b6c05d0065159e2b2856700ba13324b5c4f51aed0e7e1c9839f070125a619d8b7a926b04b445e482591f604b4412473b8e76117a3d4c7a91269259e2518dae926b1e1c11c879a82d305a449a496385ba2f7a4afc15703c22f54258495d839611e2208cea70821252e09a887e929313cc09b840d1bb90ffe1ff8a02927f3974159493b85b20d3c61147a984761ea211bc551046d24e607e844080470a0c0114937803200ac1d48be4925f13c4467839107fe0a9421f462b869e18aa493c05107512496142816c92470ffc01947f19572336230bc453150116be1ee83e10e11169e0188a6887f732d430b8c56859716bc19d828704aa02d405788cf01320dfc06e82cb07f6169a3f4c34317951f9e0b283408fbf1fa43f883830fbd08163f38204919f152c4674173831605ca180c57d0601248619e8b7888870554221491f9a7e0fd43b8891a8f8b0cec1a787c516f1246e1d083950171154e279801b026e154a219ca83086511fe23f80330b9e0ef425841bd86fe13cc019849b0379244e19f8912909f0cfc42749138baa20022c6c58d0ad11fce2da82ba8d3b1a743f9490b8a7e242c2c4490d87d61b62485c5250db123b67538a0287d31f241f4810c8e6323b439844ad95d612b4186435786ae17f2481c357069923de6b782b68ff739c418647eb8ff60fbc3f548f5875a169a476c2c911d923ce4cb89b507de26a2478ccad1bb50c965c58509064923be72e827691db0b1447548459bf2)) (q (ReplayFast.packedGroup 6 0x2fa462a84a9020e31342618365150a06241da86850a2a347c1dc856f0b2e176c200845e820f12a46268021189e03cc1ed8aa901de01841e180cd00ca111c0e68097001e0ed431785150d1e1a7c20a845e81ff2aa4077801116b601840108c4f00ca111c0e68097098a0a4c32580c681e707a40108c4f00ca00445ad800f00c200e4077807f02361862066c01116b6062c0c98507161901966288c5300ca031605384551b3501c607580ef10922c32032c4a5189a0084627801116b60f0c2538c8d01fe2ec2010c021019a06ca010c0c5161a0194605801116b6064c62880711896011c0078021082a34ac5548e93027503360328c0b039a0314586801116b6314422880eb001e029c1e784a9010a2ec431e80cd0c4e14540798460818b03142128c50818b031462840ff9962286a062c065181600841e78e6e80cb029c0328b0d18a21144212852f08c902ee261841280cb0194050809100222d6c0078aa901d202ec25284a918a62ec408281d7089e33c205dcaa900e2312c0088b5b001e3134749886f0c321a0431d8db7018a25f450983fe80e302ec0388b0c810b00445ad800f0952021205dc0bb1cde3142038c07101770f7462a407180222d6c00780bb00e212942548c531762075c50986410c3e19dc16640bb98a2114420f80211ad2302a038c3c3014e089c628402188a2029c0108aa907c6118a010c021189a00445ad807101de02ec30c861f0d02195407f818b03262c3463b850709ae312c749829c81ff11440538465001e145428f8203039a314a05dc0ef00222d6c01c8451001e029c03f83c308c5008662681f100222d6c0078be9020e06340e380bb155200e407780210ca6194430e864700fe05c408b8e92804307c462680bb155203bc0088b5b00722fa40e3818d08a2003c05382030a2a11841e183d700fe312c30c861d0d0218ec0108d8f1b6e2ec40f5897c81772fa42288011014e0f8c5bf846118a614a407f8b0d0096204c05d40f380222d6c20a84250cfa2c32010c01116b6041c0e3864902e2130c053848d001e03cc62482bf004231341b783cf197238f42a28dd08043071c0498067089a008208bc4c3193103ce0798d6281ff00445ad80910896019c28a800f03a606442978c0b01d63672042ccaf176100de0c7805e8023004408b8c51010a312c01b8b0d035a302c0d28be9038e06dc008818b0a2a003c0538a3d04fa2aa401e80ef0406194c30e807f07863a4c2298463086213b2042c037161a06b460581a517d2071c0c58011014e314421680ff010a07a61ed8aa8810b145400780ef0406194c32a861d010a01e46184085971e10b451e82a5055e311c4be86a2806f0214625803717d2044439a40ff8796394201bc1e9181603fc554803701d20214625801103161454007863f0ca6194430e86270cee02941e18415092507a6008852f18a103fe04283591895021604280e901d607a45544085802202145d880ff04fa314207fc04306f6062c28a800f014e2aa4628852f18160f4432986510c3a189c33b80a51d26315420a84531a690216008818b0a2a003c05384a718a602145548c510a5e302c0e682030ca6187407f8676827719dc0748dc48023314409d8c5104f20044605825d1896029c6088aa9007a228462682530c321a046db8c9f12f9094e007825284f3029c608827880230c6c008813c86373144053827d155203bc1a58be906360d7c30c868d193a117c233866f18a6114c6278c4d082a2f6a1afc25d189609f4554803d001e09e403f431b84ba312c13e8aa9007a062c007831a86970974625827d155200f40c5800f034a0c6e586831b014a18a430e82790ced0c6e0538415082e1d7c4c5848d189d0a764be8db684f309740538e931142314212ec25d0022229451e8a830ab6315212eca8b0023314400884b508bd052e150869c80231054243800f04fa126c5548c4b007a00440a58c4d1d2620fc33f862304a703c403f414b879e185a008cc4b04fa2aa40538c0b01de094c00888a11d250046077803d001e01fc30c861b0c76195c41f838d189a0044254814b1761094e01e800f07860f3c03f8c4d0c36195c41f400f801e302c628852f03c62632115c253098107a66aa8c0a83c7314409dc3e118a9045e259813c8197043c39a406598aa029c6e4400f98a23154007831b1551003e0f88071087612a4007807103e20a740b08b5b08762fa44be8c4d18a60734077810f0126032a007c07103e20a744be800f18a607340b08b5b0876043c07780a703c62f1c2968065022e2c32032c09b02860694032834b07f2097208bcc4d0122043c065c0610e6a03fc0658c4a81ff043c39a807109523a4a007c00f161a01c40f8829d18a607340b08b5b0876043c07784a9189a25f407f811701220184065c6151b6d003e2e6807103e20a7462981cd02c22d6c21d810f01de01840538a3d00a6032c0f481e317d212a400780bb197604ec5e9849b096a3a4c086400f92fa31340498c4900a602640c5800f045600cc1af8cfb07863144749842d1a9d003e6268093188e208c77c86350022003c68f8d4d04f20ecc14c8c51171e3a4a065c05301320a7421d810f072e0bfc16c80cb0952050c09f835f189a25f45f4849b01263a4c67d435987be3a7a166cda9155107ce1e984a10b8d045e39a8c4a819b064c67a8a1a8193) (q (ReplayFast.packedGroup 6 0xb6c16e806b02120b642d8847500660a4c13380cd093a179c25b8175030215920c3c86516560c9a0c0c5970dba242a0bac2db0495033602882db05ba0332084c5b102ca11d42798ddd03820e2c15285a8819b246c125406b80a20b7416d82d90b9a11d42eb809b006601ac0f3815712a211fc25a83670e4e37740c3406b80a20b6c16e809b00660b640c084f3179a092a028c93b00a212dc25a830709661d0c29f88a700d613c427984e5092e082c0c38db900aa013c18b8595019a2db46378ab7183e05843498327070a1dea035c051096a0c1c25987430a9a229c2d88475093a017413983d900d6061c4b788c080d711d424e84b302ca02dc4fe8e29021205d469382790879014625b88a70b62059423a85d7109601440c7887e80a312dc25a830709661d0c45385b102ca11d410d80510e4e37740f5806b133a0f741ef85b104aa23d422f883684ab14fc06a405182ca16c442584b7096a12cc29f85d7092e015c028885904aa0a7438d85a101aa05942ba82df0aa50c1e3a188a7060e12d425984b7009b152c29f854d0b6205941f98059009a014c09b871b01ab082c2ca80d487e700cc5d2813883f30864053877503f2209a1eec9d3064e24ac4b889d913822152183c8a7096e063a06ac3171cc62c44422402f896a12dc00d802f011612cc10585d7031e0c5c1ee83df11ba0432017c15505ba00bc00d8027005a05942eb86ef07e625bc34c84b7062e063c06a8307065a138a1f9c02d1a5a16dc36f43e3914620640fe88c4831f055416e802d031e2eea1efc8e30fb50f7624082dd1e12258a1edc5d5073e1f1a1eac54113fd031643280c487a72f145c58180856f08a415b43d1894e18021e5cb8d060d008e011802482171f0c03381f902150ede68e82b2876b04f47218c9717850ece0678d4a81f7046453b407181f617c403843978856117a021c8151df6205a01bc043006d0e4e4db8d26871b08d4162873c86cb1bac559435f86be1dcc3ce81fd0f490d7e41087fd10390d661c987ce86970e1c43a43378f02169a166c2cd014d0c9e3e6831b85920aba175cd33045e2f2c15942cd84720aba08fc11f025204ac40342bf8a72147215cc4ef0fc90abe3cc84bb0f2a1d043cc429d8b620ae20efc1df12bd0a4e2db892e81c303846c9426788ee099a13ec53d137909e62db88aa84e714fc22b418783f6061a133c02f0805097627384b884a7049c5b0424d8b1615a211ac78f115e12ec454889511f222ba119c23505d508ae4d68954844f05745ec4219922e0b24443420984de003a0a4cea90291080e466859683d708ac10541e98a5e26320f1c9b90f0d076e498808d17fe24e20e9c891059225820e3c5df16d506ce2c583368327285c0c8ca53078a293a0c7c31710a503a60748e410ce90636095886c83070ebc4134171985a309c1e28aa2827739f44aa411b824e219a08bccc30c06099c083c2f70bf903fe3018ae9069e0b6439c40f38c062d241a782d90959029e3de84bb0f7a12dc05340ef90d6218c1f7885681db1fac40140cd97fa236460f40c592e234cc49540678f52019a060c931113902a60298111034a04e2053c7ad0f7a1edc3d984bd0a361dd43d780a70f621dac3dc806f058e1e6a053c38308de20bc28b86c308d60fac27c8a010f69021e27a833f016e09cc0b640858052027400c809f049a16c42d4407f91720b244cd407184b22672033c7a70f7208d43cb40658b722322010c1650fe500464158d331075003e0f1800f00ca302c0538c5108a63542007cc5100ca302c34a807f00e200445ad8bb10042313c62680651816030464680850c7a1a3c313869f0986003c62984c517d2019c0c581a1161a00fc07680a480cf019460581db0786060c00d8086801f31340108c4f06ca11145d8807101820ee4042863d0d1e0fcc29d869f191a0f0c03f801116b604140338097014e15cc3198c31008a183410c800f098e2fa2007c0670042313c04b801116b604141b280450c1a019460581e1014e08240088b5b008a18e431380651816003c0c581a102622c3411980a8810b00846278c4d176201c40608c8d07860d94222807f00222d6c0828067012e003c053814d1b1e38dc1768be9189218cc6188045010a0fcc348860f042e38ac623408580420212060c01116b600846278365088a003c34186870d1e19041f9814d1b1e38dc1768be9189202167158e9080ff2ec46268021189e00445ad800f155200e403f8085191901fe0088b5b15522ec40828021189e31342228097001e0f0c62880c518a6075c0788cf080e300445ad8bb10042313c6268445001e31440388c4b082e2c3403f8aa91d26011c6db80858d0e1a2c32086230182284a03fc0651952302a038cc51082a019460583d71ba501966288065039a0084627801116b6003c0668c4b008e01c41e183e3079e2aa462680ef00fe18743424071819a312c0328021189e00445ad8071161a105c33e86290c4e344407f8085189901c606680f3189a01c41938e9281e700846278065088e073404b84a9010a2ec4320806301e6031a038c065039a008462780711d761a1207fc021189e019422381cd012e019c038862e81e703bc42440cd80ca03345d8801116b604140108c4f088e025c0078522819b03cc1e180cd0042313c0328447039a025c0078a3d07b62aa403080ef01fe) (ReplayFast.packedGroup 6 0x2f7425a8b47005e24c402a805f024e1f041ae87d680bf05a44874055862a1e1441a884d10822cac1a2811903ea304a017cdb5106a21343d58840804f082c0158099004e36d436a40178bae11d42e88cf309660f7c105800b062a12d402a802f12ba261c27885b7096612d400b84710736043c57084370eaa02bc655851108ce11a2017c3df04160c540a2802f1832227c0458ec910c1015625a84b300160c5410583df00a216dc2eb82490fc612cc679831504160f7c60d8055085a13546da851b10cd01562788ae109220284091851b033a219a028c45f183500a66a482ba804f00a401383f2805f0c5410580ed07be3062008c03306fe37ea005c4b50bae11d40058011017200bc02885a711e1014601780b9096e004400584750bae1d0c0288085006a12cc02e8059169e013c02a821b1bba104418b820b1852129c5428db50b32017c637408588ea175c05c8da5005d014623a80110bae38bc01780b900a213c444b8475001602e401780110bae1d0c2bd805109e213ac07a808901dd017e55b8b1b190231ec5fe887100bd01462eb802f08ea32b405c8b4b049500be25a80c5096e03542598475005e17c424e8397030100be06284b701aa12cc23a802f1bba07ac1ef8317183d00be0b2884b00a2004405c84750bae0aec02b8e2f055a0e9c404802e80a302e425b859500a216dc06a849108f211d400880b9096e002c2eb87430a9e397438d842d0301014625980b908be043406a80b90022002c0b284750bae1d0c43e849d010a17c46ea8050810b03540b28475093a1f242f8808481ab055406a85b7017211d400885d71c5e12cc22f8b53028612dc74f859907d105560a180d50b6e02e425b858f0966117c74f849b07d1050e06a85e51c8d03d66ea8cd71e12153a06ac0d502ca02e425b8011001611d42eb874301ea050c66b854f0afe12642fb85f91775050e06a80110e8630a40b285d7093217742fb40f580221d0c06a81650bae12642fb80f50bba30a207ac16500221d0c2a387e081ab059442580b9002211d42eb815501aa016c1b583a7006639740b686ee81ab03540aa81650272014c15d40df87be307a06ac0c5096602e425484a701aa037c0b28a03010a03be22f83e881bf004400585d70f1202dc20840d5826e13cc0ab81550172004400584750bae0d5432d84c909b20ad457681431cba1c6a066c4f11051031605c84b70b3102e635d84b502ca175c008847504421d0c2a185410b6a12dc4bb8851088502d63ec80ed18f101462a788f1127d004625b84b50b9a004405a85b50aca298402882dd001605942cb885101720ef41ea80cd0a120312066c6ab018902d625b84b5016a014600882dd05b6033402840b5896602d2066c4f10b6e2f940358491006604e41b78a0280a3004402882dd05b6173423a84f10b6e2f940358491006604e44ff864307fa0332008c4b701be0b6c16e8011013200cc48d84b3071e0e4405ac31708be166463f401189660b6c16e80df0716014416c85cd0016059423a84b5096e126c24b81c30a160e7406a80111c3a11e4736838080230b6c16e80df07160b642e6805102ca126c24b81c30a1612d425b800b08ea0e7406a822f06f6117c16c87bf016a004206ac37b057616dc1cb80d481bf0dec02882dd05b21734005816508ea2984259806b00b60e6402b87030be212dc1cb81c30d5e142c1ce80d58f7e215c05ac0ef0831014616d82d90016059402880b500ba015c38185e504ee0ac205ac051096602d409b820a816b12dc25a84b303d501ae0b284750b6e02d410d8059057501462598a6700a201ac2fd40c585b60b7401983bd039e0c04153406b80d616d416d82d9001608a475781e1053e3af2035c0511c36082a028c4b302ca01ac028838080d7179416c800b02ca082c06281ad00d6037c15b40c58bce082c35d85e505b2002c0b2847508f20dc406a81df0cc601ae10780cf056d01465d280d2801701442e682d905b60b74005806b01ea05d404f838b006612cc1b78405096a12dc0c7822f037e349468c8317018906fe02885cd0b62063c23a817500d60b6c16e809f00660dbc20480cd001604e40b284f3037e0a942d2418f88ea01ac02882dd00160b6c0ba809f00660dbc09c85b10812033420285cd01ea16941408165057609a405581ee82eb002c24d806b00a20b6c16e85b10b9a16a404e803313fe0ef41dd84b3001603d425b84a50952117c0ba858f03030c5c63f41758b9a16c4101856481eb16c407a85a9013a00cc0e58391140503d604f892280d7002c2d8805900a61e22005c05105ba0b6c16c85cd0b6201ac08480f502ea142c3938b4f0016129438d82b51ca618020bac0f50b6201442e6847500d6086c29285a281eb014403585cd14c211d410d84b301ea017402784b5021a117c4328da30f9103d62d880510b9a01ac00f8475043605d425b82d9021212cc0c080f500ae12d41ee85a319d20bbc17a41818b621e220bac05105b201ac08484e50b923102084c0190b62059470d80b10aa62d3c2ba829d080d03565328951173d033616e82d902a2254466c406b80a20b6c16e85b100d617341c585a2810b24c415d406b80a216c403584b5123e12cc23a85d7093a37742f384b70bf6059415985cd094a022c2fe8e0301a901ae02885cd010a12d403540859a7e0212035c0510b9a)))) (q (q (ReplayFast.packedGroup 6 0x12e04980971c121c2a019c0010c06021430581010ed21bfc5ba86e8800f000403a80b5000e01d400082d905da02fc049809718ba00cc59d868917f20bdc17c8d451ade2fb45c88be70c262a62019c00700020b64004833d0ba600cc0e081b909ea3abc4d5403380a6174c00082d91d4e0024042802500ea0a340478033009602cc02b82ef00e6024c5fd4053800e00040bd896e800f0214000802500ea0a3416c85d3011e001c0da81371295001e0428001004a01d4146800900a61a6c00185d3012e02440038689065a067c58f835b1609001e0498097034a21ec6b78a9917ce2a0c138853f000d014e0428001004a01d414682d90ba6023c04980911d4e1684541803300a6016c57a832d0795016e0428001004a01d4146808f0ba60b6475385a1150600cc02d806900020b640428009060a01ce2e98ea70a4a0bbc2ef84bd0f9201ca03ac92100010136095807e8013000419e804c800f024404a86d70db60a8c3764003810a1be416286e280032da435f8001010a01d40018669176a174c04781ed000e14245db8a7f195602b41a68ea8800f01d40428001000619a45da86030ba6023c284860b0b4a1f2c2a684f51b1a02cc10381b7094e001a001cbb50c06174c04980910d66093c2d086bf03da35c418f84d3015a2bc425585890dfa2bda000c0850ba600045b486bf04b635c2000c075015e2ed430180850ba6062c05f80090002030c0498091012a2da426b81e70312054471c87f113562b9408884f51b1a000c0d18aff1436056c31e8d110c72194c0988201058e0c8c37b40758c0602142e9808900ea025c0498bf90126025c2ef8c04815f180c2e98075835206ac03a40898d7e024404b8095162a1a2466381e5005a0f4a042c089010a12dc0574085860a022404285d3016e2ed45db89ab050e197c1958668816f02140488097012a2c5434480b5865a1afa044c33f009b174c301804c810b0cfc2e98603009a02243018085016e0cfc2e98093012e025405784f31c3621641558bb717e502be0498095015e1da439083230e1902be04980950e3e0c8c38540898c06021405880b70ba6023c0498097012a02a40578bb717e60a94044827d064216e470987468113023c2e980850c0602bc05880a90126025c04a80890ea6133c3b240af815602c419f8667110a196c155850d066a0d440724089811e02c40548603016e024c04b8095176e2fcc1558e1b011102a670c82e104e902260498097012a382c3a68e090ead021630181ab067e174c03ac60b0bed01ce39486fb058608d2035c129014d017e259874e80ab1ccc388405196ea1bca026c60b1d9500be03a80730469009e09d8218802f059401784b309e6005c57185d70016009c0a48475009a25243738033026a2e7c53285010c01013600b85b1005e175c0058027029212cc0b2847500a201346ee4051826e04d4054802907e501360268165005e12cc279801715c6175c0058027029212d408482730a6a1d0c08e82e312320a146c8404d805e175c23a880900de1d746d2402f8bae002c00b8027029212dc2d884b502ca00bc761804d114e37cc3738033023a044c67980510a4a124400b804d114e00bc00584b5096e175c013814902ca3b0c2a286e7006603ec08e8cf300a216c46f981130a4a129430080c90966082c18a8427057636d43198b2b0f0901462d88e231d5a38542cc404d804e17040b280171d8600bc00585d7029212dc2d884b3096a0c54105804d0e86360402880330232022c02a87ff1bda14442d18c9908160e6c45d4055896611d4248849d08be179c46f818680a31b9c00b404d829e0c5410580de805f009c25b8017096612d400584750bae007400d82e30ba2229c017804d043500be25a84b30016009c00b85d708be12dc23a801d00360b8c2e8814f001612dc0174027802e0a1c63085b1096612d4005816508ea175c02884f10a420f6416588cf195a2d2c06e88f505120fc42fc80270ea9014600b84b50966117c25b8c61128a163c005802f862a31fa013c287150a386419a82e106a6056200bc4b70027002c23a85d7002e004c192875d101232b412e4013802e13cc0c584b3096a002c0b28475062a009c757898d005e051405a8c79113e01446ee8c6b033e09a4692836317f62c642d58ab310ca004c2528c7c80a3126c2798503194a054a017c5b7016e3a1438483910825009e013801700aa005c005831509e612cc25a8475005e051402880b518f223cc0ff8a0513f60fbc4f34055896612d423a85d70cba117c71486431d2a202409a84cb19b20e4419788ec805f38a424d8708804f005c27984b302ca2b8a00bc4b3096a002c18a820b07be014400583150966082c1ef8017004e026c25a84750bae13c42db895d005e015409c8033073a38742488cad1cba191438d405592ba13c45e384b307be082c23a85d702220474248805507f231043ec86a7173230ba02ac1fb030a0794300402f92ba026c259820b07be0dfc0178111168e146c10c811b0fa500be2eb84750ba20a3c2388986804f12cc25a806b00a1005e25983df0416002c18a8cf3002e009c25984b500a216dc0664027802e12cc1ef820b00160c5425a84750436014200bc4b307be082c0058315096a05942eb8027002e17346c0802f06fe2574028402f82ca12cc0058315004e005c67983df0416) (q (ReplayFast.packedGroup 6 0x12ec03a4031897627e2014c031005212ec0014035870e01a2018c073007200c40b98035135207dc4594039896600a201ac4bb005300a44d082c9117d00c642382c9102100a601482c910622042014c84713422af43e84005800a17ac2f780290baa091c0278df5043e23da014c0c5000a17bc2f583e71ade0aec06340058ba6012401a80310ade00a400285d50bde17ac01e82470b861b7c00e8213141e03c451f825719fa186402085d7010200e409f8a20806b00d4024c029000a283c1378a3e806b00f46a28005043e37d402e8059006a17541238299142a17ac2f684410baa174c2eb8a1d149a289419483c300a603a201ec005142a00a40028a3f006200a401e805b007615bc10a8cfd0c320124041405b800a28e201ec03d141609bc519403d84e220f2018c0050baa174c0184029800a17542e980290063164452c4029806200a401e4049800a17542e980418786166452c403d8ba61cc2018c0050afa2962014c005142a0014528856f000a17542e285d30b0216641e1802901e2174c5268093148e0c4c17b82fb1496075451540298bde17ac01482bb187e28e452a803b0a6200f2014c05d1a750016002803107860f3c1eb83e10052293c50b8a3b14a600f430c8681089a36da01ec27118c500c6034803d000a17b42ea85ef0bc6174c2eb85eb0092016c0308599147628c413880f10076023c0c88a4f06520ce40188937008201e403e815f06ee29246a38a2c808315bc22986190c3633f431382150082290450f82c101f239bc0728a57038a381a018c453146212941e083ad0952296c0188a57145a10d4326844702be0244520408f84e217542eb83a3085a032420a814b143d016e2ea85d30b32285a024c5d30bae14bc260403d8bc617f2014c0d51422012450540058052023c1e7808f0786037c2f685ef0bc617ac06680ed149e294c01e836100b60ddc0028a2d01de17542f785eb043a0bec68e86df048d03be0788a53148209bc354405b81e217542eb8de300b604f45208e430532062c04181030c361a843138a4301460a9450f400581e205745cb86190c760014176814c800b294c59680050a562902002c15d04de0012076c3e1011d033604783e1142d023e0348e8d03263a342ea8453142e169c1e084a50952296c51681d701e201842f685c50bde178c2f58583089e033404783770c820574509402980ba17542f785d70bd6091c2d38df5075610b401440df8baa174c3c18a4881bb388444540d5807a00ec51a40cd80b234ea064c5ed0bde178c2f58a17146205840af8377019628b2062c5d30baa166406240c78baa174c46340c5862e2922034c0c5097601a425b80c480d304340648069018e24a44e389cf1cf20c9a063c0c5018e14f42c585d30c06330c06681070b0903362c58cc305e20bcc55784a51d7d032606380c5021a180c064878d08fa216c1788220819308d403482c9131d031e03480c50c06031c4c789d70e1e0c9a063c0c503660432034c38d018e01a4062816f12b60c9c48882d3019226144ba8e7f10850326034895b1222043400380c8818f031425b80c7071903262dc8990818f0434064806f046a031c164810d122226142dc805f132103260628235018e0b2448880b318b2210a063c2c9128503160348992800f108c00340a9813202c4054817b04e9030e5ab82ae817f2c4c1a3878a8173089c56040b787c623241158251128e07f441a40b5933e02ce25d86030c6e01fa057c25917fe15aa04bc2c5117902565c988bc802b1754219400180020052049c00109050246000820c811f0004063408998d6158461e40858a560eda02fcb1d000d012e0f281e7155d00ce25b804b006601cc1c384b700be3a7443a87f90e8202143fa81730c0e1dfa042c073070e2822019c779113212dc48a807300660d2c3e8407380e601d637089a880e712f44c48069859208d202fc70108b6238202dc8db1c8501562ce8239140d014e49a888880a307fc03f404b916e00ce16489988013114c0f9400787ea0dec486841880070c6c3eb40018096000435c8003024e1c1a001c04b012602440cd400180020b1c37a82c70096000404980910d6a07dc09381948003000c25b80330006180c0048001000e01fc707872c800f1da43a880070e5d000600480010d9a1da436540338976000a004c0090002357436387071c1e0862004c0090006024c048804b0c0600cc38e833b00a21ccc39640338096383c029804b006639f2029c0090006357402981d30e2e0d3c42d40538006180c00480530e3a1c3c35b40538c16000c30185d306761c8c27380531c261c4a029cb7b09a22ba2028c60b1bc1012e00086c91aba1b3c00186030e1e1ac2004c0010012199436340098012357433282188067357410c81270d81002670786650e0d000e00086d30e6e383c3b0805f00021b4c049809100a9000600080030eb600243828093012e382400b874e80070004001871900661b44392403380021994388400980020b1c39b400380021c4400080030e0a000404b809500121dbc705876700de384c3a440098002002439282d1128a1f543b3875b18c20c842ec8e891df60b9c235846d06f6048c6ee874e8013000439b809305ad000e02880018976000c004860300021d44003c70f0d7900060008603000e024c04b860b0202012c0198e090e29) (ReplayFast.packedGroup 6 0x1314638411382fe2d9207ec167029d03962c688c8819314fc69f80c881bb27840968856802f12dc00b873081a308ec3cf40b3895200c2058c17b126502ae095891c80a70b24029409389de024c28b80a9935e0b2446240938bce13e427985ff068604e404980030152333405a40a9800639e45d9409389de17c401185f5135e074c10c82c705d62412014c1070d85008e39880118052008c00882bf01b500a600b8011004629cc014813f027205b2014c0db002702f41f783e500261062011c00b015210ba008c01100462a341888093067a004401185b5128a002c01480e305660aec14180b100ca01bc2da88d10aee38542fd836702363682014c093067a16d415d85b50022008c04980d1128a01bc0b1833d005202cc055846501ca05dc06bc17118f1034619e80b305160aca049c24304820cf40148a7301a214f406b82d90125035e11780dd1c420b244a340d1928a019400540298b6a2142011c33d0b6a02cc5d2802906f62514005806f00462e5436189e080470cf42da80b3128a386c1d083950bf2008c1f840298052035c07180d10a2500a64a2800b01fa0fbc01480a1083500a607e894500de05e419e85b5016629cc0058317005103f603780bd932e0b2445a402987de20342da85ab08be1e4c2328e8f04c6008407e87c5001e08bc558826f01b90046539894500de0cf409f81390c2200440a281490bf21d2c19a833304fe173c16785cd01ca054405580bd0382051c091822f05d1004609c813f067a06140898029013e172c1ba85b500222464206856a830b04fc09c815483032e045c384c5168104c609887de82ff29c40348b6682fb22f41f280da82f7041c244405380a620620bcc45902c505d656188ad153505ce58c82a11879056e5e0815b183505c663e84c517f505b609b810f005101a61e2806880ef01dc034407b80f601a20b5c37d00d105a626184f682c7130c207415789863362014c4db0051055626e802882a3137c014414f89c200a20a6c4090051052e1fe80288293143c01441458a1a00a20a1c4d7005104fe0bf802882771214014413989d200a209bc47d005104d60f283d2807709c401d403781d600da031c4bb06090006031800082631544102412b906220ca013c02713e60862094c81f0592014a03cc079132d049e73e894c80f3279c42b816b12d100ee01d80790536085c1e6411f8bbe305a08ec17100d1043e284802880ab2c3c42f404593c223544964025911a01a2009c3891179002e4da859d004a01141a782d9021e3ad40b3800b10d6015450281fd0026166c4fb4055808a16fc01240458b3a002c4358959002631644fb402593061674005886b004a004e1638012804b30344fb400b936a1674012898305a60474172817900160152012c0250c0a047c15c8044823f26d4087c2c712110096012859d008a26d4005895905a2005c4fb8e7b0005011606d859d07ca232a005c10f0052002c022410f8da2260c08f83430a121802022c12700de27b419f82991306357450285510b3a0b4c1728cb5008a048c087812906460b243364129867e059c0e081d9014207c420d84c50a31049e4c1859d12122e4c465401380262422005c34f0b3a371c012800b13ee2354001411f8632167408ec983058e0d7448481f1067e0bac2f883fa823702740de82968227254c014411187d6043626c802882132fbc1378a9a820f0e0c034405580aa232a06dc10d000624f406d8869024e26c40fb810901b6000c49e8869024e041a086c93d01b621a40018e8112ad036e39880db0219043e2f885e71d160baa086c029127a005c0b189f482130d741a18197033a059c5b88eb7120d036e4d8893d09d2036c284898107ee0b4c699835d03e20c741fd829b067e241a083ccb51301040e2bd8038820331b463484c517e903ee447817d0e6903d608f8c0e81e30c7c35f4005800a2df2077c0050eb10026002800881db00141da40e9800a07ca06fc005084103560028966819b00146c340c9800a159a063c00510b1031600288ee818300145c640b3800a2002057c0050529024e00284cc81230014200408f800a0992041c00509150206002847280eb00146bc4073800a325a038c0051b6101860028b2680b700145414059800a0892027c00519ad01260028eaa80830014656403d800a17da01cc0050ba100ce69f8e6c806321940344029806200e44d2803d122a01a403a88990fa201ec014805901660d2c4d183c90b720dec4d385df0cd500a60188075005212ec4d04029800a00f403480310fa2145444c807b0072269448a8075005200cc30184b7134602cc09583c90b720dec19889a707ea13d403785b3060a076c1da88d3045a25fa01cc00500ea00c402080b30072268c01e8069113214f42c5891500521f4403d812b009229ec5418e4315160932024c0af11ce17c40274041806201d401c89a3007a01a444c858b00521f7425f845f0fa201ec1628ac111c20cfc038403180621de201cc03300e900c638080750092180c01c803100821c3c47e404180ea180c01489750e1e278a018c70100ea00c43018073009200a420a876311fa1b94020403180ea00cc02487630061016625b80748093012416387a2809301d401480330c061fdc15c80490fe9013e2f980c080931c3c18d404180fe278c3fa838310e900f625e80748073))) (q (ReplayFast.packedGroup 6 0x469c8e9f0046321424d8a8f00023a7c69c8023190a000469c8e9f1582126c60383730aa21bbc065811501f603b4048806f052202dc057834118ce013401d40158282005444740b7800234e46224067846e019a001c0f10005012e025800281670e4c00140b182de000a055c117000502a60798002814b03fc00140a18cf6000a031c0630005025e4df8002812b25d4001408d8f1a000a044cbb5000501f65b4800280f72abc00140779986000a03ac6bf0005016e3018002808f162c001402f8bc2000a010c5db0005003e4bd8002801b000c0e38b848003000c25e80030002003425d820a801b000c000802f001e31fc006858b1aba239c0f18a67101a098c061400d8006003c63f85db18d6000400b802f0262239c044803109ea0eb4252800d0871003e63f8003002e00042ed8047067e01cc1d182bd0abe03dc15d400d834201d2000c01700b62dac01780a700020c6c1d74001800236a40018001002e016c0178021001a1784157804700e60e8c15e858b06ca20b40074021800231fc001801700b600bc2ed8021008e059403983a30b16157c15787e104d9011e01781e280430af42b08e291d9e333a000c18b002e306c02d8b6b005e029c635804700422acc01884a9178204140e48a1b0c7a190431c861f026601f40b5800105aa08c41724021800600bc498800d055217840988cbd0042078a02dcc7f000601dc01785db00b631ac74f82af002e04f427d808900f6038c06c8b568113000c017858b03c601cc098407b8782005c547407798fe016c74f803080b71cd426a855b00b501d606b8154805f000c04b8c1b006e00bc04681530362005c25d8095035e31fc2ed803d00ea391c01840758abe1352017c003012e306c0ee84bb14ce3abc14f8b19002e02540c5808d156600dc017807700f6128c254803118fe0dec2ed8089074610540488073014a03bc03a86290c4a30f40b98c5f0cb234bc10b827b1d3608fa044c003006e0234254803101962dac1bd8ab318fe025c60d81dd0976299c757829f1632005c03d80890ac20a84010818d0e7d025e01b808d156605843788b6b019602ca04ac08d1566082c09e8c1b02c22daa046c003097a000c6b78b19012a306c74f8bff04b202345b58c6b187a033c0ad8211137e12a4253862905da31cc63e84a31a3e19841b0844b077209ac2b780cd001d025647383e718fd01a6001811d0bbe047c1d880691829024e00184bb1385021e0b280c680ff34ac5b5407991ae36ca032c00301c21afa02fcc3b187201a455240158ab6005202ac157090229d2029c11900a30d240ac404d800618c437885df1582057c5ec4045809a086201bc4bd0005001602e800480533114085851b0f85009e5ce845e8047322c0348ac08017002c080401384de0aba008c0b500a20d62005c59f00d2046a004c0030bbe053c2cf810100d200246388c75162e00dc5fb4009953a000c0348c1b0012047a001c017000629ca003c0350b79000e6ae800311aa000c03f809711f6001c3dd885f012e23ec0b28cb512f2094c0b38b7b00a9001e003806f01b6001c0118979196a34cc091822f01a2021c47d4007802e02f4009801114e634cc1178027012e23ec0b2800700160fbc20d80a10fe6036c70b88bc800f004c0088a73000e05f2009c029002229cc699822f05a60b9c0138013008a002c00380db132a04b42f285f10be616c474588e9104900a60088a731a6608bc0138013016a00a40058045972a0dec1c485b901ca036a014c0b5002229cc699800701b604b411d85b111d5009e0088a73004e02d47638002804f004453982d3004e014c1734027821e024c0088a7305a60b9c091802702ce05541f5841b014206e40e081f10bd23a2c1ae4027802229cc1fb8c568027004c013892d015624cc05880930052041c235810f02221062013c0270016011406d85571d3501160088013004e002c022805f016a146c418885f012a23ec19f85b506b60baa02fc029020e146c28b848f1606106420e8489039a03ac27c812f07d60fb427f846b0d2e053c3138167179e028a013c027008b011400140278022001c009851508be00441d18557190a10642c783eb11861fa475940139aba02a2008c73100be04ac00b801300220d3c087860080230044539800b0026357405b802700ca0fac03c80dd1cfa20c44a340dd9cfa20d203cc01114e604a409084190b72217c710837b020e0e24464822f0b1a036a032c0111aba009c53980650242043c710822f026e04340a7833b0be2179c2ff832d056501960088a7306760154032884d128e0b4409b810f05d204340a7822f0bce17fc2f88167065a2bbc39940659cfa20d45148137021e03f202ace7d129d004e53980110016357400983ef01ba01e405b4013802229cc00980db00ca015405b406586760efc4b440558022049c27c86010686015401481990b6a3a3c032405580fe015405a41279b9a009c05a81bb10bd02de06e812680bf017c630894501b6232429b80b680bf017c00b8979121e39e4001412d871222c420c8745119102de44d855480bf35742d8805f0256008c49d833b18c20a1c04285910622003c05b876d183d04ae44982c912c9017e02f814d0db1017e36c8945121e25cc69f853f0256006c09d808100be2502095c3eb12e634fc48c83f506f6106208dcc7517ee) (q (ReplayFast.packedGroup 6 0x1ba003c001002e00dc001800512020dcc6d4837b1aba34e4105801900f2010a001c001009a009401b80171a72357402d82ed000e34ac02480b308be119c07c800300d20034030808f004e004400a849f00f60bdc00580ed0025005600080371aba001c22f800d004e01840088025011e013469c8d2b016601a4001804908ce03e41768039001e0b6c0058dff0027091c0dc8299078e37e2006c5cd001e003439c807a801b0004007800700063574024803708ce03e422f80b31a72016c695801705da0be400580ed048e0a6404a83c70121002e000804d006e34e402d80071a5602cc03480031aba117c2b882af1bf21a940398066800f00040268025006e34e46ae805b000e35bc4738e9f0116096400e801b003e005400585cb0b9a003c3fd834f05f212c4087858702ae153c0dc800c8017016c00585fc801b1f9c12f80288017000417880090071000e00080050006005401b80171a72357402d804908be119c07c8ea1066e16cc111800f00fa17f4052810f177a02ec21f8ddf09ea002a002c015004a00dc6ae805b0aba158c0308735004e00340ab80050166117c216842903721f9c01e400d80c200946b582d9069e02a402c8082800b000400a855d00c200940138157000601740108735011e00dc12c8d39000a127c5ec807b030205d417b815d0026316a002c001002a15740308025004e055c39a808f0ac60174001803704b2005c69c8d5d00b60bb40208005007203140b282f105e6214430883db001a05a455d8b630212062c0e88c66804f000408781370075008604f808906d202ec09b80808007000469c85ad00062a2463240038002028401b8d39015614fc054866b0ee21cd4012808f002a017402d88ff10ee16b40198259002e35741768245019211ec1ed8299010e37b46d6845f021e3514001815702d2039c0c5800d14d62d8c084803f014618a46888d0917b1003600080371aba117c69c82af0172003200ac0011a72141402d801502ca16d429982b3016209da00ac0011a72357400b8037004e01ec253800f00420c341578015059e086402282e6804f000469c8037002e357417b8027004315c400588e7004215b2013cd5d002e0054092402580b60d5a00ccd5d041604f400c885d0eee0b342ac401980322d42011c00105ee15c2010cd6f0be217cc44e400b841604f4005835f0f422d4200ccd5d03f22d643494015855e006400a87630169006615787631101005646a82ae801f000417b80748017002c00780a704660aba007c00b027a00541198d5d041604f4005880b001e000200acd5d0002082c0fc800f9a722d42005c06b058603d2003c0011a72008a000c0370002016c0468007001e013c004c49f00f9001e6ae80af0042002403b800b0002156c1cf80c1061100060108009002e3b3c00080250c56030c00c8015009201dc02d8b43004e0bfc03880e900ae1fb413b82b1017e21e40038872804f0f44000402580420c0c03a4019804200040048017114a3b3c005808305fe0f4200ac0010012005c010892707a20db406a400180ea008400b8009009200541d1800b1aba240c26a8035015a06e40598000802b01f400480170746229408780118096055c0318d748017002400c802b0016005c1d4400b8016026404e809b001201dc6ae8eb91d9a16cc2b084f51bbe005405f80d31b6a1b12005c02b0032002400b83a48013005c6ae8021004a048c036804d00ca00c40f88075069e00246ae804908ce03e432e845f00b6127c09b80550372002c3f380de80130084004807505fa01dc02781030c990026010800907a20c2a004cd5d0042258c315806d009a00c422f881b0092119c07c806503e200940918009004e04d40dc8db50022060c16380070f421a4c2da89190f11009e6ae804908ce03e432e845f00b6008406f87e70372055c0a1823c8013357401089630c5601b402680310092119c07c865d08be01940f880250246016c00480df02961f9c0ab81b88013357401089630c5600bc036804d0062012423380f900ca07c403b89ff06f204d461484a7001100960368025009a044a012cd5d00ee016c09e8a8f009a00c4012845f009200b427a829101da009c0d383f5017605b2012c4fb027a357402d802500ca01cc664804700bd0126288807c808f3574033402f8042128c27e402d8abe16cc22f80308043011c03f8017006e12a40168077004200bc01888a500a100be03f8077004200b402384a3095200dc6ae80170cba0ecc22f8159009222942e180651686017c6fc82af00e608da016c047006e3574029865d02b200b467783b3178e005c03f8261010a00bc59c85e70bd22e7c05e4085808e129c01085fa80a7011c254803700fe31fc01880210ab6014c060407f812e011a032c031131a01a2012c45f0049011e01b8d5d015e011c031805b1aba00040328467137617f2036cd2b0001011e00b8d5d016e031c105806d027a2db4023807f14e2024c162835f02ca16d40428208818f357405e40c38b2601da05bc037016d02f609e820b01ea37e45a340b79aba00d6105803501ea01b60008d2b00da029c16483ae806b04f40498693002200d4247406b875e060c03580b4815f117c00040919bf203d45a8406f808a074c65a8218807701ec17880388047008c642400d9aba016c006803700760136252807c8077) (ReplayFast.packedGroup 2 0x830f000a003c00140058002129c17c807a800700040048003002e00dc00288a512020dcc1d18da9009a34e402d84b1021e004400585cd00e21fec02b8587000e2fc401181e9055e02e45c2400b809a002425880011a7202a400b8003006e001427c89011b5235742b882af0a2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22529 : (runProg 6 (evenMask 217) (s22529,get4 s22529 0) p22529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h52 h54 h56 h58 h61 h64 h76 h84 h90 h96 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u55 := (R (R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64) u184 184)
  have u24 := (R (R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64) u184 184)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have u23 := (R u55 (R u24 (R u7 Z1139 7) 24) 55)
  have u88 := (R u24 Z1182 24)
  have u119 := (R u55 Z2825 55)
  have good : Claims4 f s22529 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4892 u60 60) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z779,(R Z5841 u60 60),Z779,Z779⟩,⟨Z1905,(R Z7375 u52 52),Z1905,Z1905⟩,(R u127 (R (R (R Z3263 u119 119) u123 123) u125 125) 127)⟩,⟨⟨Z164,(R (R (R Z5075 u84 84) u90 90) u96 96),Z164,Z164⟩,⟨Z1053,Z6750,Z1053,Z1053⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z7766 u28 28) u52 52),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3642⟩,⟨⟨(R Z386 u88 88),Z5292,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1381,(R Z6936 u28 28),Z1381,Z1381⟩,(R u107 Z2428 107),Z4231⟩,⟨⟨Z646,(R Z5575 u60 60),Z646,Z646⟩,⟨Z1718,(R Z7161 u52 52),Z1718,Z1718⟩,(R (R Z2660 u119 119) u123 123),(R Z4744 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4930,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R Z6130 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1952,Z7454,Z1952,Z1952⟩,Z3357⟩,⟨⟨Z247,(R (R Z5123 u84 84) u96 96),Z247,Z247⟩,⟨(R u24 Z1088 24),(R Z6788 u40 40),(R u24 Z1088 24),(R u24 Z1088 24)⟩,(R u108 (R u107 Z2217 107) 108),Z3823⟩,⟨⟨Z436,(R Z5353 u90 90),Z436,Z436⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z7017 u40 40),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R u108 Z2486 108),Z4391⟩,⟨⟨Z680,(R Z5625 u96 96),Z680,Z680⟩,⟨Z1758,Z7195,Z1758,Z1758⟩,Z2764,(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4977 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,(R Z6442 u52 52),Z897,Z897⟩,⟨Z1976,(R Z7547 u40 40),Z1976,Z1976⟩,Z3427⟩,⟨⟨(R u7 Z304 7),(R (R Z5170 u60 60) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R (R Z6876 u40 40) u52 52),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u108 (R Z2294 u76 76) 108),(R Z4023 u76 76)⟩,⟨⟨(R Z491 u90 90),(R Z5429 u60 60),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z7066 u52 52),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R u121 Z2541 121),(R Z4507 u60 60)⟩,⟨⟨Z703,(R Z5661 u60 60),Z703,Z703⟩,⟨Z1814,(R (R Z7252 u28 28) u40 40),Z1814,Z1814⟩,(R u57 Z2947 57),(R (R Z4811 u60 60) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5029,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z964 u84 84),Z6715,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2078,(R (R Z7650 u28 28) u52 52),Z2078,Z2078⟩,Z3501⟩,⟨⟨(R u71 Z331 71),(R Z5239 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),Z6902,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2347 u125 125),(R (R Z4138 u84 84) u96 96)⟩,⟨⟨Z557,(R Z5514 u96 96),Z557,Z557⟩,⟨(R u1 Z1663 1),Z7104,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2602,(R Z4667 u60 60)⟩,⟨⟨(R u71 Z740 71),(R Z5715 u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u108 Z1861 108),(R Z7302 u40 40),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R Z3119 u123 123),(R Z4844 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4907 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z806 u76 76),Z5962,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1914,(R Z7409 u52 52),Z1914,Z1914⟩,Z3317⟩,⟨⟨(R Z190 u84 84),(R (R (R Z5086 u60 60) u84 84) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1060,Z6756,Z1060,Z1060⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z7818 u40 40),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,Z3649⟩,⟨⟨(R u1 Z398 1),(R Z5308 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1391 u123 123),(R Z6944 u52 52),(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R u127 (R u107 Z2439 107) 127),(R Z4271 u90 90)⟩,⟨⟨Z651,(R Z5590 u96 96),Z651,Z651⟩,⟨Z1729,Z7173,Z1729,Z1729⟩,(R (R Z2665 u119 119) u123 123),(R (R (R Z4752 u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4940 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),Z6202,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1961,Z7468,Z1961,Z1961⟩,Z3375⟩,⟨⟨Z272,(R Z5131 u84 84),Z272,Z272⟩,⟨Z1110,(R Z6808 u28 28),Z1110,Z1110⟩,(R u108 (R u107 Z2224 107) 108),(R Z3895 u76 76)⟩,⟨⟨Z453,(R Z5358 u90 90),Z453,Z453⟩,⟨Z1481,Z7040,Z1481,Z1481⟩,(R u108 Z2491 108),(R Z4423 u96 96)⟩,⟨⟨Z686,(R (R Z5630 u60 60) u96 96),Z686,Z686⟩,⟨Z1762,Z7202,Z1762,Z1762⟩,(R Z2770 u125 125),(R Z4780 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4984 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z913 u84 84),(R (R Z6562 u28 28) u52 52),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u55 (R u7 Z1993 7) 55),(R Z7588 u28 28),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,Z3445⟩,⟨⟨(R u71 Z318 71),(R (R Z5185 u60 60) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 (R u24 Z1200 24) 56),Z6886,(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4071 u96 96)⟩,⟨⟨Z514,Z5449,Z514,Z514⟩,⟨(R (R Z1579 u23 23) u63 63),Z7074,(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,(R u121 Z2548 121),(R Z4547 u60 60)⟩,⟨⟨(R u7 Z710 7),Z5668,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1844 u40 40) u44 44) u52 52) u164 164),Z7262,(R (R (R (R Z1844 u40 40) u44 44) u52 52) u164 164),(R (R (R (R Z1844 u40 40) u44 44) u52 52) u164 164)⟩,(R u121 Z2953 121),(R Z4819 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5045 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,(R Z6726 u40 40),Z969,Z969⟩,⟨(R Z2082 u120 120),(R Z7742 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3517⟩,⟨⟨(R u7 Z335 7),(R Z5243 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6909,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u126 Z2384 126),(R Z4151 u84 84)⟩,⟨⟨Z609,Z5522,Z609,Z609⟩,⟨(R u65 Z1692 65),(R Z7131 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2610,Z4695⟩,⟨⟨(R u71 Z748 71),(R Z5741 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1867,(R Z7322 u28 28),Z1867,Z1867⟩,(R u126 Z3203 126),(R Z4853 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4913 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z5998,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1922,Z7427,Z1922,Z1922⟩,Z3322⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5108 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1072,Z6761,Z1072,Z1072⟩,(R u108 Z2164 108),Z3665⟩,⟨⟨(R u65 Z418 65),(R (R Z5340 u90 90) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z6969 u52 52),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,(R u127 (R u107 Z2444 107) 127),(R (R Z4307 u60 60) u90 90)⟩,⟨⟨Z657,(R Z5594 u96 96),Z657,Z657⟩,⟨Z1743,Z7182,Z1743,Z1743⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4758 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4946 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z866,(R Z6342 u52 52),Z866,Z866⟩,⟨Z1966,(R Z7491 u28 28),Z1966,Z1966⟩,Z3385⟩,⟨⟨Z290,(R Z5138 u84 84),Z290,Z290⟩,⟨(R Z1123 u88 88),(R Z6842 u28 28),(R Z1123 u88 88),(R Z1123 u88 88)⟩,(R (R u107 Z2241 107) u123 123),(R Z3975 u76 76)⟩,⟨⟨Z461,(R Z5376 u90 90),Z461,Z461⟩,⟨(R Z1495 u125 125),(R Z7048 u40 40),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u108 Z2499 108),(R Z4447 u96 96)⟩,⟨⟨Z691,(R (R Z5641 u60 60) u96 96),Z691,Z691⟩,⟨Z1771,(R Z7217 u28 28),Z1771,Z1771⟩,(R u126 Z2807 126),(R (R Z4788 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4996,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,(R Z6634 u40 40),Z926,Z926⟩,⟨(R u71 Z2007 71),(R (R Z7592 u28 28) u40 40),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3470⟩,⟨⟨(R u71 Z322 71),(R Z5198 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),(R Z6891 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2325,Z4103⟩,⟨⟨(R Z519 u43 43),(R Z5486 u60 60),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u127 Z1594 127),(R Z7080 u52 52),(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2560,Z4623⟩,⟨⟨(R u7 Z719 7),Z5683,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1850,Z7275,Z1850,Z1850⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z4830 u76 76) u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5061 u84 84),Z141,Z141⟩,⟨(R u24 Z982 24),(R Z6738 u28 28),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u57 Z2093 57),(R Z7748 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3545⟩,⟨⟨(R u24 (R u7 Z340 7) 24),Z5250,(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨Z1368,Z6919,Z1368,Z1368⟩,(R u126 Z2391 126),(R (R Z4182 u60 60) u84 84)⟩,⟨⟨Z621,(R Z5530 u60 60),Z621,Z621⟩,⟨(R u65 Z1700 65),(R Z7147 u40 40),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2629,(R (R Z4733 u76 76) u84 84)⟩,⟨⟨Z758,(R Z5766 u60 60),Z758,Z758⟩,⟨Z1893,Z7336,Z1893,Z1893⟩,(R u126 Z3207 126),(R Z4862 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4919 u60 60) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z819 1),Z6030,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z7447 u28 28),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,Z3351⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5119 u84 84) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,Z6773,Z1076,Z1076⟩,(R u108 Z2175 108),Z3753⟩,⟨⟨(R u65 Z427 65),(R (R Z5346 u90 90) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R (R Z6996 u28 28) u40 40),Z1447,Z1447⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z4363 u60 60)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5609 u96 96),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1753,Z7189,Z1753,Z1753⟩,(R (R Z2718 u84 84) u120 120),(R (R (R Z4766 u60 60) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4967,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z879,(R Z6382 u40 40),Z879,Z879⟩,⟨Z1972,(R Z7523 u28 28),Z1972,Z1972⟩,Z3413⟩,⟨⟨Z294,(R Z5150 u84 84),Z294,Z294⟩,⟨Z1127,Z6849,Z1127,Z1127⟩,(R u108 (R u107 Z2273 107) 108),(R (R Z3999 u76 76) u96 96)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5399 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1499 u125 125),Z7061,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u57 Z2512 57),Z4473⟩,⟨⟨Z699,Z5655,Z699,Z699⟩,⟨(R Z1791 u43 43),Z7224,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u56 (R u55 Z2826 55) 56),(R (R Z4793 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5013,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z942 u23 23),(R (R Z6682 u40 40) u52 52),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u71 Z2018 71),(R Z7613 u40 40),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3491⟩,⟨⟨(R u71 Z327 71),(R (R Z5206 u60 60) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1274 121),Z6895,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2342 u125 125),(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R Z540 u76 76),(R Z5504 u60 60),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1600 u96 96),(R Z7093 u52 52),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z4641 u60 60)⟩,⟨⟨(R u7 Z725 7),(R Z5691 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1856,(R (R Z7285 u40 40) u52 52),Z1856,Z1856⟩,(R u57 Z3033 57),(R Z4838 u76 76)⟩⟩,⟨⟨⟨Z160,(R Z5067 u84 84),Z160,Z160⟩,⟨(R Z1044 u23 23),Z6745,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u121 Z2117 121),(R (R Z7754 u28 28) u40 40),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3611⟩,⟨⟨(R u71 Z364 71),(R Z5266 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1373,Z6926,Z1373,Z1373⟩,Z2401,(R Z4203 u96 96)⟩,⟨⟨Z629,(R Z5549 u60 60),Z629,Z629⟩,⟨Z1706,Z7155,Z1706,Z1706⟩,Z2642,(R (R Z4738 u76 76) u96 96)⟩,⟨⟨Z771,Z5817,Z771,Z771⟩,⟨Z1899,(R Z7356 u28 28),Z1899,Z1899⟩,(R u127 Z3247 127),(R Z4879 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4899 u60 60) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z780,(R Z5845 u60 60),Z780,Z780⟩,⟨Z1908,Z7377,Z1908,Z1908⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z165,(R (R Z5078 u84 84) u90 90),Z165,Z165⟩,⟨Z1054,Z6751,Z1054,Z1054⟩,⟨(R u121 Z2126 121),(R Z7806 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3644⟩,⟨⟨Z387,Z5294,Z387,Z387⟩,⟨Z1384,Z6939,Z1384,Z1384⟩,(R u127 Z2430 127),Z4239⟩,⟨⟨Z647,(R Z5582 u60 60),Z647,Z647⟩,⟨Z1723,(R Z7164 u40 40),Z1723,Z1723⟩,(R (R Z2661 u119 119) u123 123),(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4931,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z6138,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1953,Z7461,Z1953,Z1953⟩,Z3359⟩,⟨⟨Z268,(R (R (R Z5125 u60 60) u84 84) u96 96),Z268,Z268⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6791 u52 52),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u108 (R u107 Z2219 107) 108),Z3854⟩,⟨⟨Z440,(R Z5355 u90 90),Z440,Z440⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7020 u52 52),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u108 Z2487 108),Z4403⟩,⟨⟨Z681,(R Z5626 u96 96),Z681,Z681⟩,⟨Z1759,(R Z7197 u40 40),Z1759,Z1759⟩,(R (R Z2766 u119 119) u125 125),(R Z4776 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4979 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,(R Z6486 u52 52),Z909,Z909⟩,⟨Z1977,(R Z7550 u52 52),Z1977,Z1977⟩,Z3428⟩,⟨⟨(R u7 Z308 7),(R Z5172 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u24 Z1193 24),(R Z6881 u52 52),(R u24 Z1193 24),(R u24 Z1193 24)⟩,Z2295,(R (R Z4042 u60 60) u76 76)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5431 u96 96),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1553,Z7068,Z1553,Z1553⟩,(R u121 Z2542 121),Z4531⟩,⟨⟨Z704,Z5664,Z704,Z704⟩,⟨Z1818,(R Z7254 u28 28),Z1818,Z1818⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z4813 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5034 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z966 u84 84),Z6719,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2079 u120 120),(R Z7668 u40 40),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3503⟩,⟨⟨(R u71 Z332 71),(R Z5240 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1282 u90 90),Z6904,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u126 Z2377 126),(R (R Z4139 u84 84) u96 96)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z5515 u96 96),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R u1 Z1666 1),(R Z7105 u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2605,Z4675⟩,⟨⟨(R u71 Z742 71),Z5725,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u108 Z1862 108),(R Z7305 u52 52),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u126 Z3200 126),(R Z4845 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4908 u84 84) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z807 u76 76) u96 96),Z5974,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1919,(R Z7413 u28 28),Z1919,Z1919⟩,Z3318⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5100 u60 60) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1064,Z6757,Z1064,Z1064⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R Z7825 u40 40) u52 52),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,Z3651⟩,⟨⟨(R u1 Z401 1),(R (R Z5327 u90 90) u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1392 u123 123),(R Z6949 u28 28),(R Z1392 u123 123),(R Z1392 u123 123)⟩,(R u107 Z2440 107),(R Z4275 u90 90)⟩,⟨⟨Z652,(R Z5591 u96 96),Z652,Z652⟩,⟨Z1731,(R Z7178 u28 28),Z1731,Z1731⟩,Z2694,(R (R Z4754 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4941 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z6214 u40 40),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1962,(R Z7469 u40 40),Z1962,Z1962⟩,Z3378⟩,⟨⟨Z287,(R Z5132 u84 84),Z287,Z287⟩,⟨Z1112,Z6811,Z1112,Z1112⟩,(R u107 Z2226 107),(R Z3903 u84 84)⟩,⟨⟨Z456,(R (R Z5361 u60 60) u90 90),Z456,Z456⟩,⟨Z1485,(R Z7043 u28 28),Z1485,Z1485⟩,(R u108 Z2493 108),(R Z4427 u96 96)⟩,⟨⟨Z687,(R Z5632 u96 96),Z687,Z687⟩,⟨Z1763,(R Z7210 u40 40),Z1763,Z1763⟩,(R (R Z2771 u119 119) u125 125),(R (R Z4782 u60 60) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4985 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z6582 u40 40),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R Z7589 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3446⟩,⟨⟨(R u71 Z319 71),(R (R Z5188 u60 60) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u56 (R u24 Z1202 24) 56),Z6887,(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z4083⟩,⟨⟨(R Z515 u43 43),(R Z5452 u60 60),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1590,Z7075,Z1590,Z1590⟩,(R u121 Z2550 121),Z4571⟩,⟨⟨(R u7 Z713 7),(R Z5670 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1845,(R Z7267 u40 40),Z1845,Z1845⟩,(R u121 Z2961 121),(R (R Z4824 u60 60) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5052 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u24 Z971 24),(R Z6729 u52 52),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2083,(R (R Z7743 u28 28) u40 40),Z2083,Z2083⟩,Z3519⟩,⟨⟨(R u7 Z336 7),(R (R Z5245 u60 60) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6911,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u126 Z2386 126),(R Z4162 u84 84)⟩,⟨⟨Z615,Z5526,Z615,Z615⟩,⟨(R u65 Z1694 65),(R (R Z7132 u28 28) u40 40),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2611,(R Z4701 u60 60)⟩,⟨⟨(R u71 Z749 71),(R Z5745 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1871,Z7325,Z1871,Z1871⟩,(R u126 Z3204 126),(R (R Z4857 u60 60) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4914 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,Z6002,Z811,Z811⟩,⟨Z1923,(R Z7444 u28 28),Z1923,Z1923⟩,Z3323⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5113 u60 60) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1073,(R Z6762 u52 52),Z1073,Z1073⟩,(R u108 Z2166 108),Z3666⟩,⟨⟨(R u65 Z421 65),(R (R Z5342 u90 90) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6972 u28 28),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u127 (R u107 Z2446 107) 127),Z4327⟩,⟨⟨Z663,(R (R Z5596 u60 60) u96 96),Z663,Z663⟩,⟨Z1744,(R Z7183 u40 40),Z1744,Z1744⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4760 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4950 u60 60) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z869,Z6350,Z869,Z869⟩,⟨Z1968,Z7494,Z1968,Z1968⟩,Z3386⟩,⟨⟨Z291,(R Z5142 u84 84),Z291,Z291⟩,⟨(R Z1124 u88 88),(R (R Z6843 u28 28) u40 40),(R Z1124 u88 88),(R Z1124 u88 88)⟩,(R u108 (R u107 Z2269 107) 108),(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z462,(R (R Z5380 u60 60) u90 90),Z462,Z462⟩,⟨(R Z1496 u125 125),Z7050,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2504,(R Z4451 u96 96)⟩,⟨⟨Z692,(R (R Z5645 u60 60) u96 96),Z692,Z692⟩,⟨(R Z1787 u43 43),Z7219,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u126 Z2815 126),(R (R Z4789 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4997,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z932,(R Z6646 u52 52),Z932,Z932⟩,⟨(R u71 Z2010 71),(R Z7594 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3471⟩,⟨⟨(R u71 Z324 71),(R Z5201 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),Z6892,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2332,(R Z4115 u60 60)⟩,⟨⟨Z531,Z5488,Z531,Z531⟩,⟨(R u127 Z1595 127),Z7082,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z4627⟩,⟨⟨(R u7 Z720 7),(R Z5685 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u108 Z1852 108),(R Z7276 u52 52),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4831 u76 76) u96 96)⟩⟩,⟨⟨⟨Z155,(R Z5063 u84 84),Z155,Z155⟩,⟨Z1023,Z6741,Z1023,Z1023⟩,⟨(R u57 Z2100 57),(R (R Z7749 u28 28) u40 40),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3550⟩,⟨⟨(R u24 (R u7 Z342 7) 24),Z5252,(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨Z1369,Z6920,Z1369,Z1369⟩,(R u126 Z2393 126),(R (R Z4183 u60 60) u84 84)⟩,⟨⟨Z625,(R Z5540 u60 60),Z625,Z625⟩,⟨(R u65 Z1701 65),Z7149,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u55 Z2630 55),(R Z4734 u76 76)⟩,⟨⟨Z761,(R Z5772 u60 60),Z761,Z761⟩,⟨Z1894,Z7337,Z1894,Z1894⟩,(R u126 Z3208 126),(R (R Z4866 u60 60) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4921 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z6074,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R Z7448 u28 28) u40 40),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,Z3352⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5120 u84 84) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u24 Z1077 24),(R Z6777 u52 52),(R u24 Z1077 24),(R u24 Z1077 24)⟩,(R u108 Z2177 108),Z3754⟩,⟨⟨(R u65 Z428 65),(R (R Z5348 u90 90) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R (R Z6999 u28 28) u52 52),Z1461,Z1461⟩,(R (R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64) u176 176),(R Z4369 u96 96)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5610 u96 96),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1755,(R Z7192 u28 28),Z1755,Z1755⟩,Z2719,(R (R Z4768 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4968,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z882,(R Z6394 u52 52),Z882,Z882⟩,⟨Z1973,(R Z7524 u28 28),Z1973,Z1973⟩,Z3422⟩,⟨⟨Z295,(R Z5151 u84 84),Z295,Z295⟩,⟨(R Z1128 u88 88),(R Z6854 u52 52),(R Z1128 u88 88),(R Z1128 u88 88)⟩,(R u108 (R u107 Z2274 107) 108),(R Z4018 u76 76)⟩,⟨⟨(R Z488 u76 76),(R (R Z5401 u60 60) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 Z1535 126),Z7062,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u57 Z2518 57),Z4475⟩,⟨⟨Z700,Z5657,Z700,Z700⟩,⟨(R u107 Z1793 107),(R Z7225 u52 52),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u56 (R u55 Z2828 55) 56),(R (R Z4795 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5014,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z943 u23 23),(R Z6702 u52 52),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2057,(R (R Z7625 u40 40) u52 52),Z2057,Z2057⟩,Z3495⟩,⟨⟨(R u71 Z328 71),Z5210,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),(R Z6896 u40 40),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2344 u125 125),(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z547,(R Z5509 u96 96),Z547,Z547⟩,⟨(R u24 Z1614 24),(R Z7097 u28 28),(R u24 Z1614 24),(R u24 Z1614 24)⟩,Z2589,(R Z4643 u60 60)⟩,⟨⟨(R u71 Z733 71),Z5694,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1857,(R Z7290 u52 52),Z1857,Z1857⟩,(R u108 Z3114 108),(R Z4839 u76 76)⟩⟩,⟨⟨⟨Z161,(R Z5068 u84 84),Z161,Z161⟩,⟨(R Z1046 u23 23),(R Z6746 u52 52),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u121 Z2119 121),(R (R Z7757 u28 28) u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3613⟩,⟨⟨(R u71 Z365 71),(R Z5275 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1375,(R Z6927 u40 40),Z1375,Z1375⟩,Z2405,Z4207⟩,⟨⟨Z631,Z5559,Z631,Z631⟩,⟨Z1712,(R Z7156 u52 52),Z1712,Z1712⟩,Z2643,(R Z4740 u76 76)⟩,⟨⟨Z773,(R Z5821 u60 60),Z773,Z773⟩,⟨Z1900,(R (R Z7357 u28 28) u40 40),Z1900,Z1900⟩,(R u127 (R (R (R Z3258 u119 119) u123 123) u125 125) 127),(R (R Z4881 u60 60) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4904 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z783,(R Z5848 u60 60),Z783,Z783⟩,⟨Z1909,(R Z7386 u52 52),Z1909,Z1909⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5080 u84 84) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1056,Z6752,Z1056,Z1056⟩,⟨(R u121 Z2128 121),(R (R Z7810 u40 40) u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3645⟩,⟨⟨(R u1 Z389 1),(R Z5296 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1389 u123 123),Z6940,(R Z1389 u123 123),(R Z1389 u123 123)⟩,(R u127 (R u107 Z2433 107) 127),(R Z4247 u60 60)⟩,⟨⟨Z649,(R Z5587 u96 96),Z649,Z649⟩,⟨Z1724,(R (R Z7165 u40 40) u52 52),Z1724,Z1724⟩,(R Z2663 u123 123),(R (R Z4749 u60 60) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4935 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z6150 u40 40),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1954,(R Z7463 u40 40),Z1954,Z1954⟩,Z3372⟩,⟨⟨Z269,(R Z5127 u84 84),Z269,Z269⟩,⟨Z1108,(R Z6796 u28 28),Z1108,Z1108⟩,(R u108 (R u107 Z2220 107) 108),Z3866⟩,⟨⟨Z450,(R Z5356 u90 90),Z450,Z450⟩,⟨Z1475,Z7038,Z1475,Z1475⟩,Z2488,(R Z4415 u60 60)⟩,⟨⟨Z683,(R Z5627 u96 96),Z683,Z683⟩,⟨Z1760,Z7199,Z1760,Z1760⟩,(R (R Z2767 u119 119) u125 125),(R Z4777 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4981 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z6542 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R (R Z7559 u40 40) u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3430⟩,⟨⟨(R u7 Z315 7),(R (R Z5176 u60 60) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u56 (R u24 Z1195 24) 56),Z6884,(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,Z2310,Z4056⟩,⟨⟨Z493,(R Z5437 u96 96),Z493,Z493⟩,⟨Z1554,Z7069,Z1554,Z1554⟩,(R u121 Z2544 121),Z4535⟩,⟨⟨Z705,Z5666,Z705,Z705⟩,⟨Z1822,(R (R Z7255 u28 28) u52 52),Z1822,Z1822⟩,(R u121 Z2951 121),(R Z4816 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5036,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z967 u84 84),(R Z6721 u28 28),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2080 u120 120),(R Z7671 u52 52),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3505⟩,⟨⟨(R u71 Z333 71),(R Z5241 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6905,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u126 Z2380 126),(R Z4142 u84 84)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z5519 u60 60) u96 96),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u1 Z1672 1),(R Z7129 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2607,Z4679⟩,⟨⟨(R u71 Z745 71),(R Z5730 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1863,Z7313,Z1863,Z1863⟩,(R u126 Z3201 126),(R (R Z4847 u60 60) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4909 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z808 u96 96),Z5978,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1920,Z7416,Z1920,Z1920⟩,Z3319⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z5103 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1067,Z6758,Z1067,Z1067⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7834 u40 40),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3661⟩,⟨⟨(R u1 Z402 1),(R Z5328 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1393 u123 123),(R Z6961 u28 28),(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R u127 Z2441 127),(R Z4283 u90 90)⟩,⟨⟨Z653,(R Z5592 u96 96),Z653,Z653⟩,⟨Z1734,Z7180,Z1734,Z1734⟩,Z2695,(R (R (R Z4755 u76 76) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4944 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z6226 u52 52),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1963,(R Z7472 u52 52),Z1963,Z1963⟩,Z3382⟩,⟨⟨Z288,(R Z5134 u84 84),Z288,Z288⟩,⟨Z1119,(R Z6816 u52 52),Z1119,Z1119⟩,(R u107 Z2228 107),Z3931⟩,⟨⟨Z459,(R (R Z5371 u60 60) u90 90),Z459,Z459⟩,⟨Z1487,Z7045,Z1487,Z1487⟩,(R u108 Z2497 108),(R Z4431 u96 96)⟩,⟨⟨Z689,(R Z5634 u96 96),Z689,Z689⟩,⟨Z1764,Z7212,Z1764,Z1764⟩,(R u126 Z2803 126),(R (R (R Z4786 u76 76) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4989 u60 60) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z915 u90 90),(R Z6610 u40 40),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u55 (R u7 Z1996 7) 55),(R Z7590 u28 28),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,Z3447⟩,⟨⟨(R u71 Z320 71),(R (R Z5195 u90 90) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u24 (R Z1203 u23 23) 24),Z6888,(R u24 (R Z1203 u23 23) 24),(R u24 (R Z1203 u23 23) 24)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z4091⟩,⟨⟨(R Z517 u43 43),(R Z5462 u60 60),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1591,(R Z7077 u40 40),Z1591,Z1591⟩,(R u121 Z2551 121),Z4575⟩,⟨⟨(R u7 Z714 7),Z5681,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1847,Z7269,Z1847,Z1847⟩,(R u121 Z2962 121),(R (R Z4826 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5057 u84 84) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,Z6731,Z973,Z973⟩,⟨(R u57 Z2089 57),(R Z7745 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3521⟩,⟨⟨(R u24 (R u7 Z337 7) 24),Z5247,(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨Z1341,(R Z6912 u40 40),Z1341,Z1341⟩,(R u126 Z2388 126),(R Z4167 u84 84)⟩,⟨⟨Z618,Z5527,Z618,Z618⟩,⟨(R u65 Z1695 65),(R (R Z7135 u28 28) u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2612,(R Z4703 u60 60)⟩,⟨⟨(R u71 Z751 71),(R Z5748 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1874,Z7326,Z1874,Z1874⟩,(R u126 Z3205 126),(R Z4860 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4915 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z6010 u40 40),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,(R Z7445 u28 28),Z1924,Z1924⟩,Z3326⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5115 u84 84) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1074,(R Z6769 u28 28),Z1074,Z1074⟩,Z2171,Z3670⟩,⟨⟨(R u65 Z422 65),(R (R Z5344 u90 90) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6976,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,Z2454,Z4331⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5600 u96 96),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1746,Z7185,Z1746,Z1746⟩,(R Z2716 u84 84),(R (R Z4761 u76 76) u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4964 u60 60),Z35,Z35⟩,⟨Z875,Z6370,Z875,Z875⟩,⟨Z1969,(R Z7499 u52 52),Z1969,Z1969⟩,Z3388⟩,⟨⟨Z292,(R (R Z5146 u60 60) u84 84),Z292,Z292⟩,⟨(R Z1125 u88 88),(R Z6845 u28 28),(R Z1125 u88 88),(R Z1125 u88 88)⟩,(R u108 (R u107 Z2270 107) 108),(R Z3983 u76 76)⟩,⟨⟨Z473,(R (R Z5395 u60 60) u90 90),Z473,Z473⟩,⟨(R Z1497 u125 125),(R Z7051 u52 52),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2507,(R (R Z4462 u60 60) u96 96)⟩,⟨⟨Z693,(R (R Z5648 u60 60) u96 96),Z693,Z693⟩,⟨Z1788,Z7220,Z1788,Z1788⟩,(R u126 Z2816 126),(R (R Z4791 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5000 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z938 u23 23),(R Z6654 u40 40),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u71 Z2012 71),(R (R Z7595 u28 28) u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3472⟩,⟨⟨(R u71 Z325 71),(R Z5202 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1244 57),Z6893,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2334,(R Z4116 u60 60)⟩,⟨⟨(R u107 Z535 107),(R Z5492 u60 60),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u127 Z1597 127),(R Z7090 u40 40),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z4631⟩,⟨⟨(R u7 Z722 7),Z5687,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1854,(R Z7278 u40 40),Z1854,Z1854⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4832 u76 76) u96 96)⟩⟩,⟨⟨⟨Z156,(R Z5065 u84 84),Z156,Z156⟩,⟨Z1032,Z6742,Z1032,Z1032⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7751 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3606⟩,⟨⟨(R u71 Z361 71),Z5253,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1370,(R Z6922 u28 28),Z1370,Z1370⟩,(R u126 Z2394 126),(R Z4191 u90 90)⟩,⟨⟨Z626,Z5543,Z626,Z626⟩,⟨(R u65 Z1703 65),Z7152,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u55 Z2632 55),(R (R Z4735 u76 76) u90 90)⟩,⟨⟨Z762,(R Z5777 u60 60),Z762,Z762⟩,⟨Z1895,(R Z7354 u28 28),Z1895,Z1895⟩,(R u126 Z3209 126),(R Z4876 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4924 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z6082 u40 40),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z7450 u28 28),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,Z3353⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5121 u84 84) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u24 Z1079 24),(R Z6783 u28 28),(R u24 Z1079 24),(R u24 Z1079 24)⟩,Z2187,Z3756⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5350 u60 60) u90 90) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7002,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2482,(R Z4371 u96 96)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5611 u96 96),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1756,Z7193,Z1756,Z1756⟩,(R u55 Z2735 55),(R (R Z4771 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4969,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z885,(R Z6410 u28 28),Z885,Z885⟩,⟨Z1974,(R (R Z7526 u28 28) u40 40),Z1974,Z1974⟩,Z3424⟩,⟨⟨Z296,(R (R Z5155 u60 60) u84 84),Z296,Z296⟩,⟨(R u71 Z1167 71),(R Z6864 u40 40),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u108 (R u107 Z2276 107) 108),(R Z4019 u76 76)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5406 u60 60) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u126 Z1536 126),(R Z7063 u40 40),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2535 121),(R Z4505 u60 60)⟩,⟨⟨Z701,Z5658,Z701,Z701⟩,⟨(R u107 Z1805 107),(R Z7249 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u57 Z2945 57),(R (R (R Z4797 u60 60) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5015,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z956,Z6713,Z956,Z956⟩,⟨Z2069,(R Z7645 u28 28),Z2069,Z2069⟩,Z3498⟩,⟨⟨(R u71 Z329 71),(R Z5235 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),Z6898,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2345 u125 125),(R Z4131 u84 84)⟩,⟨⟨Z548,(R Z5511 u96 96),Z548,Z548⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z7100,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2596,Z4655⟩,⟨⟨(R u71 Z736 71),(R Z5696 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u108 Z1858 108),(R Z7297 u28 28),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u108 Z3116 108),(R Z4841 u76 76)⟩⟩,⟨⟨⟨Z162,(R Z5069 u84 84),Z162,Z162⟩,⟨(R Z1049 u23 23),Z6748,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z7760 u28 28) u40 40),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3633⟩,⟨⟨(R u71 Z367 71),Z5285,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1378,(R Z6930 u52 52),Z1378,Z1378⟩,(R (R Z2426 u43 43) u63 63),Z4211⟩,⟨⟨Z632,(R Z5564 u60 60),Z632,Z632⟩,⟨Z1714,(R Z7158 u40 40),Z1714,Z1714⟩,Z2649,(R Z4741 u76 76)⟩,⟨⟨Z774,(R Z5826 u60 60),Z774,Z774⟩,⟨Z1902,(R (R Z7360 u28 28) u52 52),Z1902,Z1902⟩,(R u127 (R (R (R Z3259 u119 119) u123 123) u125 125) 127),(R Z4883 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4905 u84 84) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z5858 u60 60),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1911,Z7404,Z1911,Z1911⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z189 u76 76),(R (R Z5081 u84 84) u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1058,(R Z6754 u28 28),Z1058,Z1058⟩,⟨Z2136,(R Z7815 u52 52),Z2136,Z2136⟩,Z3647⟩,⟨⟨(R u1 Z392 1),(R Z5301 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1390 u123 123),(R Z6941 u40 40),(R Z1390 u123 123),(R Z1390 u123 123)⟩,(R u107 Z2438 107),(R (R Z4263 u90 90) u96 96)⟩,⟨⟨Z650,(R Z5588 u96 96),Z650,Z650⟩,⟨Z1726,(R Z7170 u52 52),Z1726,Z1726⟩,(R (R Z2664 u119 119) u123 123),(R (R Z4751 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4939 u90 90) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z6162 u52 52),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1957,(R Z7466 u52 52),Z1957,Z1957⟩,Z3373⟩,⟨⟨Z270,(R Z5128 u84 84),Z270,Z270⟩,⟨Z1109,(R Z6804 u52 52),Z1109,Z1109⟩,(R u108 (R u107 Z2222 107) 108),Z3868⟩,⟨⟨Z452,(R Z5357 u90 90),Z452,Z452⟩,⟨Z1476,Z7039,Z1476,Z1476⟩,Z2489,(R Z4422 u96 96)⟩,⟨⟨Z684,(R Z5628 u96 96),Z684,Z684⟩,⟨Z1761,(R Z7200 u52 52),Z1761,Z1761⟩,(R (R Z2769 u119 119) u125 125),(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4983 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z6550 u28 28) u40 40),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z7568 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3443⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5181 u60 60) u84 84),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u56 (R u24 Z1197 24) 56),Z6885,(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,Z2313,(R Z4059 u90 90)⟩,⟨⟨Z499,(R (R Z5441 u60 60) u96 96),Z499,Z499⟩,⟨(R Z1574 u23 23),(R Z7072 u28 28),(R Z1574 u23 23),(R Z1574 u23 23)⟩,(R u121 Z2547 121),Z4539⟩,⟨⟨(R u7 Z707 7),Z5667,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1839 u40 40) u44 44) u52 52) u164 164),(R Z7260 u40 40),(R (R (R (R Z1839 u40 40) u44 44) u52 52) u164 164),(R (R (R (R Z1839 u40 40) u44 44) u52 52) u164 164)⟩,(R u121 Z2952 121),(R Z4818 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5040 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z968 u84 84),Z6724,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2081 u120 120),(R (R Z7680 u40 40) u52 52),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3506⟩,⟨⟨Z334,(R Z5242 u96 96),Z334,Z334⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6907 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u126 Z2382 126),(R Z4150 u84 84)⟩,⟨⟨Z599,Z5521,Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z7130 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2608,(R Z4687 u60 60)⟩,⟨⟨(R u71 Z746 71),(R Z5736 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u108 Z1864 108),Z7314,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u126 Z3202 126),(R Z4849 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4911 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z809 u76 76) u96 96),(R Z5990 u28 28),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1921,(R Z7421 u52 52),Z1921,Z1921⟩,Z3321⟩,⟨⟨Z194,(R Z5107 u84 84),Z194,Z194⟩,⟨Z1070,(R Z6759 u40 40),Z1070,Z1070⟩,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z3663⟩,⟨⟨(R u65 Z415 65),(R (R Z5338 u60 60) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),Z6964,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,(R u127 Z2443 127),(R Z4295 u90 90)⟩,⟨⟨Z654,(R Z5593 u96 96),Z654,Z654⟩,⟨Z1740,Z7181,Z1740,Z1740⟩,(R Z2713 u120 120),(R (R Z4756 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4945 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,Z6266,Z864,Z864⟩,⟨Z1965,(R (R Z7481 u40 40) u52 52),Z1965,Z1965⟩,Z3384⟩,⟨⟨Z289,(R (R Z5136 u60 60) u84 84),Z289,Z289⟩,⟨Z1121,(R Z6841 u28 28),Z1121,Z1121⟩,(R u107 Z2233 107),(R Z3974 u76 76)⟩,⟨⟨Z460,(R Z5374 u90 90),Z460,Z460⟩,⟨Z1490,Z7046,Z1490,Z1490⟩,(R u108 Z2498 108),(R Z4439 u96 96)⟩,⟨⟨Z690,(R (R Z5636 u60 60) u96 96),Z690,Z690⟩,⟨Z1768,(R Z7213 u52 52),Z1768,Z1768⟩,(R u126 Z2806 126),(R (R Z4787 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4994,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z6622 u52 52),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u55 (R u7 Z1997 7) 55),(R Z7591 u28 28),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,Z3469⟩,⟨⟨(R u71 Z321 71),(R Z5196 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,Z6889,Z1235,Z1235⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4095⟩,⟨⟨(R Z518 u43 43),(R Z5471 u60 60),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u127 Z1592 127),Z7079,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2556,(R Z4583 u60 60)⟩,⟨⟨(R u7 Z716 7),Z5682,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u108 Z1849 108),(R Z7273 u40 40),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u121 Z2963 121),(R (R Z4828 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5060 u84 84) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u24 Z976 24),Z6733,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u57 Z2091 57),(R (R Z7746 u28 28) u52 52),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3524⟩,⟨⟨(R u7 Z339 7),Z5248,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,Z6914,Z1358,Z1358⟩,(R u126 Z2390 126),(R Z4176 u84 84)⟩,⟨⟨Z620,Z5528,Z620,Z620⟩,⟨(R u65 Z1698 65),Z7138,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2613,(R Z4715 u60 60)⟩,⟨⟨Z754,Z5761,Z754,Z754⟩,⟨Z1879,(R Z7330 u52 52),Z1879,Z1879⟩,(R u126 Z3206 126),(R Z4861 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4916 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z6022 u52 52),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1931,(R Z7446 u28 28),Z1931,Z1931⟩,Z3328⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5117 u84 84) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1075,Z6772,Z1075,Z1075⟩,(R u108 Z2173 108),Z3752⟩,⟨⟨(R u65 Z424 65),(R (R Z5345 u90 90) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R Z6994 u28 28),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64) u176 176),Z4343⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5606 u60 60) u96 96),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1750,Z7188,Z1750,Z1750⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4762 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4966 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z877,Z6374,Z877,Z877⟩,⟨Z1971,(R Z7502 u28 28),Z1971,Z1971⟩,Z3390⟩,⟨⟨Z293,(R Z5149 u84 84),Z293,Z293⟩,⟨(R Z1126 u88 88),(R (R Z6846 u28 28) u52 52),(R Z1126 u88 88),(R Z1126 u88 88)⟩,(R u108 (R u107 Z2271 107) 108),(R Z3995 u76 76)⟩,⟨⟨Z484,(R Z5397 u90 90),Z484,Z484⟩,⟨(R Z1498 u125 125),(R Z7058 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u57 Z2509 57),(R (R Z4463 u60 60) u96 96)⟩,⟨⟨Z695,Z5653,Z695,Z695⟩,⟨(R Z1790 u43 43),(R Z7222 u40 40),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u126 Z2818 126),(R (R Z4792 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5010 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z940 u23 23),(R Z6666 u52 52),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u71 Z2016 71),(R Z7603 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3489⟩,⟨⟨(R u71 Z326 71),(R Z5204 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),Z6894,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2336,(R Z4123 u84 84)⟩,⟨⟨(R u107 Z538 107),(R Z5497 u60 60),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u127 Z1598 127),Z7092,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4635⟩,⟨⟨(R u7 Z723 7),Z5688,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u108 Z1855 108),(R Z7284 u40 40),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u126 (R u121 Z2997 121) 126),(R (R (R Z4836 u60 60) u76 76) u96 96)⟩⟩,⟨⟨⟨Z159,(R Z5066 u84 84),Z159,Z159⟩,⟨Z1041,(R Z6743 u40 40),Z1041,Z1041⟩,⟨(R u121 Z2115 121),(R (R Z7752 u28 28) u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3609⟩,⟨⟨(R u71 Z362 71),(R Z5256 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1372,Z6925,Z1372,Z1372⟩,Z2396,Z4199⟩,⟨⟨Z628,Z5544,Z628,Z628⟩,⟨(R u65 Z1704 65),(R Z7153 u40 40),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2633,(R Z4737 u76 76)⟩,⟨⟨Z770,(R Z5784 u60 60),Z770,Z770⟩,⟨Z1897,(R Z7355 u28 28),Z1897,Z1897⟩,(R u126 (R Z3210 u125 125) 126),(R Z4877 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4927,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z6094 u52 52),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1951,(R (R Z7451 u28 28) u52 52),Z1951,Z1951⟩,Z3355⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5122 u84 84) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,Z6786,Z1082,Z1082⟩,(R u108 (R u107 Z2216 107) 108),Z3757⟩,⟨⟨(R u65 Z431 65),(R Z5352 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z7003,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u108 Z2485 108),Z4383⟩,⟨⟨Z679,(R (R Z5615 u60 60) u96 96),Z679,Z679⟩,⟨Z1757,Z7194,Z1757,Z1757⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4772 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4972,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z887,(R Z6430 u40 40),Z887,Z887⟩,⟨Z1975,(R (R Z7529 u28 28) u52 52),Z1975,Z1975⟩,Z3425⟩,⟨⟨(R u7 Z302 7),(R Z5165 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),(R Z6872 u52 52),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u108 Z2280 108),(R Z4022 u76 76)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5413 u60 60) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 Z1546 126),Z7065,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2538 121),(R Z4506 u60 60)⟩,⟨⟨Z702,Z5659,Z702,Z702⟩,⟨(R u107 Z1808 107),(R Z7250 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u57 Z2946 57),(R Z4803 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z5019 u60 60),Z88,Z88⟩,⟨Z958,Z6714,Z958,Z958⟩,⟨(R Z2077 u120 120),(R (R Z7647 u28 28) u40 40),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3500⟩,⟨⟨(R u71 Z330 71),(R Z5237 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),(R Z6899 u52 52),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2346 u125 125),(R Z4136 u84 84)⟩,⟨⟨Z551,(R Z5513 u96 96),Z551,Z551⟩,⟨Z1659,(R Z7102 u40 40),Z1659,Z1659⟩,Z2598,(R Z4665 u60 60)⟩,⟨⟨(R u71 Z739 71),(R Z5703 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u108 Z1859 108),Z7300,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u108 Z3117 108),(R Z4843 u76 76)⟩⟩,⟨⟨⟨Z163,(R (R Z5071 u60 60) u84 84),Z163,Z163⟩,⟨Z1051,Z6749,Z1051,Z1051⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R (R Z7761 u28 28) u40 40) u52 52),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3641⟩,⟨⟨(R u71 Z369 71),(R Z5290 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1379,Z6934,Z1379,Z1379⟩,(R (R Z2427 u43 43) u63 63),Z4215⟩,⟨⟨Z635,(R Z5570 u60 60),Z635,Z635⟩,⟨Z1717,Z7160,Z1717,Z1717⟩,Z2655,(R Z4743 u76 76)⟩,⟨⟨Z777,(R Z5833 u60 60),Z777,Z777⟩,⟨Z1903,Z7370,Z1903,Z1903⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R (R Z4887 u60 60) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22529 ok22529)
