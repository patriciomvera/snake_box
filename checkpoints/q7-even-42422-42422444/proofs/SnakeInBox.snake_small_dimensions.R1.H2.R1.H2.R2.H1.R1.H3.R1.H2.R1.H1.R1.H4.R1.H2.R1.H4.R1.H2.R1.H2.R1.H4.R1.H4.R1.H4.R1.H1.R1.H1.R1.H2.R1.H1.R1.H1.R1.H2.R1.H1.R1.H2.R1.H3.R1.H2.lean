import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s10869 : Store4 := (node (node (node (node (node (lf 548883) (lf 6510321741) (lf 136353133035596) (lf 91264163037210)) (node (lf 7046832167) (lf 925805) (lf 123158724870216) (lf 7046832167)) (node (lf 140750441873584) (lf 17249018097) (lf 16844980250) (lf 140750441873584)) (node (lf 101553901350691461298487368) (lf 3424613) (lf 12348604424) (lf 101553901350691461298487368))) (node (node (lf 5435957257) (lf 1827030) (lf 7379472334386467536924) (lf 101166210433062)) (node (lf 3154468903) (lf 16108085478) (lf 126457528238156) (lf 3154468903)) (node (lf 125358554284229) (lf 3244303) (lf 1130525563401519142) (lf 125358554284229)) (node (lf 121510599237781) (lf 3506553) (lf 81368826675212) (lf 121510599237781))) (node (node (lf 32437673631771) (lf 13134604257418583777348) (lf 131951865233436) (lf 12348686406)) (node (lf 1507476) (lf 2023651) (lf 9150621013826612281444) (lf 1507476)) (node (lf 57729796874309) (lf 3522881) (lf 16845832272) (lf 57729796874309)) (node (lf 5973401685) (lf 123155772080156) (lf 91264431472652) (lf 5973401685))) (node (node (lf 14765236372) (lf 66527500755017) (lf 131953878499386) (lf 118754235842640)) (node (lf 2048187) (lf 2039929) (lf 16844931084) (lf 2048187)) (node (lf 100344827939107644646129676) (lf 3424597) (lf 16845176906) (lf 100344827939107644646129676)) (node (lf 136903762043081) (lf 125356808634426) (lf 747678904822841364) (lf 136903762043081)))) (node (node (node (lf 73735) (lf 15101305045) (lf 1753174) (lf 12348882970)) (node (lf 162734700625928) (lf 7584194661) (lf 125357748158536) (lf 162734700625928)) (node (lf 42336097181763) (lf 17248952513) (lf 16845832224) (lf 42336097181763)) (node (lf 696403) (lf 3359083) (lf 107757508788232) (lf 696403))) (node (node (lf 5704491029) (lf 12986944728738600517664) (lf 7379562406379015110684) (lf 1071947978161831974)) (node (lf 7449600047) (lf 62129856716849) (lf 9150593983432754987092) (lf 7449600047)) (node (lf 98531217821735768226848774) (lf 3277079) (lf 16844898346) (lf 98531217821735768226848774)) (node (lf 990909030104334484) (lf 3375485) (lf 91262015455244) (lf 990909030104334484))) (node (node (lf 10404224882845128286226) (lf 61029942616135) (lf 105564659515436) (lf 12348883024)) (node (lf 16577405079) (lf 137455464104146) (lf 16844537864) (lf 16577405079)) (node (lf 48933703852041) (lf 3227975) (lf 138001460543550) (lf 48933703852041)) (node (lf 8120901719) (lf 10469212167) (lf 675621314945531924) (lf 8120901719))) (node (node (lf 6375612447) (lf 66527500738633) (lf 109964048269376) (lf 6375612447)) (node (lf 4362575917) (lf 1693419988130267224) (lf 137998776188950) (lf 4362575917)) (node (lf 15839494349) (lf 3391835) (lf 1130534363252768862) (lf 15839494349)) (node (lf 1117012018962530504) (lf 125357211287616) (lf 81368826855444) (lf 1117012018962530504)))) (node (node (node (lf 42334217805837) (lf 14832803997) (lf 131956697071716) (lf 5369315360)) (node (lf 10994520702001000833058) (lf 16175177957) (lf 131954818023496) (lf 10994520702001000833058)) (node (lf 55531042054213) (lf 3318163) (lf 16844980256) (lf 55531042054213)) (node (lf 102762974726248130400632900) (lf 3285391) (lf 6979895304) (lf 102762974726248130400632900))) (node (node (lf 10256777031044682629126) (lf 827491) (lf 8265042150715703230492) (lf 96761721258026)) (node (lf 7583834161) (lf 140753663541484) (lf 9150593984532266614870) (lf 7583834161)) (node (lf 57729259987013) (lf 3195179) (lf 16845176874) (lf 57729259987013)) (node (lf 122610110881943) (lf 3473789) (lf 118753161592844) (lf 122610110881943))) (node (node (lf 33537319477275) (lf 131407143526567) (lf 112161729380396) (lf 107757508804676)) (node (lf 135252279607446) (lf 8121147495) (lf 138001460477960) (lf 135252279607446)) (node (lf 1646788) (lf 3391821) (lf 1130534361105285182) (lf 1646788)) (node (lf 66526963769417) (lf 125355869110316) (lf 81369229377556) (lf 66526963769417))) (node (node (lf 4362346525) (lf 7584161865) (lf 131954281152576) (lf 4362346525)) (node (lf 35738356244527) (lf 1711431637323710524) (lf 137999849668634) (lf 35738356244527)) (node (lf 6376005711) (lf 3375457) (lf 101166210138120) (lf 6376005711)) (node (lf 1558297154291384394) (lf 123158724870216) (lf 82470351667222) (lf 1558297154291384394)))) (node (node (node (lf 1140957193) (lf 6510338127) (lf 136354877866086) (lf 91264163069990)) (node (lf 33538393350157) (lf 15906480301) (lf 117661435084876) (lf 33538393350157)) (node (lf 125908377215173) (lf 3195149) (lf 1130507971215212582) (lf 125908377215173)) (node (lf 121510599237843) (lf 3408249) (lf 118754235842568) (lf 121510599237843))) (node (node (lf 2214780937) (lf 1876069) (lf 117658213859356) (lf 130849266253866)) (node (lf 16107577516) (lf 974931) (lf 125359358771296) (lf 16107577516)) (node (lf 44535120453641) (lf 3309873) (lf 138000521019440) (lf 44535120453641)) (node (lf 1108004270019068054) (lf 94568469331996) (lf 118753161641996) (lf 1108004270019068054))) (node (node (lf 18143888187405) (lf 1108016365720846502) (lf 105565599039546) (lf 118753162035270)) (node (lf 1531963) (lf 2040055) (lf 138003608223752) (lf 1531963)) (node (lf 1679437) (lf 3178833) (lf 16845176902) (lf 1679437)) (node (lf 123709622509781) (lf 105565599039546) (lf 81368826773524) (lf 123709622509781))) (node (node (lf 1876141) (lf 7449698347) (lf 9150539933640156676168) (lf 1876141)) (node (lf 1441187619047702560) (lf 2105581) (lf 16845832218) (lf 1441187619047702560)) (node (lf 7449731143) (lf 3490145) (lf 4966400008) (lf 7449731143)) (node (lf 761941) (lf 116561923440716) (lf 4966318106) (lf 761941))))) (node (node (node (node (lf 548899) (lf 6510321693) (lf 123159530176596) (lf 91264431472666)) (node (lf 7046750217) (lf 893029) (lf 8486529204579442917448) (lf 7046750217)) (node (lf 5033746499) (lf 17249018081) (lf 138003608223770) (lf 5033746499)) (node (lf 101553310987325458780586000) (lf 3457381) (lf 12348686344) (lf 101553310987325458780586000))) (node (node (lf 5436088337) (lf 1843297) (lf 94568469331996) (lf 101166210678822)) (node (lf 4228243499) (lf 1966319) (lf 136353133035596) (lf 4228243499)) (node (lf 125358554316997) (lf 3293455) (lf 12348989482) (lf 125358554316997)) (node (lf 119311307415701) (lf 3539321) (lf 81369229328396) (lf 119311307415701))) (node (node (lf 32437539397651) (lf 15369789637) (lf 136349911810076) (lf 12348883014)) (node (lf 12819308711) (lf 2023635) (lf 126459138850916) (lf 12819308711)) (node (lf 44535120437257) (lf 3547567) (lf 138003608961118) (lf 44535120437257)) (node (lf 66526963769431) (lf 125354795368476) (lf 96760244813836) (lf 66526963769431))) (node (node (lf 2214846491) (lf 8121032807) (lf 7822320312737077985344) (lf 1071975465952804952)) (node (lf 4362575931) (lf 13872496543863466164312) (lf 137998775828502) (lf 4362575931)) (node (lf 129757137707204) (lf 3490133) (lf 138004682096714) (lf 129757137707204)) (node (lf 123709622493385) (lf 131953878499386) (lf 747678906701889556) (lf 123709622493385)))) (node (node (node (lf 188423) (lf 15101305037) (lf 126458870415456) (lf 96760244813856)) (node (lf 3959791659) (lf 7584194605) (lf 9150620998433449492552) (lf 3959791659)) (node (lf 46734412161093) (lf 17248821441) (lf 138001460477984) (lf 46734412161093)) (node (lf 712787) (lf 3391851) (lf 107759119400968) (lf 712787))) (node (node (lf 14295474325) (lf 12986944727638820388896) (lf 105563585773596) (lf 1071947978161864742)) (node (lf 1450033) (lf 13577312605488510992432) (lf 123159530176596) (lf 1450033)) (node (lf 98531217821735768159698950) (lf 3195163) (lf 16844931114) (lf 98531217821735768159698950)) (node (lf 1761367) (lf 3391869) (lf 2818785292) (lf 1761367))) (node (node (lf 1286173) (lf 61029942616103) (lf 7527172396562072010796) (lf 118759604682840)) (node (lf 12819161239) (lf 991349) (lf 16844587016) (lf 12819161239)) (node (lf 57729796874249) (lf 3260743) (lf 138001460576318) (lf 57729796874249)) (node (lf 53332287332425) (lf 1277980) (lf 81366679240724) (lf 53332287332425))) (node (node (lf 2080595991) (lf 8121032805) (lf 112163071557696) (lf 2080595991)) (node (lf 4362575901) (lf 140754200477880) (lf 137998776221718) (lf 4362575901)) (node (lf 129757137707204) (lf 3440987) (lf 81370839941128) (lf 129757137707204)) (node (lf 1117015867454570696) (lf 126456722931776) (lf 792714905257377812) (lf 1117015867454570696)))) (node (node (node (lf 9887652997286160605188) (lf 14832738461) (lf 136354743648356) (lf 118754235842592)) (node (lf 1417261) (lf 16175177933) (lf 136352864600136) (lf 1417261)) (node (lf 55531042086981) (lf 3449251) (lf 138003608223776) (lf 55531042086981)) (node (lf 102762974726248130400632852) (lf 3457393) (lf 130849266253832) (lf 102762974726248130400632852))) (node (node (lf 1753239) (lf 843875) (lf 9150485866255372320796) (lf 96761989693482)) (node (lf 91882494649641645491191824) (lf 1153054011731837104) (lf 123159664394326) (lf 91882494649641645491191824)) (node (lf 40136939708425) (lf 3375405) (lf 138004682096682) (lf 40136939708425)) (node (lf 135804250415255) (lf 3506557) (lf 2818834444) (lf 135804250415255))) (node (node (lf 15944730714125) (lf 135805726941351) (lf 123156845821996) (lf 107759119417412)) (node (lf 1581241) (lf 8121147479) (lf 16844898312) (lf 1581241)) (node (lf 1769673) (lf 3440973) (lf 16844931142) (lf 1769673)) (node (lf 6510288969) (lf 131952938975276) (lf 972858889278275604) (lf 6510288969))) (node (node (lf 6509830173) (lf 8121032777) (lf 8265060189303468556360) (lf 6509830173)) (node (lf 35738356244511) (lf 2105595) (lf 16844668954) (lf 35738356244511)) (node (lf 7449747535) (lf 3408225) (lf 1071947978161569800) (lf 7449747535)) (node (lf 1558296054108602394) (lf 126457259802696) (lf 101165136936982) (lf 1558296054108602394)))) (node (node (node (lf 2214731789) (lf 6510338079) (lf 1884262) (lf 1071947978161602598)) (node (lf 11068532865974057410602) (lf 1957999) (lf 123158993305676) (lf 11068532865974057410602)) (node (lf 125908377247941) (lf 3244301) (lf 137999849930790) (lf 125908377247941)) (node (lf 119311307530437) (lf 3424633) (lf 122052770775048) (lf 119311307530437))) (node (node (lf 2214764553) (lf 107598678076773038304280644) (lf 123155772080156) (lf 118754235842602)) (node (lf 16107700401) (lf 811091) (lf 126458870415456) (lf 16107700401)) (node (lf 57730333745223) (lf 3359035) (lf 138000521101360) (lf 57730333745223)) (node (lf 1108007568621101206) (lf 102265050841116) (lf 91262283989004) (lf 1108007568621101206))) (node (node (lf 33537319477261) (lf 66527500755045) (lf 112162668904506) (lf 6979977286)) (node (lf 34638576050203) (lf 16577781975) (lf 16845176840) (lf 34638576050203)) (node (lf 44535388921869) (lf 3244369) (lf 138004682096710) (lf 44535388921869)) (node (lf 119311441764553) (lf 112162668904506) (lf 81369229426708) (lf 119311441764553))) (node (node (lf 1867948) (lf 1630363545496207434) (lf 116561655005256) (lf 1867948)) (node (lf 1441187618913386528) (lf 2105565) (lf 138001460477978) (lf 1441187618913386528)) (node (lf 53331750395977) (lf 3514795) (lf 101166881308680) (lf 53331750395977)) (node (lf 761933) (lf 123158993305676) (lf 118753161642010) (lf 761933))))) (node (node (node (node (lf 9518817198302440767492) (lf 6241820749) (lf 125358553464916) (lf 91264834125850)) (node (lf 7046832137) (lf 893005) (lf 8855464086054305038408) (lf 7046832137)) (node (lf 5570617411) (lf 17249018049) (lf 16845176858) (lf 5570617411)) (node (lf 101553901350691461298454544) (lf 3506533) (lf 12348882952) (lf 101553901350691461298454544))) (node (node (lf 1812127763) (lf 53332689952801) (lf 7379535384781250838556) (lf 1071957877524906022)) (node (lf 7449468971) (lf 1958118) (lf 8265105231896812109908) (lf 7449468971)) (node (lf 98530627489893313900199942) (lf 3326223) (lf 16845832234) (lf 98530627489893313900199942)) (node (lf 990910679573217428) (lf 3187075) (lf 972858889278226444) (lf 990910679573217428))) (node (node (lf 3959660571) (lf 129757741859012) (lf 102266124582956) (lf 130854232637510)) (node (lf 12819308695) (lf 2056419) (lf 9150666049822886068324) (lf 12819308695)) (node (lf 57729259970569) (lf 3162439) (lf 16845832296) (lf 57729259970569)) (node (lf 6510288983) (lf 131951865233436) (lf 4966400012) (lf 6510288983))) (node (node (lf 2214846487) (lf 7047274569) (lf 8265042170506912530496) (lf 2214846487)) (node (lf 4094124077) (lf 1693419988264583272) (lf 137998775877654) (lf 4094124077)) (node (lf 14765629636) (lf 3424599) (lf 138003608223824) (lf 14765629636)) (node (lf 136903762026697) (lf 136351925076026) (lf 747678906970325012) (lf 136903762026697)))) (node (node (node (lf 581639) (lf 15101304989) (lf 136354475212896) (lf 4966400032)) (node (lf 3959808043) (lf 7315693645) (lf 126457259802696) (lf 3959808043)) (node (lf 55530505183301) (lf 3195139) (lf 16844931104) (lf 55530505183301)) (node (lf 14430150867) (lf 3441003) (lf 5369282568) (lf 14430150867))) (node (node (lf 14228357269) (lf 140752589668572) (lf 7527172387765978988572) (lf 101166881308714)) (node (lf 4362477613) (lf 13577312605488510795824) (lf 9150611997831264501844) (lf 4362477613)) (node (lf 1646665) (lf 3457321) (lf 16844980266) (lf 1646665)) (node (lf 103367511432038939215151174) (lf 3416479) (lf 4697833484) (lf 103367511432038939215151174))) (node (node (lf 18143888236565) (lf 57731273252903) (lf 109962706092076) (lf 122058139566174)) (node (lf 135252682408102) (lf 958565) (lf 16844668936) (lf 135252682408102)) (node (lf 57730333745161) (lf 3457353) (lf 138001460625470) (lf 57730333745161)) (node (lf 6510288981) (lf 102266124582956) (lf 81368558288916) (lf 6510288981))) (node (node (lf 4228112411) (lf 7047258185) (lf 117660629778496) (lf 4228112411)) (node (lf 4094009373) (lf 136905708208312) (lf 1130525562327777302) (lf 4094009373)) (node (lf 5436465227) (lf 3473755) (lf 82470351585288) (lf 5436465227)) (node (lf 1117015867454554312) (lf 136352327729216) (lf 972858890352525332) (lf 1117015867454554312)))) (node (node (node (lf 9887797121270329483268) (lf 1826911) (lf 1867876) (lf 792724797103882278)) (node (lf 26941055131661) (lf 16175177901) (lf 9150539935839179931724) (lf 26941055131661)) (node (lf 117111747322053) (lf 3482023) (lf 1130500274633703462) (lf 117111747322053)) (node (lf 102762974726246480931749908) (lf 3482023) (lf 118753162035208) (lf 102762974726246480931749908))) (node (node (lf 2214780949) (lf 15504023779) (lf 109961632350236) (lf 12348637226)) (node (lf 132504104607917) (lf 140753663525040) (lf 131955757547606) (lf 132504104607917)) (node (lf 48933703852103) (lf 3440941) (lf 138001058758704) (lf 48933703852103)) (node (lf 1108007568621101266) (lf 3539325) (lf 4697882636) (lf 1108007568621101266))) (node (node (lf 33537051025421) (lf 135255904018658) (lf 126455380754476) (lf 107759119499332)) (node (lf 2039993) (lf 16712130791) (lf 16844931080) (lf 2039993)) (node (lf 630859) (lf 3457357) (lf 16844980294) (lf 630859)) (node (lf 8120967257) (lf 136350985551916) (lf 81366679289876) (lf 8120967257))) (node (node (lf 53330676293661) (lf 7449976875) (lf 9150503904843137646664) (lf 53330676293661)) (node (lf 12953575611) (lf 2056429) (lf 138000520839194) (lf 12953575611)) (node (lf 5302214727) (lf 3440993) (lf 96760244813832) (lf 5302214727)) (node (lf 1810525) (lf 136352864600136) (lf 2818834458) (lf 1810525)))) (node (node (node (lf 5435957261) (lf 15034212566) (lf 136355548954736) (lf 828759099599880230)) (node (lf 15839133869) (lf 7584211047) (lf 9150611993433217990732) (lf 15839133869)) (node (lf 116561924391109) (lf 3162383) (lf 137999849963558) (lf 116561924391109)) (node (lf 121510330785941) (lf 3449251) (lf 81366679191564) (lf 121510330785941))) (node (node (lf 5972860937) (lf 13134604257418583777378) (lf 125354795368476) (lf 101166881767472)) (node (lf 131954281685164) (lf 811059) (lf 131956428636256) (lf 131954281685164)) (node (lf 48933166964745) (lf 3350935) (lf 16845832262) (lf 48933166964745)) (node (lf 1108007568553951382) (lf 112160655638556) (lf 101166210138124) (lf 1108007568553951382))) (node (node (lf 1286292) (lf 7047274597) (lf 123157785346106) (lf 118754235842630)) (node (lf 11584834534455804051498) (lf 2023655) (lf 138004682096648) (lf 11584834534455804051498)) (node (lf 100344827939109294114947140) (lf 3342673) (lf 16844980298) (lf 100344827939109294114947140)) (node (lf 136903762043093) (lf 116560715481146) (lf 972858889278324756) (lf 136903762043093))) (node (node (lf 1884327) (lf 1630363545496207402) (lf 8265105225299742343240) (lf 1884327)) (node (lf 106115691389105) (lf 1941725) (lf 16844898330) (lf 106115691389105)) (node (lf 62127843418185) (lf 3375461) (lf 96762392346632) (lf 62127843418185)) (node (lf 761885) (lf 125358016593996) (lf 91262283989018) (lf 761885))))) (node (node (node (node (lf 872488965) (lf 6241755165) (lf 136353669906516) (lf 96760244813850)) (node (lf 1333122667527847944) (lf 892973) (lf 9150611991234194735176) (lf 1333122667527847944)) (node (lf 1613893) (lf 17248952545) (lf 138004682096666) (lf 1613893)) (node (lf 1728595) (lf 3539301) (lf 107756837699592) (lf 1728595))) (node (node (lf 1220629) (lf 12986944728738600517712) (lf 102265050841116) (lf 91264431734822)) (node (lf 7449468967) (lf 1974385) (lf 9150548947436481200212) (lf 7449468967)) (node (lf 98531217785703672605851654) (lf 3227927) (lf 138001460477994) (lf 98531217785703672605851654)) (node (lf 972894631594852500) (lf 3219847) (lf 2147696652) (lf 972894631594852500))) (node (node (lf 3959676955) (lf 1892455) (lf 7379562415175108132908) (lf 12348883018)) (node (lf 12416508055) (lf 1859795) (lf 16845283402) (lf 12416508055)) (node (lf 57730333810761) (lf 3211591) (lf 138004682702958) (lf 57730333810761)) (node (lf 5973401673) (lf 136349911810076) (lf 12348882956) (lf 5973401673))) (node (node (lf 4228128799) (lf 7584161893) (lf 9150485886046581620800) (lf 4228128799)) (node (lf 4094124061) (lf 1693419988264583256) (lf 138001058545686) (lf 4094124061)) (node (lf 15839371460) (lf 3359067) (lf 138004682096720) (lf 15839371460)) (node (lf 1117015867454570708) (lf 1523770) (lf 792714901499232276) (lf 1117015867454570708)))) (node (node (node (lf 598025) (lf 14832804045) (lf 126459138850916) (lf 12348882976)) (node (lf 3959775267) (lf 7315693613) (lf 9150666034429723279432) (lf 3959775267)) (node (lf 42336097181701) (lf 3227907) (lf 7852392480) (lf 42336097181701)) (node (lf 14363033811) (lf 3457387) (lf 118753161953288) (lf 14363033811))) (node (node (lf 2080563219) (lf 140752589652184) (lf 7822320292945868685340) (lf 855780690384781354)) (node (lf 7583703085) (lf 141303419363505) (lf 136353669906516) (lf 7583703085)) (node (lf 44535120453701) (lf 3522857) (lf 138003608223786) (lf 44535120453701)) (node (lf 119311441748119) (lf 3441021) (lf 4966268940) (lf 119311441748119))) (node (node (lf 18143888236557) (lf 61029808136231) (lf 8855355984270085161004) (lf 130854232637544)) (node (lf 135252682408086) (lf 958549) (lf 16845832200) (lf 135252682408086)) (node (lf 99135754527527676485877768) (lf 3375437) (lf 1130525565012131902) (lf 99135754527527676485877768)) (node (lf 8120901717) (lf 123156845821996) (lf 81368826724372) (lf 8120901717))) (node (node (lf 6375858207) (lf 8121098345) (lf 123158187999296) (lf 6375858207)) (node (lf 1564735) (lf 2056379) (lf 16844587034) (lf 1564735)) (node (lf 5436465223) (lf 3490139) (lf 6979584008) (lf 5436465223)) (node (lf 6375956507) (lf 1572928) (lf 747680004065935382) (lf 6375956507)))) (node (node (node (lf 9961593105864873607174) (lf 6510338135) (lf 131956831289446) (lf 101166210170918)) (node (lf 33538124898317) (lf 15906676941) (lf 116561923440716) (lf 33538124898317)) (node (lf 125907840344261) (lf 3178765) (lf 138001058676774) (lf 125907840344261)) (node (lf 102762974726248130400518164) (lf 3252619) (lf 6979977224) (lf 102762974726248130400518164))) (node (node (lf 1543675913) (lf 15436906723) (lf 112160655638556) (lf 12348882986)) (node (lf 12886352044) (lf 974947) (lf 136353804124246) (lf 12886352044)) (node (lf 57729796874311) (lf 3457325) (lf 1130507971886301232) (lf 57729796874311)) (node (lf 999917878962176150) (lf 3383707) (lf 4966318092) (lf 999917878962176150))) (node (node (lf 51129237069837) (lf 135255434215590) (lf 131952938975276) (lf 130849266286662)) (node (lf 16711688377) (lf 16712130775) (lf 16844980232) (lf 16711688377)) (node (lf 614467) (lf 3490125) (lf 138003608223814) (lf 614467)) (node (lf 8120901705) (lf 1409068) (lf 81368558338068) (lf 8120901705))) (node (node (lf 6510092321) (lf 7315480619) (lf 112163608428616) (lf 6510092321)) (node (lf 12886466746) (lf 2056413) (lf 12348989466) (lf 12886466746)) (node (lf 7449731147) (lf 3473761) (lf 12348375048) (lf 7449731147)) (node (lf 794717) (lf 1638472) (lf 4697882650) (lf 794717)))) (node (node (node (lf 2214731785) (lf 1835231) (lf 2031736) (lf 101166210400294)) (node (lf 7449485359) (lf 7449927727) (lf 125358016593996) (lf 7449485359)) (node (lf 125358017413317) (lf 3211535) (lf 137999850012710) (lf 125358017413317)) (node (lf 121510599237829) (lf 3473785) (lf 81368558239756) (lf 121510599237829))) (node (node (lf 5972959241) (lf 13134604257418382426180) (lf 126454307012636) (lf 104465953521726)) (node (lf 1515669) (lf 2056439) (lf 136354475212896) (lf 1515669)) (node (lf 57729259986953) (lf 3408193) (lf 16845832266) (lf 57729259986953)) (node (lf 1777753) (lf 116558702215196) (lf 91264163037196) (lf 1777753))) (node (node (lf 1802397) (lf 7584161895) (lf 126456320278586) (lf 118754235842634)) (node (lf 16778772667) (lf 2023639) (lf 16845832204) (lf 16778772667)) (node (lf 100344827939109294114947084) (lf 3391829) (lf 138003608223818) (lf 100344827939109294114947084)) (node (lf 123709622509769) (lf 123157785346106) (lf 81370840039444) (lf 123709622509769))) (node (node (lf 3288653833) (lf 1630362445313294378) (lf 117661166649416) (lf 3288653833)) (node (lf 140750441922744) (lf 140754267504860) (lf 16844931098) (lf 140750441922744)) (node (lf 62128917192781) (lf 3391845) (lf 96764002959368) (lf 62128917192781)) (node (lf 6510321749) (lf 126457528238156) (lf 101166210138138) (lf 6510321749))))))
set_option maxRecDepth 524288 in
private def p10869 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7e152824700da0004266801f09ae134c26d80a302da0034081806f826e0c9a032c00109a9018e00084dd04f21332024c0010991011e18b801480431574011850c803f0004265802309ad000e2668001803e000c010801f00020bbc27180f68043000427a807f09e1007e00f800109b1007e00f800109f5007e0008501000213f400f82a3054e0a94123804901460004004816f0042011c00b831d06420e941cb83590692141c2814049800213ca023c06f0a05008609c80090442087c0d58223014d000e06180cb09cd000600f800100061552000c00100420884001804900ca08940b981ab008e032c031852909d20294188406585e60bd417782a30a9203dc27682b48093000c01080470092146c03f85388093087c11082f7057e0bcc17780f7045e03f40d880d0808f000c00085488007000400180470092137c04a854c8093011c001851f00fe14ea023c0030042087c111822103560004004816f027201240538225012a149c29b80a5055206141ae833d064a005c02381ee809304e40b780030042087c1118221035600040048065044a01240488047002e027c0bb4091857e0b1412c809080cb04e400480a68007000400180a90a11018e03180650196142a054c0030042087c111822103560004004816f0272029c11280a90a9614ac052850d0196018c18884ea8153002401082210356087c111813902de0412053c16f05460a9415382470305000e00080210012144c11281790152029c0018349072e0c8400b80630a21000e0bc8221035600240ab810308be000c09440a7814e147a0abc179044206ac0048673025502a60008513044a055c22f8009004208840d580010a26089409c815702ee05e415f82c504b202a422b4183825206ec0c2417782f20c841cb834908be04a20abc1390002144c11281790042087c111822103560024082c103024a0d141d2835902aa060a054c047002e029c22e409f86420e5c1a4831d074a0d6409c8009020608b4092824f0356145410e82a902ed024622b824f03de1452024c09f014e1452000c01f000214842a980010a4214ba000c0a90002012413c85528093000405480a300da002400b831d074a0d64010855b043e088c2aa82a3054e06140a58558800302a4051806d0012005c190839706920c7c1d380db004208540ab8279098e08840d5800300020492001c1390ab90006198832b0002000c0828049012207f407682750cdd05de111818482af02a4051806d0012005c18e83a506b200840ab85630546087c153855d044619d20abc0a9014601b4004801706420e5c1a4831d074a0d6401081570a3205540bb4519801208840d5812b048e0a942b34177801204e40928671030502a628c81770a3202a403680210012005c1908397069214ac2948103001208840d58125027214b228cc0210a66087c11182a30a5214f415385190a620d1409f83a506b20614296453d8a42154c297c16d0aa914860ba816f0ab9146611081ab001214ac081812b0a2f091c1524513858a0afc12b82a483df0bcc17a82ef05520acc2304021804207bc2b4855f04f214ba284c54d01861502276c0fd0a791176177851901ee03f428b42258a8e1542010c1ef0aca14bc01080630a250086152824703de157c010854f044a155c116c16d0012040c1164021854a091c0b680210012028c00b8321072e0d240ab8557001208b609c8126844b157c0b6802100120d241cb8321002e028429080cb0a2600e427641ef88ba07bc17b82f305de157411682250a19141e0b88021001204e40c2821702511176283845d03de141c27680390a19141e28385090a9e03142a1450981b614ba283c1ef0a0e152c062853e8a0f036c0f7852a89cf142401c84e689db13b40f784ea88bb16542764225844a117226cc4d90a0d19de18e80168ceb04e40c24673849e147a338c1ab044608722cac0390a25163e1128184803f007c0108510861b001400b858f06190c5e18b80168a6b03a405680fa8a4b034c060451d85ca13e61788399075a0eaa196c3950659139604e807a86d30eb41b4439b873a0e6a1afc3ad06bd138e07e84f889b313cc13c84fe8993136426444df85e60bd426f4311804a0c4226fc2b50545019603284e300c61392188c00b002e0c44018433b876e0cea032c06500d613ba22fc51d049e154a18cc3a706310c5e18e83a5062d115e177845e82ef05dc0bc855286730c8400b4327802e049c1908323872e0d2204ac0c30a4a0c8c2a380c30b2a025426f40b38166005a04ac09505ea0bcc15985410552115a191c0c30a690c461938397064102ce19180b306220ce22cac2f50139163e1d3831e8a8f163c06985468b1f0bbc07b438b875a0e2a1c9c0d505d50c5618a83928723080c0398228834b0634108802b03490b9e16582e686c30e741b04367876e0d9a1bac20d00bd037e17780de86270bc41d78313070208f20a3c39b073a0dd209dc13b0b2a04dc2c7413b826a165c09d858c81c30bbc0704135828e04d42c8432987220ca2120c2cd04820bc41c0839d075d0b0e105816883770d141d28358836f06ec16181b689b313540f784d88cdf07c41788367076e0ea2336c39906ff0eb41bf433781360bc419b8395076119ae10582fe8cd307ec0aa81f28ccf0b2c13981d105d119960fb8217031607c2171c2cb05c5) (ReplayFast.packedGroup 6 0x2ac1488381055e041c1ab80b7060a03d406983d507ca0304143808b0136009c001833505fe0c3c1b081f5033a061c0ca840687670a8c03c822901c20f941ea808b0aea02b41f680d30aed0d5e03c806e84bf097c20e430986ae0eca180c0e107c90be6101830885ab038407b406f80de0b5420784190452099c20b42d584ba1052037c2d5083d0076006801d00dd0b5616a830501aa0bac17c8301017613921f8c32100f5027617c809c87a70f4c04583e2824703fc0a9812302a1026e072809a83c709e431441238246078c08f4215821a08521dbc3b70c4e092431543b7849a092c32b43b38766167a1dac5a50ba6013c2ee43b38bae013c2e642e584da1312093c10302ea049a16bc21705c9078616b81e085e7035417943558596081c075836e810301cc073818e80ff020403f4317849e092c321412582ea040c092403782320d5201ac037006a15ba0fcc1190689059e0fb831682cb059c17e8164832307e40c842f183aa075c1f8425384a60b22154c0790551026e045809a8553017c15482fb05e10aa615480b68683038c22242a986ea08ec154805e866f022c19b42a984260bdc06981ed05220aa4187807d023a091416080d10066087c1a043b185960dba1cbc0e501d211620d9c1d5072d052e09b814b0b0106be0d981af05910e9e0aa849a80ff18f403f862286bf183c2c280390be5072e0e581cf074d072e24984af039612fa040c0810c3a020c2bd4081810202142b842cf83f20b3a089c113022211d204ac1fb012909561af81ee832f044c0cb825486bf030c1af432b84d60b8c1cc837f0655035e06b80c0875f003c044422986020b641c941c583ee07141148664875b00ac06041e183c20bb21a8c35104f50eae058844684eb07dc13a81f082c7045c14b8162855702bc15543a981aa0302156c17f05590c3e11a830e874f12ac0e8847a874b0754255439d82f60e3a11ec2cb04790e5e0e481d708f9025604a83670cd10e56142828708a10e3e10b82750cc90e3614282870502113a1bcc29706f10d3604f833f01f50bbe177834c871307dc0fd849a870709a40e881ef0cda0b8a1c0c29106890dee16884a086d30b6c16442cf83f6125a0c8c18903210aee08982ba832f065c1c24191859e064214ec29b056106c61678067036209520cbc16d032d051e0a382e284eb0da413a423f85a208fc14e4379822e0d121b8c17304550dbe04f813b8732088a09ac13b02690db61b3837086cb045c0a8430980ea063a15fc2cd050608c415f425585060952098c13f026108b6011822c82030c24080412b850604aa14ec281053908fe11f82e6863b191c32782790c6d0956089812a809b013418e85fa829304e40a1413d85ba08d412a413b827a04ea09ac13d0b2e04d42cc413d827a05221b1c56f0ada00d42b5431184e209bc243414d841a0c1c0a641c1838207140e484a8842b0a3410a418f862208aa0a2c18f0591013602c804d0b61050e1b18143028a196a1b1c6510296194a163c245058e06a20a0c1410b1904c609b813086bf0e7c111413d827a04e409f8660829b0a5417f4149829a05240a5865c829b19640a6865a826304c42c4435d84620a0c0f74133826619521abc3570bee014c2da435780b201342d6435585220912080c0b502010c1616c80d70609095e05880fa80d701e405c4025846a095a005c06b004a002a1a8c12906d90d360c6834985be0b221a2c23504890d0e0ae815707090d0616f81b4853b0a74119827a84bf097c20c433d84ce01e420940a18142060a192c29702d10c1618282ea85d30ba419240ff84160cf2077c0ef01fd0cf61498168864302d41904331812601ea11ec23d00cd0cbe2e180530bcd0cae11881ee863f0c7c195804f00a61752195c31f0b3a01342d94325839a06240c94321852a027218fc5ab0bea01642e5419185d2064212cc2cb04b10c7602985b8862f19940e1821704530da41b98228825708c4095431182e60292187c2dd059103d607a80de85eb082417f42f386020baa178c29105690ba60b680a485cb07dc11442bb86be0dfc10a82bb0321069e0c681a6857f0244094827e85530b1c08e824484eb0dcc113425989f20b8a11fc39b071908f61cd82e680c30834030416b853205aa11bc237059108ee108805e845f02fc02e40a782f2029a116c1710b1d04d60a4813482570b3411f4127801a049a092c00d024900c6006812a8017002c0184197859e065a0cac2cf0329064e1678192844b0b2c172422385960ba20c8c2cf03210856166823a83df0b3411e41bb873a0d920d8c39d0701027e1d6809e830b0eb41a84005872e00120c1c3a50ced05e61a1834082ef0d0c197417386f60de20b7c37b06dd05b61bd836282af0dec1ab4129872a0e3a082c39506a903f61ca834c81870e541c140a9876e0e22053c3b505e102961d982f0813f0eac178409587520bc2048c3b105e1019e1d782f0800b0c3c00240018002136a032c0bf0c69018e18382b480930124027804d0b4101262db80530bb1008605f85e4803f00042674017803e13fc26c84fd020605d427d84f301461404282813709de00340338023002e0c841cb83490a2e049a00fc06500c600042688049054a091c15182a700da007c295855d0042154c2b080a3001a05bc09b8017063a0c841d2839706b20d240c286710251)) (q (ReplayFast.packedGroup 6 0x8c4009843502f609a4086806e80270824107843702aa10ec0fa82fb05fa06fc0ed84390316085c1c7802102fe0a6c1588440801f082403a8443041e10dc0aa843b03ea0bf4007843503b607e421c843f0316085c11980650041003e03a844305960824107843702aa0a141e4843b03ea06fc0bd838f04e6013410d8219001e088c1b78399073e0e840c2838b065a03f40b9815d02be053c1158109021e006c03b807f00620d1c18c806b002501fe11f823304f609fc14f824f012e02cc0434075841e10dc0aa8209087607d40df81e503ba10d41ce843880df0d0c10a406b841e10dc1048155033e07d417e843b00d6110c1a281dd087e087421c8265001e085c2cd406b887605ec0df82cb0cce09cc1b78399073e0614196815f01320eba024c17f00921262032c1c305a6062c332821706d60e6c0dd82e3049206b202ec293060e19aa01fc26b051e02b40f78255070e05e40bb8535007e022202cc1df02a5014e31f863701b61822026c1f704ea089c15c8146808f070402381cf03aa1292024c2170389011e0e084b103820734253404184a2094a017c0a3067100ae075850f05f100a623480eb01c61092013c0e901d6108200ec139025e162a003c3f306ca0ffa001c02b01b200a4013807900560364003801d000500ae003800301c209bc1f1401d84de0072014c02700f2001c05f8046804f001c020401d80ba0f141e9831e800f00a41988029003a017c109805900060124035828500ba009c070802b00be084c017815501c6017c106805d00560b2c04f80a5067e05b4026840300ee001c07c404d804e06240e7819280930124037402f87ba0f6c1f081cf032d00a607083e700f20f5c00e805f042601e41ca820d00ba00ac013805900060b2c072802907f20ba41fd40298116055400e806500b9007602c801d00520384026804900de00bc1dd83c3077a022c0728155057d0126001832100a500be070806f00d600bc02483e080df000c13583d0809b007401480e1000601ac042800304d60f84022807102aa17e2024c08b009100a60148291003a01e41e580e1009a11441e68155008a13fc2fc807300860f3a026c0e1009a01bc008808b02aa16dc270807300860f7a037c08b07b50136070804907b6011427985f500e6010c1fd4049802205542e24043860e0bd2014c079003a00b4070802907760ef41dc8155011617a4306803b0af100a618f804901c2078c0aa8450803b0a4c07f800302d20594107810700ea045c00e806f00fe000c14180590596010c04880c3025500760b280ff052605a4107807502ca045c096829302d2083c016810701c203fc0ac8059054e000c17083cb009a0c7c02481e7061206ac0ba8103024a0c8c1ad82770086007420181810052020a00ec0030596027c0c8837307ba10141c8807301020114046825b043600742d3404381c203ac07680e707b2010c1e64075805a041c070800305c20bc40f68121009a01e41dd83b9077e03941438190809b01341da405983ea07f402f81fb03ee0ef407f83c08093012403a85f900b216ba042c26b0785020e2ed85d1009e168a03fc1cf077d01d602485ce80df073c202406b800609ac1fe405384d60fa2020c0410005011e05c800304de0f4c2bb80850c59010e001832100f20106017826f082100be135800280430554142835103e1005617d805e800f183406d85f8800b04fc0a1400380060014182800705b20bcc06a80bb013a0baa003c2d9060a02dc17980d500fe01ec03e82a3027900161808007000a0c8419e841c800b008403e8003000e00141ba840d010a0f54143808b01ca034c292807b0a4600ac09e840703fe0052010c0030106001c010832107aa022c06986168043097c20e82dd04ce0094209400787da001400180850106002416a80df07ca001c05b83d50116185431986310b8618bc03e813f02ea040c00c80f301e2091c193400787da0f940718079045e104c14180c100be00ac0fa8213080e06c4200400586020f1c00180850106039c002807d000e04f414d8021005e0c2c02083d5050e022c04d8333067602a413e82bd01a603bc06e404186420a8a017c079016e0f54045862d0c0e02fc1974021878e103401083ed00ea01e405b83d50116182a010c20301ce008400a8281050e107419083d48043034c02284f6802b0a6c00a841d04e20fd40488379062a0ab4200401586420cdc1ea40078006021420982cd04da099c14183f5083a048c206800707e20fb2003c20301ce01d41a64005878e000c0358007002a00142fe85bb00a602fc2f040158b82180c0298020800f16fc3008053017e178a002c003027e001402285a8800b040c0ba808f011602340048019000e01040218047002a0c6c1918005024a00bc0d580330bdd010e0ad860480830104021830c80d7002431085bd0bfe187c30b8019000e0104021817502060234047830c800701bc001807d00d60384114841907ca01e41ea808b054a061a035c00300d601bc12f82d901560c0c1c940ab85b20c1415080ab064a0bec1c940ab80fa02ac20b83eb08160ffc058817f0af902ae0ca80ab0ae5078e045819d82aa0f6a0cac187076e092c12481e2830f061c12582490c31061e31c824d0c3502ae126859280d7000c0358229083d01ae05d830504bd000e037813d076601ac037813d0766) (ReplayFast.packedGroup 6 0x11e06a8032806b00cc05f80030069005e090811f002e01ea020c19b03d100e6049823900f5007e0708086801f003c0ed8152801f063416f8079001e018c11b80550001003e00780178532083c0b4400f802e063416f8079023e003c00f81a8801f005c16f800f003f02fc00e82d50199003e03c811f001d005e0c68079002e007c107804705f60bf402080630182031c1588038808f02fc00e80e105aa011a00fc18d003a007c0d480bf01c20b540b58046803f01e4037811e802f0634162801703b2026400f401785be087c03f8017003d018e06a80a4808f000c029819d0c8d00960128007018e087c0db402f81c20222011c1c90811006e24880af0755006607580a700c9003600182248013002400e807905220c1c05b82b480130a9c006812d0032000c32485850c6e183c3268023045a00240b8806906b2060c05080a300e618fc065835e803301e403180d3016d003603c800d0442016400e8291060e02dc00c82a5056500661c0809700360472006c2910585002e0698047000f04b40058025000e01cc04a800b004a0a92003c0030c8e171c003815b0c91002e0d5812d00fa091c00680030b8e161431b86470c86182400c812702ea0d2c1918329001617cc065863f00da00ba04ac317012901ce001862280e30a2c155402d800600b2022c04500e601c4232400d801200342c040a985b20c0c17540a585b202040ee82ec81030c1416c808080bb000402e408185aa020204ec2cb014d026e0eb844c81330b7c16481b9002f031400b408981320224213402d805a012204cc0e501ce108a031c29100c5018604c8060808f079c023402d856e00b204cc099095a042c088849c813304340888494805b0b34189401d805a0dd4016801d013208a4154409981a60074080807a803b00b406983ad05460c140e581ed00060072037c29902d100b629283f7000a00b409a404f8b3202fc037401d8cbe007431d402d834600b201cc04f006b0d8c01c80348117072c045406f80de17b201cc03b00721722007c00f034d004e11a8012812f000c0004011802206cc04b401d84f2198a002c0050039025e0e981c7096100ce01985850c9204e432140958c8a1894126864e8123073c1d2408f83fa07ec21b406f8076184a02ac06f00a90216042842b01da1122021c2950085011e023864a811b07dc0fe843a811717b4309803b0b3100860ed8020811303b42224087872e0d04224408581d603a4211402585b60092041c287050a112a002c005026205042c340338296160c09f86408037063400d4013858200cc00940818066033a03fc18d037901be135827300dd01de08a815080eb07240ea84b280d707f4035406f84c6120a035c1fb0859019e0338207040611ca033c431040210b2032c0eb00e203ea013c027085203b4223402b839e00ac09d406188f2044c243405b817e018202ac055098209b4245405584ca0974243401d803a165c099865a803b052400e859080a30a5c08d820f058d013e027826b062209cc242404f809e0b94247404f84ce0c42026c28d04810126165851c806b177c01a85f0808b10a403b843080570a34015400f8422003a00ec137003900c610581628057081415d402185b606340da401b846a0da2009c07d01a100462498481038611fa007c20f0022004c00d8155041e0044009801b001e082401084b7097e076c249817b097e01cc3084021841e0044009801b050a003c0d0820903ca0774259847f02f606fc06b84b300e600ac236401b8946077424c40138022068410780130752128a009c2090022003c00981550042006c25f402183ca120400dc21700e60712009c1ab0342082409683a903d50046165800f033e068410781f505fa06fc008815500420b4c24c81db08ee004c111839b0036127c1418030804306fc1738209041e0e9c0aa8073059606fc1d0839b02e60b5c24c81db08ee006c24f823105060e0a00dc20f03ea006c03380790729004e1348013093d0046104820f001e0044022828503ea06fc010848103b612cc169823d041203b42298079065612e2010c00f002208241078045050a06840fa82fb05fa06fc0398021009a076c02480eb0a4a11b2024c2cb0122063c11e812900920adc13d829d096901360df82e10332068410481eb050a0bdc02682d1091a14941a48469046a0d541358488809b07d411e80ed089a01e41958488808b126c23b81db0932008603981668023083c008802105060e5403c849e8043083c0cf81a103ea06fc010849f04d200c60df83b101d614942354021841e0b2c0fa82fd0026006c052825902de0ae4169837b03e6126411a804505de116a00dc20f01da01e4228401384c2091411a84a08023067c0d081bf00260a1410481f505f60bf400d817d097a008425c823104d2043410a837d070a02a40ab827b02c20a6c00882b308a602d41aa846e8043082400d817d097a0a141c084bb04c2008416881f501da096200dc285041207d400d815d02be043400884b9004301e4229401b8596041404880eb0a4a11ba009c1f5037e05ec13982850596004c0af801b05720b8c12c83a100b60dc200dc2850036063c02780948037016c02a822b06da19a2009c28505960d4c1a7810507360d9c1bb809105c608ac02882b90cd1003e107820903ea10ec21b828502aa01d4221800f087a))) (q (q (ReplayFast.packedGroup 4 0xa401685c701ee182402980570849005e0088001000a124400b80790912006c21a81fd0031006e002801d08d1005e05f8011002a00140008491003a009c05e801b0afe17ac00b803d04460e8c0bc825708d10046002801d08d200140008491003a02c400880bb0c79004600a82e100b6004200ac02b002a0014249401585b2035400a82ea805700cc002802b086500ce002804b092600ae06a80a90069006614482cd01620062000c005003a08a4023803300f21224020800300020174021806b0056119c219847500c203ac026402b8082000c02e800508ee0014023803300f21224001804100ba0004021801d008a01ac015828d08c603ac0164045885e00ac2164041800a00cc0238229003a011402080030c1e15bc30980bf007a177a020c1eb001e07b201fc041091100ce002801d008e009c114803f00120114019808300ce124c00183b1013a026c29a846880670014023803f001208a4001801d006602fc02881ed011500fe1148005003a1224249844d046200fc2344047812e08a41548047029a01ea023c22900060042020c039089900ee05e801b0c7900d6002801d01aa00ce022860e802300d40198011034a072a01ac23b03d900ce027864a802f17ac01d857e800b001400b8035008e00cc04b80c904860b2409a81af0081) (ReplayFast.packedGroup 3 0xd9400040098012004401880008013004403c83d70022002400b80e501d2003423880f508c1003600b80e9001a0e7c18a800300e20a6c1f780d30639005e00b8395001e08ec1674017872a00bc047800e802b01e4008c415001a0e641bf800306b9003e00683990596027a006c0030446008c00080590006088c03a800d05a2000c111800f03aa12ea007c003044606fc00780250001003e008800f0006088c00682d1002e074401f801508aa00e42614017897200e42294015843e0082008c0030122088a002c00302a2001c08c8545046a0b740a24001800600140008491003a00540088017007601e424480e10512)) (q (ReplayFast.packedGroup 2 0xc00080d30009000e005823b00120234007801500060b4420d400380160034008800101a601dc0018037000e004a007c0f50019000e001838d01120122005c00d0012004400182e100160002006c01100f2005c0fa800d072a007c0074017802200041b2805f002201e40048389010a01e41ca800e801b) (ReplayFast.packedGroup 0 0x180d50006020400181e10001000e20f8011001a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10869 : (runProg 5 (evenMask 217) (s10869,get4 s10869 0) p10869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 27] [57] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h69 h76 h80 h82 h84 h90 h91 h94 h99 h104 h109 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u18 := (R u82 Z864 82)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u20 := (R (R (R u69 (R Z4188 u63 63) 69) u84 84) u127 127)
  have u45 := (R (R (R u69 (R Z4648 u63 63) 69) u109 109) u127 127)
  have u53 := (R (R (R u69 (R Z4720 u63 63) 69) u117 117) u127 127)
  have u68 := (R (R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76) u84 84)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s10869 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u62 Z2362 62),(R u69 Z4548 69),(R (R Z7325 u77 77) u99 99)⟩,⟨(R u20 Z977 20),(R u62 (R u53 Z2774 53) 62),(R (R Z5692 u63 63) u127 127),(R u20 Z977 20)⟩,⟨(R (R Z1658 u80 80) u94 94),(R u126 Z3301 126),(R (R Z6276 u77 77) u104 104),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2051,Z3778,(R (R (R Z6841 u28 28) u68 68) u99 99),Z2051⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z4925,(R (R Z7591 u28 28) u101 101)⟩,⟨(R u7 Z1141 7),(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R Z5746 u63 63) u127 127),(R u7 Z1141 7)⟩,⟨(R (R Z1762 u66 66) u97 97),Z3385,Z6440,(R (R Z1762 u66 66) u97 97)⟩,⟨Z2175,Z3863,(R (R Z6895 u70 70) u101 101),Z2175⟩⟩,⟨⟨Z602,(R Z2586 u18 18),(R (R Z5055 u63 63) u127 127),(R (R (R Z7749 u28 28) u99 99) u104 104)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R u121 Z2955 121),Z5855,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z1830,Z3619,(R (R Z6552 u28 28) u104 104),Z1830⟩,⟨(R u12 Z2246 12),(R u69 Z4096 69),(R (R Z6965 u70 70) u101 101),(R u12 Z2246 12)⟩⟩,⟨⟨(R (R (R Z704 u70 70) u80 80) u94 94),Z2674,(R (R Z5585 u63 63) u127 127),(R (R Z7844 u104 104) u116 116)⟩,⟨(R (R (R (R Z1498 u77 77) u85 85) u89 89) u94 94),Z3071,(R (R Z6080 u70 70) u101 101),(R (R (R (R Z1498 u77 77) u85 85) u89 89) u94 94)⟩,⟨Z1949,Z3710,(R (R Z6668 u101 101) u116 116),Z1949⟩,⟨Z2276,(R u69 Z4400 69),(R Z7095 u85 85),Z2276⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u126 Z2386 126),(R (R u69 (R Z4620 u63 63) 69) u127 127),(R (R (R Z7360 u28 28) u77 77) u116 116)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u28 28),(R u62 Z2783 62),(R (R Z5697 u63 63) u127 127),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨Z1713,(R u126 Z3305 126),(R (R Z6312 u28 28) u80 80),Z1713⟩,⟨(R u57 (R u45 Z2089 45) 57),Z3801,(R (R Z6858 u68 68) u104 104),(R u57 (R u45 Z2089 45) 57)⟩⟩,⟨⟨(R u12 Z453 12),(R Z2477 u64 64),Z4979,(R Z7617 u99 99)⟩,⟨(R u7 Z1149 7),Z2888,Z5772,(R u7 Z1149 7)⟩,⟨Z1790,Z3427,(R (R Z6468 u85 85) u99 99),Z1790⟩,⟨(R Z2187 u122 122),Z3873,(R (R Z6919 u70 70) u77 77),(R Z2187 u122 122)⟩⟩,⟨⟨(R Z620 u5 5),Z2619,(R (R Z5246 u63 63) u127 127),(R (R (R Z7761 u28 28) u104 104) u116 116)⟩,⟨(R u91 Z1377 91),(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R Z5968 u68 68) u77 77),(R u91 Z1377 91)⟩,⟨Z1836,Z3645,(R Z6576 u99 99),Z1836⟩,⟨(R u12 Z2252 12),(R (R Z4117 u63 63) u127 127),(R Z7051 u116 116),(R u12 Z2252 12)⟩⟩,⟨⟨(R u7 Z714 7),Z2680,(R (R Z5597 u63 63) u127 127),(R u7 Z714 7)⟩,⟨(R u62 Z1515 62),(R (R Z3097 u28 28) u64 64),(R Z6208 u99 99),(R u62 Z1515 62)⟩,⟨(R (R (R Z1974 u70 70) u101 101) u104 104),Z3735,Z6708,(R (R (R Z1974 u70 70) u101 101) u104 104)⟩,⟨(R Z2292 u76 76),(R u69 Z4448 69),(R (R Z7112 u85 85) u101 101),(R Z2292 u76 76)⟩⟩⟩,⟨⟨⟨Z267,(R u126 Z2393 126),(R u69 Z4684 69),(R (R (R Z7474 u80 80) u101 101) u104 104)⟩,⟨(R Z1044 u5 5),(R u126 Z2809 126),(R (R Z5706 u63 63) u127 127),(R Z1044 u5 5)⟩,⟨Z1726,Z3326,(R (R Z6332 u80 80) u104 104),Z1726⟩,⟨Z2157,Z3823,(R (R (R Z6867 u68 68) u99 99) u116 116),Z2157⟩⟩,⟨⟨(R Z519 u27 27),(R u57 (R u53 Z2512 53) 57),Z4995,(R (R Z7636 u85 85) u99 99)⟩,⟨(R u20 Z1200 20),(R (R Z2925 u104 104) u116 116),Z5800,(R u20 Z1200 20)⟩,⟨Z1821,Z3519,(R (R Z6488 u85 85) u116 116),Z1821⟩,⟨Z2222,Z3877,(R (R Z6928 u70 70) u77 77),Z2222⟩⟩,⟨⟨Z655,Z2652,(R (R Z5267 u63 63) u127 127),(R (R Z7798 u99 99) u104 104)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R u57 Z3020 57),(R Z5996 u68 68),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116),Z3672,Z6600,(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116)⟩,⟨Z2259,(R u69 Z4232 69),(R (R Z7063 u77 77) u104 104),Z2259⟩⟩,⟨⟨(R u12 Z770 12),(R u20 Z2685 20),(R (R Z5651 u63 63) u127 127),(R u12 Z770 12)⟩,⟨Z1555,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6244 u77 77),Z1555⟩,⟨(R u7 Z1986 7),Z3758,(R (R Z6808 u28 28) u68 68),(R u7 Z1986 7)⟩,⟨(R (R u45 Z2316 45) u61 61),(R u69 Z4488 69),(R (R Z7200 u80 80) u116 116),(R (R u45 Z2316 45) u61 61)⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),(R u45 Z2403 45),(R u69 Z4704 69),(R (R Z7571 u85 85) u99 99)⟩,⟨Z1090,(R u126 Z2818 126),(R (R Z5724 u63 63) u127 127),Z1090⟩,⟨Z1752,Z3373,Z6416,Z1752⟩,⟨Z2163,Z3859,(R (R Z6879 u68 68) u116 116),Z2163⟩⟩,⟨⟨(R u12 Z551 12),Z2560,(R (R Z5028 u63 63) u127 127),(R (R Z7672 u85 85) u99 99)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R u57 Z2940 57),(R (R Z5842 u63 63) u127 127),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z1825,Z3550,(R Z6508 u99 99),Z1825⟩,⟨(R Z2239 u99 99),(R u69 Z4056 69),(R (R Z6942 u70 70) u80 80),(R Z2239 u99 99)⟩⟩,⟨⟨Z663,(R Z2665 u99 99),(R (R Z5520 u63 63) u127 127),(R (R Z7823 u99 99) u104 104)⟩,⟨Z1447,(R u121 (R u91 Z3048 91) 121),(R Z6020 u68 68),Z1447⟩,⟨Z1924,Z3689,(R (R Z6648 u99 99) u116 116),Z1924⟩,⟨Z2269,(R u69 Z4372 69),(R (R Z7076 u80 80) u101 101),Z2269⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R u53 Z2735 53),Z5670,(R u90 (R u82 Z908 82) 90)⟩,⟨(R (R Z1629 u28 28) u64 64),(R u126 Z3201 126),(R (R Z6256 u28 28) u77 77),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u7 Z1996 7),Z3762,(R (R (R Z6823 u68 68) u85 85) u101 101),(R u7 Z1996 7)⟩,⟨(R u62 (R u45 Z2354 45) 62),(R u69 Z4516 69),(R (R (R Z7301 u77 77) u80 80) u101 101),(R u62 (R u45 Z2354 45) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u62 Z2364 62),(R u69 Z4564 69),(R (R Z7326 u77 77) u101 101)⟩,⟨(R u20 Z980 20),(R u62 (R u53 Z2777 53) 62),Z5693,(R u20 Z980 20)⟩,⟨(R u1 Z1672 1),(R u126 Z3302 126),(R Z6284 u77 77),(R u1 Z1672 1)⟩,⟨Z2052,Z3780,(R (R (R Z6843 u28 28) u68 68) u104 104),Z2052⟩⟩,⟨⟨(R u7 Z343 7),Z2454,(R (R Z4936 u63 63) u127 127),(R (R Z7595 u28 28) u116 116)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R Z5752 u63 63) u127 127),(R u7 Z1143 7)⟩,⟨(R (R Z1763 u66 66) u97 97),Z3388,(R (R Z6453 u28 28) u85 85),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2177,Z3864,(R (R Z6896 u70 70) u104 104),Z2177⟩⟩,⟨⟨Z605,(R u82 Z2596 82),(R (R Z5056 u63 63) u127 127),(R (R (R Z7752 u28 28) u99 99) u116 116)⟩,⟨(R u91 Z1372 91),(R u121 Z2956 121),(R (R Z5856 u63 63) u127 127),(R u91 Z1372 91)⟩,⟨Z1831,Z3620,(R Z6560 u28 28),Z1831⟩,⟨Z2248,(R u69 Z4100 69),(R (R Z6971 u70 70) u85 85),Z2248⟩⟩,⟨⟨(R u7 Z707 7),(R u20 Z2675 20),Z5588,(R Z7851 u116 116)⟩,⟨(R u62 Z1504 62),(R Z3092 u64 64),(R Z6172 u77 77),(R u62 Z1504 62)⟩,⟨(R (R Z1971 u101 101) u104 104),Z3713,(R Z6672 u101 101),(R (R Z1971 u101 101) u104 104)⟩,⟨Z2279,(R u69 Z4412 69),(R Z7100 u99 99),Z2279⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u126 Z2388 126),(R u69 Z4656 69),(R (R Z7423 u80 80) u85 85)⟩,⟨(R u53 Z1032 53),(R u62 Z2787 62),Z5700,(R u53 Z1032 53)⟩,⟨Z1723,(R u126 Z3306 126),(R Z6316 u80 80),Z1723⟩,⟨(R u57 (R u45 Z2095 45) 57),Z3803,(R (R Z6861 u68 68) u116 116),(R u57 (R u45 Z2095 45) 57)⟩⟩,⟨⟨(R u90 Z485 90),(R Z2480 u64 64),(R (R Z4990 u63 63) u127 127),(R Z7622 u101 101)⟩,⟨Z1182,(R Z2900 u64 64),(R (R Z5773 u63 63) u127 127),Z1182⟩,⟨Z1791,Z3443,(R (R Z6472 u85 85) u101 101),Z1791⟩,⟨Z2189,Z3874,(R (R (R Z6920 u70 70) u77 77) u85 85),Z2189⟩⟩,⟨⟨Z652,Z2620,Z5247,(R (R Z7764 u28 28) u116 116)⟩,⟨(R u91 Z1384 91),(R u62 (R u57 Z2966 57) 62),(R (R Z5972 u68 68) u80 80),(R u91 Z1384 91)⟩,⟨Z1837,Z3647,(R Z6580 u101 101),Z1837⟩,⟨Z2253,(R (R u69 (R Z4120 u63 63) 69) u127 127),(R (R Z7056 u77 77) u85 85),Z2253⟩⟩,⟨⟨(R u7 Z716 7),(R u20 Z2681 20),(R (R Z5607 u63 63) u127 127),(R u7 Z716 7)⟩,⟨(R u62 Z1516 62),(R (R Z3119 u116 116) u122 122),(R Z6212 u101 101),(R u62 Z1516 62)⟩,⟨(R (R Z1975 u70 70) u101 101),Z3737,(R (R Z6746 u68 68) u116 116),(R (R Z1975 u70 70) u101 101)⟩,⟨(R Z2293 u76 76),(R u69 Z4452 69),(R Z7126 u116 116),(R Z2293 u76 76)⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),(R u126 Z2394 126),(R u69 Z4688 69),(R (R Z7484 u80 80) u116 116)⟩,⟨Z1076,(R u126 Z2812 126),(R (R Z5707 u63 63) u127 127),Z1076⟩,⟨Z1729,Z3333,(R Z6340 u80 80),Z1729⟩,⟨Z2159,Z3829,(R (R Z6868 u68 68) u99 99),Z2159⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),(R u57 (R u53 Z2518 53) 57),Z5000,(R (R Z7637 u85 85) u101 101)⟩,⟨Z1206,(R Z2928 u104 104),(R (R Z5801 u63 63) u127 127),Z1206⟩,⟨Z1822,Z3527,(R Z6492 u85 85),Z1822⟩,⟨Z2225,Z3878,(R (R (R Z6934 u70 70) u80 80) u85 85),Z2225⟩⟩,⟨⟨Z657,Z2657,(R (R Z5297 u63 63) u127 127),(R (R Z7801 u99 99) u116 116)⟩,⟨(R u91 (R u90 Z1421 90) 91),(R u57 Z3021 57),(R (R Z6004 u68 68) u99 99),(R u91 (R u90 Z1421 90) 91)⟩,⟨(R (R (R (R Z1869 u68 68) u99 99) u104 104) u116 116),Z3674,(R (R Z6632 u99 99) u101 101),(R (R (R (R Z1869 u68 68) u99 99) u104 104) u116 116)⟩,⟨(R u12 Z2260 12),(R u69 Z4244 69),(R Z7064 u77 77),(R u12 Z2260 12)⟩⟩,⟨⟨(R u12 Z771 12),(R u20 Z2686 20),Z5656,(R u12 Z771 12)⟩,⟨Z1556,(R u126 Z3195 126),(R (R Z6248 u77 77) u85 85),Z1556⟩,⟨(R u7 Z1987 7),Z3759,(R Z6817 u68 68),(R u7 Z1987 7)⟩,⟨(R (R u45 Z2320 45) u61 61),(R u69 Z4496 69),(R (R Z7255 u28 28) u116 116),(R (R u45 Z2320 45) u61 61)⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),(R u45 Z2405 45),(R (R u69 (R Z4708 u63 63) 69) u127 127),(R Z7577 u85 85)⟩,⟨(R Z1098 u18 18),Z2825,(R (R Z5737 u63 63) u127 127),(R Z1098 u18 18)⟩,⟨Z1755,Z3375,(R Z6424 u99 99),Z1755⟩,⟨Z2164,Z3860,(R (R Z6881 u68 68) u116 116),Z2164⟩⟩,⟨⟨(R u12 Z557 12),Z2581,(R (R Z5041 u63 63) u127 127),(R (R Z7683 u85 85) u116 116)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u87 87),(R u57 Z2945 57),(R (R Z5846 u63 63) u127 127),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,⟨Z1826,Z3589,(R Z6516 u104 104),Z1826⟩,⟨(R Z2240 u99 99),(R u69 Z4068 69),(R (R Z6959 u70 70) u85 85),(R Z2240 u99 99)⟩⟩,⟨⟨Z666,Z2668,(R (R Z5541 u63 63) u127 127),(R (R (R Z7825 u99 99) u104 104) u116 116)⟩,⟨Z1461,(R u121 Z3058 121),(R (R Z6024 u68 68) u116 116),Z1461⟩,⟨Z1928,Z3691,(R Z6652 u99 99),Z1928⟩,⟨Z2270,(R u69 Z4380 69),(R (R Z7077 u80 80) u104 104),Z2270⟩⟩,⟨⟨(R (R u82 (R (R Z913 u66 66) u81 81) 82) u84 84),(R (R u53 Z2740 53) u61 61),(R (R Z5671 u63 63) u127 127),(R (R u82 (R (R Z913 u66 66) u81 81) 82) u84 84)⟩,⟨(R (R Z1632 u28 28) u64 64),(R u126 Z3202 126),(R Z6260 u77 77),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2041,Z3763,(R (R Z6829 u28 28) u68 68),Z2041⟩,⟨(R u62 (R u45 Z2356 45) 62),(R u69 Z4528 69),(R (R Z7303 u77 77) u80 80),(R u62 (R u45 Z2356 45) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u62 Z2365 62),(R u69 Z4568 69),(R (R Z7327 u77 77) u104 104)⟩,⟨(R u20 Z989 20),(R u62 (R u53 Z2780 53) 62),Z5695,(R u20 Z989 20)⟩,⟨(R u1 Z1674 1),(R u126 Z3303 126),(R (R Z6288 u77 77) u116 116),(R u1 Z1674 1)⟩,⟨Z2055,Z3782,(R (R (R Z6846 u28 28) u68 68) u116 116),Z2055⟩⟩,⟨⟨(R u1 Z398 1),Z2463,Z4967,(R Z7596 u28 28)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z5754,(R u7 Z1145 7)⟩,⟨Z1787,Z3390,(R (R Z6456 u28 28) u85 85),Z1787⟩,⟨(R Z2185 u122 122),Z3866,(R Z6897 u70 70),(R Z2185 u122 122)⟩⟩,⟨⟨(R u45 Z609 45),(R (R Z2607 u116 116) u122 122),(R (R Z5234 u63 63) u127 127),(R (R Z7753 u28 28) u99 99)⟩,⟨(R u91 Z1373 91),(R u121 Z2958 121),Z5860,(R u91 Z1373 91)⟩,⟨Z1834,Z3642,(R (R Z6564 u28 28) u116 116),Z1834⟩,⟨(R u12 Z2249 12),(R u69 Z4112 69),(R (R (R Z6976 u70 70) u85 85) u101 101),(R u12 Z2249 12)⟩⟩,⟨⟨(R u7 Z710 7),(R u20 Z2676 20),Z5591,(R u7 Z710 7)⟩,⟨(R u62 Z1509 62),(R (R Z3093 u28 28) u64 64),(R Z6176 u80 80),(R u62 Z1509 62)⟩,⟨(R (R (R Z1972 u70 70) u101 101) u104 104),Z3719,(R Z6680 u104 104),(R (R (R Z1972 u70 70) u101 101) u104 104)⟩,⟨Z2282,(R u69 Z4416 69),(R Z7101 u101 101),Z2282⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u126 Z2390 126),(R u69 Z4668 69),(R (R (R Z7428 u80 80) u85 85) u101 101)⟩,⟨(R u53 Z1038 53),(R u62 Z2789 62),(R (R Z5701 u63 63) u127 127),(R u53 Z1038 53)⟩,⟨Z1724,Z3319,(R (R Z6328 u80 80) u101 101),Z1724⟩,⟨(R u121 Z2112 121),Z3805,(R (R (R Z6864 u68 68) u99 99) u104 104),(R u121 Z2112 121)⟩⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u76 76),(R (R Z2504 u80 80) u104 104),Z4991,(R (R Z7633 u28 28) u85 85)⟩,⟨(R u20 Z1193 20),(R Z2902 u64 64),Z5777,(R u20 Z1193 20)⟩,⟨Z1818,Z3512,(R (R Z6476 u85 85) u104 104),Z1818⟩,⟨Z2210,Z3875,(R (R (R Z6925 u70 70) u77 77) u99 99),Z2210⟩⟩,⟨⟨Z653,Z2623,(R (R Z5257 u63 63) u127 127),(R (R Z7766 u28 28) u116 116)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R u62 (R u57 Z2970 57) 62),(R (R Z5984 u68 68) u85 85),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z1838,Z3656,(R Z6584 u104 104),Z1838⟩,⟨(R u12 Z2255 12),(R u69 Z4200 69),(R (R Z7061 u77 77) u99 99),(R u12 Z2255 12)⟩⟩,⟨⟨(R u7 Z719 7),(R u20 Z2682 20),(R (R Z5624 u63 63) u127 127),(R u7 Z719 7)⟩,⟨(R u62 Z1520 62),(R (R Z3121 u116 116) u122 122),Z6224,(R u62 Z1520 62)⟩,⟨(R u7 Z1981 7),Z3738,(R (R Z6762 u68 68) u116 116),(R u7 Z1981 7)⟩,⟨(R Z2294 u76 76),(R u69 Z4464 69),(R Z7168 u116 116),(R Z2294 u76 76)⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z2401,(R (R u69 (R Z4692 u63 63) 69) u127 127),(R Z7567 u85 85)⟩,⟨Z1079,(R u126 Z2813 126),Z5715,Z1079⟩,⟨Z1749,Z3335,Z6408,Z1749⟩,⟨Z2161,Z3830,(R (R Z6874 u68 68) u104 104),Z2161⟩⟩,⟨⟨(R u12 Z547 12),(R u121 Z2535 121),(R (R Z5001 u63 63) u127 127),(R (R (R Z7646 u28 28) u85 85) u101 101)⟩,⟨Z1223,(R (R Z2930 u104 104) u116 116),(R (R Z5815 u63 63) u127 127),Z1223⟩,⟨Z1823,Z3530,(R Z6496 u28 28),Z1823⟩,⟨(R Z2236 u99 99),Z3879,(R (R (R Z6939 u70 70) u80 80) u99 99),(R Z2236 u99 99)⟩⟩,⟨⟨Z660,(R (R Z2660 u99 99) u116 116),(R (R Z5306 u63 63) u127 127),(R (R Z7810 u104 104) u116 116)⟩,⟨(R u91 (R u90 Z1424 90) 91),(R u121 Z3046 121),(R (R Z6008 u68 68) u101 101),(R u91 (R u90 Z1424 90) 91)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z3675,(R (R Z6636 u99 99) u104 104),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u12 Z2261 12),(R u69 Z4248 69),(R (R Z7070 u80 80) u85 85),(R u12 Z2261 12)⟩⟩,⟨⟨Z774,(R u53 Z2723 53),Z5661,Z774⟩,⟨(R u91 Z1580 91),(R u126 Z3197 126),(R Z6252 u77 77),(R u91 Z1580 91)⟩,⟨(R u7 Z1990 7),Z3760,(R (R Z6818 u68 68) u85 85),(R u7 Z1990 7)⟩,⟨Z2348,(R u69 Z4508 69),(R (R (R Z7295 u77 77) u80 80) u85 85),Z2348⟩⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R (R Z2450 u79 79) u109 109) u127 127),(R u69 Z4724 69),(R Z7578 u28 28)⟩,⟨(R (R (R Z1126 u70 70) u85 85) u94 94),(R u53 Z2826 53),Z5741,(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,⟨(R (R Z1760 u66 66) u97 97),Z3382,(R Z6428 u101 101),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2169,Z3861,(R (R Z6889 u70 70) u85 85),Z2169⟩⟩,⟨⟨(R u12 Z561 12),(R Z2582 u18 18),(R (R Z5046 u63 63) u127 127),(R (R Z7695 u28 28) u116 116)⟩,⟨(R (R Z1234 u72 72) u84 84),(R u57 Z2946 57),(R (R Z5851 u63 63) u127 127),(R (R Z1234 u72 72) u84 84)⟩,⟨Z1827,Z3613,(R (R Z6544 u28 28) u99 99),Z1827⟩,⟨(R Z2241 u99 99),(R u69 Z4080 69),(R (R Z6961 u28 28) u70 70),(R Z2241 u99 99)⟩⟩,⟨⟨(R (R (R (R Z699 u70 70) u77 77) u80 80) u94 94),(R u20 Z2670 20),(R (R Z5571 u63 63) u127 127),(R (R Z7828 u99 99) u116 116)⟩,⟨(R Z1469 u61 61),(R u121 (R u91 Z3059 91) 121),(R Z6028 u68 68),(R Z1469 u61 61)⟩,⟨Z1945,Z3696,(R (R Z6656 u101 101) u104 104),Z1945⟩,⟨Z2271,(R u69 Z4384 69),(R Z7078 u80 80),Z2271⟩⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R u53 Z2741 53) u61 61),Z5673,(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,⟨Z1637,(R u126 Z3207 126),(R (R Z6268 u77 77) u99 99),Z1637⟩,⟨Z2042,Z3775,(R (R Z6834 u68 68) u104 104),Z2042⟩,⟨(R u62 (R u45 Z2358 45) 62),(R u69 Z4532 69),(R (R Z7320 u77 77) u85 85),(R u62 (R u45 Z2358 45) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u62 Z2368 62),(R u69 Z4584 69),(R (R Z7332 u77 77) u85 85)⟩,⟨(R (R u20 Z995 20) u28 28),(R u62 (R u53 Z2781 53) 62),Z5696,(R (R u20 Z995 20) u28 28)⟩,⟨Z1712,(R u126 Z3304 126),(R Z6292 u77 77),Z1712⟩,⟨Z2083,Z3783,(R (R Z6856 u68 68) u99 99),Z2083⟩⟩,⟨⟨Z440,(R Z2475 u64 64),(R (R Z4978 u63 63) u127 127),(R (R Z7612 u99 99) u101 101)⟩,⟨(R u7 Z1148 7),Z2878,Z5759,(R u7 Z1148 7)⟩,⟨Z1788,Z3425,(R Z6460 u85 85),Z1788⟩,⟨(R Z2186 u122 122),Z3868,(R (R (R Z6917 u70 70) u77 77) u80 80),(R Z2186 u122 122)⟩⟩,⟨⟨(R u45 Z615 45),Z2613,Z5235,(R (R (R Z7757 u28 28) u101 101) u116 116)⟩,⟨(R u91 Z1375 91),(R u121 Z2961 121),(R Z5930 u101 101),(R u91 Z1375 91)⟩,⟨Z1835,Z3644,(R Z6568 u28 28),Z1835⟩,⟨(R u12 Z2251 12),(R u69 Z4116 69),(R (R (R Z6999 u28 28) u70 70) u116 116),(R u12 Z2251 12)⟩⟩,⟨⟨(R u7 Z713 7),(R u20 Z2679 20),Z5596,(R u7 Z713 7)⟩,⟨(R u62 Z1510 62),(R (R Z3094 u28 28) u64 64),(R Z6196 u28 28),(R u62 Z1510 62)⟩,⟨(R (R (R Z1973 u70 70) u101 101) u104 104),Z3733,(R Z6688 u104 104),(R (R (R Z1973 u70 70) u101 101) u104 104)⟩,⟨(R Z2291 u76 76),(R (R u69 (R Z4420 u63 63) 69) u127 127),(R Z7107 u85 85),(R Z2291 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R u126 Z2391 126),(R u69 Z4676 69),(R (R (R Z7451 u28 28) u80 80) u116 116)⟩,⟨(R u53 Z1041 53),(R u62 Z2790 62),Z5705,(R u53 Z1041 53)⟩,⟨Z1725,Z3321,(R (R Z6329 u80 80) u104 104),Z1725⟩,⟨(R (R (R Z2131 u73 73) u97 97) u109 109),Z3806,(R (R Z6865 u68 68) u99 99),(R (R (R Z2131 u73 73) u97 97) u109 109)⟩⟩,⟨⟨(R u12 Z494 12),(R (R Z2506 u80 80) u104 104),Z4992,(R Z7634 u85 85)⟩,⟨(R u20 Z1195 20),Z2913,(R (R Z5788 u63 63) u127 127),(R u20 Z1195 20)⟩,⟨Z1819,Z3515,(R Z6484 u85 85),Z1819⟩,⟨Z2219,Z3876,(R (R (R Z6926 u70 70) u77 77) u101 101),Z2219⟩⟩,⟨⟨Z654,Z2632,Z5265,(R (R Z7768 u28 28) u116 116)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R u62 (R u57 Z2971 57) 62),(R (R Z5992 u28 28) u68 68),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z1843,Z3671,Z6592,Z1843⟩,⟨(R u12 Z2258 12),(R u69 Z4228 69),(R (R Z7062 u77 77) u101 101),(R u12 Z2258 12)⟩⟩,⟨⟨(R u7 Z725 7),(R u20 Z2684 20),(R (R Z5637 u63 63) u127 127),(R u7 Z725 7)⟩,⟨Z1553,(R u126 (R u121 Z3157 121) 126),(R (R Z6236 u77 77) u80 80),Z1553⟩,⟨(R u7 Z1984 7),Z3739,(R (R (R Z6791 u68 68) u80 80) u116 116),(R u7 Z1984 7)⟩,⟨(R u45 Z2310 45),(R (R u69 (R Z4468 u63 63) 69) u127 127),(R Z7175 u77 77),(R u45 Z2310 45)⟩⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R u45 Z2402 45),(R u69 Z4700 69),(R (R Z7568 u28 28) u85 85)⟩,⟨Z1084,(R u126 Z2815 126),(R (R Z5716 u63 63) u127 127),Z1084⟩,⟨Z1750,Z3372,(R Z6412 u28 28),Z1750⟩,⟨Z2162,Z3854,(R (R (R Z6876 u68 68) u104 104) u116 116),Z2162⟩⟩,⟨⟨(R u12 Z548 12),(R (R (R Z2556 u81 81) u97 97) u117 117),(R (R Z5011 u63 63) u127 127),(R (R (R Z7650 u28 28) u85 85) u116 116)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R u57 Z2939 57),(R (R Z5816 u63 63) u127 127),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z1824,Z3531,Z6500,Z1824⟩,⟨(R Z2237 u99 99),Z3881,(R (R (R Z6940 u70 70) u80 80) u101 101),(R Z2237 u99 99)⟩⟩,⟨⟨Z661,(R (R Z2663 u99 99) u116 116),(R (R Z5311 u63 63) u127 127),(R (R Z7822 u99 99) u101 101)⟩,⟨(R u90 Z1433 90),(R u121 Z3047 121),(R (R Z6012 u68 68) u104 104),(R u90 Z1433 90)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z3677,(R Z6644 u99 99),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u12 Z2262 12),(R (R u69 (R Z4252 u63 63) 69) u127 127),(R (R Z7075 u80 80) u99 99),(R u12 Z2262 12)⟩⟩,⟨⟨(R u12 Z777 12),(R u53 Z2729 53),(R (R Z5662 u63 63) u127 127),(R u12 Z777 12)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R u126 Z3198 126),(R (R Z6253 u28 28) u77 77),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R u7 Z1993 7),Z3761,(R (R (R Z6819 u28 28) u68 68) u85 85),(R u7 Z1993 7)⟩,⟨(R u62 (R u45 Z2351 45) 62),(R (R u69 (R Z4512 u63 63) 69) u127 127),(R (R (R Z7300 u77 77) u80 80) u99 99),(R u62 (R u45 Z2351 45) 62)⟩⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R u69 (R Z4732 u63 63) 69) u127 127),(R (R Z7590 u28 28) u99 99)⟩,⟨(R u7 Z1139 7),(R u53 Z2838 53),(R (R Z5742 u63 63) u127 127),(R u7 Z1139 7)⟩,⟨(R (R Z1761 u66 66) u97 97),Z3384,(R Z6432 u104 104),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2173,Z3862,(R (R Z6894 u70 70) u99 99),Z2173⟩⟩,⟨⟨(R u12 Z564 12),(R Z2585 u18 18),(R (R Z5050 u63 63) u127 127),(R (R Z7739 u28 28) u116 116)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R u121 Z2954 121),(R (R Z5852 u63 63) u127 127),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z1828,Z3615,(R (R Z6548 u28 28) u101 101),Z1828⟩,⟨Z2242,(R u69 Z4084 69),(R (R Z6964 u70 70) u99 99),Z2242⟩⟩,⟨⟨(R (R (R (R Z702 u70 70) u77 77) u80 80) u94 94),(R u20 Z2673 20),(R (R Z5580 u63 63) u127 127),(R (R Z7838 u101 101) u116 116)⟩,⟨(R (R (R Z1496 u77 77) u89 89) u94 94),(R u121 (R u91 Z3060 91) 121),(R (R Z6064 u28 28) u70 70),(R (R (R Z1496 u77 77) u89 89) u94 94)⟩,⟨Z1948,Z3708,(R Z6664 u101 101),Z1948⟩,⟨Z2273,(R u69 Z4396 69),(R (R Z7080 u80 80) u116 116),Z2273⟩⟩,⟨⟨(R u20 Z976 20),(R (R u53 Z2744 53) u61 61),(R (R Z5679 u63 63) u127 127),(R u20 Z976 20)⟩,⟨(R (R Z1655 u80 80) u94 94),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z6272 u77 77) u101 101),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2044,Z3776,(R (R Z6837 u68 68) u116 116),Z2044⟩,⟨(R u62 Z2360 62),(R u69 Z4536 69),(R (R Z7322 u28 28) u77 77),(R u62 Z2360 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10869 ok10869)
