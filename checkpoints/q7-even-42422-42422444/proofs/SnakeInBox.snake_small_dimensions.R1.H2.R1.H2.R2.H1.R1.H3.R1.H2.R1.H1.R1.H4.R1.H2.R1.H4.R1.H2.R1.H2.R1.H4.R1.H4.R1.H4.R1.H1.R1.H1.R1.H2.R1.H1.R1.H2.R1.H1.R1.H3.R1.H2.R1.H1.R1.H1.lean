import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s36674 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506553) (lf 909804095509413900) (lf 155653)) (node (lf 90068884532267569981440010) (lf 126453166243942) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323533) (lf 94565517049900) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693613) (lf 1130534357749841932) (lf 7315693613) (lf 7315693613))) (node (node (lf 900799099506311300) (lf 11543863340) (lf 12349292570) (lf 900799099506311300)) (node (lf 12416606373) (lf 7822194192156302082076) (lf 12416606373) (lf 12416606373)) (node (lf 12544308438262509879364) (lf 954875276826345530) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2040055) (lf 1130511269750145062) (lf 2040055) (lf 2040055))) (node (node (lf 1543675923) (lf 100064618299446) (lf 765703200816054310) (lf 1543675923)) (node (lf 105565935550622) (lf 116559775957036) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101304989) (lf 954873079279550536) (lf 15101304989) (lf 15101304989)) (node (lf 3260687) (lf 81372987424776) (lf 3260687) (lf 3260687))) (node (node (lf 120956816359564) (lf 954873077803057163) (lf 8560226106682844512324) (lf 120956816359564)) (node (lf 98531217785703672605851654) (lf 136353669906516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1026940569324912730) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 8781505937789120135176) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138823) (lf 3506559) (lf 114359142055956) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 14227767320) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449731147) (lf 8412580088802280210486) (lf 7449731147) (lf 7449731147)) (node (lf 16040902862) (lf 1130496975025029142) (lf 16040902862) (lf 16040902862))) (node (node (lf 42334217805837) (lf 14227767307) (lf 114360215797796) (lf 42334217805837)) (node (lf 101717107859607) (lf 85769423634460) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826967) (lf 1035947767908483130) (lf 1826967) (lf 1826967)) (node (lf 1153058410315186360) (lf 1130534359763107882) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1220629) (lf 100063074762763) (lf 8560081977201117233194) (lf 1220629)) (node (lf 1153027620231119024) (lf 126456051843126) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101321375) (lf 9150620998433449492552) (lf 15101321375) (lf 15101321375)) (node (lf 3326235) (lf 6125012661583527231496) (lf 3326235) (lf 3326235))) (node (node (lf 2885984291) (lf 981896878281670732) (lf 2885984291) (lf 2885984291)) (node (lf 15638012101) (lf 15435907174) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394278) (lf 1117018059967381604) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375445) (lf 6051207673089068548108) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409392645) (lf 123154362794008) (lf 7453340371076686266388) (lf 1409392645)) (node (lf 3288719403) (lf 112155286781976) (lf 3288719403) (lf 3288719403)) (node (lf 53331750363153) (lf 8412670160794827784246) (lf 53331750363153) (lf 53331750363153)) (node (lf 974965) (lf 1130511268944838682) (lf 974965) (lf 974965))) (node (node (lf 7527046286980775231620) (lf 917515) (lf 130853695766576) (lf 7527046286980775231620)) (node (lf 16711622839) (lf 9150485866255372320796) (lf 16711622839) (lf 16711622839)) (node (lf 52232909905995) (lf 900825486107148352) (lf 52232909905995) (lf 52232909905995)) (node (lf 7449862207) (lf 138004682702958) (lf 7449862207) (lf 7449862207))) (node (node (lf 12282159251) (lf 126453166161978) (lf 7674728336952530599984) (lf 12282159251)) (node (lf 55531042021443) (lf 112163071557696) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859683) (lf 1008918474234003532) (lf 1859683) (lf 1859683)) (node (lf 3326247) (lf 6493992579054663139336) (lf 3326247) (lf 3326247))) (node (node (lf 1351717) (lf 116557293158484) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 1008900880973905964) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835916005) (lf 138004682154094) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440993) (lf 91268860657676) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1105927) (lf 900805696709787676) (lf 127553416003606) (lf 1105927)) (node (lf 91882494649641645491191824) (lf 100066027552796) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1008921229322190992) (lf 918839882200645690) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056371) (lf 13959602256) (lf 2056371) (lf 2056371))) (node (node (lf 927828394321723526) (lf 918828891312324652) (lf 13959299142) (lf 927828394321723526)) (node (lf 4094124077) (lf 981870488190664732) (lf 4094124077) (lf 4094124077)) (node (lf 6510321755) (lf 981890279399964736) (lf 6510321755) (lf 6510321755)) (node (lf 3449251) (lf 138004682096710) (lf 3449251) (lf 3449251))) (node (node (lf 120407060603027) (lf 1026926274868150283) (lf 936859785516154954) (lf 120407060603027)) (node (lf 125908377215173) (lf 13422690376) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076771388835266596) (lf 1008922871877861460) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473723) (lf 7231916385199915925512) (lf 3473723) (lf 3473723))) (node (node (lf 10847144912192639614982) (lf 1117012563684425818) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 42336231399437) (lf 8412634126500250615852) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076604459) (lf 1130525561388253192) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539307) (lf 828755799320117260) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 155659) (lf 3375485) (lf 8781695091172493295628) (lf 155659)) (node (lf 94569476931722) (lf 9329049706) (lf 94569476931722) (lf 94569476931722)) (node (lf 8117504253868195217548) (lf 900819985864540214) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 1130496974890811412) (lf 15906480301) (lf 15906480301))) (node (node (lf 106507) (lf 475143) (lf 114359544709146) (lf 106507)) (node (lf 12349489316) (lf 7084369465202851627036) (lf 12349489316) (lf 12349489316)) (node (lf 12544308438262509764628) (lf 112157300195386) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023607) (lf 1130525563401519142) (lf 2023607) (lf 2023607))) (node (node (lf 5570224147) (lf 864791193341919286) (lf 855785095410728998) (lf 5570224147)) (node (lf 12819284126) (lf 126455380754476) (lf 12819284126) (lf 12819284126)) (node (lf 8265136760400524181660) (lf 981894677043822664) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3277077) (lf 7674512142180183867400) (lf 3277077) (lf 3277077))) (node (node (lf 6375596059) (lf 1008916274136809483) (lf 1071967769371164742) (lf 6375596059)) (node (lf 44535120453701) (lf 14630600794) (lf 44535120453701) (lf 44535120453701)) (node (lf 56631493189671) (lf 1117012562409242714) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457353) (lf 909801896486158344) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1204363) (lf 116557292929035) (lf 7674584206371291693076) (lf 1204363)) (node (lf 97318390292621) (lf 15435874328) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 7527172402059630149686) (lf 14027448523) (lf 14027448523)) (node (lf 16040902862) (lf 1130514567211335702) (lf 16040902862) (lf 16040902862))) (node (node (lf 81000834017453136398098442) (lf 15033491552) (lf 107763280150566) (lf 81000834017453136398098442)) (node (lf 105015642841239) (lf 7822284264148849655836) (lf 105015642841239) (lf 105015642841239)) (node (lf 1745097) (lf 123152416636986) (lf 1745097) (lf 1745097)) (node (lf 892989) (lf 1130507971886301232) (lf 892989) (lf 892989))) (node (node (lf 14295408787) (lf 1116992772475125814) (lf 1044936280029069354) (lf 14295408787)) (node (lf 1597507) (lf 12885426234) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 8043735291414593568844) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 90169080578056) (lf 3473693) (lf 3473693))) (node (node (lf 3422904355) (lf 112159515033676) (lf 3422904355) (lf 3422904355)) (node (lf 14027399305) (lf 16643981418) (lf 14027399305) (lf 14027399305)) (node (lf 1108016365720846502) (lf 1117019159479058534) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490133) (lf 7453160222693544607756) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630683653) (lf 9060614168) (lf 936830091722801172) (lf 4630683653)) (node (lf 3154468903) (lf 7516667928) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298487312) (lf 8486484158687564480566) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974931) (lf 1130525562596212762) (lf 974931) (lf 974931))) (node (node (lf 385055) (lf 16644137080) (lf 13557497930) (lf 385055)) (node (lf 34638710399019) (lf 8412634117704157593628) (lf 34638710399019) (lf 34638710399019)) (node (lf 12765570287955625001034) (lf 8265060184905422045248) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17249018081) (lf 1130517868430622782) (lf 17249018081) (lf 17249018081))) (node (node (lf 153933305790472) (lf 9060614202) (lf 882809992917844030) (lf 153933305790472)) (node (lf 55531042086981) (lf 125357211287616) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 9150611993433217990732) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 7010510420318724866056) (lf 3309867) (lf 3309867))) (node (node (lf 11611185315) (lf 1117009265149542484) (lf 11611185315) (lf 11611185315)) (node (lf 981897982156300482) (lf 1116987273641410604) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1117020816129425608) (lf 1130488177992351752) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375461) (lf 104463000387596) (lf 3375461) (lf 3375461)))) (node (node (node (lf 581639) (lf 1026906483658555403) (lf 8560036930209727168534) (lf 581639)) (node (lf 12886352044) (lf 112160655638556) (lf 12886352044) (lf 12886352044)) (node (lf 6107603027) (lf 1035933474257109050) (lf 6107603027) (lf 6107603027)) (node (lf 1126035161941164210) (lf 1130494776941264932) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5435957261) (lf 1008900880973791243) (lf 127556905664586) (lf 5435957261)) (node (lf 4094009373) (lf 1008892085954936860) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 1026926275673751616) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 1130525566220091472) (lf 3178761) (lf 3178761))) (node (node (lf 981871590588432522) (lf 105562176831552) (lf 1071984267011932264) (lf 981871590588432522)) (node (lf 117111747289221) (lf 123158993305676) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474425509) (lf 1026937270790029396) (lf 128108474425509) (lf 128108474425509)) (node (lf 3350935) (lf 8781442887394336833544) (lf 3350935) (lf 3350935))) (node (node (lf 100066766635142) (lf 123154631360608) (lf 100066766635142) (lf 100066766635142)) (node (lf 100344827939109294114947084) (lf 954857686116761644) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13355938164705535279146) (lf 1130488178260787212) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3441009) (lf 8560054939110678544396) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548883) (lf 3473789) (lf 90169885884436) (lf 548883)) (node (lf 33538393350187) (lf 136348770959472) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707854109071898083468) (lf 1035927976698921014) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211051) (lf 137998641971220) (lf 7584211051) (lf 7584211051))) (node (node (lf 1155211) (lf 12885426187) (lf 828753601236353050) (lf 1155211)) (node (lf 12349374612) (lf 864776894657544220) (lf 12349374612) (lf 12349374612)) (node (lf 14832804037) (lf 1008922871206674490) (lf 14832804037) (lf 14832804037)) (node (lf 206716307161204) (lf 138001058709546) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10403094675) (lf 954863185889493046) (lf 936839987327451174) (lf 10403094675)) (node (lf 175926223028284) (lf 12214288438) (lf 175926223028284) (lf 175926223028284)) (node (lf 53332690034719) (lf 1008916274808094792) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277079) (lf 7010438362724686807048) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 1026930675532202056) (lf 1071984262045827142) (lf 10671579287)) (node (lf 44535120453641) (lf 126458870415456) (lf 44535120453641) (lf 44535120453641)) (node (lf 108203214782563847118798918) (lf 1035951066711900256) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293515) (lf 1071931485487415304) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597587) (lf 136348502523915) (lf 792714902975676436) (lf 1597587)) (node (lf 97318390243469) (lf 94561892663320) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 8412616117599299239990) (lf 16040714443) (lf 16040714443)) (node (lf 62129856716849) (lf 16845586458) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112711552868493) (lf 15436144742) (lf 104465013653546) (lf 112711552868493)) (node (lf 135801968320663) (lf 864776897476165660) (lf 135801968320663) (lf 135801968320663)) (node (lf 2040009) (lf 125351842578490) (lf 2040009) (lf 2040009)) (node (lf 2056429) (lf 1130525564072607792) (lf 2056429) (lf 2056429))) (node (node (lf 14295408773) (lf 109960491499578) (lf 1044928579018211370) (lf 14295408773)) (node (lf 5570617411) (lf 14630469690) (lf 5570617411) (lf 5570617411)) (node (lf 193520556818512) (lf 954875278705459276) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195173) (lf 107761266884616) (lf 3195173) (lf 3195173))) (node (node (lf 12013838499) (lf 981901276059746388) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 7379517379178834346028) (lf 1663051) (lf 1663051)) (node (lf 57731273498697) (lf 2056309) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473755) (lf 6051225687487578062860) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221568645) (lf 10470121500) (lf 6272586621870053474326) (lf 13221568645)) (node (lf 7449468967) (lf 109958679560216) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573321) (lf 9150593966940080570422) (lf 123709085573321) (lf 123709085573321)) (node (lf 679987) (lf 16845717546) (lf 679987) (lf 679987))) (node (node (lf 1187975) (lf 94567060160556) (lf 15973417070) (lf 1187975)) (node (lf 34638576115739) (lf 8043735265026314502172) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610379350171) (lf 8265096213702441074752) (lf 122610379350171) (lf 122610379350171)) (node (lf 3187075) (lf 138001863196740) (lf 3187075) (lf 3187075))) (node (node (lf 50029725442067) (lf 136348770959418) (lf 1071961177267748926) (lf 50029725442067)) (node (lf 112713432342723) (lf 136352327729216) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007331) (lf 1117004865827848268) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 8560036922513145774088) (lf 3178801) (lf 3178801))) (node (node (lf 15369347237) (lf 1035947770123173978) (lf 15369347237) (lf 15369347237)) (node (lf 981896882577490058) (lf 8486367059599694495788) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136355080093896) (lf 1130496974085505032) (lf 136355080093896) (lf 136355080093896)) (node (lf 3506533) (lf 114358605185036) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1122313) (lf 85771235967004) (lf 7453367393773962166294) (lf 1122313)) (node (lf 3959873587) (lf 125354795368476) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 918844280247222330) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 1130514568150859812) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 94567060553772) (lf 127558247841886) (lf 9731940489)) (node (lf 4362592311) (lf 1035913683719208988) (lf 4362592311) (lf 4362592311)) (node (lf 6241820701) (lf 7822338331533634011208) (lf 6241820701) (lf 6241820701)) (node (lf 3178765) (lf 1130534363923857512) (lf 3178765) (lf 3178765))) (node (node (lf 10478164998020038606860) (lf 105560632983563) (lf 936853181466984510) (lf 10478164998020038606860)) (node (lf 7822338331541218279556) (lf 13691125836) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307766132901) (lf 116555749605460) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473729) (lf 936849886690279432) (lf 3473729) (lf 3473729))) (node (node (lf 1400875) (lf 125353386180708) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 981879284283686956) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584194667) (lf 1130496974353940492) (lf 7584194667) (lf 7584194667)) (node (lf 3359091) (lf 8781442889593360089100) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 12349243412) (lf 1138821)) (node (lf 59926403964941) (lf 475160) (lf 59926403964941) (lf 59926403964941)) (node (lf 6376005711) (lf 7379562420672666271798) (lf 6376005711) (lf 6376005711)) (node (lf 7584210991) (lf 1130534358286712852) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 13422911560) (lf 1044936278955327514) (lf 1155085)) (node (lf 101717107957927) (lf 981870486714007580) (lf 101717107957927) (lf 101717107957927)) (node (lf 990909030104334484) (lf 116555749425210) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130745) (lf 1130514568553513002) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013723795) (lf 1035927978913873974) (lf 8560226090190170095654) (lf 12013723795)) (node (lf 141300197744825) (lf 116560447045686) (lf 141300197744825) (lf 141300197744825)) (node (lf 6376087583) (lf 1026930673317609544) (lf 6376087583) (lf 6376087583)) (node (lf 3490073) (lf 7674521149379438624776) (lf 3490073) (lf 3490073))) (node (node (lf 14966579351) (lf 109960223391816) (lf 14966579351) (lf 14966579351)) (node (lf 57729259970569) (lf 126459138850916) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407277777063) (lf 1035953265735155812) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490125) (lf 8560289124092278980616) (lf 3490125) (lf 3490125)))) (node (node (node (lf 872488965) (lf 9060171800) (lf 101165002440724) (lf 872488965)) (node (lf 1062946280693907620) (lf 864791188308672536) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750395977) (lf 8043699250522946633782) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510992464) (lf 1130496975293464602) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6346382602072256233604) (lf 868363) (lf 11811733552) (lf 6346382602072256233604)) (node (lf 9076626847213796245654) (lf 8043681221830785957916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354475966664) (lf 7517061178) (lf 136354475966664) (lf 136354475966664)) (node (lf 1941725) (lf 16845832262) (lf 1941725) (lf 1941725))) (node (node (lf 30238650343447) (lf 119852807700491) (lf 1044936280431722544) (lf 30238650343447)) (node (lf 14161633475) (lf 868410) (lf 14161633475) (lf 14161633475)) (node (lf 17248821471) (lf 981896876067078220) (lf 17248821471) (lf 17248821471)) (node (lf 3211559) (lf 122054918258696) (lf 3211559) (lf 3211559))) (node (node (lf 15235080355) (lf 1035944471856726100) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 900814488306401324) (lf 58829979607107) (lf 58829979607107)) (node (lf 66528037642341) (lf 138001460928574) (lf 66528037642341) (lf 66528037642341)) (node (lf 3318163) (lf 7010456379322219577356) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 85765799510027) (lf 107762206408726) (lf 11074183301)) (node (lf 62126769446957) (lf 123152819290136) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085524113) (lf 1035927977370370102) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023635) (lf 16845881406) (lf 2023635) (lf 2023635))) (node (node (lf 1695883) (lf 864785690750451723) (lf 114362363281476) (lf 1695883)) (node (lf 11584834534455803985946) (lf 954848890426392604) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9224371956933029675162) (lf 9150539929242110165056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 138002265882694) (lf 3318163) (lf 3318163))) (node (node (lf 85232590831888008332066826) (lf 954868679756480523) (lf 1044942878038360132) (lf 85232590831888008332066826)) (node (lf 125907840311491) (lf 123158724870216) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930430971973) (lf 981901274113589332) (lf 59930430971973) (lf 59930430971973)) (node (lf 3408183) (lf 765686708141637640) (lf 3408183) (lf 3408183))) (node (node (lf 1368103) (lf 119855828041818) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 8412616112101741101100) (lf 51132727140427) (lf 51132727140427)) (node (lf 59930565173323) (lf 1130511267736879112) (lf 59930565173323) (lf 59930565173323)) (node (lf 3391851) (lf 8560027917512914272268) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79791760533807327459983364) (lf 1116978478823964700) (lf 8560226081394077073430) (lf 79791760533807327459983364)) (node (lf 1466531) (lf 136349911810076) (lf 1466531) (lf 1466531)) (node (lf 14698569923) (lf 1026930672914726970) (lf 14698569923) (lf 14698569923)) (node (lf 974951) (lf 1130496976098770982) (lf 974951) (lf 974951))) (node (node (lf 14026940553) (lf 94565516541963) (lf 7010555471708161441828) (lf 14026940553)) (node (lf 4228341791) (lf 11543199788) (lf 4228341791) (lf 4228341791)) (node (lf 14832853197) (lf 918844282663174216) (lf 14832853197) (lf 14832853197)) (node (lf 3326221) (lf 6493884492663606050824) (lf 3326221) (lf 3326221))) (node (node (lf 86321998758028) (lf 918844284206678088) (lf 8781695118660283990078) (lf 86321998758028)) (node (lf 8412670172896167501956) (lf 125358553464916) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1062977070778040484) (lf 1008926170412744794) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3178821) (lf 7453340364479616499720) (lf 3178821) (lf 3178821))) (node (node (lf 58827831861283) (lf 1117018061242564708) (lf 58827831861283) (lf 58827831861283)) (node (lf 112713566560397) (lf 1026915280154820652) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194661) (lf 137998105100300) (lf 7584194661) (lf 7584194661)) (node (lf 3408249) (lf 936849886958714892) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 8781559983183671934988) (lf 286725)) (node (lf 94569476931722) (lf 1117019160485757030) (lf 94569476931722) (lf 94569476931722)) (node (lf 121509793800333) (lf 1116987273641803820) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315497005) (lf 16845537300) (lf 7315497005) (lf 7315497005))) (node (node (lf 109960357789828) (lf 12214919222) (lf 104463939911706) (lf 109960357789828)) (node (lf 12416606357) (lf 774704904928591900) (lf 12416606357) (lf 12416606357)) (node (lf 12544308438262509879316) (lf 981896874993221690) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130743) (lf 137999849930790) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 100059450884107) (lf 8781415882289246978086) (lf 1812111379)) (node (lf 12886466742) (lf 119858310889516) (lf 12886466742) (lf 12886466742)) (node (lf 14832804045) (lf 954873079682203720) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 828743704423596040) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 954873081494143048) (lf 8560289157077627813956) (lf 1302559)) (node (lf 12027736546106405347334) (lf 123159932829786) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029942616135) (lf 1035947768177016922) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260743) (lf 882780298453483528) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204359) (lf 3539327) (lf 122055723565076) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 14630469656) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6375989319) (lf 864791191127326774) (lf 6375989319) (lf 6375989319)) (node (lf 1958118) (lf 1130500273559961622) (lf 1958118) (lf 1958118))) (node (node (lf 80999653353768227677749252) (lf 14630469639) (lf 127554355527716) (lf 80999653353768227677749252)) (node (lf 135802102669479) (lf 1116978477548388380) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023575) (lf 119853881704506) (lf 2023575) (lf 2023575)) (node (lf 2056411) (lf 101166881873968) (lf 2056411) (lf 2056411))) (node (node (lf 46731190542357) (lf 100064887177270) (lf 8781442906086034505770) (lf 46731190542357)) (node (lf 140750441922744) (lf 12214681654) (lf 140750441922744) (lf 140750441922744)) (node (lf 14967070927) (lf 109958679838792) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 7010456377123196321800) (lf 3375389) (lf 3375389))) (node (node (lf 2886000675) (lf 1008918476045942860) (lf 2886000675) (lf 2886000675)) (node (lf 13490495625) (lf 15435956326) (lf 13490495625) (lf 13490495625)) (node (lf 1071984270166999206) (lf 1117018059967430756) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3391829) (lf 6272568601973985820684) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 125353386082328) (lf 8560145015501272629268) (lf 2483134469)) (node (lf 3288719399) (lf 119852807700504) (lf 3288719399) (lf 3288719399)) (node (lf 62127843385361) (lf 954863183674900534) (lf 62127843385361) (lf 62127843385361)) (node (lf 958563) (lf 137999044624410) (lf 958563) (lf 958563))) (node (node (lf 253969) (lf 1138800) (lf 12752191550) (lf 253969)) (node (lf 136902151184567) (lf 7822338307344378200092) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909905947) (lf 9150485886046581620800) (lf 52232909905947) (lf 52232909905947)) (node (lf 210014640652382) (lf 1130511271360757822) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 819742003734659206) (lf 7114014727) (lf 936845484885590064) (lf 819742003734659206)) (node (lf 46734412161093) (lf 116561118134336) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 9150593979034708475980) (lf 6913040483) (lf 6913040483)) (node (lf 3162411) (lf 7231862342004387381256) (lf 3162411) (lf 3162411))) (node (node (lf 1315075282931302404) (lf 116555749425163) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 120410416455883) (lf 1035922479140782124) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108608659657) (lf 1130480481410842632) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490145) (lf 93467883945996) (lf 3490145) (lf 3490145)))) (node (node (node (lf 73735) (lf 954848888546885643) (lf 130851950936086) (lf 73735)) (node (lf 11216124835161333678096) (lf 10469457948) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1008921229322158224) (lf 954868679756480570) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1859795) (lf 16846028880) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 954857688331354156) (lf 14898937926) (lf 1187857)) (node (lf 4094124061) (lf 9150566931048665137180) (lf 4094124061) (lf 4094124061)) (node (lf 6241869909) (lf 1008911877164236864) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 1130517869235929162) (lf 3482023) (lf 3482023))) (node (node (lf 711654513434574986) (lf 1026926277485690944) (lf 1044946176573243466) (lf 711654513434574986)) (node (lf 117111478853765) (lf 136352864600136) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678076773038304034852) (lf 1008922872280514644) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3506491) (lf 792708305905909768) (lf 3506491) (lf 3506491))) (node (node (lf 10847144912193109417990) (lf 123152416636939) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 59928820162629) (lf 918828889097732140) (lf 59928820162629) (lf 59928820162629)) (node (lf 58830516477995) (lf 1130531058946473992) (lf 58830516477995) (lf 58830516477995)) (node (lf 3285391) (lf 7010528436916257636364) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286731) (lf 3391869) (lf 82473304375316) (lf 286731)) (node (lf 11476942986) (lf 136348502524010) (lf 11476942986) (lf 11476942986)) (node (lf 8707800064226900869260) (lf 918834384642457654) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307430383788) (lf 1130500273425743892) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 221195) (lf 1105978) (lf 127553684439066) (lf 221195)) (node (lf 12349489300) (lf 7379517370382741323804) (lf 12349489300) (lf 12349489300)) (node (lf 14295916741) (lf 112157702848570) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 1130531060959739942) (lf 2039929) (lf 2039929))) (node (node (lf 3422773267) (lf 900819990092513334) (lf 1044936279760633894) (lf 3422773267)) (node (lf 1581121) (lf 11543593004) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 981894677446475848) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 8559955857719852957704) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 1008916277022687304) (lf 1044949469739221062) (lf 4228112407)) (node (lf 57729259987013) (lf 14630649946) (lf 57729259987013) (lf 57729259987013)) (node (lf 65428391780423) (lf 1026943867457142880) (lf 65428391780423) (lf 65428391780423)) (node (lf 3162443) (lf 936823494653034504) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335435) (lf 9060565003) (lf 7674593213570546450452) (lf 1335435)) (node (lf 130304007577771) (lf 868376) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966989007) (lf 7822320307239519846454) (lf 14966989007) (lf 14966989007)) (node (lf 16040902862) (lf 1130517865746268182) (lf 16040902862) (lf 16040902862))) (node (node (lf 81000834017453136196747268) (lf 15033171979) (lf 11140644902) (lf 81000834017453136196747268)) (node (lf 100617327796375) (lf 8043645193033766928412) (lf 100617327796375) (lf 100617327796375)) (node (lf 2040021) (lf 123152819290170) (lf 2040021) (lf 2040021)) (node (lf 761917) (lf 138000521019440) (lf 761917) (lf 761917))) (node (node (lf 10537312389) (lf 105562176487482) (lf 1071957877793341482) (lf 10537312389)) (node (lf 4765294659) (lf 13422362682) (lf 4765294659) (lf 4765294659)) (node (lf 53332690051153) (lf 8265096220299510841420) (lf 53332690051153) (lf 53332690051153)) (node (lf 3490077) (lf 91268592222216) (lf 3490077) (lf 3490077))) (node (node (lf 6644129827) (lf 112159246647372) (lf 6644129827) (lf 6644129827)) (node (lf 128107132035209) (lf 16643981424) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 136347495825514) (lf 1908841) (lf 1908841)) (node (lf 3539285) (lf 7674521151578461880332) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9463472261) (lf 136348502523928) (lf 7674755343157132083220) (lf 9463472261)) (node (lf 4228243499) (lf 105560230330392) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298454544) (lf 981884781841825846) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974899) (lf 1130534358689366042) (lf 974899) (lf 974899))) (node (node (lf 647199) (lf 819749693805658123) (lf 13960151120) (lf 647199)) (node (lf 34638710399003) (lf 918820093004709916) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765570287955625000986) (lf 918839884616663104) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 17249018049) (lf 1130525565012131902) (lf 17249018049) (lf 17249018049))) (node (node (lf 153933305774088) (lf 7516667915) (lf 104465953243198) (lf 153933305774088)) (node (lf 55531042021381) (lf 126456722931776) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789635) (lf 1035940071595622476) (lf 15369789635) (lf 15369789635)) (node (lf 3375405) (lf 7231871349203642138632) (lf 3375405) (lf 3375405))) (node (node (lf 125905692565667) (lf 1008926169741606923) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 7527136367765052981292) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355080093924) (lf 16845438984) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391845) (lf 107761535320076) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122439) (lf 1026906486276390940) (lf 6494019608349008805910) (lf 1122439)) (node (lf 11879678096) (lf 116558702215196) (lf 11879678096) (lf 11879678096)) (node (lf 1745107) (lf 105560230330426) (lf 1745107) (lf 1745107)) (node (lf 991349) (lf 1130500274499485732) (lf 991349) (lf 991349))) (node (node (lf 3288473609) (lf 1008900883859898412) (lf 122059750096976) (lf 3288473609)) (node (lf 1564735) (lf 9150593952646429409308) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 9150611986836148224064) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 1130531063778312272) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 105560230330379) (lf 882809985267433534) (lf 1286173)) (node (lf 125907840311429) (lf 125358016593996) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307497681061) (lf 9150611997831264501844) (lf 130307497681061) (lf 130307497681061)) (node (lf 3375425) (lf 855785093397463048) (lf 3375425) (lf 3375425))) (node (node (lf 126455045701766) (lf 1117015862219309152) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344827939107644646129676) (lf 954857686519414828) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13355929156955920744490) (lf 16845471756) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3457393) (lf 8781415867995595816972) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 548899) (lf 3506557) (lf 91269397528596) (lf 548899)) (node (lf 26941055131661) (lf 10469212184) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 100062672142390) (lf 1695823) (lf 1695823)) (node (lf 62129856929839) (lf 1130514567077117972) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1269899) (lf 12886040640) (lf 747682205236772890) (lf 1269899)) (node (lf 1499191) (lf 900805692213379100) (lf 1499191) (lf 1499191)) (node (lf 14832803989) (lf 1026937269984591930) (lf 14832803989) (lf 14832803989)) (node (lf 141303956300009) (lf 1130507971483648042) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12013707411) (lf 981884780365135883) (lf 1071947978161831974) (lf 12013707411)) (node (lf 175926223028272) (lf 105565330604086) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510338127) (lf 1008916275210747976) (lf 6510338127) (lf 6510338127)) (node (lf 3293463) (lf 7231799291609604079624) (lf 3293463) (lf 3293463))) (node (node (lf 12819095707) (lf 1035937874518523976) (lf 8781695125257353756746) (lf 12819095707)) (node (lf 57729259986953) (lf 15033253984) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214782563847118798886) (lf 123152819372128) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342667) (lf 8560199052099731406856) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597603) (lf 1105944) (lf 7674638249566820237332) (lf 1597603)) (node (lf 130304007577765) (lf 94565113888792) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 900819988146356278) (lf 16040845519) (lf 16040845519)) (node (lf 62129722695761) (lf 1130493676758532122) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112710479093893) (lf 15435874315) (lf 127554758180906) (lf 112710479093893)) (node (lf 7010591510958326464662) (lf 864776897878818844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101239497) (lf 1117018059967332410) (lf 15101239497) (lf 15101239497)) (node (lf 2056413) (lf 1130534360165761072) (lf 2056413) (lf 2056413))) (node (node (lf 954848892909928580) (lf 112155286781963) (lf 1071950177185087530) (lf 954848892909928580)) (node (lf 13624713411) (lf 15033172026) (lf 13624713411) (lf 13624713411)) (node (lf 193520556802128) (lf 9150539935839179931724) (lf 193520556802128) (lf 193520556802128)) (node (lf 3227941) (lf 9127378952) (lf 3227941) (lf 3227941))) (node (node (lf 15235063971) (lf 981901276328181844) (lf 15235063971) (lf 15235063971)) (node (lf 50032947060803) (lf 7822239236948668891180) (lf 50032947060803) (lf 50032947060803)) (node (lf 66528037642343) (lf 137999716098084) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490139) (lf 6272586616372495335436) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000375941) (lf 774704907143184412) (lf 828747003898052630) (lf 10000375941)) (node (lf 7449600047) (lf 1008918473160097816) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556937) (lf 1026920777712959542) (lf 123709085556937) (lf 123709085556937)) (node (lf 13651122103079349665842) (lf 16845766704) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1302673) (lf 94561892663307) (lf 114361960628286) (lf 1302673)) (node (lf 34638576050203) (lf 8265096193911231774748) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 8486457142587358347328) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 1130517868833275972) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 900825487650652224) (lf 107764488126532) (lf 50031738724379)) (node (lf 117111478853827) (lf 112163608428616) (lf 117111478853827) (lf 117111478853827)) (node (lf 1035953273856082082) (lf 1117004865827897420) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211569) (lf 8781397851398063046664) (lf 3211569) (lf 3211569))) (node (node (lf 125905692565637) (lf 1035947770391609434) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982089117834) (lf 864785693569187884) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355080077512) (lf 1130500272620437512) (lf 136355080077512) (lf 136355080077512)) (node (lf 3359079) (lf 127552744914956) (lf 3359079) (lf 3359079)))) (node (node (node (lf 40133852209157) (lf 85770967580700) (lf 7674728322658879438870) (lf 40133852209157)) (node (lf 3959840803) (lf 126454307012636) (lf 3959840803) (lf 3959840803)) (node (lf 1794259) (lf 954873077803057210) (lf 1794259) (lf 1794259)) (node (lf 991351) (lf 1130517866685792292) (lf 991351) (lf 991351))) (node (node (lf 11879456909) (lf 94565113888779) (lf 130857453863016) (lf 11879456909)) (node (lf 4362592303) (lf 85769424027676) (lf 4362592303) (lf 4362592303)) (node (lf 6241755165) (lf 8043699260418551283784) (lf 6241755165) (lf 6241755165)) (node (lf 3195149) (lf 76974940848136) (lf 3195149) (lf 3195149))) (node (node (lf 85837127663780156267462668) (lf 105562445316160) (lf 1044939574134489150) (lf 85837127663780156267462668)) (node (lf 8412634141899923931268) (lf 136353133035596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474179749) (lf 1117009263874359380) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506497) (lf 1044936277747367944) (lf 3506497) (lf 3506497))) (node (node (lf 58827026571307) (lf 125351842578443) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912724082829) (lf 1008900881645305900) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742821) (lf 1130500272888872972) (lf 7315742821) (lf 7315742821)) (node (lf 3391859) (lf 855785093665898508) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 104463537258516) (lf 1204357)) (node (lf 33538393350181) (lf 12885426200) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449747535) (lf 7527136373262611120182) (lf 7449747535) (lf 7449747535)) (node (lf 7449960551) (lf 16845553686) (lf 7449960551) (lf 7449960551))) (node (node (lf 24740957921293) (lf 13691314252) (lf 91270471270436) (lf 24740957921293)) (node (lf 101717107957911) (lf 1026906483658801180) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827027) (lf 1117009263874179130) (lf 1827027) (lf 1827027)) (node (lf 17249018089) (lf 1130517867088445482) (lf 17249018089) (lf 17249018089))) (node (node (lf 12013756563) (lf 1035927979182309430) (lf 8781587019075087368230) (lf 12013756563)) (node (lf 141300197744817) (lf 119858981978166) (lf 141300197744817) (lf 141300197744817)) (node (lf 12913153249393756454942) (lf 1026930673720262728) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162395) (lf 8191029983444245594120) (lf 3162395) (lf 3162395))) (node (node (lf 14966841503) (lf 109960491827272) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874249) (lf 15301689444) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407143526567) (lf 1035953266137808996) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178833) (lf 8781695088973470040072) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409359877) (lf 112159246352408) (lf 936849887495585812) (lf 1409359877)) (node (lf 1062946280693907596) (lf 900819985864507416) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843418185) (lf 8486421108292781178934) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992432) (lf 1130500273828397082) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7526974222789667537028) (lf 1138794) (lf 111062486171696) (lf 7526974222789667537028)) (node (lf 9076653869361651826838) (lf 8412616103305648078876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 136347495776314) (lf 1794139) (lf 1794139)) (node (lf 140754267504860) (lf 138002266783818) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 84022336846697872777953286) (lf 119856096297018) (lf 1071957878195994672) (lf 84022336846697872777953286)) (node (lf 15235375299) (lf 917562) (lf 15235375299) (lf 15235375299)) (node (lf 15101305041) (lf 981896876469731404) (lf 15101305041) (lf 15101305041)) (node (lf 3227943) (lf 127552476479496) (lf 3227943) (lf 3227943))) (node (node (lf 12013887651) (lf 116557293109332) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 918828887084318764) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454227529) (lf 16845283398) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342687) (lf 7453178237092054122508) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221666949) (lf 85771235573788) (lf 10066903062) (lf 13221666949)) (node (lf 62126769446929) (lf 125351842578456) (lf 62126769446929) (lf 62126769446929)) (node (lf 1008921229322191048) (lf 100063075188790) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023603) (lf 16845930564) (lf 2023603) (lf 2023603))) (node (node (lf 1302663) (lf 864785695783780396) (lf 122058944790596) (lf 1302663)) (node (lf 11584825526706189451290) (lf 9150539909450900865052) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9224371956933029609626) (lf 8265123235300205346880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326211) (lf 138002668585030) (lf 3326211) (lf 3326211))) (node (node (lf 85232590957989897477251082) (lf 981890277923356683) (lf 114361557975110) (lf 85232590957989897477251082)) (node (lf 125908377182403) (lf 125357748158536) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076773038304280644) (lf 981901274516242516) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359035) (lf 8560054936911655288840) (lf 3359035) (lf 3359035))) (node (node (lf 56628540137507) (lf 119854284357643) (lf 56628540137507) (lf 56628540137507)) (node (lf 59928820162635) (lf 900814490588217388) (lf 59928820162635) (lf 59928820162635)) (node (lf 59930565173291) (lf 137997836664840) (lf 59930565173291) (lf 59930565173291)) (node (lf 3441003) (lf 747674508655378444) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9740205138888510980100) (lf 11543085063) (lf 8781695096670051434518) (lf 9740205138888510980100)) (node (lf 1466515) (lf 6715389547731715719196) (lf 1466515) (lf 1466515)) (node (lf 14698569875) (lf 109958276907066) (lf 14698569875) (lf 14698569875)) (node (lf 974903) (lf 1130500274633703462) (lf 974903) (lf 974903))) (node (node (lf 14027202705) (lf 94567329038380) (lf 8560081973902582349860) (lf 14027202705)) (node (lf 4228309039) (lf 105564659515436) (lf 4228309039) (lf 4228309039)) (node (lf 14832853149) (lf 9150503904843137646664) (lf 14832853149) (lf 14832853149)) (node (lf 3162383) (lf 7010393326728413020168) (lf 3162383) (lf 3162383))) (node (node (lf 120956816408724) (lf 918844280247222283) (lf 936856480001867844) (lf 120956816408724)) (node (lf 56629748359235) (lf 126458065109076) (lf 56629748359235) (lf 56629748359235)) (node (lf 1044961022799544484) (lf 1008926170815397978) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3195205) (lf 7674701293364533772296) (lf 3195205) (lf 3195205))) (node (node (lf 90067113590792198824411146) (lf 126452897759334) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301381) (lf 1026915280557473836) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194637) (lf 1130514566540247052) (lf 7584194637) (lf 7584194637)) (node (lf 3424633) (lf 1044936278015803404) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 8560226075896518934540) (lf 548869)) (node (lf 94569476931722) (lf 9060614250) (lf 94569476931722) (lf 94569476931722)) (node (lf 130305886822541) (lf 1116987273641852972) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 1130493676355878932) (lf 15906676941) (lf 15906676941))) (node (node (lf 109960827576454) (lf 12214255627) (lf 107762474844186) (lf 109960827576454)) (node (lf 12013838485) (lf 774704905331245084) (lf 12013838485) (lf 12013838485)) (node (lf 12544308434414017740820) (lf 1008918473160097850) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023655) (lf 1130514568285077542) (lf 2023655) (lf 2023655))) (node (node (lf 1812127763) (lf 100064886734902) (lf 792724798580326438) (lf 1812127763)) (node (lf 12886466718) (lf 123156845821996) (lf 12886466718) (lf 12886466718)) (node (lf 14832803997) (lf 9150539933640156676168) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 7231790284410349322248) (lf 3326223) (lf 3326223))) (node (node (lf 2080595991) (lf 981894679258415176) (lf 8781695121958818873412) (lf 2080595991)) (node (lf 12027736546106338197510) (lf 125358956118106) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616103) (lf 1035947768579670106) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293511) (lf 7674728314962298044424) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335431) (lf 9059893259) (lf 127553281785876) (lf 1335431)) (node (lf 90673421238057828838834188) (lf 15033171992) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449731143) (lf 864791191529979958) (lf 7449731143) (lf 7449731143)) (node (lf 16040902862) (lf 1130507970141470742) (lf 16040902862) (lf 16040902862))) (node (node (lf 81000833945388945089052676) (lf 14630838362) (lf 96768163708966) (lf 81000833945388945089052676)) (node (lf 135802102669463) (lf 7379562406379015110684) (lf 135802102669463) (lf 135802102669463)) (node (lf 135254830104726) (lf 119854284357690) (lf 135254830104726) (lf 135254830104726)) (node (lf 958557) (lf 138001058758704) (lf 958557) (lf 958557))) (node (node (lf 10182981046450943836164) (lf 1116992772206690358) (lf 101166478835754) (lf 10182981046450943836164)) (node (lf 140750441922736) (lf 12214730806) (lf 140750441922736) (lf 140750441922736)) (node (lf 14967070879) (lf 1117002666804592712) (lf 14967070879) (lf 14967070879)) (node (lf 3391773) (lf 693629114103578632) (lf 3391773) (lf 3391773))) (node (node (lf 3422871587) (lf 1026932874287022156) (lf 3422871587) (lf 3422871587)) (node (lf 128106595131529) (lf 136354877866086) (lf 128106595131529) (lf 128106595131529)) (node (lf 1108013067185963174) (lf 126451354255462) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3424597) (lf 6493929530858903093260) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630618117) (lf 126452897726488) (lf 882786895523250196) (lf 4630618117)) (node (lf 4228259887) (lf 123151745237016) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 954863184077553718) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958547) (lf 1130514567479771162) (lf 958547) (lf 958547))) (node (node (lf 385041) (lf 16644104312) (lf 13154844740) (lf 385041)) (node (lf 16711688377) (lf 8043699236229295472668) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 7822338327135587500096) (lf 52232909840411) (lf 52232909840411)) (node (lf 210014640652350) (lf 138001460543550) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 13745439023113) (lf 7114014731) (lf 8560226095687728234544) (lf 13745439023113)) (node (lf 55530505183301) (lf 119859653066816) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181475939) (lf 1026932872340865100) (lf 7181475939) (lf 7181475939)) (node (lf 3195179) (lf 8560027915313891016712) (lf 3195179) (lf 3195179))) (node (node (lf 10773348923200854310916) (lf 116557561593940) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410282221763) (lf 94565114003500) (lf 120410282221763) (lf 120410282221763)) (node (lf 136904835915977) (lf 1130484879457419272) (lf 136904835915977) (lf 136904835915977)) (node (lf 3514795) (lf 96766418878476) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 981870486713761803) (lf 6272631657866327261206) (lf 188423)) (node (lf 106114751766673) (lf 105563585773596) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229187940496) (lf 981890277923356730) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859763) (lf 16846143582) (lf 1859763) (lf 1859763))) (node (node (lf 1140957193) (lf 981879286095626284) (lf 15570108486) (lf 1140957193)) (node (lf 4362575917) (lf 8412724189696705167388) (lf 4362575917) (lf 4362575917)) (node (lf 6241869901) (lf 9150593972437638709312) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 1130525565817438282) (lf 3514795) (lf 3514795))) (node (node (lf 981871590655615114) (lf 1035933476472012864) (lf 999913478834339920) (lf 981871590655615114)) (node (lf 125907571875973) (lf 116561923440716) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307766132963) (lf 9150593983432754987092) (lf 130307766132963) (lf 130307766132963)) (node (lf 3522875) (lf 7674638242969750470664) (lf 3522875) (lf 3522875))) (node (node (lf 88859811120685952352403462) (lf 123154631311456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 918828889500385324) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355938164705535475786) (lf 1130534357481406472) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3375473) (lf 7453250294686092181516) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548875) (lf 3416479) (lf 7674521155976508391444) (lf 548875)) (node (lf 1417261) (lf 136348770959466) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 954863182198292534) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 1130507970007253012) (lf 1957999) (lf 1957999))) (node (node (lf 352267) (lf 1138746) (lf 6272631660065350516762) (lf 352267)) (node (lf 101167016476820) (lf 8486322014807327686684) (lf 101167016476820) (lf 101167016476820)) (node (lf 14295916693) (lf 1117004865827602490) (lf 14295916693) (lf 14295916693)) (node (lf 1693419988264583272) (lf 1130534359494672422) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5570256915) (lf 900819990360948790) (lf 1071957877524906022) (lf 5570256915)) (node (lf 35738356260913) (lf 11543642156) (lf 35738356260913) (lf 35738356260913)) (node (lf 53332690034767) (lf 9150566955237920948296) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211543) (lf 82472499068936) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 1026930675263766600) (lf 1071971067906097222) (lf 6375596055)) (node (lf 40136939708425) (lf 136354072559706) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808136231) (lf 1026943867859796064) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 999873890375745544) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597579) (lf 9060614155) (lf 828755799856988180) (lf 1597579)) (node (lf 95119232770189) (lf 917528) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 8043681236124437119030) (lf 16040730831) (lf 16040730831)) (node (lf 62129856913489) (lf 1130525562327777302) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 95118293082253) (lf 15301927012) (lf 114360350015526) (lf 95118293082253)) (node (lf 105015642742935) (lf 8265006121918684200988) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843401) (lf 1117015860944044090) (lf 1843401) (lf 1843401)) (node (lf 1711431637323710524) (lf 1130514568956166192) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 117108525670533) (lf 105557411708939) (lf 8781505956480817807402) (lf 117108525670533)) (node (lf 5033730115) (lf 13690830906) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457348688) (lf 8412670172889455689804) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522845) (lf 96766150443016) (lf 3522845) (lf 3522845))) (node (node (lf 11208532131) (lf 112157702848523) (lf 11208532131) (lf 11208532131)) (node (lf 15638012041) (lf 819749694074175532) (lf 15638012041) (lf 15638012041)) (node (lf 62129454243941) (lf 137997837049864) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359067) (lf 8559964867118130970636) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000343173) (lf 10470088732) (lf 8560226080294565445652) (lf 10000343173)) (node (lf 7449468971) (lf 918844280247222296) (lf 7449468971) (lf 7449468971)) (node (lf 114912858317001) (lf 8412724203990356328502) (lf 114912858317001) (lf 114912858317001)) (node (lf 811091) (lf 16845668388) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590002182) (lf 819749699509993516) (lf 14899675230) (lf 81605370723245044590002182)) (node (lf 33539064422427) (lf 918820093407363100) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765570287955624935450) (lf 9150503900445091135552) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 17248821441) (lf 1130531062570352702) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269787) (lf 9329049658) (lf 936853188446388286) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 12885770304) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789603) (lf 1035940071998275660) (lf 15369789603) (lf 15369789603)) (node (lf 3391789) (lf 747672309632122888) (lf 3391789) (lf 3391789))) (node (node (lf 15369281699) (lf 1008926172627337306) (lf 15369281699) (lf 15369281699)) (node (lf 927853687049044106) (lf 7822284272944942678060) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 128108541542600) (lf 1130493675550572552) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424613) (lf 9395814412) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1237127) (lf 1035913685262712860) (lf 1044936278686892054) (lf 1237127)) (node (lf 105564995944592) (lf 119857237147676) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698586323) (lf 105560632983610) (lf 14698586323) (lf 14698586323)) (node (lf 958565) (lf 1130507971080994852) (lf 958565) (lf 958565))) (node (node (lf 5435957257) (lf 1035922481355735084) (lf 127557308317776) (lf 5435957257)) (node (lf 35738356244535) (lf 1026906484061798428) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321693) (lf 105560633327680) (lf 6510321693) (lf 6510321693)) (node (lf 3227913) (lf 1130534362313244752) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 105562445267008) (lf 7674728344649111994430) (lf 15944730714125)) (node (lf 125908377182341) (lf 126457528238156) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 1035944469642133588) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408193) (lf 882806691161735176) (lf 3408193) (lf 3408193))) (node (node (lf 1035927981061849222) (lf 125351439925259) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114897932) (lf 9150539918246993887276) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13355938164155175485482) (lf 1130493675819008012) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3482023) (lf 7010555458514021908492) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 93468420816916) (lf 77978150488493595035746308)) (node (lf 33538124898341) (lf 11543085080) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436465227) (lf 100063074795574) (lf 5436465227) (lf 5436465227)) (node (lf 7584211047) (lf 936830094205911060) (lf 7584211047) (lf 7584211047))) (node (node (lf 1400971) (lf 13422878792) (lf 828755800259641370) (lf 1400971)) (node (lf 34638307581975) (lf 918820090991296540) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295802005) (lf 1035944469373550650) (lf 14295802005) (lf 14295802005)) (node (lf 141303956299961) (lf 1130511270018580522) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14161191059) (lf 981884783653765174) (lf 8560199068592405823526) (lf 14161191059)) (node (lf 175926223011888) (lf 109963377180726) (lf 175926223011888) (lf 175926223011888)) (node (lf 6510338079) (lf 9150593976835685220424) (lf 6510338079) (lf 6510338079)) (node (lf 3326231) (lf 675614715594063880) (lf 3326231) (lf 3326231))) (node (node (lf 14966579355) (lf 109958276907019) (lf 8560289163674697580624) (lf 14966579355)) (node (lf 57729796874309) (lf 15033303136) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407277777123) (lf 1117015860944126048) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375437) (lf 8191291192222633558024) (lf 3375437) (lf 3375437)))) (node (node (node (lf 7158066364012550996100) (lf 1138712) (lf 8560081965106489327636) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 94565516541976) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978771065200842) (lf 900819988549009462) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 62129722499121) (lf 1130494776270176282) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 112711552835717) (lf 15436177510) (lf 12349472816) (lf 112711552835717)) (node (lf 9076653869361651925158) (lf 9150449837458353291292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950549) (lf 126450951569466) (lf 16711950549) (lf 16711950549)) (node (lf 2105581) (lf 104465953628222) (lf 2105581) (lf 2105581))) (node (node (lf 1237015) (lf 112159514787898) (lf 8560226092389193351210) (lf 1237015)) (node (lf 14161584323) (lf 15301640250) (lf 14161584323) (lf 14161584323)) (node (lf 15101321437) (lf 8265123241897275113548) (lf 15101321437) (lf 15101321437)) (node (lf 3260709) (lf 111059801817096) (lf 3260709) (lf 3260709))) (node (node (lf 11476983971) (lf 1008922874092453972) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 8264961094718503436332) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454243913) (lf 137999850315814) (lf 62129454243913) (lf 62129454243913)) (node (lf 3539291) (lf 6493947545257412608012) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074117765) (lf 819740897712504843) (lf 91269531746326) (lf 11074117765)) (node (lf 1450033) (lf 112157300195352) (lf 1450033) (lf 1450033)) (node (lf 114912724066449) (lf 1026920778115612726) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056439) (lf 1507445) (lf 2056439) (lf 2056439))) (node (node (lf 1695889) (lf 94567328596012) (lf 127556100358206) (lf 1695889)) (node (lf 11584834534455804051498) (lf 8412670146501176623132) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 120410684874907) (lf 954868681233039424) (lf 120410684874907) (lf 120410684874907)) (node (lf 3252619) (lf 1130525565414785092) (lf 3252619) (lf 3252619))) (node (node (lf 50031738740763) (lf 918839882200645643) (lf 909834889216999492) (lf 50031738740763)) (node (lf 125907571876035) (lf 116561655005256) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876069) (lf 8265123246295321624660) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 6494019600652427411464) (lf 3309873) (lf 3309873))) (node (node (lf 15369281669) (lf 119853881704459) (lf 15369281669) (lf 15369281669)) (node (lf 1679437) (lf 864785693971841068) (lf 1679437) (lf 1679437)) (node (lf 61030211084363) (lf 138001058430984) (lf 61030211084363) (lf 61030211084363)) (node (lf 3457383) (lf 130851279847436) (lf 3457383) (lf 3457383)))) (node (node (node (lf 40133852274697) (lf 85769423388683) (lf 936831191234428950) (lf 40133852274697)) (node (lf 3959840787) (lf 10469851164) (lf 3959840787) (lf 3959840787)) (node (lf 1728707) (lf 981894675969933370) (lf 1728707) (lf 1728707)) (node (lf 8121147495) (lf 1130525563267301412) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 94567328989228) (lf 7010528450110397169700) (lf 14026940557)) (node (lf 4362592287) (lf 1116978477548830748) (lf 4362592287) (lf 4362592287)) (node (lf 15101305051) (lf 8412634141893413404744) (lf 15101305051) (lf 15101305051)) (node (lf 3244301) (lf 6051162634893771505672) (lf 3244301) (lf 3244301))) (node (node (lf 10478164998020038557708) (lf 1116998269764829248) (lf 1071961172301365310) (lf 10478164998020038557708)) (node (lf 8412670170696942895236) (lf 119860995244116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307497435301) (lf 1117009263874408532) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522881) (lf 7231979435594699227144) (lf 3522881) (lf 3522881))) (node (node (lf 58827831877675) (lf 125353654616164) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793849541) (lf 1008900882047959084) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315742797) (lf 1130507969470382092) (lf 7315742797) (lf 7315742797)) (node (lf 3252619) (lf 882806691430170636) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 107762072190996) (lf 1335429)) (node (lf 26941055082509) (lf 13422362648) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 7822284278442500816950) (lf 5302214727) (lf 5302214727)) (node (lf 7449960527) (lf 1130493676490096662) (lf 7449960527) (lf 7449960527))) (node (node (lf 24740957888517) (lf 13691347020) (lf 107763145932836) (lf 24740957888517)) (node (lf 105015777091751) (lf 1035913683047759900) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728663) (lf 1008926169741606970) (lf 1728663) (lf 1728663)) (node (lf 17249018041) (lf 1130525563669954602) (lf 17249018041) (lf 17249018041))) (node (node (lf 14161240211) (lf 100062672109579) (lf 8781695105466144456742) (lf 14161240211)) (node (lf 141300197695665) (lf 123157516910646) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321435) (lf 9150611991234194735176) (lf 15101321435) (lf 15101321435)) (node (lf 3195163) (lf 8559964864919107715080) (lf 3195163) (lf 3195163))) (node (node (lf 1335331) (lf 954875280517398604) (lf 1335331) (lf 1335331)) (node (lf 12101532530700077006856) (lf 15301738596) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 135805726941351) (lf 9150621013826612281444) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244369) (lf 81373255860236) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483101701) (lf 116557292929048) (lf 7231979442191768993812) (lf 2483101701)) (node (lf 1062944631225090188) (lf 105557411708952) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192781) (lf 918834386655871030) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 138001058578458) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7527046280383705464964) (lf 917511) (lf 114361021104176) (lf 7527046280383705464964)) (node (lf 9076653868811560468630) (lf 900805694495195164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52233044189211) (lf 136347495825466) (lf 52233044189211) (lf 52233044189211)) (node (lf 7986864191) (lf 138002669437008) (lf 7986864191) (lf 7986864191))) (node (node (lf 10256524826167014998022) (lf 125353654517818) (lf 8191210149419573297200) (lf 10256524826167014998022)) (node (lf 1017928978064244931) (lf 16643981370) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 17248821457) (lf 8412724216084984234060) (lf 17248821457) (lf 17248821457)) (node (lf 3260711) (lf 130851011411976) (lf 3260711) (lf 3260711))) (node (node (lf 15235113123) (lf 116555346771979) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 954857684640153644) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500738633) (lf 138002266234954) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375457) (lf 8191048000041778364428) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221798021) (lf 864776894657298443) (lf 114359276273686) (lf 13221798021)) (node (lf 11215908654132681342992) (lf 7517061144) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8265082710607389065360) (lf 1116992771199991862) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056419) (lf 2056262) (lf 2056419) (lf 2056419))) (node (node (lf 1695879) (lf 900814492802809900) (lf 127556503011396) (lf 1695879)) (node (lf 11584834533905444192282) (lf 8412697168098940895260) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9224362949183415074970) (lf 8412697187890150195264) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3350935) (lf 138003608223814) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897410068490) (lf 981890281211904064) (lf 127555697705030) (lf 85232590957989897410068490)) (node (lf 117111747322053) (lf 126457259802696) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304280612) (lf 9150566961834990714964) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391803) (lf 8781415865796572561416) (lf 3391803) (lf 3391803))) (node (node (lf 10846928735012479320070) (lf 119856096477274) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921869) (lf 900814490990870572) (lf 44535388921869) (lf 44535388921869)) (node (lf 59930564976683) (lf 1130514566271811592) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457387) (lf 7453232280287582666764) (lf 3457387) (lf 3457387)))) (node (node (node (lf 79174032212100) (lf 11543830572) (lf 91269800181786) (lf 79174032212100)) (node (lf 12282388643) (lf 774704901707366428) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 109958679560250) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 138001058676774) (lf 7986798647) (lf 7986798647))) (node (node (lf 936845489248239752) (lf 1116987274648551468) (lf 855785095276511268) (lf 936845489248239752)) (node (lf 96111964126363120197550110) (lf 109962706092076) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305045) (lf 8043735289215570313288) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 7231754255613330292744) (lf 3211535) (lf 3211535))) (node (node (lf 120956816408716) (lf 918844284475113544) (lf 1044942872669372484) (lf 120956816408716)) (node (lf 56630151028807) (lf 14227947604) (lf 56630151028807) (lf 56630151028807)) (node (lf 1062975421309026468) (lf 9150593986731289870426) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3162439) (lf 8191210127429340741640) (lf 3162439) (lf 3162439))) (node (node (lf 90068884478223274941366282) (lf 126453166194790) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323589) (lf 1035922479409578028) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194605) (lf 1130517865075179532) (lf 7584194605) (lf 7584194605)) (node (lf 3449251) (lf 7453340366678639755276) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548871) (lf 3219847) (lf 8781587004781436207116) (lf 548871)) (node (lf 11544125578) (lf 7517061131) (lf 11544125578) (lf 11544125578)) (node (lf 8707854109071898132676) (lf 864791188308705334) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676909) (lf 1130494775867523092) (lf 15906676909) (lf 15906676909))) (node (node (lf 1138699) (lf 12214951990) (lf 10335338522) (lf 1138699)) (node (lf 12416491669) (lf 819740897981153308) (lf 12416491669) (lf 12416491669)) (node (lf 102762974726246480931749908) (lf 1035940071326974010) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781943) (lf 1130517866820010022) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422740499) (lf 864791188308672523) (lf 8781442903887011250214) (lf 3422740499)) (node (lf 105565935550622) (lf 125355869110316) (lf 105565935550622) (lf 105565935550622)) (node (lf 14832738461) (lf 8412697192288196706376) (lf 14832738461) (lf 14832738461)) (node (lf 3195157) (lf 666607516339306504) (lf 3195157) (lf 3195157))) (node (node (lf 4228112411) (lf 1008916276754251848) (lf 1044946171204288582) (lf 4228112411)) (node (lf 1646665) (lf 126458467762266) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 119854284488794) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 8560172030501967134728) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597575) (lf 100064886702087) (lf 6493992585651732906004) (lf 1597575)) (node (lf 97318390292645) (lf 15301640216) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 9150449851752004452406) (lf 7449862223) (lf 7449862223)) (node (lf 1958094) (lf 137998776188950) (lf 1958094) (lf 1958094))) (node (node (lf 81000834017446539126980612) (lf 14630871130) (lf 12349390886) (lf 81000834017446539126980612)) (node (lf 105015642841255) (lf 7527136358968959959068) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843413) (lf 1026943867054456890) (lf 1843413) (lf 1843413)) (node (lf 893021) (lf 855780694075883568) (lf 893021) (lf 893021))) (node (node (lf 10537312403) (lf 1116992771199516683) (lf 909828291207708714) (lf 10537312403)) (node (lf 140750441873584) (lf 136351656640566) (lf 140750441873584) (lf 140750441873584)) (node (lf 1008928926708908190) (lf 1117002666804641864) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440925) (lf 8559982879317617229832) (lf 3440925) (lf 3440925))) (node (node (lf 6644097059) (lf 112157300195339) (lf 6644097059) (lf 6644097059)) (node (lf 15638077641) (lf 917610) (lf 15638077641) (lf 15638077641)) (node (lf 1108016365787996326) (lf 1117019159479009382) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3473749) (lf 7231799293808627335180) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483200005) (lf 9329000472) (lf 7674728321559367811092) (lf 2483200005)) (node (lf 7449485359) (lf 7114014744) (lf 7449485359) (lf 7449485359)) (node (lf 101553901283135817486237712) (lf 9150539923744552026166) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974947) (lf 1130517866014703642) (lf 974947) (lf 974947))) (node (node (lf 253959) (lf 16643981323) (lf 1507398) (lf 253959)) (node (lf 136352328261814) (lf 8265060165114212745244) (lf 136352328261814) (lf 136352328261814)) (node (lf 50033349713947) (lf 8043699256020504772672) (lf 50033349713947) (lf 50033349713947)) (node (lf 210014640521278) (lf 1130514569895690302) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1261021641035644936) (lf 9329000506) (lf 8781695110963702595632) (lf 1261021641035644936)) (node (lf 55531042054213) (lf 123158187999296) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 1026932872743518284) (lf 7181492323) (lf 7181492323)) (node (lf 3244331) (lf 6272640657369000624136) (lf 3244331) (lf 3244331))) (node (node (lf 1315106069256880132) (lf 1117009264881107028) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120410416439491) (lf 94565516656684) (lf 120410416439491) (lf 120410416439491)) (node (lf 136904835899593) (lf 1130485978969063432) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539297) (lf 12349177868) (lf 3539297) (lf 3539297)))) (node (node (node (lf 319495) (lf 981870490002604060) (lf 6493992586751244533782) (lf 319495)) (node (lf 105564995944592) (lf 109961632350236) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728595) (lf 1026926274868150330) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 16846274670) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 1008900883591462956) (lf 114362765934666) (lf 3288473613)) (node (lf 4362575901) (lf 1008892085552283676) (lf 4362575901) (lf 4362575901)) (node (lf 6241869853) (lf 1026926275271098432) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 1130534361910591562) (lf 3383707) (lf 3383707))) (node (node (lf 981870491076804746) (lf 1035933476740448320) (lf 1044949475108126800) (lf 981870491076804746)) (node (lf 125908377247941) (lf 119860458373196) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474425541) (lf 1026937270387376212) (lf 128108474425541) (lf 128108474425541)) (node (lf 3277119) (lf 8560081958509419560968) (lf 3277119) (lf 3277119))) (node (node (lf 127005875298467) (lf 123152819290123) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114947140) (lf 8486457131592242069548) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13355938164705535475754) (lf 1130485979237498892) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3408241) (lf 8191120057635816423436) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 286739) (lf 3441021) (lf 84672327663636) (lf 286739)) (node (lf 26941055131685) (lf 136348502524016) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 981884780365168694) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929895) (lf 1130511268542185492) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 614411) (lf 12886007872) (lf 6493992588950267789338) (lf 614411)) (node (lf 11946721428) (lf 9150404801462079504412) (lf 11946721428) (lf 11946721428)) (node (lf 117112149942421) (lf 981901273039798330) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693419988264583272) (lf 1130500274902138922) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10134659219) (lf 918834388870463542) (lf 909818389160575014) (lf 10134659219)) (node (lf 1441187619047702576) (lf 136350985551916) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510338139) (lf 8412724213885960978504) (lf 6510338139) (lf 6510338139)) (node (lf 3227927) (lf 6124994647185017716744) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 1026930672914726923) (lf 1044957166320730182) (lf 6375858207)) (node (lf 57729796874311) (lf 125359358771296) (lf 57729796874311) (lf 57729796874311)) (node (lf 65427854647335) (lf 9150612004428334268512) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244363) (lf 1044909887320539144) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335443) (lf 136348770959367) (lf 7231916391796985692180) (lf 1335443)) (node (lf 130303739125901) (lf 16643981336) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 8265042165009354391606) (lf 14966972619) (lf 14966972619)) (node (lf 62129856913457) (lf 1130534358420930582) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112710479126669) (lf 15301959780) (lf 127554489745446) (lf 112710479126669)) (node (lf 135802505322647) (lf 8412580074508629049372) (lf 135802505322647) (lf 135802505322647)) (node (lf 2040033) (lf 125351439925306) (lf 2040033) (lf 2040033)) (node (lf 2105595) (lf 1130517867491098672) (lf 2105595) (lf 2105595))) (node (node (lf 14295474325) (lf 105562444922938) (lf 8560172049193664806954) (lf 14295474325)) (node (lf 5033746499) (lf 14227767354) (lf 5033746499) (lf 5033746499)) (node (lf 193520556818524) (lf 954875278302806092) (lf 193520556818524) (lf 193520556818524)) (node (lf 3178789) (lf 12349145096) (lf 3178789) (lf 3178789))) (node (node (lf 11476967587) (lf 1117004867103031372) (lf 11476967587) (lf 11476967587)) (node (lf 1044949476249731208) (lf 7084369473998944649260) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66527500755045) (lf 137998105485324) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391835) (lf 84671790792716) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074084997) (lf 10469212171) (lf 84672461881366) (lf 11074084997)) (node (lf 4228243495) (lf 1008916274136809496) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573325) (lf 1008906379606097974) (lf 123709085573325) (lf 123709085573325)) (node (lf 811059) (lf 16845684774) (lf 811059) (lf 811059))) (node (node (lf 1187979) (lf 94561892663303) (lf 15570763880) (lf 1187979)) (node (lf 34638576115755) (lf 9150503880653881835548) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765561280206010400794) (lf 8043735284817523802176) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 141303889002688) (lf 1130534361105285182) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 50029859676187) (lf 136348502523962) (lf 1044939579503476798) (lf 50029859676187)) (node (lf 97926681079912863791333380) (lf 12885819456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 112157703094348) (lf 15504007363) (lf 15504007363)) (node (lf 3457325) (lf 7453232278088559411208) (lf 3457325) (lf 3457325))) (node (node (lf 11611185285) (lf 1026940568519524363) (lf 11611185285) (lf 11611185285)) (node (lf 981897982156300426) (lf 8265006130714777223212) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1117020816129425608) (lf 1130494775062216712) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457381) (lf 111060070252556) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1368199) (lf 85769020735499) (lf 882787995034877974) (lf 1368199)) (node (lf 12886352016) (lf 123155772080156) (lf 12886352016) (lf 12886352016)) (node (lf 14295916739) (lf 1116998268757737530) (lf 14295916739) (lf 14295916739)) (node (lf 958549) (lf 137999715713060) (lf 958549) (lf 958549))) (node (node (lf 5436219409) (lf 1035922481624170540) (lf 130855843250256) (lf 5436219409)) (node (lf 4362592315) (lf 1035913683316555804) (lf 4362592315) (lf 4362592315)) (node (lf 6241820749) (lf 1116998268758081600) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 1130534363252768862) (lf 3293449) (lf 3293449))) (node (node (lf 10478164998020038606868) (lf 105562176880704) (lf 8560172060188781084734) (lf 10478164998020038606868)) (node (lf 8412670172896167502018) (lf 13691076684) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307766132933) (lf 1035944470044786772) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440961) (lf 101164197134344) (lf 3440961) (lf 3440961))) (node (node (lf 126456052375686) (lf 125353654567012) (lf 126456052375686) (lf 126456052375686)) (node (lf 114912724082885) (lf 981879283881033772) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 1130494775330652172) (lf 1941613) (lf 1941613)) (node (lf 3506545) (lf 8560081960708442816524) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 96766955749396) (lf 1106053)) (node (lf 24741897609229) (lf 12214255640) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 1116992771199549494) (lf 5436465223) (lf 5436465223)) (node (lf 7584211023) (lf 1130517865612050452) (lf 7584211023) (lf 7584211023))) (node (node (lf 1663115) (lf 13422362635) (lf 828759098794573850) (lf 1663115)) (node (lf 11437512784544503578662) (lf 954848888547131420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510330671253) (lf 116555346772026) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775456441) (lf 138000118366250) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403111059) (lf 1008906381418037302) (lf 8781559997477323096102) (lf 10403111059)) (node (lf 106115691389105) (lf 112162400469046) (lf 106115691389105) (lf 106115691389105)) (node (lf 6376087631) (lf 8486529204579442917448) (lf 6376087631) (lf 6376087631)) (node (lf 3424537) (lf 7453160220494521352200) (lf 3424537) (lf 3424537))) (node (node (lf 12819095703) (lf 109960491778120) (lf 8781695128555888640080) (lf 12819095703)) (node (lf 44535120437257) (lf 136354475212896) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608643239) (lf 1117015860944175200) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457357) (lf 8560226073697495678984) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1089541) (lf 100064618266648) (lf 8781442893991406600212) (lf 1089541)) (node (lf 792728653582860428) (lf 100059450884120) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 9150485880549023481910) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 765696606900404250) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112711552966797) (lf 1106026) (lf 107763951239216) (lf 112711552966797)) (node (lf 9076653869361651925142) (lf 7822320292945868685340) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950537) (lf 126451354222650) (lf 16711950537) (lf 16711950537)) (node (lf 2105565) (lf 138001461477438) (lf 2105565) (lf 2105565))) (node (node (lf 30238247673875) (lf 119855827861562) (lf 855785096081817648) (lf 30238247673875)) (node (lf 15235326147) (lf 15435874362) (lf 15235326147) (lf 15235326147)) (node (lf 15101321425) (lf 8486484170782192386124) (lf 15101321425) (lf 15101321425)) (node (lf 3162407) (lf 114358336749576) (lf 3162407) (lf 3162407))) (node (node (lf 12013854883) (lf 1035944471588290644) (lf 12013854883) (lf 12013854883)) (node (lf 58829979639883) (lf 864785690750566444) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500755017) (lf 138000118751274) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277151) (lf 828747003226963980) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221601413) (lf 819740903416971292) (lf 12349259798) (lf 13221601413)) (node (lf 62126769446959) (lf 112157702848536) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085556881) (lf 1035927976967716918) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023651) (lf 2056376) (lf 2023651) (lf 2023651))) (node (node (lf 1302667) (lf 864785695515344940) (lf 13153910852) (lf 1302667)) (node (lf 11584834534455804051482) (lf 954848890023739420) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9224371956933029675210) (lf 954868681635692608) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293443) (lf 1130534361507938372) (lf 3293443) (lf 3293443))) (node (node (lf 85231410240267290920763402) (lf 918839886428602432) (lf 936856486981271620) (lf 85231410240267290920763402)) (node (lf 117111747289283) (lf 119860189937736) (lf 117111747289283) (lf 117111747289283)) (node (lf 59930162520133) (lf 8412697198885266473044) (lf 59930162520133) (lf 59930162520133)) (node (lf 3359031) (lf 7010528434717234380808) (lf 3359031) (lf 3359031))) (node (node (lf 1026915284114751620) (lf 119856096428122) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 9150449846254446313516) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030211084331) (lf 1130507969201946632) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359083) (lf 7010501415318493364236) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9739988966106397196292) (lf 85771236016156) (lf 7674755344256643710998) (lf 9739988966106397196292)) (node (lf 1499315) (lf 10469900316) (lf 1499315) (lf 1499315)) (node (lf 1728659) (lf 1008916274136809530) (lf 1728659) (lf 1728659)) (node (lf 8121147447) (lf 1130534359360454692) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456905) (lf 94567060602924) (lf 8560054952304818077732) (lf 11879456905)) (node (lf 4228341815) (lf 100067101294636) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 918844282260521032) (lf 14832853205) (lf 14832853205)) (node (lf 3260685) (lf 6272523563778688778248) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 1116998270033264704) (lf 8560226103384309628990) (lf 86322065875085)) (node (lf 8412670172895966150788) (lf 123159530176596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1062977070778040516) (lf 8412724223781565628506) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3547567) (lf 855758700689211400) (lf 3547567) (lf 3547567))) (node (node (lf 58827831894059) (lf 1117018060974129252) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886871749) (lf 9150593961442522431532) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742765) (lf 1130511268005314572) (lf 7315742765) (lf 7315742765)) (node (lf 3375481) (lf 909828289194442764) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 9932685332) (lf 1597573)) (node (lf 33538393350157) (lf 13690830872) (lf 33538393350157) (lf 33538393350157)) (node (lf 6375989323) (lf 8043645207327418089526) (lf 6375989323) (lf 6375989323)) (node (lf 7449927759) (lf 1130494776001740822) (lf 7449927759) (lf 7449927759))) (node (node (lf 42333143932933) (lf 14228185172) (lf 11006427172) (lf 42333143932933)) (node (lf 105015777091735) (lf 85769020981276) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023647) (lf 1026940568519524410) (lf 2023647) (lf 2023647)) (node (lf 16712016057) (lf 1130531061228175402) (lf 16712016057) (lf 16712016057))) (node (node (lf 7748434236364146507923) (lf 100064887128118) (lf 7010555475006696325162) (lf 7748434236364146507923)) (node (lf 106115624272048) (lf 125356540198966) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321423) (lf 1035937872975020104) (lf 15101321423) (lf 15101321423)) (node (lf 3277083) (lf 84671522357256) (lf 3277083) (lf 3277083))) (node (node (lf 2617548835) (lf 981896874993221643) (lf 2617548835) (lf 2617548835)) (node (lf 14027399365) (lf 136354743648356) (lf 14027399365) (lf 14027399365)) (node (lf 1108016365787996386) (lf 125351842627684) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3342673) (lf 7674512144379207122956) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630585349) (lf 119855827861528) (lf 855765297758978068) (lf 4630585349)) (node (lf 1062946280693858444) (lf 109955995090968) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192777) (lf 918834387058524214) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312604388730732592) (lf 1130507970409906202) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7527046286980976582794) (lf 1106032) (lf 127555160834096) (lf 7527046286980976582794)) (node (lf 12953526455) (lf 900805694897848348) (lf 12953526455) (lf 12953526455)) (node (lf 51133398212635) (lf 900825485704495168) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986733119) (lf 138003608961118) (lf 7986733119) (lf 7986733119))) (node (node (lf 10256632915856606773254) (lf 126452897726522) (lf 882802288686039088) (lf 10256632915856606773254)) (node (lf 1613893) (lf 109964048269376) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942032) (lf 1008918473831350348) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309863) (lf 6272631650169745866760) (lf 3309863) (lf 3309863))) (node (node (lf 8338730055520019054755) (lf 116557561544788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385855918090) (lf 981879282807029804) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66528037642313) (lf 138002668888144) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408225) (lf 8781343810401557757964) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7231862348606289805445) (lf 864776899690758172) (lf 122055857782806) (lf 7231862348606289805445)) (node (lf 11216124826914795126800) (lf 94568469331996) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 941365585509941392) (lf 900825483422728250) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056403) (lf 16845979722) (lf 2056403) (lf 2056403))) (node (node (lf 1695903) (lf 918828891043889196) (lf 130855037943876) (lf 1695903)) (node (lf 4362575931) (lf 981870487788011548) (lf 4362575931) (lf 4362575931)) (node (lf 1810525) (lf 981890278997311552) (lf 1810525) (lf 1810525)) (node (lf 3416479) (lf 138004279394374) (lf 3416479) (lf 3416479))) (node (node (lf 120407194837147) (lf 1008911876090232843) (lf 130854232637510) (lf 120407194837147)) (node (lf 125907840344261) (lf 13422641224) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678058756990325784612) (lf 8412724220483030745172) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440955) (lf 7010555456314998652936) (lf 3440955) (lf 3440955))) (node (node (lf 10847144907794593103878) (lf 1117012563415990362) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132458688581) (lf 9150485875051465343020) (lf 51132458688581) (lf 51132458688581)) (node (lf 61030076801099) (lf 1130517864806744072) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506539) (lf 8560036924712169029644) (lf 3506539) (lf 3506539)))) (node (node (node (lf 900799099506311300) (lf 11543085067) (lf 93468823470106) (lf 900799099506311300)) (node (lf 12282388627) (lf 7084324429206577840156) (lf 12282388627) (lf 12282388627)) (node (lf 51132995625029) (lf 1117002666804314170) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130791) (lf 1130507971215212582) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 1116987274916986924) (lf 8781695104366632828964) (lf 1204243)) (node (lf 106115691372703) (lf 112161729380396) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305037) (lf 8412670170690432434248) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 8559919828922833928200) (lf 3244303) (lf 3244303))) (node (node (lf 990878240020267148) (lf 954873081225707592) (lf 8560199085085080240196) (lf 990878240020267148)) (node (lf 12027628456416746422278) (lf 14227996756) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1062977070777794724) (lf 1026940568922259546) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3211591) (lf 8560145008904202862600) (lf 3211591) (lf 3211591))) (node (node (lf 90068884532267570048622602) (lf 126452897808486) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724033677) (lf 1035922479812231212) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 1130525561656688652) (lf 7315693645) (lf 7315693645)) (node (lf 3473785) (lf 8560145011103226118156) (lf 3473785) (lf 3473785)))))))
set_option maxRecDepth 524288 in
private def p36674 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fa984c0ef01994c1e40c875a9dbf16142c68edea60b037c18453038d46025c1e78df907e63b6a980c1851c614bfe01d8076a5fb3a142c68ed88de7201c3795257a4ae097a97dc29324b94be671a858d1c8546fe32986ad237e1fc297bc6c7102f1ab48df8816a5eb46a43e452f381ea4bc602a80b8a5df023403381a3259207f4976c73925d7201c3a252b3a5661cea974c6fb100a1bc2973c091009602e2972c61119694b8e3518d85196e054c57852e180da01fc96fc6b3009601340bf52dd80721b6403d81df0dd2004c368877d070149ce2149272a55b10842128ed88dbb1e1c06686dd0e091b6639b873f0da21b64374878525594b6e36a92d98dfe0332950d2a1048e1a8c9548e391d2e3a6c6e884250c62361465b815525af033437d86ff0da21b543748781255b4ab403d52d5819a0e0437f92d38fea1e02968c73f0f721e12967c06700d23a0a966c08d048e1a8c966841b0c6236946c28cb703ea097c3a886d10df61cdc06692c902aa38d2966ce871db64b24212873f0db21e141c152cb833a082a964c1a303bd4b1e2c692c6a4e702443519272a58f0cbc1c252c5805e082a961c06703ba49740ce820b1d1d4b062128eaaa4b7024c92d52bf8e1e04ea5f7c0ff020a49fc71c46df9cce1b7c5f78e56a57b2e9c0fa8b3aa57701dc000813a84c309840664e0580fa01340278e04a54b013403e4befa52649d403786a3053a0c240f480d701be066c0c98033035a0f4c7298e511cbe2fbc10782131bd91b7e03786df035a4a9472b52b1a562033295cc7f50e1d4ade3088a2ca56b1c3c959c7f50dfd4ac63808755a3ee04ea130c70304c21b643aa52af830a062471652ad800a0e02955c5e117114aa6045808d1c714a8607780eb1bbd1b7e36f806f0cc24a840f45255a4aa1ba2953c06f254b0a740f4471f8fc61c7a5f7c6a30bc22fbc71892a3898a399236fce670cc21b7c950c29d051148ee069923aa53f07d430d8b369ceb2c2c30d8b088dbf00cc04881b503b21a8c175830901be066c1e986b10472394472f85e116461a8c2f08b0b16722e2417082710cf60a5c3ac86df0eba0b5c2628e75041e3ac20dac1b504154a7618b829d06054a6e149830b23f54a661218067019a496437f830b0daa0c0c39d829303b949de93b8736a3f709748fd81dca52f201439b5295900e1c72949c6b1252308ec11f928d812a06bc10551d987aa1a8c1fc83f31dc23b5c7768069082e0cac1c4928d1dde10bc293852923b14a3e402877ca51b105c0348189019a1bfc36a878106fd4a2e40386fca47b1abc91e52898d464a1e0498164a49f198432a806d00de0ae4927528581a6099a941c0cd25031bfc36a870f027949fe0c99232a4fb043c0a1527b8e2249e63f1873c8e1704ec03b870b24ef20143744707900e1c1a93ac095040d49ce1f983cea3df025c8f752718db21cfa937c19b094949b6025807ca4d7206c934c80d0fb1499e14f8142a4cb03cc13552638e7e033436c8702a4b71a8c92d52618746491292fc09324b5031e06480c724bb068c0ee525b822e05a292cc25d24af03343a89255900a1bea929c053017149462118ee0a49f036c184524d961a16cc584524b81a60c22924c06f248f06b40f4524580d6020a921c2c10d41490603781ad03d51fae31d86e38dc61faa91fc3910b2148f607b923b864e0c1291cc6b10cba013c028857ca46f19cc36291ab0d1948d621b8406a4671a8c918c09302d146be33991aea45f037c18241b9836e06e433446e58dca2002916c4ed0a5d1dae3b58310815f02bc208522b8cea16dc346522982a605ba373c7f70dce205c913c6730d8d483e907875a8dc31fec370876f061d489613b828aa4471f0c3728773062148860d88034a43f1dac3738817243548760d7805503ad486e33d86c68eaf20643ab52198a5a485e3d1880d0f7d48563358690a42713e435d47a58ffa1e923d6c7ad10321c8a38cc6e50e31484640c87aca41f20643fb520d805e00c42a9520b8a0e02bc0be520984b60c52903c5030c0a0d9c20352058a5a11963fd87fd0f81116e22d80d508c9480e00d803106e1081604a81af0409480603580f700f947fe03583ad010547f636485d2a3f71cdc4028750a3f3034c06a8526a3ef1f8c38851f581b2037401a51f38d5a1f343fe880e836306c40d98668a3e3025c6f091ef885e0f4a8f6c69f097147ae21980e0a3d313fc20651e780d601f28f2c06b074601fa8f1c10f0265478627f8410a3bf182435d51dd8856118a8edc06b074b0e9404051d986fe11148ebc77d23ab20143cd51d38856118c0698526a3a337742628de0a39f025c19983ef08520f2a8e6c47508ee199c8e48288a3971ab4187880b101a1db28e4c1d5039a00d28e3c6090cbe471628386baa38713941da85f52383132435687ad237f20644044203836a080a8dec66b0d1e15748ddc7f90f9720343e5422189ca180c11086ad0e9e1fb440851b98c1246de27f86baa36b13941da84cea3671384265445988a2116407051b18cd619cc2d285a90b5618348d7c68f235b1b148d5c7f72353206440b51a78cd6469633b869095672acc16f82e715412ace55982e318d9468e23784710069467e8cf91a18bee2e9a8cfc1d1161946762fe82590c7d466e13882ed05be0b521f3c5fb09d60f9a346c66b0d19466621d843f1a85) (ReplayFast.packedGroup 6 0x37c06d80d700c61a8c1e783d307de49cc1ea93db1d423a5412993dd01994f6e194801f00624f6a9eec6ff0fea1e04194803300c60e3495d8380a7b74e94385938325524f5c0c180630496033437d88050ef21bc4359817d1cb637ac01f838d069a029423e813326514f6614981e8a7af4c842128e669d7f4a7475f53d585d246fa9e9c24b05a60044009815d077208029dbd3b71ca54f463608eb0a76f037c31393b6a79f0e4c96bc06325ad4f2636e8382a76f399c03193a50e161b7c9c193c31cb24aa40c193c91ca217849db80cd0dfe1fd43c093b701be035c03186a30c36397c1e98e5d06520ccc1c0838d1cb54f361ac857ca79305949e48e50a7971b0474e53c985a62ce295fc7f5257d4ab69568ee1083a3b9a9e3c6fb01994f169398ec6a7874e841228e928e17037c313870aa73b4aa471c81a324c51c2e3858197273a4ef69de825104a639fa9dece8d049e3b3a9ced39d1ccd4ec601e81c2a73b4ef4385819727624e949e18e891d9639249e28e9d05a64e742128edca73b4f1474e81a3274a3924045818301be035c03186a3019a1bf437f88070fea1d143c082010bc23b941e98edd06520ccc2c6939d1da94f169d28e490116060c06f80d700c61a8c1058033033a0f4c772842124c6163476e53c38e16065c3608e58a7831b0474953bf8b1a4b229ddc6a3277639629dec70b032e4ec49d286a301d603940768e311cb239947338e531bd6398c9c492731ca24eee72f82d30bc213146515263a4c6077a385c70b1c354ee632e86550b5232d29d8c70b0332386a385ce4f27621c2a9dbc4251cb94ec69d893a51c611c2e72c93b71cca393c9d28e310e164e94718808b0306037c72b83171ca603ac9cb8e53084e4a643688e50a76f066c72c53b5825e12623f9c80d0fe6194a385ce4f01be0c0c149870b04a24e5a93cd27924b94ece1778b10a7630a54127870aa75f068c169873d841a07ea385c1050306018c09f87110fc61cf4385539b85e24e6a632c6a3183e0bdc63253ad8c2231629d5c2d305f94ea629b8ec8a74f3a841138e76a74b06549d1d25b266d4e8612582411d514d1e01c803b1bde4d1c703539f84a63a829cec38d07014aee2c081ea8e270c2c137470b81ae49740ee92cb1ca11bbe03186ef0f721cfc0ee800f00061c2a377c0630dde1c4c95d5251884e4942959d2b303c54e6e35182ef181d4e663608ea0a72f189c733539581a609ba9c9c2f712594e46185820d04cd4a2e00a80cd25161b4a3a4c7b90e9139ae735928d1d1d4e3e9c78e4a844f06bc113538f85a63a829c6c10f24cd4e2e3b48786a71302441148206a5d34ba406653878dfa03328eac0cd0896475437d53859d1e0b4c7545383812a06d29c0d36f0629089e04a822704114a9e0d692a6a6ff03947298e4d25e237aa9bec6ed0de94dee0c98304a6f302340fd537783260af29b2c66b26c94dd6919811103014dce16f82ef061d4dc640d875d901a1d729a1d2330222496c9a18e1a8df31da437c52f1812203cc11892f0a6df1fec3b7536d83820a3a36bc749002a1ee436b468f8d1e4dae35687f9101a202a92ac0cd24aa01e29b4c01b009606040b352a581a6036c95246918cd61a42372c6e50f514d9e232852ea6cb19cc347533f8cc24cfa9b1c23103011ebe40d876b901a1eba3add3450eb620643b547fb8ffa1fea9b0c70301994d7e71f925b1c49059659c86af02ca0bac17782f7169a2c8c15f832282cb22ec35986a31cb238c492d932b032649fc0b28e1b1c06006c0c088b714564c3c0a28dcaa6bb496c71e53538cd619cc348c69108d2138c3fc84830f4720343d14c238616308c9a9535b984631aa9acce4b26af1b047245355862e38f2611c2f705de308a9a9c2f118254d4696486218b0218829a7c093040d4d360c98308a69716bc8de525b8322496a9a3c0930d464d1a9a4c0930d4600e401d8df51c1a4d1e088817702cd4d1613882f705ad4d0e0a28e02a68310b431347558eaa399c585861116194cfe995828aa67b38e42f08e44a47b034c91e51d1a3a23722937c43d076a3b8a3aad27524de195433083090eaa4cf415c925b25524cc4182830b0d462be4581887b0c4e104c218842d08664cfc92c80ef1dd23b8c2628e46a67f055428c8e48a67b49bc18482ad26774cdc99cc4330c4d4cde32a865f094949be32a865f032e49ba99ac10526154cce21680e0a66309041218e78a65f10cc2934bef80ca3a745f7818d027d4cb699083088eab1d5412a930d265a1a8c58186b30d5e037c2168433061214fc14e8b050a1e3a22996c75504aa189c986532b822249fa929c0d301ae494a994ce031c6205b46f5532780d601f4992c0d50c4d499e036819724cd4c0620986268eab1d54980932181be189a3aac7551ccd4c0699083089ceb4c0470d475583b2197432a85a91ce9187e3aa80670e021cf4066861f03c94c8e066928b0e891d0e4028742a6430afc18251ff809e47fa36ac5370a4d1b460338247019a1bfc36a873b0df61b443a89320a5330254103820b041a067494c5321a4ba4b24149861506060c2c131531f834616340f2531d80ce49740f1858d1d2d4c6e959925ca6331fd439d53179c4238246e89315828a04ea376c7f50dd94bfe03392fea627065c14f8308a6231784742530f81e201f2986c6df1c9d4c2e03280cd256a)) (q (ReplayFast.packedGroup 6 0x18c06686ff0fea1e0437d88050f363b845f78eeca8170354137531381ca03b43608e02a5b70e341bf46d1a77603143688df381d603b46f98e81a3b2398a368c44927be4b6c733824d277649440c4808b00c6033437d86ff100a1fd43cd940b0da21cec3c0824d012e0314351850f17de4c4c8e78429079e0f4c013832901c23a0422b861b0c2a364a368ce671d8a3a0c3688eaaa8174f7c928808b0312112496d8e67049a018c06686ff0fea1cec3c086fb100a1e6c9dd80c523b2502ca08c0c517de503e7628305062e3ae2a05d3131db54fce0628e7d9cfe39f4182539985260c228ecc0970d464762989c24d018a018c7438ec903461634184829303c94b6e9ef93bb0892062404582d30d824b6a971c33301e6104296dd2db01ca03b470152db9d1a068c12586a3012e494403180cd0df61bf437f8805100e1fd4374879b0e8a1e040fd92db1d663a5410983331c020fe41e852db8d463b8404b9251018a2fbc77691d9885203ec9f983d297df018c1c880970d46143c1bf844506520f541e84449818a195432f91d908924e0c74986d786120ab4252444997de4f7c73393bb018a1b5c22493bd048e09441828e7b1cfb0c5c73e44498d46025c105803307a20f541e98429040e083432a865d0b5249440c4808b00c6033437d88050de21e6ca06940b016e143c96d92e308923a1c2c68edaa5b7184430a92e502a62bba5f7d1d927764f7c92881890116018c7508e791d26094436b92db0e1e0314184829317de38849898e909be737cc9398eae9d2b018c7708ed7007e3a528ecd3bb27be1b5c8ec938327311b5e04b80c501c603ac07280ed0dae082c01280e108523abc9c48dfca3b34f7c17593bd277649440c4808b00c6033437d88050de21b048ec540d8072029aa05cdfd1bde37e41c894098b1a4b5a8ecc097011603143518ea1040e082c1068033035e0f4473b83d523b200f40538e00a80f018c92e54058d823b9aa01c0eb083a4f3a9ffc41500c60cbc9ff540180c64ffe1c88380a7fb497436c93fb8b02188a6f9c0eb01ca37ca740c0630f021cec1c0838d25923a029fcc211237d060e0c180cca7ef1e6c223537f812a082c01286b1012a081c10580e1035e4dfa9fac01106fd4aee031819d0026068c1c092bb1d094f7e9ef8e64a7e7009c07053dfa74a4eea9e2c20f0ea94eee2628e5ea74b10c4313537f81ea08fa72dc095041600cc351843107a51bb6066803d03071bfc376807a818b037c9d2818301ca03b40628de91c8e49cc31393de9c9b37fc9398ee89c0738049398eec8e173b2c7648df5098a4f1236bce9d1be23a6c26292731d3103160c180eb0e16394c17e818301ca37ac0768e6324e6397c38593831ca24c8473385e10d46396406282d3065a328c72d83b307fe3222062c18301ca37ac0768e6324e6397c38593831ca24c8473385e101d603149d292a901b61acc33086551cb24eec1698e650332386c08286d726fe3934701817a8daf018c01e81a10dae0802767ce2f1d9e04149f8c2d302b94fbe94e8e90a7db4e0c74853eb9c1e3a4a9f4c70501994f9e3608ee4a7c738b42628e28a7bb3b849ebc6c11db9491e9cf92468307060c72e53cb9d8a1b0477053b78c223292923ce93049a3b3a761ce67049a39426fbc3d327ba0ccc761418383064edc38582fda53a395a0c1ce5927ae4c849d2870b27064aa40c18063273e033417e8df69c1f4f2c7504e03a48e0a1c15b4df7a7ae4c8438593a501be036c06b86a327be0f4c9ee83331c810bf638593831ca20bf49d2870b27064aa49eb818300c64c849cf80cd0dfa201c3a2871d276e034c1698157001e07ec106826a8e7b125425c471387aa0f3a17ed3a50e164e0c95493d70306018c990939f019a1bf440387450e3a4edc06980db01ae05ac39e82fd26523944169939102ba003c08181fb1c1e083402b80b885fb1cf40b58713274a1c2c9c192a927ae060c0319321273e033438087e30ece1bf440387450e3a4edc06980d71c060b4c17e815d27d200440078df703f6083405c93e3072237f2701c70b2706394239ec70b27064e949549321273e4f5c0c18063019a1bf4403874502a64edc37f87f50e021f8c3b382fd27d205440b5870f27ce066439e8e1b1c06494e0a2813c8e7b4e943859383255237ac7288e4d24a6068439e53e99ca239340d0821703f54f9e0a993e69bef1c2c9c19321273e4f5c9db93a52552060c06980db00b6014c6f893911bed4f9e385938326424e7c17593d7276e4e94954818301be034c06d80d70d46399c7288e6527224eec72d833307a50bf63859383273e060c06980db035a0bf2389c70b27061c4c7284e95871a01ea389d3211d2a4f7c9d2870b27064aa49eb818300c64e7c06686fd100e1d14169871303f608349f34713a6423a549ef82d3274a1c2c9c192a927ae060c031939f019a1c043f18767276e034c06d819d27064e7c17ec1e905261c4c17e53e7a76e4f96069826aa7c74e94385938325524f5c0c1806326424e7c06687010fc61d9c37f87f50f024edc06980db070216049f0c1ef04ce0a4c18582fca723018c06687010fc61d9c37f87f50f021bf44038745071a0cac1c0858103d607bc0ce829303f64e4417e53df8e164e0c9d293db82ca4cf472543c18bc20f029cfc24b273d3a569eb9321274a1c2c9c192a90306) (q (ReplayFast.packedGroup 6 0x28c9c193ef1d25028e22484331cce10bc215865d0caa16a40519425284639c635986b101320f742068c890c36321a051c3310826022c062815502a650bc73880a327123a4c18283171d21028e22484331cce10bc2098df1014637baa17c4490866399c21784131d323a14051c251014539c601c832f07ba029437a87f50f0239c2198c3311cb950b614a942b8bc2304a737c42b1db50cc619880e501da37ac04880eb1ca6508c16980e3018a39bca14942724e6398aa14c06f01c139be224842f1cdd509e32e86550c4e16a472f8e671c9e17845f74e039dc63bb42f08e02a84739449c48deaa38737f49c48e9a9cdf0cc407680e501d6112421593b11dc63abc6fe93891d360b4c2f08b3883531c743a2878d0351380e32e86551c063a1a198ce5d1cde1124198842f084a4e5a737c6a308920314198842f0a4e14a404b83d306660ca41e783d51cde092c0c3808b00c6033437d86ff100a1fd4378879b0f02470c768803f25ae3aaca1193030426029aa11c39708894b5e04b86a307a60ccc01383cf0d62476407080f323c14aee6da84a11c4d470e0318e7106fe0e3429b8ed286630cc420991c18c4e4ab2198ce6f0496061c0458063019a1bf4403871d0e8a1e3419891c103523b628e0c331089236bc6dec6271dc136d60c3808b25ad241614a89049b5f10cc77043319cde092c045818700c6033437f87f50f021bf4403878d0e8a1c7416984490a1603143519423035236f46d785271b660cc41bf4db38722175e29b8ee286631d1438e808b0022004c1988157040207ec27382e90bae47026d7ce6f0496022c0c38063019a1bf4403871d0e8a1e34a1181a91b7a36d403786ff0fea1e0437d88050f360b4c224850b08563b8c1c892bb040207ec10681ab1d5a504c10886310702111c19891c28357035413541a985a6092c0c3808b098e12fc9e985e1077a08044a381ff07aa180c00781a1035606a410686bd02ae05ac17480a1237e36bc6d98055018136d6a11860d1cde092c045818700c6033437e88070f1a1d1438e82d30cba19542d48db5284b4bf465bd2e5196d36d630686550cba16a4169824b030e022c26384bf27a617841de8201196a07fc301800f034606ac0d4858b02ae36d49ea47d98fb2203440d86c2a8471124a1193391dcd508e737824b0116061c03180cd0dfe1fd43c086fd100e1d1438e844927a639c4a10c0c500c61a8c9d88527070a1604315941f8a6e3bb29d8c42b08663bb2738c0631ce139be0c3844901161a8c7378097085e0f4c01993b104163a5c21293a51d414ec6351842f012e0f4c019820b0d4610bc04b83d30652018c74b93b10f021fd437f80cd274a4e7a737c44926724ab4a0f8253030e11240458063019a1bfc3fa87811cde4e0c74c8e97258f4e0c19792c72763031403186a30a4e0dfc1c893dea58f0cbc9c1806308563a6c738c39106fd39bea0f92c71ce2061c045825300c6033404a8207041608340ce81af0df6201439793b11cdd39c6129808b030e018c06686ff0fea1cec3c08e4d1d0a4bf40ef8013070939360458063019a05441d946d18a6e3a1a1d9c0950df620143978207041608340ce81af276239a20a8c32f00c6033437f87f50f021b42051c0950116018c06682272712081c105820d033a028c76c86fd100e1b4c37d88050de2022c0318e6f1bf200f41d940a38116018c06686fd100e1b4c37d88050de2054401e8ded1d0a37bc19780a29bdb018c72641518dfa201c36986fb100a1bc404580631ce237b419780390147054405152c784a6022c0c38063019a1bfc3fa87811d3239e474b8063258d507e22493391dce4ab47508095036a0bac9de81870116018c06686ff0fea1e04770941b818a1a8c197941b07223bb4a0ec42b0da9506e031837ea74f1bfc3fa873b1d4202540da8e8d05d64ef40628063274e067c10581dd004a00bc1498295028638baa0cd4191db210549a08edaa833107420b93411dc5505e122824f1cf550560318e831d2e0254105819d03bd4f7e29b8e9aa5af041476ac29526151c2e777870b049a10940458063034639362c692629bff3934045818705a637fa726c0e501da39326ffceef049a3b543518edd084a025c03180cd0df6201437893df1d624b5ca098ee924e610a4a088dfea82718c430d8cb8a7bf3b547778edd084a093403180cd0df6201437f87f50f024f7c03786fd100e1d143cd80c523b23ba4a0994010b0207ac0ce861b0401504e12680970d460ca400983d104020f543088446a7bf3bbc76e842500c63a242c683829dab1a8c76e838d07223b548e78ee8a777160c65a53138c2a32e275fce891dde197432a8edd1c0716a45f7c58d19691c2e7448ebf0dbd11262248e648da316341c243b3a81a028c1d9815182a20052224d3df018a4eec22486d11c062fbc07280ed0e163a0436f4bef88924f7c9dd86d11c06399c126809724a2062404580630d46033437d86ff100a1fd4378879b0f024c4c36f8ea91d8a2fbc76494170e1550461099414a6274f7c928808b031211249dd86d11c06399c1268063019a1bfc3fa87810df620143cd80c523b25044764929d1d79380e0c4808b2626092ca0986c124a2092c03180cd0dfe1fd43c086fb100a1e6c3788ee11d662fbc04b86a31c063bb4a0bc21308525056389940ca8271b0406291d924a2) (ReplayFast.packedGroup 6 0x3b643c383bf077617840028e7c8baf022c0c38063019a1bf4403878d0e8a1bec40286e9086610bc0518e811db21e1c2eb83ba9d03022c0c38063019a1bfc3fa87810dfa201c38e80a31d020b4c9fa815c9d03022c0c38063019a50249d343c987923a0476253af88323b72740ce810792189c9ee53a980c6033437d88050dd201ec00192629d030f247408ec4a49f0f041dd8e9307ba4e246fa4e818792018c0518e8127b9475e7448ed18d823a32740c1870826036404584311db23a0c12780cd0df61bf440288070de21c743a2878d0f0e0eec00293d31cfb3a5c9c482071bf208340534787849e035406c808b07aa0f5c1ee8ed11bf24e2402b8e97275e02f22ebc0630bad0f260458063082e0e441e48627277a39f476581890f0e033273ec3c90c4e4ef420b808b00c6061c0668063082e0e4431387878dfe1fd43c0844986fe0e0c194832f26264bf477343c98722105c045806307923b2c73f81890892399c9de858d2791112620b80a30116018c2188ec7065e112437cd3fb27fd11263bf8781100e1fd43c686ff077603341ee82491bea4e2474943c9882e022c031818707924ef406686ff0fea1e0437e88070e3a061c1c884170146022c031837f070600440ae82d31cfa4e9a1e4c431030e03641c884170116018c1e480cd0496093c72f8e79065e4e24103837f1bde08343c383dd0df250321e4c0630dfe1fd43c0814f06fd0cc60c380d9011600bc07f820b02ba0b4c728414f865e397a051c0c508920cc405180e301d603940768e591ca637ac18280911cc60c5c215924e81470f240a786a308920314051879d8a4e14dc76d43c98662028c062814f0f3a189c733841b2706022c1e4830905260ab49ef8e971c4e093499a479d829e1124062879d1cce0f247408db89da7055459d4db98cba19546dc8eaa9d03198432a830506120c5c25082b88793053c1988ec4829f112435180c50146149c198814f07923a0431386df27513a061e4814f0146112404580630cba19543ce8e670b52109436893ef0f021fd437f80cd02aa393c3cfc58d196d1e7605186268e0b033437d86ff100a1fd4374878106fe175e002807a8793053c3518449018a028c29385290662022c031841707220f249c186271cce1b7c7498ea9049a18c4225879d0f3e1fd43b487810e0a0e0c066815528250f261c88417029e1a8c22480c50146149c294808b00c6189c73393ef0bae055406693990791175e32a865d0b5250bc8eb414f8d46112406280a30a4e0cc40458063029e4b5c74086271cce4ab475e824d27be03342eb85e11da54f7e0a68e751cb24b3615683089da70cbc03780c500c61bf437f88070fea1e343c083bd06fe0e141ea8387071a16040f5801d005600cca1480fb1da6129c1b84ebda7061a8c9ef85269d03031435184490146149c96b8e5f00c6028c22486a3018a149c29483910c4e399c20b808b065e0dfc3be8781100a1fd43cd86ff089611141da8619019a05542568c7a859b160475e414f818a0b340a78e811cbd053e05186271cce109404580c5059a4b3403184490da21e043fa86ff019a053c0aa877d100a1bc40a686b30762509ca118099007202941da817d153d1b4621286a3018a149c03186d106520cbc98992fd1b660e0a989c6a325cb025c1e952cd849a09449de83051cf23a1c18b809501f6493e92780e08da3109435180c50a4e018c1c2858d0da10b3605186271cce0b3473ec58d1c9d0b3603180a308921a8c06285270a520cc43138e6707220b341e484250caa19742d4808b1cfa475e21292e51d7b0e0c8eb844a8793109435186fb0dfe20143fa879b0f0211141bf838307aa0ca41e492fc859b0e4419880a30c4e399c21286550cba16a43518449018a149c294808b00c60cbc1bf877d0f0220143fa879b0dfe112c1668e7d82aa033412893f2859b185465b40a38662112432e86550866399c0518ec51cde0b3475586df1b7318c42d4858b9746186c5d342cd818a0cc4a0780a3866211242198e670856197432a80a31d920b3436f8e870b5216345d0861117450b360628331089210ac0518ec9060a0c5c75e40a3866211242198e67085e104c285808b00c60e44051824d1cfa4b3436f8ec71b723aa425f85e10c6232e40aa82cd019a1bec37f88050fea1e6c3c0844727fe0f6c2c592f6a59b1124219842b1cfa399c051824d072210bc209808b029a018c32e86550b524b342f09399019a055498952cd80c63ab497e92cca7331bfc3fa87811d770e4403193989cfb0cc4224842f1cfa50c4763929d1d7550c6a1884490866399c051824d01aa022c2f0943326274c4c65a54338b024ffc3bf826b100e08343a281fea86311242178e5f0826022c22484331cce028c126806302aa033437f87f50f020e449ccc32f06fd39f61988449014610bc06293991cfa3b1c18283171d7539f622484330caa19742d483311cce03142f08cb50b1a39f29ccc331089210cc73380a3049a10bc209808b018a018c0aa80cd0dfe1fd43c0873b27e6068c2c693ff03ca4e6476340a3889210cc19880a328624e0c36f8e92a8631124219842b01460e44733842f082603640a6865d0caa16a49508207041a39340aa8cb7285f1634a098e7a9c9b4fbc04580631c9a3ab43189256a7df091c1288e7aa543018c0388e8f1cf2163495040a38662)))) (q (q (ReplayFast.packedGroup 6 0x53a75ec43105fa022c0318eb7a742053e0a780cc9cdf0bf40458e8f1d2639e412283c9a7f64ea217ec0c505fa104c1e48e6f0c4e49443cec79d1db939be1e48413083a108c3c791d923811e3e3518ee91dc64b5c29343c988261a8c20b8415275e149c96b8ed885fb0f24062878f05fa39726fbc5e11cbd36fe737870b27ae3b12385cee1085a3b6a17ec2fd07924e0c04580c51b7e0c2414982ad1bee189c7338ed7020a503c3858ebd049a4c2a6fbcdbf0792031418482ad05fa4e0c051808b00c637dc733940f0e1610ac2178e9b1dc6093475b4e7d9cfa033276bcdbf0792031418482ad05fa4e0c051808b00c638ac71091d9049a38a475bc0cd078239f673e86fc9bef195432f8eb69b7f0bf41e493830146022c06280630d4636fc3139247019a1bf437f88070fea1e343c08df71dae3b946ff852725ae4b1c6d9832f0782508276bc08b00c60f249c182fd1b7e189c92380cd00de028c06286a3274e0b4c49d86c101c203ec7764dbf85fa0f249c1808b00c636fc6e09247019a3b5c764842b1d953b5e37e88070f1a0bf46e083c92706028c04594091bfe10ac21793b107823b8a6e0c433085a3ba26dfc2fd07924e0c051808b018a018c6df9247019a1bf4403878d1b8237de7498ec91cce47641e08ec69b83022c03180cd0dfa201c3c687450e3a035417e83c900de028c35193a705a6328c9c8815d02b61b0435f8ed70022003c086810b1b823bb48e781fb280a0ba42fb85e327920eea6dfc08b0d4610c42168ee31d9236fc74d832f04960b4c0668ca30dfa17742f186bf100e1c743a2878d02ba4f540ad42fd8792031417e878f830e4f7a17ec78f05fa0f223c7c78f079237dc92786271d8a4e0c05180c50d463b742938ee125ae3a5c1698ca32797178476c524f9bee493c9e54df78f1e0f249c180a30116031403186a3072237dc3139247019a1bf4403878d1dca3a4c7338ecb0782149c96b8ec69dcb1bfc3fa87810dfa201c3c6871d07924e0c051808b018a018c3518dff0a4e4b5c1bf92c700224fc26ffc0a301163bbc74e8dff07823b926fbc78f07924e0c03780a30116018c351924f248e033437e88070f1a4f747498e6707823b1c04b8df6a7bb1b04733524f8c4e1e3e1e4878f253a3ae43c783c9018a0c24156829305d64f7c9c1808b00c60e449278e67281e1c2c21793dd049a033437f87f50f021c3c9f043c1865e0f029f0c37f00220cbc09f8e28a7bb0f2494e93ec8e171c2c74e524f8cbe1e3c1e480c506120ab432a8eb7886612923c7c78f1d8a0f249c193dd0f1e028c3518ee11d2e0b4c712d3b719451e3e9ee83c90146022c031839127c2061c0c293f31cce38942178ec7065e493c3c787f50f023ada9f0c3c927064f7492380a30116018c06693f50dfa201c3c693e11d96399c2178ec7065e493a9f0c3c927064f74923808b00c6033438087e30ece1bfc3fa87810dfa201c3a2871d27ea035403780a328120b4c0ae8011001e50040fd8581041a4f82a04d3831d3a10bc963c6ff0fea1e049c192c71d314fd61c893dd0792022c03180cd0dfe1fd43c09409281e3ade9fa8eb6a81f142c99b54098116018c06686fd100e1c7421b850b086a0e4406a80d9079201bc05186a3274e0b4c9c88c7502b605743608ed702d603fc08183331c320f4402d835d02654e9e36093a6a7eb01bc15081ef0b020e0a9eec3c92706028c04580630d4610cc21893f327ba3b146dd8e971dba3b64169824b194603342ee85e30d7e1bf4403871d0e8a1e340ad815d27a64f561dd84f3001e043408593d503f54fce0c381891d954f7621883c92706022c031814f019a39641258e50829f4fec37f87f50f02053ca0043c987924ace0628305062e395a2ebd2b301990f262eb80a30792189c9658ec4a79313cc8df52cb9cce39fc8ebc6a30cba19548eb43c98792175c7648e7f01461a8c32e8655085a3b142d492ca8baf0f242eb84132792189c9ee879d8d46104c062879ca7bb1a8c20980c50a4e1094a0f53c9a6024944777842527b9175e2eb83c92792061c0458063018a189c9de80cd0dfe1fd43c093f30da21a8c3ce53f38d460314a0f8526a793028c351865d0caa10ac21993b11cde3a1c8ebc5a91d75175e2eb862723ae175c31380a30d46197432a85a927ba4b2e7338ebb8b1a360c3088d848baf0f242eb93bd1d764f7295dcee90d823bb275dc65d0caa16a48eb81870116018c06686ff0fea1cec06c80a30d463aec2c68ca105a60bdc3608e9d2596079275dc1870116018c06686fd100e1e343a2871d01461a8c7778dc11dda4e9c214940505a6068c9e98ca302b605740fd83bb0bba178c35f84f3021a042c9ea45d7830e0f240458063086210b47718e871db60cbc12780cd0dfe1fd43c093fb07090f266de85d71cfe0f2405180c50d463aec29386270a52399c76286a30cba19541c884490b1a16a43be8d83100a18443cd844a9d77028c0458433085e3b147338ec70b1a0cbc9ff924f1d031dfc73ec8070f19175e2eb8dbd8826105c20d8dbc8baf0f242eb8627277a189c045818700c6033437f87f50f02112495d8e828f0f025c1e7444980c60e4422445d7830e0f240458063086610bc9de80cd0dfe1fd43c085d71d063aec74245d78116061c03180cd0dfa201c3c687450df62014378842f01b2028c2eb83911b5e) (ReplayFast.packedGroup 6 0x5740ad800f020605ac0fd820d0426083c9a08e171bfa39cc313805901aa02e21d9d3831d3610b431585810b323a5c9e78e9e84c710d4166808b00c60f649de80cd0df61bf437f8805100e1fd43a8871d0e8a1cec1d984471d8a028c0a78dbf277a10d404586a305a6328c0ae800f03f6084c981826308934c447464263886a022c05182d302ba03fc3518937018a018c92e92c90526098c0a18ece888f0ecc76283b31d060ecc21a808b00c60f649de80cd0df620143a882cd014611242238ee104c71a8c30d861504c6328a224c3b31d2d111e04a80cd0df620143a885d724c60a4c0ce939b0412083412e43b3829e10d4045806307b24ef406686ff0fea1cec37e88070e8a1c7437d88050dd20b340518447076611241698e7f277e399a224c6550cba16a4051808b0d46328c49d815d02b63284007810302d6186c0fd8e191d2a0834109805b1c020f2607a80b8876719541ec865d0b524ef421a82cd0146022c03186a3076639fc7498e67012a16346c19263033a1844104820d24ad0ece1ec84350116018c9de80cd07920ecc73c43c981460bf40a783d9088e195432e85a9086a022c03193bd019a1bfc3fa873b018a0f249bf86a31d424c742c682f719410f26051814f07b2111c21a808b00c64ef406686fd100e1e3416680d90856112410583c9040d112675093c11bfd111e32a865d0b521a8c7438ebb1dd90f661ec8435830e39621ecc3d9086a0bf49d082cd0146022c03186a3019a1bf4403871d0e8a111c73f82d3127605740ad800f02d607ec1068213041e37bc9798e68888f1bfc3fa873b085a018c9a84435829e028c3518e6d1d910f669a082cd029e3a1c74d8ec9049e02541058207030e0f260ce820d08690b3617e80a307920b3475586df1cf6475c75943c985fa3aac17e8ea9030e022c03182cd1d66094c06686ff0fea1e0437e88070f1a053c75780c50d460f249c18e4d283a37fa1e4ceb31d5e389421586d0859b0bf40a793411d5d053e6de814f05fa0b341e486df1b72399a1e4c14f01461a8c1e483d927063b142238631194a0b4c74b4447859a053c77043d987920b340a780a307b1098e1778262886b022c03180cd0dfe1fd439d80a324b20774149939a87b3197432a8ee10b5239aa1e4c2fd029e3aaa166c14f018a0b3418483c9053a3ae21e4c2fd1d56189c06283090526022c03184331d063b7412181892532033498d8e96859b053c17e80a30116018c35182cd07924e0c31393c3086610c49f98dbb1db23b747628e97019a0b4c37e8ca3100e17742f186bf0e3a1d143c693d302ba0eec007810d02160f649fc81fa8793053c313808b00c610cc9f98e831d8a093c06686ff0fea1cec9fd8e8300c64b24a0a42cd85fa3aaa0a7c2fd01461a8c32e86550792053c36f8e670b5239ac7378e7b0b1a18446c1414f85fa0f240a783910146031403186a308924e0c21a844727e6399c29386311cd614a41664447879211249c1924701460bf421a814f0722022c03186a3019a1bec37e8805100e1e6c3c6844b1cce3a4c31883c113ba111c3898ec688970f242249383248e022c03180cd0dfa201c38e86fb100a1e6c37480a305fa10d40a78391018a112c16986d688971a8c750863108961b0429485271d39112617e83c9029e028c04580630cba19549de85a9089203340c38e671cd63aa2224c6ff0fea1e042244e6b8c6239ba712cea927a23aca1e4c627029f0bf405186a307924e0c0a786df086a38940c393f31cce3a4c21786311d8e17846c34e2581460bf41e49383029e1b7c21a92470722022c03186a3019a1bfc3fa87811cce18c46c3861b07051b5e051808b00c60574000807a886b1a8c9c28e251d65053e1e480c50866053c9f992cd255d053e21983c9018a195432f86d708620bf404580631d6e10c41e4938305fa022c0318e931d1e09140a743c987220bf4051865d0caa0f242d4877d086a061c7338e6f0c6239ac7544e6f8d46361c30d8d849cd7018c73d8e6f0b1a1b6221ac2fd07921df404580c500c6033421a86ff0fea1cec73583091cce0a4c98f930c9cd70bf41e4877d086a022c03180cd0caa19742d483911d6239ac7448e7f1d1a10bc169939928493ac617e877d1cd63b4473f4e6b81164ea42c68e669c9b3aa43608eb28efb4fbc73344358d620bf406c814d086e0e441e48e6b040e082c0d7823f041a00cc0458063019a1bec37f88050fea1ba43cd87810efa3ac421a8e4d28363b9a758c3910d460f441ea83f9088e18c474a4e6b8caa19742d492a11d411df673d8e6b1d66067c6f643c987220bf4062806308660f24064818927e63a24758830506120c2c14986ed27fa3a72376c0d90416081c0ce820d23f50f2617e83c903e21bb437cd331049239ea376c3c9018a1bb418482930862022c03180cd0dfe1fd439d86f9280e3a1237cc08b00c6033437f87f50f021be21e4c6ed086203641c882fd0116018c1e4820b035e3af477282431d0a39a401e807b0dd220143be86f89dcb0bf40318ead1cd60cbc01e807b1daf1ba4402877d06fd3af606c8391018a0c1418583c9040e083403180cd0dfe1fd439d92591cdf0314184829301b24b0c73d43c99d1e39e412183c89cdb0b4c59846ed886203641c882fd0116018c75e8e6f041606bc76b8e7f1d5239b412186ec9daf0bf40458063282e)) (q (ReplayFast.packedGroup 6 0x3142eb93bd0e0636ba51dca3b05ee28fa6d7d2ad0146018c7258e351c8a10d42c6832f044e0e147198785033e1ee439f81de8e071acc3518702886b028c9ed40798bae028c03c8daf076610d49c1939f01ba175c9c1870b24b61a8c06c80c502d200bc07f841303d20a4c65091d90dda38ac74d808d26153286051816519423942385c0a302ca03147238e4b23b24cf221ac0a300f236bc06c8165018a1a8c21a870b1c8605a4017820b1d2e178476c91d91db536be06c80a302ca0314351842b276210bc7238ee302d21784017820b1d3510d62eb8079018a10d48ec92ba886b028c1d985d7277a03640b280c50d4610d40b4802f0416383c650cdf71ccd10d620980d9014605947258e351c8a4cf40479389041637a40ce80e51bd901e620980dd01b2175c05180c500c61a8c0768079086a0ecc6509383273e1b4492d8169005e03fc0888e971c4e38440468145019a360e0f486ff05264afa650c0a300f210d41d985d7277a328221ac0d9014605946d7842f279610d2650c0ed0826036406280630d461b4492d8169005e03fc088820b1d2e3a0c7138e11011a0a540a292b098cb104c051816500c601c404680cd0dfe1fd438783c90bc23a1471487131c250f260318e2f1c321c4c7464071882603640318071079239e4710808f052a033495a93168da3028c721407981ba03642eb80a302ca031435186d124b605a4017811104164e7c22481eb0b0201e4217879d029f0e44076841301b2018c0a783c91c52384c046803b028a495203cc5d70da2112406e86a301b203140b4802f03d61604105939f072203b420980a300c60ecc9f5808d019a1bec37f88050fea1ba43c08381000a4d0c03c444981b21a8c0628169005e082c08880ff24b6028c0b293a3085e11243cec18b1c5e38a430fc5e11c4111269cf80ed0826028c0b280630c3e1b5c04680cd0dfe1fd4387844900c616347178e190e270a5498a461f81da104c06c8063029e3b9c74283c91c52384c04681a3052a051430f46d79d42163473c46d18146059472586d127061b5a368c0a31c96094c1c880ed0826059471a858d0da21b5e99e842f26ad1b46051806327124b746f445dd81464d622ebc0a3018a1acc35193410dda1b4471f8ec901264a240b4802302221774051935f1c7e1a8c04980c502d2044470681452692018c20984311d8e3b1419785d68da3189c9a080a30caa197c21986d70da21c4c72346d7814610cc1d9841301ba03649a086ed018a018c35184351c860234125925b02d2033471380ff02221bfc70887f5028a1c3c09d86d7052a3a0a368c0a3086610c432a865f0da23914389d25b09491b463689383014610cc1d9841301ba03649a086ed018a018c351871324b605a401780ff022207ac2c093ff029e1e0c12587e31c42382438892528e271b449c180a308660ecc20993410dda38e412582628da3028c21983b30862104c06c93410dda031435187131d0a0f24722824f011a1b42389c0a308660ecc20980d9018a1a8c3898169005e082c3ce824b126f093c73c479da6821e3e37682628e27028c21983b308264d043768e35049e098a381c093251205a401181110bbb177407046ed81da398a36bc0a3018a018c3518e4324b605a4713802f01fe0444708814527b204ea368d25b02d238a407f8ed48bbb03cc0c045d787223b5c03c444ba51e1ba2223c0a3018a1a8c71f8e930783024c1e04435814603143518e4307823a5a1e4c0a3018a1a8c7228e9907834b140b443b38316063c716925b1c91098e9fd814f80c6023c36e93fe8147053c0758e5325660f0406280a3029e03ac07280ed04c60ecc35183c91bea399c93992ab1d8d0f6673f8e670d46197432a85a91d8a16346c143c98d46028c73683c1829e03ac729814f01ca508a1d9c6a31d5e3b2477691c305a61b046518ee90bc23b8c217878e84c74d040a780ed01ca03ac05186a31d5e3b2473691c2836b4e6c632414f836a053c13192511cce10943ce42fda5823aca131d301036b0bf413181b50dbe399c05186a30cba19545c4861b0b522e1a166c0630dd906d6131814f018a0c2416681b504820ecc9a0829301163a1c1568e2b020a061498543b3859a06d412080c504c60c24149814f0116018c92e873f0f721c0c06681891b82189a0dac2cd029e098c9a080c506120a4c182830b00c63a6c04a81b524ea082c743820d033a090c8fd4263859a053c17e80a30116018c21a826327064f0c06686fd100e1c743a283b307b20f047628dbf278610d404586a305a6328c49d815d02b6111c007810302d607ec1068213041e4c0c9e583c887830f641d9814f086a022c03182cd05fa098c9c193c3019a1bf4403878d0df6201437880a30d46112c7648e6707823b1c04b9273085250446fa444b87b20ecc0a784350116018c16682fd04c64e0c9e180cd0dfe1fd43c086fd100e1d1438e80a30d460b4c651893b02ba056c008800f020605ac0fd820d0426083c22383c90c360e121e4ce191c0239dc02c83c8888f1a8c65193b71dd90f6613193831d22098c9c18e93086a0b3417e93c301461abc1ec939b064a31921ecd38301160a4c15093351c410ece0a784350116018c16682fd04c64e0c9e180cd0dfa201c3a2871d07660f64764842d0c5616042cc8ec5279e3b321ecc14f0146022c35182d31276) (q (ReplayFast.packedGroup 6 0x1c405180c500c638d471d80c7012a49d4105820d060a0c240ce929a818f028c722807900e2031421a8e3906120a4c063873f0c4e188c3dc842d0b021e1472393ff1c8501e6038814f02a204ec03c81f3a74a1b7a03cc14f02a204ec062938303e601e438184311d8507ce062814f00e2054412f813a82a303146f9413b829e025c06286a303c605440b4803107a6104c218877d027505460a781e300e2028c031865d0caa38d47218e3b0486054473385a9084a16349ce88b32531053e0518165029e4e0c0f986ed1cbe4d0472882638bc2399a0f9c071029e031418482ad053a0c149c186af04c60c9c35183c9018a4a24038932b0146059435986af0e064d0c7288181049a07dc0f98e67148628c49a08433016e14fc5208a4924de29121e4d33b0869098e038814f018a0c2414e83050d5e098c19380798d46024c062816901fe00bc0388309055a4e0c03780630e064d0c7288413011a033403c8e1a84c701c40a780c504bf0c2414e80a31c79053e03886610caa097c131925b029e4dec9a683170571098e0518e3084bf01c406286a30cc2195412f83050612098c049925b02d20ae4017831704161be4728426380e2031418280a31c6a090c9aa8e3a84bf097c051816504c618747334263a602097e12f813b8d46024c062816901fe00bc92d807100c60c2410582932686394404680cd0dfe1fd4387813b1c35097e0f180a31c76391471a825f082610849cb425f814639140478071018a018c06692990dfe38e43fa873b25f60c220f1c071014603143308655060a0c2418b935d057101e60318d8280e3396403c80a300e2097c9c183cf274a098c3518097014603140f18ee11c8605a401883d3085e4f5a0f1c6a3012e03141e481e302d200c41e9842f266d078e051806303c50f26051806324b6078e71d92a91c9603ac21280cd0dfe1fd43c081e326260ca419992db1c81097e051825f04c70ecc250826284bf01e4a0b86a300e2025c05180c504be3aac7218e8301d6496c0b48111088d097e03c8071282e05443518097018a097c0b4803107a61124214842f2575097ea0b81510146018c7258e3b1c6a4be421280eb03c64c4c1998e41071a4ea436c800b03bd078e21785dc82a3028c06280630862396c9898031066648cc7208e3b1c8638d471c803f071a03ac03d86e9100a1cdc9a840718146059403881e3270610d492d879d00e2078c9c184350d46024c0628169022203fc03c814f24b6028c0b2939f02a2018c12f8ee11c52384c74c8145011a0f2430e80cc8793018c940425f80e2078c9c184350d46024c0628169022203fc03c814f24b64e7c031808f04be0f24066425f814605949c1861f00c61bfc3fa870f04be178451d425f8df6201437480631c3200ec12f41e382a21b4492d81e30316389a0f1c07900e205449de86d10d46024c06281690222053c92d85d700e24ef403c81510da2496c3308655057a1c440f183c98842399a0f1d34f011e1a8c04980c502d2044407f814f24b6018c06686fb0dfe20143fa86e90e1e0f2438981e3268e387c703825f828a01da0f1c08f00c6033437f87f50e761bec40287510de20834051816504be4964307939b24c6078c1da8003033e0a540538e1d045a379a389c0631c46382c3898e7a8e231a8c04980c502d2044407f925b1b721c420a8c07100f2028c0b28151270610d492d814f0f3a4e7c21a86a3012603140b4811101fe496c95680a302ca018c3c7808f019a1bfc3fa870f0c3e31942f092531c3131960318a3ba4a6382230fc61f1c5d1e3e0318e991c52384c046814525050be67568e8f0bc23aca0a8c07100f24ef417c925b04c601e403893bd05f21a8c04980c502d2044407f802f0cc2195492d82bd029e4ab43c78c650a4e12b429b934314760e446d98eed1d0e023c0a84c6580e201e49de93a305f11e3e1058c6485f3195432e85a9255a028c7258e451c6a16343c782f9196d1e3e04780a31c7603ac0a8470b95f60bbc57c44479c4e111c70845d79d0a38a47098447852a051437742638316386a0a7c0eb1ca501c631380790146031403186a301b20374209842d08661bb41d9826324b605a401780ff0222082c1e780711db2389c708808f028a033437d86ff100a1fd4374870f25fe04ec9ec8e8280e301e406c86a3018a098c0b4802f04160f3c088925b014610cc1d9842d01ba01c40f585810b32053a1e7d3a127863a3a0a7c14f1dd63a6c7718eaf011a500a038c0d90d46031403c826302d200bc105811101fe496c0518433076610b4376841300c6505c038808d019a1bec40286e90bae0f3c7428e29088e384a2ebc6ed1d0e38ac70b8447828a4bfa1e7c41300f2505c0518433076610b43c74263814610cc1d9842d0dda104c71d8e451c8e390c122826280f3028c0b280c500c61a8c2eb80791c7e4d7c733809302d24d2401881111c1a05141e7808d049a178476383d31d8a104c214842f0dda3b247658391031a49521e7c44700f3175c06286b30d461ac403c8daf27061c0c3858435086e025c1e783d325c650a26d7cdaf00f2031438186d08e23018c7178ea11d1a062c14a83c924f21c426dcc0a302ca17847284daf8bae4ef403c80a3018a018c3518daf012e0f4c0198031065248cc7258e3525f210941c287850f721cfc10580a300c64b2471c4daf80f2) (ReplayFast.packedGroup 6 0x5762ef85d504be301a0abc0a30277399c3608e64821b1abc03c83250146505c0c3808b03c6055c062806b0276024407880e1082610ac9678e5105a607ec08686fd100e1c743a28207001e068c0ae81a91d19081e13182008277393c03c9417027507ee7018eda83c7505c35182f91cf63a3c9c282fd1d66250c6518c6b05e206a44038739263e3aaa051c0790146056e3588095040e082c0d7823f004a007498780c481474c8472f80a3085a1a8c36a81568277019c0c3808b0d6208ec72882d30346394c09d8deb0426039c5e281fb076e4c8a066c7010199055e03c80c50192053e358823b1ca20b4c72992a302771a8c5df82131bd5028e0518e4e821b1054984407f870e01fa064c04b00d64c3a051c079018a01aca0b86a3014603c402580c90866149c256807e819303c403381870116394416981a302161bf4403871d0e8a07ec10692e7019205ac0ad8157020a4f8a085ce63082a03340778e528193012c07880910d661ac497380bd25c20e8c20340a380f21acc33086550d6210340be80c909420af405140c98d6208ec3518e5105a639942628a9919062efc0508dea80f301e471840c7809e4802061c6111829028e35986b1081a3944169810b0d46304c60783b5181501e672c865500f2037c313865d0b52198409d80c700f2037c31386550cba16a406980db0d66198405182bd029e03249c4817d0186042e72782951c35030e038810b021a3a0c6e7858301863a2a086c10b018a030c76f410b8d46304462481531519032632a865d0b52042c06480c3021a3a0c73c8e8b05a617849dd414f8caa19742d480710d661a8c6f28e8d1c5e3b8406182951de2161c6088c49271e054c9c4817d1519031e32a807901be189c32e85a90cc2031c09dce851dce4bf409d82bd1c520a549d68c56827706649f340c780f2037c31386550cba16a433080a3057a031c9c48e670192393c086c295029e0b4c71040c981920b4ca15410b80e23744169810c818f195432e85a91cce393c35886b3081a089c09d810a814701e406f862701ae06640f980c703c64faa03cc0a300e201e46e440a3814601c46eb807980f202540f1c1e30415089e14a8e2b1bce0bdc738410b8d46042c624413b8b1a3b6c6fc83dd0c3630f2085cc57076a30ea051c079012a082c01282272712081c10680a30116061c08580f70275097e16882cb0d7a46fa085d2ad259e01c46ee810b03e603ec21580e083c703dc0f141f380e237943608de0814701e404a820b00e2189c06a80a303c63722051c0790c4e035404a820b00e2028c0f18dd68147022c051934100f20254103820d2712089c967941903e6189c06a809503c6082a0f9c071021637720f1c0250277007403e410b80e2373c6ef8dcd1b86093c02183dd01d2032e97480a680f3197432a807901464f6c0c38ec71cfe3a4c73385e10b523b141ec858d02aa32d2051c0a31c7e4ce41d940a3a6724fca03cc10b01464f6c32a80710cba16a403c8dd71d8e39fc7628e6700d603dc06540798caa028c32e85a902164f6c3308079057a0b4c09d8e851c523b9c97e8295182104ee08580a327b60b4c330865500f20af4063810d03c610ac09d41e381ee01ac3518527095a02120b4ca8705e22a420a7c2951c4e38bc30f8bee82770b4c351813b1946303c2f0814f1d1904ee169810d0276393c0a7c2951c4e38bc30f858d277104ee06a80dd0caa19742d486b30d62304c60885e1076a3a347708c0b0b0e10342038ef100960e92086c0711b9e371ca168de48217028c9ed86610caa01e415e8e931d3239e4710829501933a846db86a30cba195474b85a90dae30446248c5705a20b2c26384bf0d7a177c2ea91be81474cec03cce5100f24f6c32a865d0b52028c07b806d01923b1c73f8ec51cce032e965858d0bc232d40a98aef25be01f2064c6550cba16a416980c91d0a3b643cf8ee681931284063c2d3018e17843608ebe818f4f7477740c38756173491c8080814701c432e86551b9e375c6ee8de505a617842d48bef1bb501e671886272682394406192a9082610cc03c8e591cbe399416992cf0d5e1acc29f86a3098a028c64e88070efe3974731832f08820dfa051c78d0e8a1c7426282d327a6028c0fd820102ba056c1dd86bf0bee178c086810b09e60ba46d891be818b01c46e540c38186092c1248e7e818724dc7494079a59e104c95480cd0dfa1bfc38088070fea1f8c38e873b0ece394403c940a8147003c0d1815d1d0a1314744407988660354036807100f20a4c05180c31b91028e06a806d00e2028c6eb80c380fa006c0a140a381aa01b4038814300360cc403e91d080f30c2c96780a3275601e471a40a3a59e39fc03cc1a327f60792038c0c500e201e40518309055a030c0638e75027610bc38140c78186028c0f98070818701c405180c506120a7499f80710146031418482ad27060f22051c0c50d46031c04b80a302d200c41e9842f0275028e063809703c601e406180c900e2028c06286a31c6a38ec0658e39060a0c24105830b052600cc16683d28197078c0518e35018e390c03c80cb018603240b280630cba19549d28e670b524be494f8b0925924a4c36c92730722391a063c0c50d46031c0498169005e082c063814f194105463f18708829f4ce409dd25b00f2386c0c68e64818f078c03c80c30192))))) (q (q (q (ReplayFast.packedGroup 6 0x37ce332857c9bdf1b6c26d4ded8d921aea6f5c50f09c214ba65bc5f3196d37a63d187cb0ab619342404dcf8be2373a6f3c46d0931379617782d89bc707441474de186ce12622f4c5f709ae187c2f44ddf8d1212926eec689056d376e26386d30bd5376633185790aee017419a8370851b09dc1464dd78a16489a6eac3670af9374e28584409ba316e43464dcf8c2217a23afc7a50ebd373636683229b971b5426d4dc98c3e1e526e3c7bf0a5937162a68034899b143c2664dc38db6200490a4dc18f4a120a6dfc673242936f63df87c10f4636ee3fd84830c9248526dcc43d1b6f17ec1f4412d825a12626dac54d0a9600d2650c4ed194136ce30f84d69b63120c09081809b5f11b42094c3d89c630f26d6d36f0621360e097828e844709641114cb7811e02346324cb58ff61f6a650c08b01120b9c0b84c838ff64852632c5450bd5315e36686ba989309c417b82dc987b11a42674c3b80ce1e14969927125b2002c0ef4c23811e108437f4c158a0e482c0708c13812205f2608c4f90855303e02b80ba98171e1c972833323c12fbe1c08bbf889601ea522ca451ebe094c7b44a9995323c440c78f1a9533062c0c68f7c951b00fc075839900f5291612382451f01290e28081809477400c2c690009463012c05d4943885a189249bc52308e6104a40cc191022e058a40ac609081d204e08d8162902303dc02891da901f06440a1480d88e613d428e84129017075c13c828a901303a402283e5014d201e0b19287023a104a402c53d0d751ff61d480848feb03ec13547f1807a01ea3f6c5530cd11f8e28286ba8fbb1d341b847d7863a1aea3ead27703b91e7e3cf81e08fa709dc14447cf81f609ba3e6c0f304dd1f1600c91e68f87140c35d47bb833647aa3dcc13302260a223dbc32b06fd1ece3a683748f5310cc31442a9855e0aa4334479fa5a20e0a3cec69f058d1e663a286f48f2f1a7c2e9479381a60c123c7d30709ad1e3601983728f1706c40eb47898dfe4fda3c0c04f23cd1df619583808ef7065c11347778df613723bac5f909b11da63cd84448ecf47cc2b047658ae60dd23a8c4dd0e9f1bec188474d866e0cd433447458e02070a39fc04d23cd1cee26d86ed0a591cde98c81dc8e671a7c2e842bb8d120ad2159c2b30cb60aea398d2d10701032e04480ca8e5b019c93146d980d21b62395c24f1b691c960358e048e3b0224a06471b84924bba38bc07123a11c4e35191f080f7018c03d407780c601da2afc66d0abd1586336856083bb019c0ee40a78112029a055c089015507f604681fc82b3022c0ac438180d20e021dec08f07790dfe034837e870b01a41c2438380d20e0a0f0c06703c1079603381e483bf019c0ef413f80ca04fa09ec06502790eee04783ba877f023c1df40a581120292054c08901510f9e21e83e6890b19bc24244898cde1222243c66f090d120e33784828403023410044818cde12020ffc08d03fd158e33685628ab719b42ad455d8cda1572388c7fd0e2d1c3e3fe87cc89b3203426c4709901a1d32381c80d0e491c063fa87328dff20149e346fd900a1e2a37dc7770ee91be63bb87648ddf1ddc39646ed8f8a1f0a36fc7c50f651b6e3e287a88daf1f143cc46d58f8a1caa369c7ed0fb91b463f687d48d7f1fb43cb46ad8fda1e22329c7ed0f9d112640c84488c3f20643eb45e390321f4a2efc7690f7517763f187b6888f201c22345d7900e1dea2eac8070e61137640a86ac89b7204c35644d990161ab226bc8090d59131e40886ac897f203c35644498fe2194a00ac6db0029111e36980148797025c1e540c18122030205ec091017907a603781e8879b025c1e643d1812e0f420f6c06f03d907ae03781ea83df01bc0f74203812a080a104c0950411110635184d8886b1a8c26d442b8d461372209c6a309ad050e0368142810b01ac04240bb812202ea05cc091017102fe04880be810301ac04041638126058a0b3c09302cd082e04a820a87b301c46f243d380e237821e7c0711bbd0f260388ddc876f01c46ed43b380e237621d5c0711ba50e960388dd086ef01c46e7433180e2373217ec0711b8d0be60388dc485a301c46e142cd80e23722165c0711bad098e0388de284bf01c46d6422780da49f2103c6cf0d7507ee3f6874e83c71b348db41b58c1208e20ccc6cd23710576304840682b7149c23984dc82af062c377410b8ed21e4a041c13b00f20c5c9ca830480fb201438d407980f203140ab810b00d61acc03e930f01a6020a0abc111254a48ca0a7c03106ed04ee0388dd48217013404986b30d464da2041c181251101e67188e5900f2397a03fc1ad03ad01e603c80c5270601fc72882d3021604ec037807d0d46034c06a8527095a020a03fd34100fd042e35986a30d62013402592df00a24ca42078a99153e0ed454a407f80f2055c062818727060f3c954862701aa10cc0a78e5102b6012c08586fd0dfe201c3fa871d0e8a1e049e9862302b601bc2c0807f02ba0e0472e415d883a105476d415780f2055c062415b80d239720abc0c701ee4e0c03786b104d649b411e410d841e1c2a03cce3100f23962061c06b009e0202051c2bd058d01e672f810d0d5e01e419280a30cc219540ab8199057a393c6d88e671c360a540ad8c2305de030a0adc1b5097e131c0ae935a821b397c03c815b021906a603880c91b95) (ReplayFast.packedGroup 6 0x9cc2f384470c264e1a470cea9122a054c04a8093212a07d448f42199cda3af442385d90bb6219c4d98ea911c2374410c8e0f139908663358091012a00ac04984e702a609c417090951f6e414c10c84dd0df20b5c14a81e92121374635a8ec4936b09ac19349b38bb2176c423886711c2035c4d989b506120bdc06c8095138a189c30e48e584e223924dac1f50bee09c417080910052006404a84f10f1e3f840b68133205926ce4df85d90bb6211c43388e105c213c433b866b1412320a4d1c2e1134319ac758490fa3521b1247ac2f70c39239617b81bc91c719940eb828890cf3aec74e8097012a219c28384fb134627344f281f5076a449a466c6db0901219e74e89b5122e19dc048809302fe0484739886690e313bc64148678d2227322edc5d90bb623344718ea905c219ac75d886709c246943fc84d90bee21c2471c8e311ca137c27484e11ce626ca475c5070819239629482e101b2035c0108091012605e460a8121121e180c6dd8eb291c72334470c0d901ae0254184862710ee0bdc30e8870919b0b843358e7910ae3aec48884e909b61b6c2748091012605f40bc84fb02423abc48a45db8bb61762435c4d910a71fe49b245db89da0b8433585db09b21fe48d388868bb717dc45d45d9908e233443588e311d6214c27882e304e219dc3358097012a48543fc84d91342238447287f311ea17642ed912691cb025c049846708d2304447248eb8cee3a7447584e9242a1fe43d18dd090d7211c75488e510d61414744486b9d5223944358e8990a6054c049908090d702440498eaa908f39b416288c9108e223443588809ba30244049817d02f213ec0908eaf11c926862fa88f490d7221c76888c3005607a418b8e911d4219dc335886b0bde182442882e31d1a3ab475489a109b222bc3fc8dd0934313cc27389a090d719dc0488095047a070414392150ff21f2c746886b0bf23a244384e91812202543038e909d1b3afc74382d31d193b460488095047608dc2f786071186070445d88af110e15142dc867723793a8675082871d9f024404981789d9b1ae411d4847908e223275dc09101263ae62828eab825e05fa74ec09101263ae23e2c0cf0f893a5e33582f7235d211e10680cf04d6211a746c0931d3a3a1a423c8470d6e035c7614c83990612fa4cec217041e3fb2423ce6d058a23244ce88471d1a214475f81531d5a3aa44534e8d83ea39cc7464847819e00640498e9703ea3aec7668eab050e479c423904f201e051478f4ecd8122024c10b820f1f693b2e7eb821321f13b262a2855c9d8f07d475f4ec581ae033c1358ec386120c9275fc0951d2e3afc0b690149d7f024404a8fc29d7b035c04b830900f13aee1068e6a9d1b3a34438499d8122024c4ce8eb98a0205f24cec0d901ae0084049899d182a243a6ddc4e91b752676170866b0c06267475bc4bf0ff636fa6ddc66b09b612fc36d8dba9d6719ac4888eb1a6d646924cec0910126137c27784eb02fe04bc4da490f85c219ac0488093121e268c8d287fb1d6212fc26f84e902fe04bc4ce4eb18bee26a2757c46909053aa604b809309ee3aa2756c029003204ca755c091012a024c7d8908d0426423a754c46d08553a860488095012608f474fc6b902f93a7674e8295209d3a76049907c9c6f131c37186388f1f025404982db1c6e1e3a74dc5f703ea0b6c2f38e998da61d823f5c7eb098d3a5e04a809320fd3a5636985e69d273a4c11d4e898a8a3a22749c0cf04dd3a460e8823c9b6736cc2f34e8f902e1b120dec2e103793a360a989d69d1719941474a099d1628242fe88f49d1717c42fb88fa9d1315744fac5b9118527be4f785f90be628224f7c9ef0be227d2743c09101263a16841901b02da3f22741c5fb09b539fe36d8801234d39ee0a9878f05ad39e62fb891e9cef118c2064e73812e024c738c473085539be37284829cdb00a406b81429cd7033c1354dc19b8212fa6f7cdef09011a3e335868e9cd3015c05e4e6596f22d941a28b54837b17dc0fa84d7260e0b520ddc1bb037a19a2731c08d04824d8272fc0fb08c13976210832f0b1a0e1272cc3cd25ca13e47064e53849e063c96c4e51833e070a727c6790d89393627f83f70d75347e2de85b91a3d386e2fc8e1a9c9316cc2db85af1a35391e8dd868c9c830b9418845618a8a15824d2c05d0f6525e67208979068e2692720c3490686263271fc66b234e0b949b54c2385ca09648e54bbf8c760e0e37187fe8403105c1c88bbf0705055626283ba800f10842f0824d01d20f7405286f10e861bf41de83bf000e004c6118155040138f637684da8237046c9184e3b80ca4a0a719c05d006938c62a78e2f8d0e19a2716c57d0c0a181c0604e2b884a160c1c04e2989d214b43df87c10f461fec24484830716192434648218dbe20843d886d30c22179432386c29c4f129c25683709c4b08d4711c0f3017918760fa86112259145e28b861d0d85388617b91a723561b1a70fc507016e060270ed1a90d852a5e54b82e718c5386e2a1855c9c33164c2f187c89c2f14bc709c6ed1041384636586ba9c1f13f462b4e0d88e61102705c11102c5382630886c49c0f195435d4de585be3792702c0f508c1380e2ad8e018e1e1f6a6ffcdef09110de66e483ea86df0dbc00f83789bfb131c371863e9bf303d405e4df780ae0fe46fac33306e1)) (q (ReplayFast.packedGroup 6 0x38763468e1d0fed46fe1c385d28b4f169c4545165a2ca407a8d7c7a3091145962d388a9034e0e448b251a581ba034422f5165a04614dc81041a780d63c020d2c1a7034a11228a9c4490fed421e372868c9dd70e1c77645a78a52169a44dc38b1f0921ce2a285f30ab9210e425921524564d9433888450b5616f442145a78b4e21cc29887c10e22052c419458f8a9215e22c4c023002e471409941378ba617442a4857c821303442e9860704d5041e1218061270e4d84775844724e2163c2c481070212077422481370fee1a3442545a790e60e1c2d3889b071a22b439e904781ba034423190d891370374068846321c1169e439838701ba034444d85a7072638a6231904c8b4f21cc1c380dd01a238a22d1c5a70cae168a44dc873070e0374068889b1c53118c824489b90e60e1c456838d1dda411c71485d30b5622b41b388c511364d9427592049c5322b4714502d87320e348ae4fcd871a455a3b2c027002e1d92714c8c51c52227a4f8d08702da3f32439c9f1072e21cc1c388ad205a1cf486b502da05a27c4439912d80da416c893c145203d42562ea81c69bc311ac2818de09e3f19cc36149f190e627060358f329357182405b841090e710fc456838f141e4d9440086ed10e642444e0487393e210fc1c7843913560e1c23588ad141e4d9440086ed245a21cc28193b506ce174a4f8c8ad087e283c1c7936510021bb43fc87cb087226ac1c4839100d63e1c78f836713e214bc353855b0a8a281278fc3871e3d3a0674083baa11b14149da4f1f915a12e24bccf0112a73bcc0b68f1e915b25e44a988ad0d3e01ac86383911e5d261e8418f6e915b3f2425880db115a254c34f806f00da242c853905712ff0a5418390c292a722b44bc84b109563f2484a908d130e25fc84887bd2352254c90d50f980d63dbc1c78f729e0f01ac783509592164236846901a9e0f3c2c1c78f06a12313a42974bef8026000c5f7508f80da01ac78e838f1e2942361cd90458722439280dc06b1e760e3c7994f059e0a0e441cb90449e0b01ac78383891e0922b6255904f211a12c4013801712f2406c1ba869f112a01ac44f88ad068e3db2846c979209e406c34f8027002e12c41ba9083112904de09c81372515420e1c8839722a5406e80d88a8a1031ba4947837e85871a0c1618866a0fb0e441c78f98a0a71a0435050518c0e1aea827c681058a219a816c43f1091406e2e38895087e22fa7e4c68305823da24bcc4b112f23f22807c06d1f6240060358f2e9f6340640a290569e37079493d813e90db4714436497981ba036c29386a30956127c800869f0d3a3bb44bc84f91e361aea4bcc06f004e005c1b88fed21da438486c90ad1f62161c4bf89931dde25e27f6c06b1e6d3c6e06e806f0c4e169c3028f1a9f9312c47f68fc8a0030374068846321953fb6258806b01ba034434f8fed08c63e527f6d0f121c60e4c44a4fd780d63ce27e4ceed22c9254e17889529f870374037867f1f6f189c2d34fb5861e1bec4114fb1a1b20e648764fab852a406a421ceef10853e9e068826e9efb181c0e88df305113da6037806d04ee0ae278dc027002e0dd40378895113e22b4458834721be42a42c690d69de3181c2bf4eef80de37d62a485a49b8f37d46e34eed81ba03442314eeb84861cb2774c6d903bd3b9e0cf8ebf84a2077a025c04b1d7d3b9602892609dc742ac1c890ac9dc303543144edf87f23b7619983ca89a7134c9184edb837207a276cc185020a04fa76bc475067619a276ac24903c93b460bb8e0a9d8b13e41e189369d7f03c40404ebd9b5a4d923b7c7a50edd3ae60be8a43022248c2759c4c70da61792758c6d30f613aae3fc87cb0ab51eb63d681709d4319d43464e8d88d63a2634486689cf301349224e0f868e380e2a2855a9043140429f47d98d6a0c92264c5f10a1e132432686490fb21792264c50f0be220842644df58bf213a42dd8dd1868e37a24f2c2e913c928460be817b00a602f2470c54911c127ae2bc857700ba37d24f2c6030142278626386bf07d927362fc86110a8a380c2f249c984f604a414744c989c2143c26449b38c2215842a287c90c3e17924d7c60f0a8e1792491c609016e08ea48fc35506ca00d20a7c01b029d245e1788e40922b015c06049118b9a219a3f4c70f0fd123d62d988b491cb223442380d70612230c06c888705ee22ec313861122a121e633f88678d961a8204dc09b11191e3e33584ed1905184e8948ffb042644e204dc613095e221c04d80d901ae025447f8a110612189c47a8a0c8c27026c3098847110e09c4433878f1d52278447f80910126239475c887891cb26bc04880930142054c7db478f93d6283475489e109c223fc2fb81f50a063aa44f082e10122024c3c781531d5621e2433c09b0c2623fc4f5888710ce2722470c5c30aed219e506885789d219bc47248278af21994144473b93ca143c4eb464f887618e2309c6cb1d89176e04b809309f610d22ecc5d91f560f5c7d345d987ba0f8483943b981b2033c2314275805607a2139c43d0e750866333828a813b38f4297409b908e39b404b85d90bb6219c10c8857122e238404d880d1229026e48884f11cf20b84335815308d2135c908861f187a132c20f8153122213c473c882705c2024404380950126248c48f81f507723ecc828878f013602740c6864f04ea) (q (ReplayFast.packedGroup 6 0x3c3203bc147020e125447b8023002e0a1c013838706ea39d412f850b1e8615e42d5869f0e7a15940ed80730d9a04cc283880505061644037806d00ee1a142d482c70c1a0af4175923700d6283c2218f3680ef01dc06e806b0c523cf42c680a280ef01bc0358f2a80231b34211806100ee4b6496992b9263200442e840a394064d4c4db401180de01b40358581070a0b1c0088013052604fc0f28f0e80ef1b342d5828300de028c17580770d1219a42e884670b5218348d88a0f12ea271c12b84850f4e1eac37186fb0c761aa418740a39f4e0374037806d00d6291431486850145051e12f85910846041c1c38e75092a008c00b88f702660a1c01383750a163d0c2bc869f0e7a141c2d588050aca1b347d381db00e60094294833f01ba01b4035806113b226c44ef93650ff21ffc40087a30d5a1c64242839d028e119c221818d094a146c34286890bba18a403b8a450199009629485070a16037406d806d00d6018401284bb1c1a0c141058ed10c4e2a6411c8a450a3623442ee85a7019a3d940748ef883b702340478831105a4d943fc92691b9e20aa039c25f0b220f5408384950046005c47b8133050e0e1c01383751cea142c7a185790d3e1cf428388050aca1b347d381db0722108c037806d20ba39847718fd1217a06341fc8073065e439a0edc39100de01b4030803901ca417477190bd2142069e0c688d6820f16441c3806b05f223f408384ff03b6069c1c988052099076e0358f0111ee1a7c12f859111fa041c0ed818d09fe108c1c3806f127e253c7ce83ff07f240ac70a90332096023c1978072929f0e1c1ea84ff03b61a7c49f80e5007206341c3806f00c2174c2b990172026235c808493f80d60be448cc10912dd076e27f806b05f20e1c03688052019041e47e806b05f2097c2c8842311ee0e1c037806d12320e4c49f869f1dda40348158e15031a253c7cf840307f21014825832f12de40cc0478073848603ac1c9806100024b6403992d3020e0e1400781db2615253e03582f9070e3bb434f83d5129e40cc084896512df1f5c7d34965892247b24a7c0e5007201bc8158061002e009412188d7019640a4106857303ad24fe06e80d11c51246603580dd01a2118c78448fd8b220e440d345918b22407a476c19f03b9164603583b711ee0cfc12f850b070e037406d806d004e005c24a8e7506e20dd42b2896f0d6e1a7436682871e8615e42d58fa713a2203470684d507f20c1431384a5047e19c43428689004a082c2c89365141e25d44a78a0b11fa0bbc30e45918ff21ffc3ae87a30da223b42c8864d0a8e12144dd45918b223d2c30d8a0491db23b44b2893f13f6246477ec1f52335274647b8495002e0a1c013838706ea39d412f850b06e201ac1db85650d3a3d0c2bc85ab067e01b477e89d913be26c4339868d0ff21ffc3d186d1090a119c32684a50d0a27447a5c6150b211b9637293649e8701b4781c6630cae129277ec38711ee01ac1db8027002e12541b885650d3a231424a86730d22227a424c61505e2393a41fc83d1096212441f84e3091219cc2df90869c771aec34e84b892df1cf434e856491ef25bc1c388f700d604ec06e80d108c620162c4880492df01ac4b784951e0640e41c8903a92df432c12f90c7070e142c036839112de43e247bc06b02760e1c35b84911dfa38ec47b90389dfb01ac09d84910d6e23dc7814e3b870e009c00b849106e20fec12f850b00da0e441c9916712df1d9414489698cce196c252407781b61b34183400181d6090c37f8e3b0dd2000403b458981ba03442c4494980e21aea495c6e726c923de0138017239d23c627f83708ea717543a948d78486067c10e80cb014e0df437a931903bd234606d830500d623dc46888f111ae0bbc3088f808b4f036c182806b0b4e28144a4896f03ea0bbc7ab45a780d60964495896903ea18447ae458987fa117a12fc5a700d6438c12f85371e71159624a858884bf438c0358f3922ca169c87190eb1f0a0e1c29a85390aca0e240358027002e3bf412f813b23a23db277ec06f00d6009c00b837723a23d2a2c4ce750b11097e06e806b004e005c012825f1dfa3d0c24a83710b120a1c98991db0662082c03c82391f2a47c69e283a49e8701ac1d986ba9dfb034403580171cea3e1c34f85d30c0a181c2b880bd1e86010c77e425f80d6097c7988e75892a47aa12fc06b004a1aec131820b0d3e0e9412f8f9523b61aea12fc1a3011a105c06e80db00da01ac013802301de1aec12f82fd26260f249198e75065e041a8edc0dd00d6009c98980829f2b01ac1d586ba8acb43ac871806b22ca169c7b88f851f2e01ac34f83cf0a7214d41c386bb0506127c24d85649f0b0e1c0358027002e0e3c1c58f85079e3e5424a837123d614e42c450eba1c6169c8b2838700d6009c00b83b71f163e3429c90eb072a47447c150eb80d6438c7c6849b21c601ac7c785a71f1a45941c390ea9d5f138c75750eb80d63dbc34f85390a6a0edc24f86bb0506159633485650ba5438e2d390eb071a0e5c870853721c543ae8b285a721d614dc29c91daa3d7009c00b83750c0a0dc28edc071070e009c00b91d123ad47668658391218d475e86b839121b143ae0388387004e005c87590db23a312548e7c375239e0dc2875c53d21d5473e3028588a387117c8e0c6050ba543ae875839121c5) (ReplayFast.packedGroup 6 0x156a083c6750a863aac34640778bfe46f200ac58d1d7d0046036806b002a20fc0088f0d070e03740688463020d00ee28381808023005441f8387002200ec1c6853b0a7a01b403582fd0d76162482c403b802201b4035801505fa252441f88fd070e162403b401180da01ac00a8949107e0e1c01d813d1e32423c34f81a70021071637a870103890046008883f1292005401d813d00da01ac78c908f0d3e0e1c27e82fd02421aec36691fd058e0df62b9825f84ee0a3a09ec83f002a041e036839120b900ee0368591071a0e448394015907e005401d838d23ae0e1c06e80d1020e118a084c5030931041e008803b028a209441f8393071a00544a483870a6e01bc03090db215243740c684230212000485b403b802a00444a4883f070e01ac0d2825f007604f429e85370a76041a09ec0151009041e79c8f310716041c09e425f80d61a7c09e838b1e6100ee090838701ba034401d84b908d61264281845d100900ee1c3806b0d3e3bb412f4015802223c44a4803b0d3e16ac00a833f073a1ab43ff9365118905462718469090100ee00a8949107e00440a8803a86f7161c4584151828a0e1c035837b02a2162479b437b81ba0344035837b08c63cda0a8c145070e054424881a50d7505460d2806b004e005c1ba837123d60df40a885490b4d0df634e84b906f714f479b41a580d603120a8c06f00d604f40a885871e5505464db812310d904f60358f3a807700ec255894900761a6400a833f00da20f42578841115a13a428584a508ce12043d187bf0a6500ee4128015070e0cfc0088101107e009c00b884b0cd619c41ba83710972054490a87ff0fee1ab43708eef108a0dec1be85b7073a00ec09e818d031624aa09ec52900de018409e870d0e2a177c22390ed07de14dc85790f121d20694260851a8dc3212c1c38671097247ac00a86550d0a21142db88fd21d919c600a8011020201b424584a71082210c3fc88010eba1bb429885330a16063447b86ab09da1384252870d0d124a5441b8159268a20e20a8c6710cea3bbc42241398bf218e2023c6c32356485200ac83f07220e1c0088101129204840358139002a406c779869f097211f40238de10ba5011e035806f1e560344013801706e602f405d85550ae608340b58f29008e067c0e2873502a2049200ac139107e252400a8010834f15bc2e94015804e005c713806b07223bcc1fc806f1e560e1c80d869f086e174c9038014827320fc1c88437070e00444a4806b008203a40d384910dc21cdc25a901b1e6a0f7409c92070ba504e603580c500de3cac1c38061004e005c1b9883b0ade15cc794813912de3cb239bc49107220e1c0358027002e031480d869f0e6e0dcc2b787648e6f10dc90388d68dc3004441f8949034e124406e802726261cdc37083670d761a7446bc391237e406a370c7370dc2009c06e9313002220fc4a481a709220e442558765802e0e1c0138373013201ac80d857312323ca411f8f2d043a239c21c88de8e6f037401383f707991b86008883f1292129c0d34139833e090c05188d70dea04e439b41a781d2010404c8391070e0374037806b00c2009c00b837123d60f54370931307ea26c44dd869f0eca3cac79489c10a72246479c81a71e59270601380dd262639324ddc391203526c61c38e3a8dc30e1c8f58027002e0dc421b91e909721a7c80d46218dc24d9200ac387082e040406e806b00c23cd480d808f065e1d947948047033e00549c58e5d070a188479e49759c7a14ca4b2d3790e92398a084d1db01ba034434f87cf0212118c29d87d6929f1bb43b949498022048449fd00f106523f629e853b0d7523de0c6813c91e30514419479d85261e72468c25905ca0c5244dc89b072e0e648c5489ba2f60e6c8be483f80222704090912d106513f6013801709fa23c2416c57703b7198c24c4011870e037406881db08c60042415c4b90a060096235849880230044012880580d60be67988f3707123cca12fc4431f0e0e247cb41db804a004412f806b100a3ccc0358f3100d620ac1c58f3b0d3e14f40ed82f9070e041e35d850b020d20ae1c48fec900b009480045a780de1a142d242f98046005c29d84fd0a0204cc17c459180da01ac789856587123c62221c38f11350be60358f051e11076e285806d266d041e35a86b9020e14fa0a3d365070618e203bc38700da01ac17e8f1307120e2c78c8f1d0a7614f434f81070d7500960a3802500ee14f429d894880ef3bac012c14700ee0e641cb802500220e1c8ad904923160a1c34f8136828f051c01290c6828f01dc1cc802521ca01dc1cb8025070e1a7c870810781ba03448e140a3843a029a03bc011004a435a039c5490aed0096008838d218a009403b853d00e613fc03886bb071a00441c990dd0d3e01cc1c391c080ef0e441c68011070e411a039c391071a00441c391a521b100961c8838d21b200461c380dd01a2009c00b859100220dc424a802500ee0e441c98073209901de0358387004e005c1b8849501ba03447838f0900e7389c22e402584be142c0368387004e005c00883710916129432d849506e615cc147401184be142c0369337070e23dc08384950046005c143802706ea39d412f850b1e8615e434f873d0b5604cc283859108460cfc2b288050d9a3e9c0ed8073004a028c41f80770021028e036806b031a)))) (q (q (ReplayFast.packedGroup 6 0x44b293cc259168548d61d89234a4ef09645a2526f885e1e1a936c4750cd149ae2148786a4c718448f5526187620cfc20347eb84b21faa92ec2c12449496e90884caa4ab04ac0ea828ea4a70d0c21c921902a1494648f8576a49f096431d524786ca15ea6a0c4ef1a8148e635a8326a45710bc1e64ea18c2209648f54383a3b60e0c750520583d2169269ac5490af534ae69a8d2aa2a7481490a4d55803a00cc1b84d2b9a5613ac2708d289a5734ac2728d549c5f152471746e58cd619d42a391531d41121637284849afb13a42718d7ca45313a42718cdaa43f0f0c2034e778122025c06780d91ced482e2748488a3fb13846ae4157849e0a540a280eb02ad47ee2a3860f0bcd320e3358c829ddb1e1c77684a49de73bcc207427389d609ca8f6c6111e3d2f961da84c897c72f8c2fa85f70be22f92601cc030bee17c46024fb59f6a1b128f5cbbf26c9476e30a85b30c713ae63028eb8a3ab053426751d18c2217948e7c6470d89300e6d585fd1805470e27484e11ab12f8e5f18d4f0c0630028e0c4ed09d62b2a6cfc33307a12f8e2fd85fd17c52fe66cf85fd0bf22fe26cfcd9f0c0230028dfc1430949469627684e115bd45f6276816ea2f7180408351658d0e154433450eb8cc61964875512d85ca25d287cc4e114d92aae55584e1155943ae0f385a8a1c74d9c90a50db867e1262808c05b06e5263e2db898f2021339667284ed15693ade3358eb6a11f1a143345087a43e0c4269ecd3d09d613b4564505d89e629ba69ecd3d09e62b9282cc05d00b21262825c61b202249ac7274e478be6391c70148cd8c0213623e8c8cd0fa102be28380aea0930d241a38cf6a08f138c2748d78a07701741ba503988d237ba819c3491bd134d627184ef09d234d27d3cfa70fa140ae27784c68bc7178c3fb50298a8619d49a54dc58afe15e41b58dc4a0373ed475f50178d0e0ae26f7c66f1bdd2f862f98be0a023151c30d85e4a01b1c3c41f4d459a8a18042ff8be29a8b2fe43018d4497c317dc2fa8be0a013119c2414ad3886216a2563c0a109b61b5c1f54ac3958e402456184eb15a5402627684f31a552b1e27784e909e22b1a803c0550175400617883109fe3095411c4fed81ea02ea7d3c6db09113e7e6f488529f2b0cec2a94f8588520f327aec099047d3d2e342859e9e7b186c727474f8e9e208a79cc5450be63cd68f9855c9d6715142f98eb29e53401c7f8863720113c6621484629e1f19fc2d44e3581aa38d2786c6850b513c1e0a98aba9e0b16e42de8abe9de74b942148410825b140c1b4812c9b5b0bb46d64eef85e236b2776c0df02853bae017820a9dd3037c71a494f929e0c5274dc5f91d353b8e22a80e09dab11d401a4ed1a7024852632c5f318c93b2e21b89aa9d7f19ec17886c49b63141c3fc87a31b61376e2188e3493b3276432186450bd63ac426749d989ae376c90889d89c6b082c01992e491ef19d447b89ae903b16cc72e8e3510393a862d98ea09d730d7c4704eab8c2a16cc91b498f8ce6263c3ed4e9b8b7221aa73ac5c10a92396a039c5c100e5398e9348e618fce18e272ec6790c2a1b0a6b6cd6d1ae1396e33f859e9adb18546b64d6f8c22186c6b74e5388ee19a2728c4770282377a726c1230d21370e6e1848888cb11949b246e78dce48522f6c5470c3617b2725c6110b721622724c5a90ba139161af857c9c87184491b4e3d8da6207c3624dad9b5a469a71dc36b1c73074c2be4e358ff64d92714c6151c9d38862fc84dc9c3b151470c4e019c02157270dc5f11b45386633991bc9c2b1fe43464e0f996a373a690c66d1a4136862dd8a309b3b03bc92b4d478c223a5a690c5f30a8a376a68fcdab0bf2368268bc5011d71279627989e4958b19ec71044c18b5a1302083c5af020d2a6633c8f4a936717cc4d9499d933a3b2a54bc2e11d3529160338e52840303b4100483f8be620fa402c4371009177e17185de8147010c05144438726110a264c611099128c62f98e0e941f00f47284a0b8b5e347a266c4e1099926c60db89b0865b105419649ab8a0e26aa2b0c5f30ac126be2f889ae940b16b470d49fb85e2486a407c117101d1c76072871c8e2701c438949d18116023c7228e43011a38e49c18e351cb6392c32e865513a1277e351816700624a1c06f92e5032601e2269c19509a5235e2c688d693b3193426749d18b1a16a445949c1887a14b24ddc2550649263e3fd868c930312dc25a898f069226024d8c29903d925be0d681ec929317e42ad491981ca02949be807a91ef32d490a48f18cca169231fc63f07064d92473c0eb11ad237e33382b891af2fbc77448ad8866066c293486d83463b52421ca9705be0b8c554483989c620e2420d16322d21784894483f8692158241dc83b107e17ec2fc8d44907f20ec6cf85ff1a9d20ee2f885f50be6351a41cc4f109de2b1238ac5bb0e2920262dd85b50b7e3672402c39111351d9634385490b3d1cde5b185b316b91cd65ad87158b7e2e7a386c349068e2d4a380c5ad0b7616e469046e19a3a392468b44d3823a134a356c0f114611a760d781d68d3311b4220467181d2106c06545df89ce48a22c8c551006916263398e1c865b0cb41eb83ba89fb047426a92308983150c70d86151c31111e0dc81ea873b0914077863723a90bf62ea8738834f0cac20b88090dea4b4c1bf413d8bfe) (q (ReplayFast.packedGroup 6 0xb8c26c486b8cd60b8c279886aa4270afc3e94e9581de106492c4e638a8a194c36993b50ab93816351921291cf398c2f2479180ba4d4a3a4c3f31c091b0e3df881b0a5a18b436147438cda3a52379cb5d16be183c5b046f18b1a16148ae44218486239a1dfc5fb16dd0ef62f885f516e107fe90b848081530cbc20e8069011e06149f4938702164bac37983bb26f2054c05440078bc2091c21083dd000e084c0028003077a07f43a48790800f0f7410985e1048e03bc2108007014e1bc43a186fd03fe054c1df418380c6060a82fc095012208dc4405023883a0cbc1bf413f831a04fa34cc4f70d313f5e0368fd72046051482f53bf89d6136200ac425033e00524e0c4eb138146061c69180a1c713a487153bd828a3cea9ddc06f00da4ee6332865705714ede07583129cdf39bc346429784e20bb414b53b5a52a07040f88238891b19a4246828ea5cf152403792e6a7130d84470537f8376082a8bec2e722f9130633c84c0a6c313ec9b052e3816e4b8a965c5f325954a562f99294a59f1b344104e3b8c1238ea701c5f31c0537563028dd48147039c0514e1389ea4dfa398c4fb259d102e30393888813102c35c8408802b16343988014919b19b446646c78a5a384c36353b384ca03829d8c4e5097d4ebe02d920302654eb60268080a757016c1b853a98382158a966c5b3259935469d48dab0bf635429d4c5f10bea354a9d3c20b04794e8e287921a9827024c60953a185de3ed29cfc091012e103a9cec093012e10aa9cdc14105714ca698a9328a7330bb418753978a960d6c2bb503989c640e22cec59d0cd128de1778a36a7231a1c2d2530d86da4c329c7c305032605f29c4c54d039615e29c2c475067949b6344926ca66f075499b50f5830205f409390f4a70309dc718537f8a3a38327d8cfb11e5d1d561d5875505a1447e1ad846f0931394e3428e52a1eb024c01a4d439a8635942758d329a8713a42778d42933b267488f8fe3043a43d29bad23102f94d4e04b9352a6df1a8c9b74bad85e20bbc5d6537185de0b5a9b7d3151d114dae1d5807923e20cc29b4cb2d09de2cba5e7cbcd09d22f3a662c4e909d633129b3c0cf04cd4d86093816102fd4b3e0b092ce9d1311cc744535f8d764dd40be535d80a24912970c27b25c14d6e3c9826ca6b30b947da4755a4ea1d5410983a4a6af064c9185355834a05f40c0809324fe0444995805b00f24d4e1998034a6a30f442a583330af947c693a91f0a4ff00cc01786a3246249fc06f934da62601e2825c5f520954d2e99e927ba65249ea261c75d0fe6130c16b53498f2602f29a3d23102f54d0e335886aa67f0b7c1778310a67b09dc744514385c24d128a0c3c5080d3d967b29141071a450a8ecd1d91e5d4b7e27d847b02c24b7c915842aa5bf13ec96f8441079a05848fa533b82be110299bd1c9263a4cda613c687262a19a260bcc17184d4cde093828aa6230bbc6045195a6224ecc589507da31e41f48ca5335871e0e6c7b753318936127c0d853298d12394a991c5790cca152c2a6828f263f049c01a531d84f209ec01a530d86b64c3298ac27d26294b5e03792d685370a6c334531b89461274334531788e64b7a98ac27f00694c4617882f716514c3e0088894a35b19cc8d640478ce6011a000c06700014c360979302984f31bc17b8c26a6130bbc16f86c726e20b62981c9c9051e09e401a5301825e0a4297fc291051e09dc16352fd83a208fa97dc0b711d54be633382b4a5df016c9778370a5e7318c17b8c1c982f0bc41778c16a5df09dc3a652e98a0237b2089c113022a19a2973c5c10cfe1692971c50710294b8691881788e6f1cdc5b052df89f6104a96ec69f22ad4b6e1778e289bfb10ec6fe52d780da036c18282b2a5a310ec6db52cf88f611026fec5fb1bf94b362fd868e90e319ac438525b8a02315a839c6731c8d41be23484e324b53c4e8398f13072241ba2f5c1f1076217aa965c5450bc94b262d88da8a58f16f42dc8b609377390c93182eb13754b1634385a0a58719b474d52b386924aca730c7cb1cc14b0630586baa4b7496c26b52bf858e0a2295dc2c506454ae635582f10e9e3afa95ac2f1102e38a2959c34719f546d62d6860f0421115e22b844f01c13ac675891b4a563151c2f34eeda4de3bb2957c6850cd216462a78590a55b459401a52ab86ae1262954c5b91c314a9602e8373254700cc0eb44cb8ca2132a10ac61104291b9e33986e6a54309140779258a53f13a45ba490f8be6243a94dc05d0f153ce623a854f211d20fe1a48fa7107d3b2623a8e30842b16e4108c6010cda084426c84d71e721f9c30f863b041e4a52108c2110fce1f2c9348ec9042a4a524b2c24112c946ee0778631048e495a806c66d2019243e34691bb1d911dde17287771c811f9648787e497f70b045fd501b85e20c3a2eec2f10c22406a28dc0cd0bba146a059c12b016600ea94cc2870301385e097817a9c03385c3634bfb825e0a2a10dc43d12e908462a2863b0422086c700929497f32fe42f885f70be62fea71ece3d252b15142f351f3a3e6380a944c4e909c2356a941c4e909c2355a93ed27d061d371e21f8dc69d2b131c2a28e949dc71134771500da01a12fa6a2c12109112f865f08d44a50319b479c476f8ede12228d6d1ad24291b6e36d88011b7d49f63718770a4f711d48e4512d8cde) (ReplayFast.packedGroup 6 0x11a409184828e77469c907919a8c3b217c4b6895d12ae24bc2f4c1f5012e024404a809301423f947d983b502a6251a2c2c50306ce4e7a2c1c93b126a0ed44a3443589ba0c0637d933e8443001c33588a71176230c446888103ea23d42df82e111323ae444e83b50442139431785e884eb22bc4fa800684cf3aa40108091005a00a400c802b026613ec87a41f9842e084c81341f78cda3aca0adc6092389039e2fe8c2280e316ac1c9889a800f001c46480e7013e039c0ad86830b560b0403886a082b72234073815b03f22144443889301ae0bb418081f7050e3a1a0fbc0e701ae0c04449888705da033c0fb41f9910e224c06b80cf1d9e0a1c180888d05da07de137873b20bd056e06b80e70b560c1c829807180e2036406b80cf012e024404a80930d6a1adc364862702b609bc21a823b019e09bc449888d1102187446140e78b560b0c472409f81ae0c12003c0e703ee027c13a85ab11921a0c00386c92485001e2d587c50d060364312800703f21adc92141f98c0a099a003c02b03d603640678461116a001c0fc8f5284cf39dc1af939e800f025413380971f96024404985850b06001c849426784ce16142c1910084cf44cc2c3910283f3161c7c841f7813e033c2d5826f05862322073c09f04ea16aca088764813f027c0738e9104e9039e06788e504cd03364f8901e813f027c06b88e5060102a64eb80a91dea083c77c40a98426085c7a0409f84ea025c0488087012a024c49e87c5120a20bc4948a0d12ee39b44a8894d05da3c8c7ab8efb1ef23d7c78881f703ea07e4073841d065e061408280a9019a4a2c1da871f013e0562482c2750f8a24f4015891b12c607b44b3892f129a161c4828f48928313b44ba491b84ea1f144b1891b01b218ac01581ed1282504a48dc0d90c56280448d89fd0c220bc47c0496381b2189c73a494d812a024c7ac8f4d1e4925062c38e5a8e77024404a899c8c3b0bbc04a82590c3a1cec89e493d8122025404d8607047523c632d88f084eb1f1413a4905812a024c7a382d31e4109d613a88b5128209d448285ab0b0e160c49e85ad11920b0c06b830501b218a44b9894d05de3e0249ec0d7005627e449e82c3060a258c17781eb1e91250613a89051cb6161c4fe80d70612250272dc0d90c5200ac0f680971e9e025477b8f530b0627f24a0ce6d005607b406c80950c56396c7408ef70b0e246c17b89409def3d1c2f08f529d033d5c2f08f809cb700ac0f680971ef23c5c7a78fcb052a246a1c0c32f083a0e2c1f08e810701238e24a837484eb23242d588e30cfe036413a8fb691c719fc06c80cf0122006404a802b0b560b0c16086a10d6a189c1378e5b0476238a4ebcef71e7e08747aa4905a82a24144eb8a0c9e9b0b4c7bb49d7812a3d6404b8f890bc250447c8490581263c9404a8f59012e3e241db80d901ae16ac33f89050d421adc364862702b63e447c6843513ad24161608847005607a47a680931e4a02547ac80d70052050c1808f151eee0b4c4825415916a22bc2d688c293af17844eb54139f2216147a6541181b2189a6e2c6051b89503e302857683b7140c1b381db1ba94f662fa84f309b13046018847918224f642094cdb99a213b455449cd8822103419f83b113992aae55584ed09ce336a71cc60706da38e2a06c23d234b03cc05d4d79a34a2b9c2738d78a81317c4641540785d213b426c54058692380aa01c0c7064d50062fc868e87e70fcc07a842908bd077e12181de8ef34a3c3bc53ff87fe303a8f9c5f323e54ff634382bca217442c8368295229d3fc616f82ed23360c3c0f88ff0a7f70b7c8e54e6384aa398a994c1130069444e6f48e14854f19a42d481b9054d1e3600e878c854f0a9c0f4511185ca0c3a883c1e9249209e414451058c0e07442c74fdb8c0e15e212ed3290069001e8889113220a001c7ed40eb81d609723a9c6b104724daa120c24d04920904883425d81de3cda0e1c0eb0482068401e820f04ba1d4c0e14f1f8a1e3c7a9fcc0551bf14fde9a6833300f14fd617b827105a94fce30885e68e731ce42ea81c2a7e318142bf52f98222045422051938a0a126288bd14b0b0e442288ac65925f1235e21288d6902f039403d46438be2445436985e523a2190c40b5115903e131c32086c4a21f19bc27884d8a10b3f2c88a91870b1a464a7e5cfcb221e160c88b4fcb8b0e16148c4416da10a05b47e553ef838a2e7c5d585ad174907160e28b9d0b662e620e2c5af0b722e8a051c043043a071405153ed83de07ac15181b8a7d700b41b953e78072010c7a24f8d9f1a13147c453e3837608229f0c6cd06490b364ef82cca7bf0cbc20e838097b317f42fc8bd8a7bb034c06f845ea3cb006c8f253db84e20b5a9ecc19502c54f5e046808b1f654796018837280a301448f247fd81f21ff29eac5490b8215e261dc07f0e5b09dc15f80590515003661d8381001a004c396473387421cca9e9d3b5085611042bd922b866648aa196c639065a4b2a9e8c4f119054f3e27893cb824612229e4c54f0b494f1e2dc85f9278b19b434786471e694f0e0979224a783203c25253b58cc61104215833b24554e1e21783caa0030b9c8004e978c2a16cc74b53798c2239844394bfb84ee2fea950c419031e4a8274ac2ff063d076617581d905690bee0c782fb1d294bd671492f514094bae15f9224a4b3))) (q (ReplayFast.packedGroup 6 0x336e66d84f109d22ab28fecd2f0be234c28fdcb6b0bf22dc262acc550be6316a8f0cce90be633b28eec2ef0dcd474628e853ea377128440c8e0c9ba705346e951658cb61984333937ea28716e42df8c7905c62aea8a0cf3f085544f62fe924e9f4717fc7d1482f89c620ba2d8c5b50b61077612781dc84eb0e3c13a4c11878a3042899c5f127e5420601790808f0b0e6c3c24183882e060a889c6091c0908b6116921ca223013c03f48178a064aaa3aad2930ea900e601c88169b5f1a149e4474988521d22440c4f71b5d0ea61d48880a20702249eb41918322497a880c6550cba169431150fb81ea4ffa87bc27724f543ae33a92cc834f0e240d34e3d8be638f2858c41b237540362ff900ca12717c48e8508180364b7a41fc4ef107d41c62749252a0df0b7c9b8506b89f24502744c6a31d1136e62758db8a0cf09f48b2506580b2488246fc65911bd261e4c3915aa0734db42b1503389d60d24889446588ca48b2813c67524293fbe1fd87d69fdb143c3634fd98246052a43cc5c510f13a2e2fd8e8a9f6f152499c859e9f67079c0df4dc789d2371a7d2c7cb0a82156a5dfcbbf0d19351619f8d449f4713bc8194e6f824639ba7d0c2e90bfa12fa73dc2711cf53e4617384be9b5317c49314da79b4e36a430d8daa9b4f184430a8da68e7313e430283c506b2103a10ec19f043a010c39c4f8d8576050a482c52512093e26336866f19fd3e1e2a8820a9ef3074497f4f258c06501a730c5f90c22398470147e58fca18e23f4c6150fd1238e02d88e292373c9448d8fa29ebf15248474f59888e0ae27abd24b04d53d5616087d29d630ed475885e49ea71a6c35d4f4f84ee4d2a3f9c2710fe50526032806302913d366df83018602200a7a4c61b25613d1e36592ba9e830d7c9f844cba44e206c3ae876b09960b5a53fcf4114fe0b7c53e4f4185ca0b845484baf885e2eba6ffc66f1bfd3cfe0b18167032a104a732c5d920e11c363868e6516d53c9604c891b20ca08748354f23803a00bc0994f21805e00cc6aa8dc506e93996732870d06862d6a78dc12b024e164278bc05b0f651c363868e649e23184494a4155883e0552005c00b082e420277dc1f513f13b5608a8ed49df3179c74c82d49def09dc9c092ac9deb36d40e889f49b970b8c6e585de9be707449814da380a63fb205dc0530175366e0e88a0b8d72282c6f9828e91f74c749a68668901320242d685b516b520265ae85bb173116c62d88b9c8dc31b8440488fb0b7a16dc6cd48fb9012368c2aa880925911b7647d84250db90936126825321613b9e017801b03ad3b3e02792449d8f0b8c6414eb39b6a15ea745c43d0c711d0e2f987429d0f4c741474e819d1615ea73ac34902790da61b481089cb715242e192469c671adc208472d8e5a484a715c1cf1b8304ac1474d7d84ee0a246ee81cf028200d26b2c64909e23702169d14f22520b4c84c4c23a4fa18ea5d7c33325c92eb612c9110957313c455c421384263fbc7ec820f1fd12b1e35a8320947b114c8f04a39a672399a3f4c5f90b5a150c31c87e90ab525de0378976946f03ec8ee4a0b86b60db424b9302940309ec0938de293fb0ba43018ac693f317c48fd49f58c0e15f24f8c33f07624b8a4f4c1f504e20bdc17082d493bb450c17b814d1ba61b9a4ebc33f275115860e0856093a7073c098828e938b00d48d18357232526e66be91fd1ac9236e07a80b88e4319bc837471f8c124bea37bc6650cae0ad21ddc3f91b3d085e46d82f105ee28f2052c41901d20f7426281590e421c7c08586f70776001405242138426448410b90fa8427087410990f68e031adc0c046e18dc2282c3808d2692ef06b44a64967807e0e5c03d470580c61c124b1c45f12ba118c3048c568efb105c1c4877c8537050c24e84a30535257622f84ff08c5255e07d933283bb0a540ee459d8b3616720f2c27d21d645920c1c3890f6d003e07684190305002e1c8807a8013062c032829500124b649859319001e0792004c00900163c6a4a7c08d04964b624a6c74d1c651e1601e807a870b0e142c6878524e23b9a03dc0ed00f50e162c6832b084a0e124a0c5c3127b181c09b40ad815a060249dc289244a24d602c8132925f0bbc5974929975a2ebc17b8bb687eb0fd43eb491b9236085c1078fa492373e841099066920b13ec99d48fb865638aa47ac24b0f1123be173894089a30654268928691b728dc51c48bb8cca0a0c140827904f60cf402f8034913b13a42768a6a9137149c73980e0910303e49d6487785e24c42428c2e705be2a4a30ed3731655136e4a7852e84eb0e441c48f8684cf03dc042422193d60dba10dc01d00660dd20b9c46b211d00b630e88da804313ac10d4007804209d400380910052006404985ab005a099c11089dd0b7e16cc4c289d30b1e34d474f8361026500b613a8e91005a2232010c88d004209d4748802d8122024c0bc885111023b1c45d402184ea001c0108091005a0064015812102e6136c43b8e9121ea04bc50488fb0a0227141708dbb13d1136e0b984bb04ea001c04880290032024c2d585b309b604cc74f8e91141208842c7857f137223bc19f82e12071088613a8e910382088226dc12f10a105ce0908275000e19ac014801902d6139c171815302663a4450484db0daa05cc2c2889b0142227244dce91110116163028584905f) (q (ReplayFast.packedGroup 6 0x4cf2000c88f060e01bc036806b104a20dc82b90c7214e3cbc33b91a7052a438c4018423031a1bec0008312860f0c1c327888f0dce01bc03682eb056647741788900860f037406d92d7060e430c31386c121a1193e807812100da01ac863806f214e096c987838704ae223c0d280db138e171445484e920ae3cbc327850b084606347a186dd267a25fc49246dd906201bc036846711be120c49287ab052a1bec18993b704861c12327d0cd2122127c3de8f69235227ec49245c5895a4c3a12dc4a9261d086609782192325095e7e4930f1106223c32785c501b60c1c45f80dd0c520344137838705e201bc035913722a2452c7b5910904ae096c46b464f8962036c183888f00221b74037890b131a0bc497387150c9d1b7636e801113311c5688b89928dbb3f0c008890b132616b4327c06f00da442a321c5f10c1e18e22ecc4e724b11676175859b80de01b4163827727f90d762a185ad0ab50426236835d021109d613a8f972302462a20dc6650cb619843338edb0b490e7602e880a84eb201413a8f8e870318141b3850310590dc63078339a35618e2186c5fb0c9d094e12992c70e6a2e72129cbab0e2a2d8a125c37506e218142c7413580ca3b3a08ec089011e3eea07fd0df07ca3f52065c6110c850196027924923ce490406380cb00fe032493d804f00ca49248f39241050a0a1c0638687023a04d415b86b52475032e1d680ada64a1d92032c1ad03d60194975924880cb49242ec81ad075a031c0328bbf0502047409a804f038201ac34382c123ce0324067928b01fe097425686630a923ea47c38ddf00fe0534470823b0a16032c05685ef04962bd4575843d159d092e6a1824b156a33646378ccd19d633bc171900c84970934173906f04950936336866f1ad5092e6468c9b1966403465d40ff8bb206b41d180c70502013c03591a31d9a19a47c388e080cb01940278ab300fe032e30480c7019249ea032c04f156601fc2ce85d9035a0a0408e813500d6031c92491e70192033c73280651f520972032c06b009e06b41d1811d0bb24a9c1d68281177e031c92480c923ce033c069807f1cca03fc07180d50d0e0a4c106866b0b020e1c19c88fb0b363e1c470883b015a3b3440392870a1612ec12980cb00ca1b9a065c08d0112023c7f240658836032c0c580651f8a3f4c125839c8197062c20d80650082092c126839d048a032c874424da17242ec85f8381216d092e0c5852915860274985830d049a092c8914253883601947ce808919b6062c36e82530a520c34561809c99b740fc821903d0702410236ec0650316094c1ce902484a740dc8189035205e094c36e48fb855623ea07fc0ff241d2ace027924923ce4c94938459d895a2efc2ec81ad07460eb4140811d009e01ac9c192490d0e031c8f380c9019e035407188e103023b3494581ad270604d483b8cdb052638bc77b859d00fe03fc11d83391bbe17bc20d8ab2a0ef197c331825c9567142c75b86e7008e2acc0c582530c2225ac9854ecda3461262470c3a30d723b344709110977f013c8f380f901c6033c92486870192031c2ec81ad07460eb414092a7023a0e1c035928b04ba166c03290ed21b23f4487790d321c242f4044824703161b7212ed26d04b923ee47d92308bb30a2c13b9248884b01a421292d485571a8c334829988f611e401a411d809e06b4063924923ce032406792410d0e04745df82ab0532170c2cb807f0516399476491f2853349241558bbf009e479c9208687019e06b4035828b021e00d49458ec8823b12c41d180c9009e479c07c806b018e492406780d52482415c14c91ff20ee1a1c0d6928b0672176420481c116e647ec08e920f9d9200d28fdc6870cd238bc2a08b6b23f64aa45b84339835a0ce410583cd1d7201fc304823a86730ce49c05077809e479c992806b009e479c06792412492415c14c82871f5247fc343859e9f53198c9074e658d6249ea47dc031023a23ea2ecc5d91cca41dc7d452958c4e167a83bc3e520ed4a4e3048a3ca5171974993859ea3130bc417387508837105c20d8415231149f65d58b0f04b22d4293dd38304752efe1509248841f1a343fc9269177e083c2f3505d8806303a124c4eb20b9068e0d1824903f949c62e18764a4bf11ec08f48138326204a910c0d301be118a8d5c3e307ae17928bfd1a723563afa897d185225e17848bf5061831a4182834c06500ce41a28f9c06b009a4ca28d9c70d22b141c60cb81429f230d448354dcb81f6118a47ac4ef06923e9c73a474f8e9e38a23e3c195085e48cc01893128eb710c476e47278a1e41c2388c66d0bf24962328c1f105b118ce33691f285af1d743b582d70ca246ca2efc5f91f211446176875a8a1b48843fc43db8a1611920a4c66b02a6177c6e587270e461bbc3fd871124224c1c3e3921526ca05240a5922d0a6619243258633073603b4288850d099e0b5c16d808f07b623d2929c01927d549462e1858ea49f0bbc75e52479ae217d46985243887e23ba265c50f0995489e0488236a10f050408f451b88164942265c15309ce132a262c2f1210d05a69138168883f022c262841f0a35489e17782f71511032e1ee8415019548863d18eaea43b13b43a8520f823e1642837c2ef09ae4bdc983864b20dd430613782368c6f40949de90608c5f18dc85e862f21dd18de31b862d2181) (ReplayFast.packedGroup 6 0x12ee16f82e31549108e2ff85f319ed10869ee882086ff119c69185450fe50dee05b84f90ff236c43e58de908ce193419f84130aba26ac1e181c11b9608fa1a7c5b90d560d241a686470c921f444a442578c12384209ec4ef0692095c32386490fa204f21a6cfa31c290d2e19f8ecb0a6505fe05b92e302fe0ec48ea43418c0217cc5ed432b89c62ae218dc153105e1d7c9ed426d98f216e463e425b9762056c54542018c1202dc11e41dd8dc617e4731863a838f30d42dc8c36834b138c74d418d93564b8c18380fb1e31052e33b868e82933e8c429413f8bf617fc68d40db9a0a4acc68e407b89ee4ed2036c25915f901269118532804f0004095931e8047079c96240018696000200bc32b0699005619580148003052c44180490002005c011831b027e430a011c00101b60c241914017918a052c441867700da04842e288a9261e469c254889f0d2222940118017026613ec3fc87a309d2120c233875d009200040d287d711162b144ee850b10fa009c98b406f8a162b12036c5c5118a4c3c4198049000201bc03688a90952227c49f831d062e052c44181490cb61a1424f828f1fae143c452807b109a048c8058fab202501ee0a58883118a069427d807b0d7615c42e541498296220c8d3867700da438c28584a508e605220c2c1d10c0e209a0acc5f9221d012698785c511522314024843700020e9c0c282bf110619dc254889f09d2454c285807a80931714024406b8c0a078a024d30f0952231498780490742000403582bf110619dc454889f00f6142c871407b9e86169c0ac406ba61e012419f88a9118a12a40a5889f110613a48d387f910021e8c376848902420a2c297850b00f50126462930f00d601241d741858296000406d80dd86120c7a024c14b0b5601b4024847301ba142c252868511060566458888b1d2e22fa0a5c001057e193a06ec883158a222a024c8a901ba036c2938f4300924d940a4c8a50fee46a444193a3027f0bdc44541258bfe4ec2082c6cd064d034638a828e80fb04bc6c18667232501ee0368968804f03740138609079901861718148809300040d2806f00da0afc46f933c807b0c6435d401382660a3a008c2e3221d00161c690e0800713dc6f3400190664c3c25680d10b1a1084987859b1152000421b83a70952000c09080050a661f046de87fb204e26da002c4e9113d000e0358005002214cc27489b70b0e000a008c7c10ff60dec9b2400580d6449c7994003a77a4092000c04901a24c3c2cd806b00023ccc79883a106f63cea000c0490b1a0d040b5801101ba0514001872f0baa4a3c03e86eb0072000481090e121b23f44811817721ce422476f8185020a0562000c001002201ec002803d0016407c143909e8017105c1bf40038b1a051498784a9009222a406880010022018409280130006067c0059021050e4282092c0d11152012498784a90b1a05140308001024a052c1439021203a105c1d0813f0b0e40920a5d30f2142105c09f909d0b0e0e84851413fa61e12a4210859b00221e7c12d89b6824b0344454888f00924c3c254858d028a0184210859b007a283c0e3860122f608044db80eb89d244b2030c421261e166c000888f21ae407c1d0828721ca427c0cf803d141e071c17286010b5e36ec4db4049911e03442c68421261e0004035833f075e16ac9b288030df6012479990e1028a259c80f86e90dd64a5c2ea8287213e067c50781dd1c8101262108001261e01ac19f83af0b564d9440086ed0e3222a42c6834102d6018479b814b020201240c1877f0f0647dc07590910f3a04fa075c7070249018601f832b111e1084987806b067e0ebc2d5936510061bec40086ed115203442c6801100c212a400585310a66063421186ab09d21edc188831510524e2c12780eb27d103462c6801100de01ac2e290ab1e56051480980d1215a09b4854803f0656002a136c06f00d63cac8558421261e000400883a1215e0a1c84d803d0f0a080400586eb0b5e004c84a40d180de01ac79590ab08424c3c2cd8011074e0e7c85790a9007e0cac13686eb0bae1a2c06e80d108c20f541a785af0dba27fa136c0d100de4c3c1cf90a9074e42bc0358f2b0682004406e8039151a3f0485284610e924b8c1364159897605622c6c06f00da41542cd88b100da416c2c6859b01ba01b43149062884323141a5c4b1261d0d06987859b002201bc0358023002e12c42548133109a1084501884b138e048c7809013203e161c8128705074e0e844fb9021203a0d041a5800a88434c3c25688a9109a13b444782e70952166c00880610cd6108436c86751da248543fc880110061c0c37686fb194248b42998311083203bc122818f190618d492b8f250f111b664228123136d108698784ad11522134276888f05ce008c00b84a902660044037806d00d6402c7809013203e1cd46de922d0a66108c076872b08421b645f78ed10cee0782395c2e70cea161c90a8ebd0ff21cac381917c8e6b4c3c254889e8e2b199c24c459b802222542cd84b11189167628580468b370004345859d00de166c2d1860d2359166e34580010b5622fc2cd82eb246e184445b47058b8e231236ec5b90b5a280a183c0b70c1208fa12dce7f2415095e2ff903280030c1c000825b10790006183825710964c3c00084ad11510006000864f80da01bc9dd88df034a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fdc8d48c7d0cee22ea01bc159031a1aa40d28b2b05c22d8417b82711d7604bc2dc9365246e24ac72187f90fee186428587cb0eba46a40e38d0908da1a644409193029a0ccc19f82dd0ac640e40d081fd0e0e1d1c01b8744838f4e8c2538d10834b346c63c82f7235a184468c418d82b230c44868c09038e155c33982e10a0a2ec40978471067e391c61941599f1206940c681591a3a349c61b8c7f1a0a19ec17b832b0df2096a195c823117d096e17b867b268a053412d84e91c26345212dc5f909ae46a445f415984a6096c0c6832b0ce64d943fc87f723520d3c0ac8c2b1a060bdc46b4159a6ca1fe40ac837b157e166c887437b85ee4d943fb91a90ff219cc2fc8e09221e2af21a7ccff1a362aec2ca910e82b330d40ac8a8a865731e46398c7d152617e4278934284b7094c12d81a509f606347c4832b0b1a0d3c61a867326ca0bdc3fc892b0eba142c9a2814d06fe11021a7c4fb26ca1fe43fb875d23520d3c1bd8c2a869f4d943fb91a90ff21d742fc934309f613a41a7837b85ee4d1490d814d0a1638321a7cc2f0d9a26ec619432b84b6069427d818d111e0cac61a936512561fe4285875d268a0534706432ba6ca390c75587f90fee200c3ae87570df619cc65f8c3327ea406c14b82590e35096e0c68c7918e631f41368c090cf617e434784e918ee0cac261888e831b063412d8c7f05c62b0212dc18d113e06342ab882f04b50d0617b8e431579096e63c8c7318fa2a4c1a782e926ca31c45dc87ff0c1231ec0eec61103b906360d2818d18fe094c1708bdf05be330c61b82f70cf6349c68e8d0509721aac35486cd22264acc6928de9103638220c6c253034a0d042c6818d1856340c17b8e431a0106369b287f90f9619cc17082df0d561aa4351834d031a0bdc495850b06f633045ee825b19f10dee17b892b0a161aa49b287f90d5637a417082df0d46390c65f904917b6096e0ad86090d9a0dea0c6c16b0d46306444d8bb104b61b340c68c328b1b346c61882f71c8634621a0cc7918e6302433b8c7d0d564d941a687f918e21f2c1a0858d18f608540c68bb88b1b1aa4261c6cd137631ea1a0c88f0657390c63d41a5834a0cac61b8c7f15820bdc17188a88657094c2c681a506563e241a08677114a09c4347936505ee1fe43ae93db112a17e468184c31a15229663c940118f916360d2858d113f09b48a182e3157d16360d285570b1a20be17b82e3246e2afc3088abc8b1b06942ab86770d1a1fe43d18c73152631d44178a3e8aaf30241718a8a834b094c7c488b1034a341468e8d27186e31fc686867b0bf209c423484e309ae11242a28d24834b22c40d244c3898624aa1a0cc351862227c45241a59f1222dc33b868d0682069417b86770d1a1fe43ae8f8927b6155c6818cfd158a12f474d455784e219dc34687f723523e2456284c31a16382468444c38d1a1fe43d1815109c6130c2ab9342834b31cc63e81a518e90d063fc876b0f4633fc68384e308d23abc0a893430b1a048419f817f068122de7c48c351862227c74d48b19162349c61b8c7f1a1a0bdc1708bdf118a22dc40d48c58cf622fe7048d24916f34142348d1d0d561aa43d1876b1bd23abc19f80db024205fa458d3650ff21fdc8d488b1117e22dc17b876b0f461aac3548c7318fa31d46f48fa308d23abc19f8c71024205fc5dc821518f522fe9b287f7235222c43fc88b70cee22fc5ab867726ca1fdc8d488c51a06235e7048d00918b3e249b287f90cee0b843d186ab0d5237a42348eaf067e1fcc09085450e1a1fe43b58bdb02ff141c0bf48bf98fa22ee7048c7a916f1dac3d186ab0d5230ac6048c2d113637a417084691d5e141c19f8bb1024205fa458cd1b18f230c433982f71c12346244acf071a0d0cae1958895156d22a67c48d051a3a349c61b8c7f1a1a2b0419585f91cf522962fc9342913f30ac2718c2c8b1b1fec3fc8f89027e13642c68cfd276233c244dcc2b186a0d3c614434186822f6468d489589e2139c67e488f90ee306443b82f718bd222e276868e91071eb4267485188d62092238c49901a211c423781cf039200d225dc8510976317a2cac59b0be23462211c5951d1904fe09f842319e90f860c080571c490f5e1f0888307ba0f5c7fa4883a2aa0f947fb43e19ff245841f0915690fb37e49ab817c904313946414197832e1292136c26d18fd10860c984211042100474f4853832605ea426cf23051d02fe07980be8003000476642ab80020aaa14cc00105310976000825c90970004832451b8002146a422c0011be520f60008d9a906f0004759483380023a1a418c0011de920b60008f20905300046be482780023b522c8c0010b21209600092ae9017000478d48078002282a402c0011ded1f46000894c8f2300043c847bd8002255a3ddc00113891ede0008c268f3f00046da479d8002226a3c4c00111751e1600093b28eff0004991475f80024d4a3a4c00121ed1cd6000936e8e5f000487a472b80024cda38ac0011e9d1c1e000931c8e0b000498644578002115a375c00126051ba600093148dbb000477146d980023712327c001123d18d60008c148baf00043dd45d5800247222e2c0012399038600080e088b3000422c4035800200d22d7c001234506367018873067e07040c645a785ce0c522cdc5f30bf2348a2c6c4e309de33ca298c2e11905) (ReplayFast.packedGroup 6 0x29742fb8a348c9f17c42fd8d4a815b02b46b184eb1a6102b62748d4080c302b4253806088a329dc2d98a7280c301844bf84ad015901863278061015a1a2c35884510b56152400387151129193e03080ad08a2193a4ccc4ef1a75193e03085ab0b1e001c2a49105120a1c541d2c205074a193c2df8afd16be07d4595464fa57a2c32228c5ab0c9e1d9422886268db72dec2d98b7e8c5f163c35c86b51f6e14fa1c0cb6509e629aa151c4ef14d102b603085ab015a25fc4cc8361127e07440ea8007039a16bc15182bf050e0e04000919309be1b6a151c0ad12fe01844cc8361127e075415191e701f2031c31190d10c5e162a4ccc9b113f602b44fb899893f701844d882a3026a02b452d897e936302b4151897f00c227ec1b292130192479c07b85ab12fe3d044fb89b11416280e30392fc854702b44bf84a9054524fe00385ab0af63a0447dc54b11f5146e303851a8547284415180ad12fe018451f893e933302b44cc806103a20afc4d8870b0bee280a49fc1d5039a09dc0038689127e0af252dc1d5039a09dc0038689057224fe0a089010d6224fa4ccc999174d28460568a11147f0bac4d84a1180c202b44bf89fb06ca0a8c90985ab1e8227dc5088a0b1361284613b85ab0c0e102c7ed8de3127e195c08782bc94172f8c3858a039d6e27fe17282e1165127ee03080ad12fe484c2d58f4113ee001c2bd857f1d02152c2a68607004e1b6a4d8d1ad0b1618444ccc5b317410a8e056924105451b6e5f189fa854702b44fb897f00c216ac3e982a31362266419f836506aa0afc36d840b03d51b6e2d5897f1e82001c5f18eb7105e0a3c3bf80270d6206e4233890b0db612024ccc0ad0b5625fc4cc83ae93f720bc75b4999815a4904056897f00c216ac1cf899893ef271c2d989e5972213a45bd49c7972a13a45bf49c5a3422c324dbcda50bee2ffa4ccc57b132715340f5497f92fe1a2c39b497f8b7e16dc5d144bd85c22bea056c061015a12f4327c5490d0e001c2d58df503ce01943278fb71ca10196032857a897b16ac0309105097924361eb8b52897b01842a4868b000e16ac13b8e89097205cc35886b30aee241425e939706ce24341e8826900f24d243aa48958a921a1c2bc8d3524261ac430292ef25fd11862a4836d112902b62d5806113261a2c4bf8eb9015a11824c9c42d0ec9263672f832692ff15242d5845b281e255e1b384b892172cbc1708b00908b18b442244bd80360db425e890a92a718b424c44bd8b564e5c00385770cc6197432b84bc871f03341c9838f12a63c224a6c5ab2209252609091ae9137226c03c493f800e16ac327879f0aed229645284e909d62d92452c8a516ed24962458668923f401c11d490da4264bac09485d49217001c2d5857f0af20db43cf49059d9e4d742bf49018baa152c38a48fb8a9a18b2470cbd105c231a23c7c2e70f1d237e2ff93be905f29fc41782e305d22eda46bc033003e075a466c4f31a5916762ce92ce918b11ac25248bf8d3210bc45448bb89f6057c50848b788e62412458c277057e484c61d82b4915311b427b9141022210aa452c4e909de2da244fc6a308da19a244dc0830ea922562d787b680cb01941d741f99f3a07e480a462d826218b2417c2e714fd1d5e27184e91939165633984e10a1e454a25ec84b0931018634593ef0d160184256825280c301842dc868b04a620bc03085b9172a1d5c003847d09d212f413b82bf24264bac49d8f230ce600c47738e511052142c2ca44bd80c216e42d587570d16094c344800724264bac25e880b024e1a8c9c8859f26422e2c0329339274a48cc38b482f89522dfa3abc0610b722d3c03085b90e8f3d3459d47458be62e9a392cb3b04b62c32030c68b04a612b4030462d825200d20e2c4f109c62b72030cb8f0d164fbc0e28061000e16ac343862d19d20afc90992eb0382048440584bd0b3e04ec9928724897b09dc00385ab0256202c25e86c383ce4e42316cf4d196105860b0925e838b01840038277038a18b45a482bf25d64f0c090880b0ce62de42748e89170a143c75787a30d8518b67a68b348aaf0bbc8d6404789c219cc28780470c5a454a265c299100901865c78a71099632c43a28bf91076155c27681c5000e484c39692eb0392048452d8dbf00c220046c086ed0d4613e414c852f100a142c97c474594e2132c65884ed0cd61d12265ca7109da19ac2658b350e8b49643fc8dbe8b2b0bac700458d85fe03822abccb11e9a33a2265c5f11735130e173910e897b209c847437f88ea20921bdca6709e62d4a1a7c6111d150d0621e89e485af0b8c17b93a30a1e054c16b881a8657073c01a42dd85c6132a136c6a309ea315a12dc2e1119907f605b850702f9063617b91a9260e486c285818d27b500de01b8b62838f1314288850b031b053434c415983ea3c4201bc253162a05645958037031a0bdc9b2892b0ff21fdc285875d2352129c9a28d13029a4e8c34c8d0a831b19dc0c685f90d1a1a3c3fc875d05ee24ac72193450a1612f40a686991a11069636791c4831b094c61882f726ca24ac3fc87f70a16129c3ae91a91a1e4d149d1814d0d32341a01bc037031a06941718abf15763c141a041a5834a00dc136815909764d9440086ed0ff249a45498c7d18f21aa42618c77245a143c28586c118ea22041d892cb18f50696136818d26ca)) (q (ReplayFast.packedGroup 6 0x19448583c7234e1fe43d1859d039a34d46a2828e8b3b011c03085ab13ed0f1e58882e115ed0ebe5598a6305d22be2032cc091d72152400385ab06c24e2449f86b50d7207342d780010c5a0a1c19e8065078e2634a0183ae897b011c03085ab0d160b1c0c28021136212f459444518a02290c088817c82ff1aac6e14047984e011c5ff804708a1042619f817e80df042454d82e718cd011e34593ef008e469c3fc8021017a1a1403086770b5619ac59d82e105c62c3453b84a916fe16740378b8a8b3b106c34287a31d5e11a409087f3051e15040e49204808f16e45c78021166a1a142dc806105c629c40238b8500df01bc5f743bfa6424ce48df43bda01219a2084c2df05c62aba010c0bd095a0082032c54924d61e1c03284310b4500862ce80bd077a16cc1df810900c219ac58e8b211d72008458b459d82120ef4228c5b900c22c7a084cc290b3a11441de85b9017a30ac09789a1171e13842758b8502122daa615cc2913420ef422885b9171e13b45384c29817a12cc2cec59d08a20ef42dc89a116f216e42748b8e8b3b11441de859d13413066308917e8b3b16e405e8b79173613c42778a7116d6114c308917f0b3a2d224d0c4510cee0ef42dc94091735114660c84509177034c45d4451817a114475c8c27114a02f41de85b3077e26824fbc1e916d911461de85b3017a0efc6138b910cee001c4fb8c8306c213b41bd8450877f17c45d08eb9077d26662718998982b35c45f589e919310ef605e84a907790dee097807d232607541bd4a118a3a2fba3a2ca07196e27ca1deca1100c2001c2d5868b077a2dfc9f78bff0cee309c5ca84e9234e30546418bf90e8a02dc6d8846708d2360434286a326c2106c33488251016073c1474c27895a02f260acbff0cee20ec4388b7097a308c471143bd8ce602f45e88eb9077a320c5b884ef16fd2f4636d8bff0cee0ef45e889f793ee320a5e8cbff0cee284405e8061000e16ac34583bd190613bc5b8835f281e3d04302865d0a96078c5e84a11983230541de80bd0ce628442288eb9157a320a508c673182a0ef450893d10db5284660a83bd017a3ae455e8eb6877b02f42d58c27077a28440e88f40984f3ae48828be2982b305460cc4a9017930563398a7716fe13c46418745173930260ea8e5a97872f0c56b84ef15952f0e27884f31a5d2af655e8bc2877f17c41df4bff80c22c92574cae915b213b46b14ae989d213c45744bc39a6213cc56c4ac9858e0612470c8e105ca0b7c5e14a9784e22a5a466cac9119a2b52009c0330062007c0eb801286c7204c0c98e0b05150d4e1b183530e0d2ff62778c1a97df22dc2398731237d2f7e144829102561c1a5eec027051d2f6e0138707051529a654484f1183909261248b6909da29a2564c4f109de2b2249ac28905163b9c49a484d84f221321c0d1c115cd0a8e1c084f105452db63428df495772dbc2798a74913b2aec44e8b76817b02f44bf4ac194e613cc5b6491f97422c845848b370e762d2a221c91f047102f6030868b0b56110c05e9105006d0e96767813a86f707342d740bd86f602f422180610d1600dc097854900c2001c23591931dca1c1454583a502e50dee2d580bd08860184345803713460dec2218bdb158219dc55f8c8297b72bf41748a669583110c5604bd98c121f0a410cccb104233825d8cbb1159a13945704bb189e6139c69d44438886129c05e49a38a9227ea221c5ab088644142df85ab088602f42a489fb17c601845928b9516e22c3459d84eb13452a961ad82790c59110e2df85bd173901c603884431f060e547c54a93a66a3dc41c9915a92931d5419246c58ce61b1205ec5ab154a441405e8b55017a16fc5bf40bd954a15245d880bd1526252459f8abf00c22f6457e8b1516a613bc71f4bd98d16018400385ab14b62f46163872a817b2ec4552854900c216ac5e88a93129207545ec850117b60a1c7678a43074a315c3028f4b264a02f25edc061000e16ac39592491b5d2f6658a867716be2bf45ac8b2b09d20b84a04494997622a9403085ab1a6a163c19f8605162a2d4c20d867709de485414789490ff12a4e0308bb1157e2bf458a8a670cee2a4a5e8c061176230d455286770a9216ac5ec86cd17ba2afc90a87f90f462f6c67c84ef17a12f6e302940f1c0a0cfc0a88d0a97b32f7455f8d1309d22f462988c7c976301842df8bb1169e2c345928ba70e762cea5dccbb905be0b945e34bb997aa0b846364bb18b7e2a945dc86cd161a2cec1708bb109de138c5b88b8b177f18147024bb180c216fc5528b250cee16ac5d88c82977316fc4e385ab154a16fc5d88061176f2c3459289a316752ec62f7919f0b1d2bae53b82e916192b3e6c98ce3189e2fd439d8caa957f2afc69185f717b92b060308b14957f17c42fe8bda957b13c42778acc957713c42748a6e95730ba41738afa956f0b840fa8def0c9a36ca16bcb93167229d416b8b8895670b8c1708a5e954b1a2c129473b83ea1cea549c2e927a12a362c885a0951716ac20d4a7f8c0e07442bf49258ada249252dc359281d28fe11e823901e602ea51ac1130265284632785b31389282e8fe85fb248d015602a8059030126de01a879f24d926c617282df15f1193e4d889b6877b193c2d983bd174d193e3278da50bea3532230c35b08c127ee1b3940e936317c42fe8bfc912b) (q (ReplayFast.packedGroup 6 0x4d943fc817f00221a2c1638a87189e0eb49a193650ff219ac4438b1f14c2151470c93d909ce070458b8b1b051230441b443ad9632130c53041b782fe004434582c7004219ac4848a89184a4d942f887f90f9606dc1448c41180e4d0c9ec85d91836307c608836914d106de0e081d110e630820bfc0110d160b1c01081b726ca1fe43d183ad04323a447bc8f7d0e56048419f835902fe1a9c2448a0a82ff3df419f93650ff205fc58b882109de390c1778c0c90431e8c3358489186613620bfc1d10ce6311461f817f10e10eb6010801126ca1fe493487cb0d160b1c58f85f30a8a386470181c1067e4bfc98085eb02422c6447a8b16836f004434582c7004224249b281b70ff230843d182191ef23df43958c1d02420cfc1ac8bfd091106de2a285f30d160b1c9b28e190ff207043e5926925fe4c047018121183a0cfc47a8c2c8023247c60c891f0be206dc1d680210cee1a343fc8821002219dc34687f90ff619ac4b9889314ca2bec55c8fa112ce139c302836703b62d140e686a3000618b447e906a92e719dc3468cb30ff1247e5a78821004219dc34688030df6245c586488f8a9205ca410c1b7075a1a2c163888f0d162082447c1d11ef22f147be48219d220d4e0e88f791efa2a9414442ed8512016c383835b0f7106de1768c1905da008433b868d0ff21d740db8b0d1dfa2cea0dbc2ed036e32fc1d680210cee1a3440186fb0ff21e8c3ae868b058e181c74881d11ef23df439582891fe2048419f83590cb632642448a1113310bb601083ad197e06dc17686770d1a2d3c3ff86e30da21a2c163889316862bec395801f095a49141a9868514222ca45a282e109c650221a9cb3f0ba22d2c7b985470c1e48fc32142ed875a008433b868d0ffe1b8c34582c705da3a447be872b06b20d54721861105ee223c1868c6085db1a2c1d681b7197e19dc1638cd712e607447be872b051205fc1ac865b18f6284441041b7997e0d4c1d68cc105da19dc34582c71362502426f88a518261cac1ac84b90a961a2c0db891f270a0ec447b42ed97720bb21a9ccbf075a008433b8cc106a6319a669cecf1cf24bfa0dbc5c316da27dc0db8ccd839a4afa633cb4716862bec59482e118cd330634582c71d223df43958355097132fe1d6868b058e086610c8ebb06b61caa008ca65165200445a1496794ca4f645a0444b869a287a1d6c68b00420b1c86785d30b960eb41d383a10b023cbc86590c5218e259c225877c99770b7c50c4cb38cd629945a38c7515f532c61ad8706873b4c04097839d043132768b28238991f13b49a14c8d85de3cf263ec5f10c2236a472191ed254218e2616c5eb18352f5669784eb1ac12f1e6168aec959f32bc1a68c8886970d2c65743538bee17c45ea42ed8cee0084567835318ce17dc1768bc6979b2f3466b8cd31df6318a63dc5f10bea332a5ddc2df05ca2eea5e5cbcb05c2318263cc60f1d151dfe74886070efd05fe1488f7d02420cfc0bf477f8af219943bf4c7783820cfc2f54a8185ce0b94540477fa4aa1dfa543c2e705be2a1a176c2ed1d7931d62fb940683b737542c281da941328245f18dd503b723ec0ed4845939220c44fa866513a5102e7488607272e102c2bf836d10891d2632f874886d3199c1b44c738d1600da416c02b10591b6640b86d88e0b1c141bdcebb06f52db62e18b6c80471544011419383264a1a1aec5f906b9304627c8c1098e300c48404a5b8d664d5240bc54b14b50476045811c849b19ac126446f88de205a636c6b1274d0cb62fc832c8f13199c3c449fd89e627f2634c6411ac9319e274868e927709dc49d48e78be2239a3a4c6630e91317e2fa8eb0905b00744164009849e0022052c189014931562fc9378907b3a4441e48319d2220c2395c72b17bd313e62a85f90be2314a2f5c2010bd64b8a5e2c05b0f712a7e5e282e905c22a7a5e2cbc505c62a0a617cc2f179a0b846314c2f85ca0b7c5de434b85be1aac3548021195230bc09e8de906963222620cc0705c62a22382cebb0e092f4e61b8bd305c231aa61bc2e505be2f12554cbcd05d22aa261acc3517a60ba45584c3585ca0b9c5414c2f992e0b7c66a4aa7985e31841718aa6986330c463582e3156130ce16f8c19181930c617382df153d30be17382df152930b60108acb069a2b5a615c01f016a016c7794c29a306463c1c68f98984f45cc7bf838d22dd22fe34286650b511b6e33382830db50cf6332865b0cce0cf49d285a8915322a41e680df1c1622fa60ad36503ba1ffa5ffc6690e9a123c9d549d793ae0862224c66b0a8a391c23f844896233054622473b97ea364c62789e919550d4e66b8c451ae22fac39d8c9880fb3aec03e83531b052ace3518e7308e62092557cd6109da2b5a54dc1c1050e436c2b149a18c2238f24c6c079129b2ebc252493f89c213b456e490b8cce1b6e40b83688b3b31042748c4c817b411c05e436984f218b41b4870689cb0bbc72144bd991e13846484381a506357a05ed1c31ac101960328adf09ca2b2a032c4e709e634e2023d1c1070213cc69f4021817a00840238065097a181c2d581d10af215fc332833f06c2378c090890b17fe167436d490b80c216cc5908b7b0b3b19dc0bf44bd808e2534032c02100ca49341708b3b00ca008492682e10b662cda032c0bd095a018405e8047151612f401086ab0b56) (ReplayFast.packedGroup 6 0x369c593907b052a4472314d3650ff21ffc3718628991f17cc2f88b9c8c5333ac3608638870b103c2148629070a43721edc03106e906fe0df82c50e7906fe16284b9100e140c09889c908d60a0c42382c5057e0c949c685d304a6098c3e1882523be4fb401b8c8f24ea06fc32b80710802084c4628a5f160a0f6c5874c8f8bde323c67cc40100e1055e5b48f9722ee4514826907902ae4462403c2c519f2211c25c8cff0dd7201c3754cff858a0afc01b845b0ba6094c67ed0ed16d32da421c843f16e12da65ca843b16d122b632d88bf115a231267cccf9108e0b1415f86b508b612e439e89c9026204dc41b8cbe99f30afc1928cf9249602ea67cc2c5097204c44e4846b0e7a0c941418847057e1d5441285d119da336e22d8cbe870b336c7c78f9b1e8a0e147a84c8f858a08241d7821314be2c146478b0e99ef484c18444218336108267ac57b1d0215342a5802687e7488422d8031078a0fcc9ba4cf39a4e33ec21e8d1499e31414283836e99df2afc528cb5315fa2d8c53384f3149f0ba49a14a4d94a2293421e8a4e99d733ac53b4ced9d0204c441b4ceb8cd62e2c2ec8b3a98c33c7414a8f5094b33ddc1c48f7a94af28ac7218a2c8667316404b83331869294e52b8a590876294a2b2cf1318c21592674c62300e21bcc39b91688acb159478a4c358e0e30d252bc439087e295a1abc49706ae39dc3164ce7872a00da671c503081d337e81690c499b70e641c690e499af07a47874cc1a46e2dca65fc071006d32ce2fe8ec699530b14365832691bb237450a4a3180b628d2009c28300b6004c1ba493180b60dd246ecb071616297c5188b0090c301640d886691096152c0eb45e9932e25f449888dd10c217a44c242d785ae2c8a64ec02117512a7e54f9342946729742fe8a3298e731cc18f4c7ba5460dd263bc4110f0d100e018801f0265015e4fa860700ae315a1dec12105060ef202bd3a700ae100c8d28c9d0fb931ce910830898d74f7418443b988b60ee41a94c69875e1a3a633cc4f225e0e341cd47918f220ccc0e6837484eb3d841c48f6280e301c413a4c61872e0e3483a4c5980b601741484c4f9f263d6c2f08f9a908f0afc4234c3f892a0a3a60cc391232d0e6e8c891870bc244c2068ce791d9e4d740684395983230fc1cd83951ed930fe7b9839722b12a4e5498c3e984318443f24987930e30847e68f7085db12541ab82ec988b39e47678290988318143e149b581aa26d261fcf7322ce0e448ae4c378cca153c2a88c358c5a0a2a619cb73076a2e32616c5b517492f563668bd4946313c409183471f4e28c2571c4f109c62b8a612c4391aa5308684183891ed90a9e99c82a6983f0a24145805923c530768af910d0b0e45a208acb4d022a2ea260dc05b11c600c40994115974e12ac08a4c19a2ce3dc41cc915698231b2c5ea4c0794ea0b8c59c4adf9efa12541b44115822a2df436582c515be2ff65ea8bc59efa0744573cbc505212b7e5af84af0d960b1482985ab17aa2e6c53485f9068e2b9c8898adf0ab52b9e22d836f22ae10fc21d8d3e95bf301c1718ae717fa2b7a603cca919462ff62878dc68ab719bc2638653068e156c3268dee97ab0c9c7ab8322822b0b1490992eb04ee1a0c49d82c323fe3c8c08a810f02760ae43348bb58b2e07aa5d9c45b21952c7e6ad84e715b12c5e35184fb20a12b9687485e121e5178e2f1868c94d729b42718a6a95ab1f2c9348e0324c24b2a0e2c1c51aae139c56a4a6f94de139c5c14ab99c6216443db4ab1a6fe08020d7c307124626ac38f81af1dd61e42557cc690d1d2a26308861b18b12a1e5d984e9176929a655784e909e22b9a505cbd509de13a469f49f7812a024474941518f961e8c2ad864d090d04267578151024204224ebc095012208f24ccc1d10c120a3c4cc8665279926660e88e91051e20cc3328e3a92e715147238c7710e5259e2fb9342923f170c4fb49098cca09ec13c857d06b20dac01a438187024a0c2718d768dd7447c068836d0dd523d66bb84e715c9224e0258811047d221e2758c8090e348b46e9917c907b07244194369907a3a440e888451bc6447c1b6870686a7205c2ea86d88697181409b93f085db0da4145418d83a20d84422401180222c8c0088a2b00220d2c0c68c351dde0bb20c6c0110696063401086770d1a200c37d900114e906361a580210cee1a343fc87a300221a2c1638ab1186231ac0c68cd509e2048c244833f1efa339c9618cec831b25b4345818d06a6339a0c6c0210cee1a343fb87f9156219ac67685f90bb2063466f43ad92160a2a1a5c01105da0d2c61b80210cee1a3440186fb16162e9c59c825927310d2e17680210cee1a3440186fb0ff21e8c3ae80110d160b1c1a586071d2208640e88f791efa1cac7f88121067e0d6464b8c8909de12221a5c01105da0d2c1d64821973617e45d343ad9b5a2ce21a5c01105da008433b868d0ff21f2c34582c70d5220841d68b9b00222df405b860905be1aac35488010dda1fe40108de91ba20cfc6398a3d06950eb634582c70022008433b868d0ff21f2c35488211736008400886770d1a0eb43fc4821804205fc5cd43ad96fa3e8c5b742ed80222d320dbc219073905fe4eb9300802305fc0088021036e004458941b7964a2bdc12c8da882ff1a2c163817f036e07447bc8f7d1d220bb20dbc021036e)))) (q (q (ReplayFast.packedGroup 6 0xc7442382c5057e045427f84a70a7e094c009882d09420a3c0f488f10441045639e81be82030fdc1fa40f587fa3fba052c07500020c7416280a500d6310425c40a580ea000418e82c5014a02fe8dc86090f8612e2052c05f017e040203ac05f014a03d408180751bc607443328fda80eb03d408180a500be000442382c5122a045414081d5039a15d42b6831b0fae4c6c26f8491240612e447e84f500ea059c39b838f14e616dc53c40758c6e285450f8a2f00ea284a08ac0f50206029402f8001063a211c16282bf0fea1bac147884d0972196c33281e90c5e15e431186b90a7e4744250922b13920882081c495275d03d6052805f14fe000402f80a501ea0734423828103aa0c6c16287f5070903d602f80a5058a34d405f8384814b000407a836f094e124422d831d0d760afc24a805f058a00dc08a8253046a040c31b880f094246ec83e8d9f03de029208ac0f506de0004248831d2581040e52990ec814b3c2c7cb8eff1e4e25e47c98103014903d602f80f502030b1415f8cbe81eb000407d843700be095416282bf061602fc4b1825308b610a421684a711fa17bc115803718ce2f0c08a93430ce618fc5e382e3197102fe3fa800080bf211c162805f050205b203ac603149d017e42382c501ea01d437580b9108e03d403a86eb051e000418e82c50972017c2b787d7017e03cc82e40bf858a000407a8075108e1bac1478279063a12e402f856f0fae14d49d3827b0cca196c333826b01a60a6c252405f8cca15f44fa805f0d7238943fa853f23a249bc3c4405f93ea02fc02f407581ea0b14141807501720b14000831d01ea0a0c03a93af0972174409b86851282152435c87f50cd2126c29f4075911e174202bc6850266209c08784a48003031400040099efe3d9c7858f511f2e3c746308f99048a03bc0c5810108320024985808f123a263c49340018002015c14382c500ea378405cc06b097101d605c82c5057e094c03a80371e7607be82290ec80eb01d419286cd058a000402b82871056017435a80b90502211c15f90fb07de07bc0e484a2844318dc5148a2d143228bc74b8a1683df12e41298ee703ae1a7442893310c46220416b8ae5216501d605c800100ae0a0442382c5057e0c6492481ef09fe078c8dc8253006e3b9c93380750a7e127c99887d100e101d6834852905d614dc1f888dd101a059c79d807521e242bc85f90e921164184121841e83df0afc02b8319017200041438281108e0b1441584b90922017423587c323be1a740eb83fd07ee094c77393310826214431180371e760b5c1cd839121d902e602b82bf01ea07540e881ef0d5e0c9448d924b01710826129826283df015c07a81cd03aa0a0442382088183030452c838d072e45c2060d16d1eea0e448b5400180ae000425386cd0502211c162832503de07540e681d10182246c18d856512fe08849339203070b01c41c2422180ae0a0400081ef03a20754060891b108e073418d856512fe0b1414386cd064a0afc92483850c46081417584a700e215d42b692030442315c40684df02ce27241c2862317c643a43148da7153e313c1cd85e1072244d24bfc0010d9a0c9415f8c6a929330b45d54629870a18a44bf838f14f118a68748629145a28bc7558a288c5343b431483dd198118a67ce93bd1f5915964238057050207bc0ea81cd03a2030448d8209863608220a2c1450ac907be07a82c50002094c0f74001858a000425c431b8a920dfa000c46b0002015c14082c50c5207540e880c11236223c4a485750ada19a418d83849293015c31481d103aa0304140891b111e11ac0008287058a126435b832505d6116c03886f3235a2d8a48dc6af1291201e95280a88c53000416282bf04a6116c67e80368947082c11d416d81ea07540e685690945000616284b900ae03d40ea85730ad207341438281108e0b1400086b302e617420a2c14505f103d616285d2819b03344bc838d02da03d2251c5d106ff394c1bf8034870b2d8c4bf8cee8637128c15f805712de0a1c248803d08b60c6c22d8b6902ae0e4c870431b96d23cda104c2c50ba105160a280f483db0e5c1c8913e81eb40741c6901e8153173c66d405781ea1b341c2805700d618140ed8bbf0cbe195432e8661109a15f4147836b0266043c4a6820b0ea5015e1c280f5058a0afc31481ed094e0a3c740884d0cc2196c332827b00ae245410484a70d9a0c9417592671026384c18d82130152246c0108807145d07b61c2862901ea0afc253884d275e15fc69a857b0bde181c0f686630cae152c25393af0d9a0c949c682c5094a14dc28e9387267201c452889c9858a32744bf8c33210a2e9246eca57145d201e0a281f88c530e1416280f50ba21524253884d057e1b3419281e9265a3c3218dca1516062c0452f8af7075e0c6c57c438581ea1b3416282bf0ba6094c131838503c646e4253884d006e082425388dd0426101467c41ef894e07ba1c2c0f5094e0b1414ac5d304a607be1b7870d21b903d6162880701ea076c25c40f5900e211c16280f5037f0a3c36d84b881eb0b1425c82c50e7a06fc35789c902620a0c4238851058a174c15f803700e207bc15f82c5037e00dc35b86af139204c4141884710a2094c2e983190d6a201c9108143070a03d42318c271d8a03d4231842d086e00dc12985d323a630a416b8c8f0c52) (ReplayFast.packedGroup 6 0xae2009c00100aa1b2c00984ab17f9004e000805500261a0448840138002015434088670d9612ac00985c118221824889812d05160a2478b8f23039e03d41bf80570a9e47bc05c8ca8825b015434086671db609ec3338681077e22fa02ac055097103d6048812d1ced015602a921302ae074412985d30392004c30481c10d1209dc975800108d6140c7468357273e30dc3118f591f2a128467180f5110208b4175816718ce35e40b0416796562d8c5338b5905ba2d5a0b0cc07174e2e6c9e38ba882af015439692eb2426004c3448277097211ac09481b110c216140eb412d812e033c06c895d0811045613b8934820315cc2e740b9a5e228dc20440a5a32230647cd40558972004c00088e5075a0004009805511ca174409483530002004c02a803704a60bb42e8807b99be3dca02ac50308d61a1402a81b100f6174c20d828b02e604c461b81d70c1239da03dcde1050a223a02ac28903b602e2009c0010026484c975872d04ee1a2402a84ab058628d460f82b90b2e490202ac4b908b6004c05292eb0ba2015413b8e8d24261a2413b800101ea0d8c03d8b5716c22d4c5ac8be516bd03d692082b4814b004c9758001097209dc764845b1d1a223c61b85d3115201544c28997133625f45f2898a80eb116c3868b6925b9004e009800100ea32a4924868110ce12ac6088bc50466073c1b785cd1c22142423980a5094a1494054c3091e8d02967368c1f067a1c1a03ac00100261a0443386cb0956116c14887b915ce007c02980750b9a3df44da83cd130e243203ac2890cca12ac4268cd7051209ec3338681077d017e11384a480ab040c038403b86de32fa009c4b90002004c02a88e505221744145827b00be01d401b401380aa174401d8001025202940c28e6b00260a145528cec802717440c28e6b00260a22052c055020602a202ac001220e0294145841b05160a4423585d30ae6126400186b700aa0c8a052c0010076116c0988129014a0a14428888f24a602fe2e98ce6814b000414480a50173174c20d40a58512199434291070b522b7c0d5862680eb116c549403b807612e202ac27b20e222b201dc00100764c1418f403b88b6000401d829100aa074401b8b6921950156000828b04f60a4404d80550ba2201c02fc5d5272e1ae488f405580020a2c20d829108d6174c2b984990d6e0c9a01dc0010076015404d403b80760a1413c80010c5a017c2e88129092a33b4054405f8cca196c235841b092a04dc9c28ac70f0e0a9c4098698807704a40988001051200ec0e8805510a212540544055812a033c91c84428077000414481290262026c42880138ba2116c40385d506b633a2004c6b30caa197c29b9273094a203c0be4001818a000416282bf00aa002436684a703c601ac8dc85d3006e004c3fa92cf093e01c4202805f0075004e02a800900d6078c00084a700260ff420292cf0076127c02fc2831e2d004e16280550002002403585d303c60afc0098a43080232fa009c00100aa00240f193e10d9a1084162806b0ba60afc0938cbf0a6e10041f8931724623a7a004c05500020b1400489570171002602a80010a0e0b1400487d70026101439e803a8013000402a8507108e0b1403a84b90e7a0454235812d0db6387c773807f0f7606cc998931b001210140c040098002015470f82c50a0e094c2e982bf007a00ec01b83ff17f207bc0044013802612e202ac001108e017c18e80a500aa03d490180bf0a0241443fa92cf0936127c290851d02c24d1a05fc00100be0c740528055017e03d638285750fc5015616288470002017c05282bf02ae1fd407a92cf0a02496c24d849f0a420584521817b1c4a01540804161824e04ac141879f0cd1055e0e8893d0efd03d61628001014a02e61bd84b8814b017c00080a519e20dbc3eb812f07c1029602f800100ea496c0528a43046a4992052c2c50002017c03a85d324b60afc0958e25014a099401b80710a02117c21493dd126e345a052c60b24b501d60008013017d017e00082bf014a017c05c85010d9a4f8492d9051084215d403a810102f501d62538d5527c2480c280812b05061d7c3ee880d093e01d496740b980be02940008847058a0afc05c8281050e07540e681d10ae615d42b6837f12de12e498d8505272e00f401a8161030239a406a86251dba03d450e87370c6d03d607a802117522e946198fca81eb116c0ab40b9814a000416287050971017e0528001057e02e407a85010d9a4f8492d817b20a2214c080828100be15ac967849b093e19a2080c28f0cb6284408d40f5800202941bd80bf858a12e205cc001014a0dec42382c5024e04ac1438283106e1e7c418857d0ba21ae441284b90172126c96740b980024f84141812702560b142e88ab300e90296052836f094e33fa052c2c50002004c14a4075824e04ac43e405f850e4fe4521401388d64232000c2c5057e000418e83170026197c32a86a30d6601e402f8075014a2ebc1f783670a7e12e2052c6b30cba195435885770afa4bc492484112682392203ac0790d460b2c01b807527ee2ebc21881f280eb0edc1d9838b0ba6098a02fceed00620f42009c001058a01d405280f50202004c90380b8802701d4000831d058a02fc052805f108e0b1415f801305020a1c02e8ee703ae31ec42881b30dc24c6c1104013800201d405280f500be)) (q (ReplayFast.packedGroup 6 0x451a288c36324261a2c97f45098e16180c59682ef168114062e8857a89832ffc97f44a380f24d6c9b544758c2218546c8922d15dd0d8e345802108ea076c00880011d7219cc1f8865d00d61a343fc866b075e22741b19343138a193c2fe8e9715ed026e04d801088eb00441e68474893f30243588a35051d126e1d7802117c64d0a24bc2f71d1d1246259824888eb2f8c3398021054631a2232c8950be228ca22fc7cf09aa1c7a22bcbf509d22faa228cb0509d22c02221cafb0bee2d32216c74d07c110a66478820880302540038091080110863038f23083f082c51f441b8c0a1524518857c880b025404880cf21811006109905e87e318141f8857884770324063823a83474bb40d140a194f22dcc0508b0e87eb28b421e8a1e87e70b9c90e43f19c8a174205cc0b91d7a2d0a1f0c1b10fd909e613c8ccc87af20f401a43b3896600020a5cd2b17c60ecc01083d716122c84170814a87af0f5c57b8b0116062c2c13884690dc90f5e33a85308767008459c8b37165a2ccc598854707650c6e5808b6506362dfa1e6c4a900010efe16f8510876b32ac2328aa08767183c1da843d11cd0eb60e8818d0ba2102a1cec43f00910e6e2e19104872f170c20d438f9d5215240cb889e870b07d43a1436d96162e4ca038a7486c72be45998b3918ea298a1abc021159e325a1a9cb3b16662ce459b8c7916590cf61638bc4864f17fc698431f93a60a240e48c3486370b84875431994d6139c2788b74862f24fc47a43098262214217cc68517dd0a6e2dd855a84eb0a6c55a82e318dd06fe2fe81be83db3d940f6827485db347c2f98e1a85bb3b5c20742d784aa3d7207ac0cf0101036e07a80da858719b43b342a79d221e7a14dc2e705be2a8a141c28317fd0a665298a4c852b0d6c316426580a604ca0ecd2f503b21302118c061268508ae3fb91a904ca1fdc8d487ff0dc608b4278823104550a46321923511ed08c627292db15dd08ae1158231153a185489e426b91b6101a132c23509e22bcc5508c8d15e108d60ab8557193108ce5e68cd4845b055c89e822d177908c663184f1152108b696d8be6845729f42788bbc844f10dc56a4221963e13c42718ae0843313a4653420989de32420f9d2891af6138c6b1400585f2475c1cb800483df349467d83b51a19078e16f84d909ba1db437c8ff0837f0b943f541ab816e0d449494173892a306a0b6c17302d9065e1b68cb08317176c14c844082f73cb485c838d216d02a679780a9218905ce17082e518dd05b65e482df17ad059e8bc917507263e020abcd6f1ad904b65dd8bca81f7503411c40f581ea03ec6b5411595c635742738ada820b4bcc17782f1181903ee1a183471a9103d61a283471a6503ce47f81f512a103468cc8cf281732a0455440a9871a431a03ac66d1e69017e35b817c801330146d58cbd1b2e317442b8d748003000400486cd188a021415f80d301ee3b0a009c6611d9e39e414740098026002201dd37f046d004e15f8001010a034c07b8ec300020b1435b80d10971002662280018002004c00492130e5a00ec74e85010d9a04146e682ff00be1ac49af80f317a2038422b851f259d017e6e682ff020a484c92d823300e900ee0049213002600049e1803b09720b0c9758ca90d461a2413b872d00be07442e081ab24820ad404182ff265618d43c3405f8d66017c10681c904621cbc1688a5b076e1acc32e83b3270a069c1f983ce80bf1a8c0d588d725ca020a01dc00925d6048490981c10d12004c00093c304ee1cb401d81d10f66017c04b80cf01b24b8c4b1898712fa26444c1883f132d017e0048277002600049e19213007607440b08ec90b9a0b0c25c403b80260024975812700024f0c909803b120239ac65484b8807700243969213007600ac0eb403b80121cb413b86890026000497581272426218403f866326360ae2004c0130002017c0828dcd00760c2429092cf0012020a01dc01300be129c0008dcd0d9a12bc280925b084201d48dc90510ba631ac01d40759d3a04146e6826b01f603cc9678a4308a2126c24f8cf7050a218202fc00100ea1984144805f03a203d202fc001002601d4330828b025e12e4096828924921734351865d0caa197c7869321265e017a03ac013000203d403a821903a23a442e282910512196c05c84b880eb000408a801301ea1b2c0ad845b09560dbc054815700ea04b20abc09701220f5c4be407586de01d2054c013022a03d4000812d02c200cc018801f08ea17342c88cd70d0232a47a380a904ca175c0cb4115806e04542e9815682c32f7c0e481cf17b5055e0008c731525045607a8013000212e4282812f26c64c0207ac0f50002304207ac013000203d410c84b881eb045400080f4825b1a044334115802600041ce40f5982212e205ccf470ef612940cd80a88027031400986cd00020c9c05c80130d9a000419182ff094e1a2413b872d25d6484c49d8a35183e00a415c92410a923c0c08a851f0f0902e600986cd000212bc07a80b9237207442e98253094e0dbc8d940f58172000414880130d9a03d48288bc5092e211207ac01300020a2432d86cd052202e48dc8665095e174c12984a7146246ca05cc00117aa004e000813b0025015e35986a30d6201e49fb8c7680ab174c10440138002015434084ab10ce004c975872d04ee3c8c51a8c1f176a) (q (ReplayFast.packedGroup 6 0x1840e18149108509262869364820f0d242434065877a01940e180611682493c596406580ca09242054065877a0a8c20082770bfe01849b287f90ffe49a4371810700ca0fc42a283371761041e27985ff020e12cc1a28a6685470a8c1de440b88020ef2151c2a3080317fc11843f1a0e60192083c10700c241cc0308aef26ca1a1c3fc8fa5113d0f1e2dc8b70877b070c0084151824205420c5c4fb03150ed613b8a8a8467154411943ad83a21dfa1cbc1d110890e3e0e8840a86e319bc55b420f8bee083a139c5fb04e50d5e2f889ba86a713c4737434d89ce220a19cc17d030204449ab422b967226ec59d41c380420004115802d038601f4153833926ca1fe43e58e030a8a20ec3fb91a90ffe1b8c9348673114a4d0c1a68f111c120cdc1648b2c867308ac0e182a7000201f409e41c3805a08ac000830b054e12a441d936510021c643fb91a90ffe1b8c3fc92690f9619cc19c8ac326860d4c2a28e0310e638249318f11066e070c1648c81152a3f645204353958619cc1ab8ec7178d04f65c98b6f027a2df219cd3650ff21f2c3358abd06720d4c4358cb9280a32621a9caf3280a2b621a6c67306990d3e018812710650d365bf834d16e10cf63398ca519322a847268a4886732b3492c8c8a866f184419c422b8042484c0168b6b054e4d9440086ed0fee46a43ff86e3005a0cdc41d8b35067a2e7421e89c1069e476c285822b05f2366219ecc4d1b16351c6c6422b9b16314c657822b1afd0cde016883b066e00b459a433790d629c218dc61506190a9e256800084fb0d242b1427b82823d62128c04715964964644423583ce0af2119c27d1f6508b69a8807884570bdc9d1410d8b8634d205dc0f7047d028e303823e813714ac31c406b84a219c2016c02d1d22014c3bf814b13ea01ac1d0800080d700b400882770fa6014c92a8e91029627d43458a010efe1c14035809b0b861a1c6aa87dd0ebe01e4175829d2361026e016805300221f4c748814b13ea1ccc3bf406b84ee4954748814b13ea280428380b7060e0fc452d817d0f9e09bc402871f01a613f2029c0210d1600b404d88450c0e27d433186570a921994147854d0cba028c9d380531062108403592130ce6485440086ed021e02ec28584a48177162423a83b5158a2a2462d40a38c0e07ac147833d0842028c15e810f0266014c9d340b990324ddc705409b805a026c000818d109a181c1b2835f041603ea04dc68b005a4bfc02d809b0cca195c2a482a70a9a0eb4087801103d6108415e80a38f26082c13781b481371a2c01692ff1d223f6c04d85c31cf2028c0ed819706b6123c45480111b3e38bc03c80830f2602ec3aa40a3a5fe39e419e884d275e1a1c20d8c6d1bee082c04181b4813700b47ed868b07421742016c02d0e0a008404d8549045609dc90987d30d0e0a3c051857d0bde1ac430293650ff21e8c05c810d077902e65be8b7f16863a8458040a3867e00b41158277051e049c090809b242609a492a87050042155405c84671c5e1ac435192511cf2128c1d5833126a20eec3af83d505a2067405140b9890a30bc05c422b813600b438280210022000492883970d720a3c0908127072e30249b287f90eba1e8c1b18eaf156608ca04dc68b045600b43828021013609dc909828f024208b4283860507e24e7c0a5422d845a04345f193650ffe1b8c3fc92690f46122424193430c9a2f4c09688e106e22ee2086d36909de2dbc5a084e516e1026e016868b0136052c1f8810c829719942a5854d17b9043601687050042043413d865b17c64d943fc87ff0eba1b8c0a588bb028628444b488a506a64d0c2858ac5078d052e1b18be30022000411984e3095a052c5db410d804200b4008828f0242000438284ad0ce61a343fc875d06c61ffc37192690f462f8c452810d06a62edc9a1848305c2193457f8b0906e22c2a119cb1b17122c0c4f48b30845b4d943fb91a90ffe1b8c3fc9269046608b411a422b84560d7c19f802d063609dc14781210e0a00849b287f90f4612b4086422b8636484c134802d04ee0a3c093868b0ba208ac01687050d16174418d8277051e008473c826327560cdc936436396322c0459789e916f90c6e016809b002200041b283550e0e0a3c3828021000219cc34687f90f4604841af833f021a00041aa835f06ca389a086c8a509122dec18d8b2e817312145a18b01125e2dfc93c8620805b04342a483630d0e00b413b80b9093e494205cc02d06c6484c010868b01720d2c1c740b986c600b4010833f08020d8c909810d0d0e00b401080b926ca1fe43d185110242106c24486a30631110e5158a15145228b477d8a188803484c1c7c82f054614249a1410d805a0d8c9098021021908ae20086d8821b20bc33593650ff21fdc8d4810d09b208ac5a1910f14c904364e284430c9e4b6c2f88b3881732d0c49780b8805b0d8c13b810d005a1a1c2a4857d0d621232016c10d0d160d8c0168a092426076c010882f09224d0a016c277051e04c409481db24264914280854b0a9a1e7c8fa80cf013e3aa401685e9111a129c22e82ef018104361b1836126ba076c90982770d1604343438549071e367c25184c0821b0d840864509905e110c2848ebc821b00849b287f723521fe49348363242620bc0ed868b04d228242e8862326862b0455d85470c36393c2f390ff021a) (ReplayFast.packedGroup 6 0x9143718599031e18e486390a7083203bc0064039801e2d8c01090ce801f12bc5ac803914ce13b400790cf1132395450e86810956219c5aa8b3f0246164480c8f23080606144718b5b218a15641f9856f05d620a201fc4ab16a900e6257800f20a61b2c204859107aa083470f80b71cf23f1c79780390e39003e2578b590956000459f800f0242489418188772185003e34d8001167e16c472b8e55203239e4797800f218a0dbc60d815b0b21003e5aa850116ae13a45ad88970e1a00fc8898afd0c020b943bb8975013a063c179800e8b6317042d34591967e16445b045a796ba2d8430a862321a110265ac840916c116461348afd04b242d22bcc001167d10265a9845b087a432a078c0f901e210221c9d0d707263cc22baced71f0915be5338b1523122cfa295ce7901920214295828f01a613ec970456596c22cfc3a78b5c8ab71b248dc43db80360f6a2abced7079514fe50984f1144114d62d88809174514c630291b68a5703240c040699bc6074433289f480c7018c0348f6e8a4b018491b40f381e628320ffc64903fd14868f38135247a0ad213dd22500b2073413d87148a3f1704350451d8f9e248a28cca2d142a096450d451783a21f4a217c42f0a4d144605a93a68a1b1ba401a825d13be0cb213dc6630cba152c34486e904f600d2070ce9501c24a42284c50f24323aba12bc6a309f2095a280cdeb242e3aba1d3c689074d0cb613f832c89cb1a0c36486a0863716d418d44cba3b614ac72e44c18d1a1ffc3718290893f151c6d9449d86ce0d2a248c5070c0a4d7a128c251066112364e285fd0be22c2a1b5c35906d61ba2242d3ef0b9649f41348474861304a418444758c46369c8a3442194f20b8c59e441b8cda237a205cd9709d235d2200cd7309d236521f8cb9709d22e021e3c3c716ee138c5c143c789c24a7a1e1ce6113e2239a070c0b101c10ef65a184e9168d0aa624e82a8874f09fc9cd436d86a24b8a14dc5f905350d8e27c887086a7185471b40d181a2365c6128d26868b06ec07d426b8a0609ac6714149a452052219ec90f1af1005e3bc8016866f1a8c265432d88ee421a16bc66102b50a8e92082b884b7027c2cb86f6842b13bc66841a1812a489a0b2c13d002100e69be80388293333c2708cd0827b00841538001095205240e181c126ca1fe43e58873027905260238149016e141c0008e1f02fa203c10a86af0342059486742158c12141c7038214845702dc30480010d9a46e452d8a3c842b056c8e3932b00f21f1c25241498aaa011c00082150d9a114c5fc92cf0a1624ac023850704560bdc5928149164502be22a80ae842b000425493650ff21d7410a8b110e7613a439242158aaa2fe49b287f90eba0f54000838706160d8c3fc82a305ae096c10a8b3885af13a427182d717250a8e3fb91a90ffe1b8c585887f10f631f2113c6111c123084113881a829318449b28e4305d60522128d1f1075508861e1840883bb4c843de93a50e3d068630485070fae0a1c183416587420e9c4d541498ff21f2c701833f0ffe1b8c93492cb0c7218ec1d8843704aa1f64203410b81c21b7490f40478022008400084a9008e042c0a493650ffe18240ee816526ca1fe42f9866d03422ba492c8b3a834309b4110925906790596023810b02924d943ff860903ba29da0a4c047021629d40a48001095229a49b287f916721c445d34149800218249b287f90ce61b348dc826d02ca12cc0a48153148e393464b41499b0e328c6ac84f10e21042e9b287f723521fe402383d50cda15545fc814900020e1c12882a303422c34308810b0bb23c7c5e0410b9c964d943ff86e30c2218e420c86730fee46a4704818f24c6091407787f924d232dc723866d05ae0cb4276810b24b2233c9f441a1a6ca1fe43e582a310e615141288001029215545fc87f723521ffc37192690ce619b419b85d90a2e2c343088e4b24c644cc31c851901de233c0d08964866f011c29483870aaa2fe41ea8b0d05af19cc72393650ffe1b8c3fc92690c22392c9318639065a03bc20c86fd0ed10a8e5858251800205242aa8bf926ca1fe43e5866d05d2501c88782a30a8a21cc1288b7f09662e52151d3650ff215545fc866d06da05242aa8bf9000212cc9b287f905d2443c5be42518ce618441074149a6ca1fe43ae8a63029229d44f48a6082932a0c53d8d47150901de53784ed21f1011e03b83c700ca070402386a90aaa01dc0a4866d0ce64d948de87f90a8a0942023c55500ca07040a482a3008e4f12151c5551075011e03281c11c3a011a03bc021002200042548065038217fc9b287f90f96158c1a4867300ee151456b886b192d05260a483c700220004259814900ca070441d8673237a19342a28d2f15960d4c52a4149802200840a48677000217fc03281c100ee1a342a287f90f96158c1a482a3278a12cc56b82e3192d0a8e2598bc28293000403281c10bfe19cc9b280770ff215143e5856309660d246214065805a01945b582d7029200b403281c30546008403793428293019401688cd05ae00840a4934305ce29c216bc1c3002209dc010814900ca00b435485ef0d4e17d45f08aed26ca0a3c3fc880302421c0c37d85a705ae05d2151c4a71a7905260e1802d169201960a4806503862a9a0a4c1c3077a01840328149186219cc7238345095212ea0a4c065077a))))) (q (q (q (ReplayFast.packedGroup 6 0x34c06380c90962047c6d380ff01e2465a07fcda701fe2dca08fc5770d6a1ac44808ec30021038e004804f23ce033c3cf81190aee12a435a86b10a3608142d88be3026a2db406a862501f2038c06980c7019212c41c388b3174a0084256806b0baa24041948143002219cc9b2906906160c9434787f705d646a436286e7084e418408f91211fd244d43188247043e098208fc241084a439208cc009009e479c06783550ba900261d18008822f037485340f1a236161c8c640dd8de2307205ec6150c222e82004c13500120e9c5b6804f0962479c06380d31efa3b8406e80111b4e49f489d4009806204d45b6804f09621ff425484ad0192479c063806b01aa02f42508141021e045c08c8de302f239640788625001102f625684a9026a2db4258804f23ce035431280bd00d6031c06487fd03a20a1c15f924b064a087438080098936369c00480a11e5102f60278477006200a409a82c7050e1a24374811f26f60af2022cd870a1e364a00bc183008a0f9400b40ad8cda17e426b40838a8a02dc4e68437078501ae03580bd0d4e1aac4e38083077a02b412c82ef03ea18442d3864b1f69055633e82f10c2a3ed205ec8a503e602f426f83c71ce6227415f8277244a202c74440bd82aa04f405e81d303ba16720e9c1d303e502f60aa813d03e602f40e9ceb9000102f605e861103a507ce0aa81f30106271c74b89e483e708a40aa806100d61a9c04189c713ca19d434687f90ffe1fdc93486e323523bec2658b9283bb01ac0ee82f702aa1b1440d80bd0eba27a20aac5c507e1038630886a70d560b5477c86f90c8e208c70440bd9b1613a46b340ad972613a45be4083966613a4597406b913a01ac45280ad08a209bc304808301c226e41c08061017903864528ec509be22740358451114a020c15f8e730c1207f4070815f0f09020e056806b0d56055409e84090cf6100404182f703e605349a286f91046382420541f3913a22940fe845082ab01ac44e88a508a209bc05686ab04f2167401086730d1a1fe43ae815503bb08646494155a68a05340fe409b8d4e184404d91ec815b02b42284149858a21e400040ad914a01ac12b83c680d708540358243029205543fb91a90412350c0ee8a0b0ce60bbc70480ac82ab4d946a14149842a01ac304889d044e085403581550662052205ec1f3182a02f20aac21500d60b440aa83318d4618240d2889c85a3085403586ab113a090c9b282ef0ff2200c3ae86fb03fa0c3c12a814d0ca2248a166c609034909e66b584e91b1d090e44e80211a861824113c9b90d460692041cc9b09d232b2035c215044e01ac5e782ef04862a1c29280830c22115a121c2930021089e5f684e917ed085622883c7113a229402b8215044e13a45bc422780ae2e3a10ac243113a229426f8e73042a1a9c35286ab138e465411384e9166609c433d8b930a8a184470485a7103607c43e587f3040211fc2b04227913a229426f8e73042a46544e38243016e4d8430486a70d562cbc33d827103122df430882270b4e16ac2d681f113ca080433f81cf24922a32121c89d114a137c739821504532c642748b1c842b02dc9b086a30d063d5413b82c103921f440b083c525c508266628215199107760ee820919090776274888683a735a42748d8c8397151435386ab1c7a192c77c418983ba0c1c946892282ab1d5c25e414b8cc219541608f550a4204ea041cbf309d22fa2035cbbd09d22f02033c2550369010e32e804303a23f6a021c14b0086072c105404382964e0c02b89df13a21a8c330865d0caa197c1ea8607041a122c1af835911260b34198837700ce055411f82d10106010c1f78ddb0e260f3c1ec818900d505569c1837700ce025435183d5041a0eec05883ff045201e41e483cf07561054077824303a60f642eb83b707a60cbc0aa81891cf9074e31890b11da62e2a0a5c65d1c761a8c02b860703a208f471681b5077620440414057816e09bc70f81fd0222052c0ad8b1709224d5c93f80df00ae082c28e414b84f2052c3578e1f03fa044404980b708be074c1ac873925c63b5c774811a88bf387c0fe811104de0c1c2f4830703fa052c357826f08be4dfa0a5ce1f03fa044404985e70db21a4c0a545e9a72a48c22f3c2791c3e07f40888093016e074c1ac873925c63ba491842799c3e07f4088809304de02dc100892303a64e5439c923084df0eb4137814b0b8e0002137c097019e036474e871f25c60d7c231414b816e181c0e889991402280c100814b0afa04ac1af8359000200d43e7826f04f223ac39a8e3488e3141409784708bc33a9c9fd45db89c23fb22ecd28d24250efe0a683be8b8b12c4000448b8afa1ac4334437589160dd22dbc4ed0a6516c63cf940e8b4f0b5437c8823239e3be22ccc0010d9d147e33f851e8b23074401645898382070a2b7c0211c3108d62f8802124c503d633386590469006600c80f48ab3330c1778c7e83a7074c0e580348a570004163441996a20bbc59e440d848623b210ec0c9064a1ad471941df833e08740ef43999d9e14aa1c9c091012e10321c5c39307160e647994409988e13a462842f38be619b43199281098e0cfc0e086d30bd509161cd8000831f070497f41858cde40aa01cc36106f5003e1818078801b169c5af80390b56003c5b1858116c217c49b2861124c61ffc8688589246e) (ReplayFast.packedGroup 6 0x2d3c00084a916fe1a2c4618277057e1a2490992eb00c21cb4090812704922e2c35184731d12240441281b10b96188c7ca8ba7041621020eec6051211005e1c4801683b30cd41ba41d3870e14d2083c4ef020d04e62dc8138838f00a41a7418585ca06120dfc5510d8506162fe822281d701743c8405380a628b201fc03f095e2eaa01fca2d054e2d3c01f8b2500c22cec16f924e81cb00fc516406d896e0002029cbab14ee014c5bf81231b7e1fe43e5806d173a011c0308ba7085221cc26181c124262d3a029cbab00a62e7402381bd0ff21f2c030867314ee2e9c21488730382484c2538b4f0f1e2e52029cbab1b7e16445868053039a07543358a7711861fe43fd80e516e218141b3818504d60f148cf8cea80db29dc278859100422bac2468aae807f01b45ca803f16fe2cec07582df038e143c5c540eb85e219ec26286ab1c0101b61858293095e00445d5403f85e219ec337847d118222f45ca806b1c02142c2878b8b08e600fc0368a7702460fcc1739001279601243b6877307c61c0c376836316e101b627d8e0d077e2cea01fc2f10cf6380428a85130f421eac3d191a90df61efc75f8313122e14cc1238d9c801b074c25781d3001a12ac0368001167e21dc5ad8b610bf200fc03581dd0ea1003613b81d3058203ac0068ecf027607040368b5b16c21a0c0ec8b5d113249740958127157204845fd8b55095e11cc5ac850116ad03ae5b081d31eaa06fc5a980eb00da2d6c2fc8b150cf6000459f8877007e2d7c3088e8f03bb0b7c59541bf837e2bf4036800d03a63d5458a867b00022cfc43b8b5b040207c44d08b5e837f074c7aa8b1500022cfc17282590bba2d7a075c1d309de13ac5aa84b516b101b60008b3f03a606fc7aa8b61162a03ac5ae81dd15fa01b40aac2e502a907760e9800d037e3d5458a8b6109562d540008b3f007e015c3038b5309de17ec0f18b2a837f074c00684ab00022cfc01f81d115fa07740f985ab0ae217045b0806d04d23a94974806b0de606fa0f9c899039a00340ea81dd17b6000459f81d115fa0b940e984ab16aa00fc40b8b5309de180c26e86fb00da18720eec1d115fa074c25582c1095e01ac5b08001167e00fc43b80e6807f074c337803e801b077458a800d1eaa074a0eec1d3007e000459f8a6703ba2d64276866f2312000459f82f10526299c17381d316c215942fc80eb16b5077625781d2801b00340ee859b16b507760e88abe801b074c01f8001167e299c261876d03a6400458a82c10019074e0008b63167e3d3459541cb8be625ca075c5490b82072c9ea8fdb157e18145b08afd16a612bc2558b5916aa10f4075857883972c5433d8b61039600040e88b3f00da2bf41789358839718445af41bd80c24d92051c7a30ed6028a0c3c2f701c106161b385030b5e254a0c1c4a70d9d05e6304830704ca08fa036cb6100da2cfa0b7c623090a369c23a820d21fe3e6c88e840d05fa283a06dc36f01b6369c8c240e585d203920a6c5c12209051e160868304ee4d7409d8c590f65047e1ae87cb0fce1f248d485f90c2a38a43f48e5d10920bec31d41198c2a16cc8f54117a1ca43741c68f3a821b1514161410980c2059207fc02d03a2119207ccd2519f607bc82540f780024bfa078c54b0af903962798603097d020e30885070c12020a070c1f501c206f2071c5f10c22051a06ec1f503950366331856d0931028e2348108814319d42f1859280c702f42c5405189fe37b2027ce73066d00260278b6d009a002409d827b009e2db445a90a701ba03640278b6d0c55013e0268009070e06b40278581123e0a4c0318051012602540488097000e3fec7b9912922c6457484c80e527be10743c192d323ee3b6483682ad229e061c4a74051809e152402681ad123e002409d8714809f4904026cf41005a12c46a8804d17522eac5b98b0f00a22e942548b81009e30cc4d786d3167a0b840c2404f9e8200b425880a10afe1ae42548b810af6198c5d5804d009e4f4c0a68cf5005a2dcc277866f161e29e41748e831d021b54090816e814312c47a0802d17522eac0288ba50c1e151c0268b0f16e6013c19f836506c20d545c0866f0142028c53c8bab13fa0ec44068341172d028e239802d175231c427d879f27a61cd40a68b27152e2cf2050cb7309de0cfc5d48bab0c1e151c5c680a3186611a462f8099014226bc0a687db0f4a121c090817880a312c47a0802d17522dcc5d5804f0d0a043472d92510a922db41aa86b100a211cc5c68be5095a2e5a028c7b71db501362588f41005a3bc47ed8607067e0d941b083550a922e940268051075a03ea051cd5117522eac5b98c330c1e0de42f24051813235440f88ba917562dcc5c089f909de1f7c36b83eb07da0ec4619843d101a2e5a026c6071fb615240168ba51de23544051823d04aa07c45d48bab16e627e430792690fce18f421e8e27172d00262588009005a0134027c0950122013c303823c809f001c04880951cd6084c47f404d8746013c00484b10af60434331865d0cca195c2a6805125fe0b1c026873f136e05049f6879305790146004857f0d6a014439f8e8080a3034c07b8cf70649013e004804f074615ec0868992809f002401684b116da013c8f38051009a3a02027cba501aa189408b400981c6002402791e7019e1e7c08c85b1026a2db406a862501f2)) (q (ReplayFast.packedGroup 6 0x12c05d8080813b0e54006406f803603f404e806f065a1a2423b89df04fe1e2c14740fd828201bc196868908ee129407e84ad013a12a40a784b113be18242688206813b01bc04e801b005e00a4018820f0a1902760378031003600a4017809c81fb01bc975409d8ada1432037c10309521a2423b8141094a12b410a84b124260e84026814f00d6142c090802f067e082c07e806f0d5217bc0ba8255013a4a120bac1b517f103f608184a9095a11dc01781410d1212941d08215009a082c25892130a16048419f80fd0a4e01bc2f78bf9281608e204ed3a70132027424487ab0f461bec37787bf062a05d42978aac813b1aa40358b770a5e136c3e08cd90ff606f2037c24d00d601bc6ff809d16ed01be13a806f108601847cf40fd820612a42568477005e050434484a507420e7c1d18215022201340a792130a4613e4738879d07f20fdc07e93a704d1085608184a9095a12c414383a1067e048400490cf00d601841768b3d170237fc1718a788207006c014802f043205cc0818215050e0e9210cc031043204a449842198036491423b827f0d1208641d3813b1ebe111a10cc029006200bc316920324260b0400d9245022211dc0a086890e7a384c4a682190086128a10cc5310a72394210ac36b0ada097204ac0070122025404982d30c262352109c007012e025404982d30b06458a108d31b1bb9083e2b3804c820f39d43268106841315cc4d2420587fa116a07cc55901f107ce75191ca82ff3aec23841518cda1dd20a4c5c7075903fe1d5804304d1038e2778dfc81b317fc3e584ef0692054481c4073839208fa036c1d11ea900e601c8a2701fe00fc039806d01b228bc0f980e3058a1b2c0a48289145628a416b821481c703fc06c8a2f03e63d5450b806d02fe00fc0398039144e17e4071866d143628ac2a282f309ba285437c8efd143107ce036817f0072289c07181c1250228aa06cc06d040a00fa036c17f00da289407f80730a0e00e4513803f0bf220d403584e1025e288c485828f051611b454d84ab0ca628bc3ff80d882ff00fc01c8a270b7228bc06ec5bb043901b601f8039144e05fc104803f02fe01b450d80730072289c07f8a1914564adc04182ef142a0374108417f8072289c515854500e600fc2fc80ff145e16e495b8673010615bc1078a1480e700fc50f817f1456084c51281f3096a038c01c8a270bf219b425f870f14423684039421381c600e4513803f143e13ac0bf84ab144212c410941f383e605fe01c8a27007e17e407f80e30cda28bc2dc93650ff21fec3e5841b09b24ec451284df09de288c510812f08da05fc1d98a9b25fd07ce27784b5144103fe01f81f30b8a03fa10ad1b5142903fe01f8039144e17e450980e301fe2884887876d14364cfc50c41f38072289c2fc80ff0a7e038c0f98a2e84270a6c00642098b7601ca102c039144e17e407181f38b724d0a07fca1301c600e451384a9001a03fc2de8673007e17e444584a7144903fe51784a90002286c5098039144e00fc2fc800d0cda490c25a8a2481c7038c07f84a9144103fe0f9820501fe28ba102c0390212289a0f9c039144e03fc5178673089607cc50a82e1143107ce07f8a2f0c1200e4513803f182a28aa07fc4b101c500e607f803901c700041044073896e003201cc039094e07cc51080e3143e13bc01f8073145e19bc2c880ff0a3200340108dfc83e7000407fc4ad0071038e5158073145e008401c80e3007e4adc9a18235235a14fc12a82eb00ae4f8428c40e381fe28ba039c4af007300e40f980730b8e081450980e3007e289400685c10b562884337806b043e10fc1a98a2881c70b9c0714205807e289401c80730b8e003421f85c1145207cc2d5806b1456190c30785470fde239c37683b10a5a142c98b850f144501ce51582130432015c50a803f040a18140f98a210cde01ac01c8a1905c2131c369844300e60cfc10a4219807e086410fc5f114550866509803f03e628843378039144a086450d9243043b12c40064219a09e00e2109ca25007e07cc510866f0072287c1fa85fb0426284c477904f1435084e01f8a1f0bf607cc510806b007212c400683430426181c5158a151432085695b83708427287c0f98a21007212c40068a25106a37643938a2309f6084c2858731082627ac33292550f3d084e51281f3144200fc50f800d0e4e288c27d845b07ea24141e7866f007209cc70882099976286a102c5fb0bfa287c02b8a1483e712ac01c40e38b8a286a06cd21526ca19dc0308a16807328bc6df87f901c62894517866b005a164401c81f3142500e60db8505025e0dec01c8399050203641b3845b053214ac1e78e8c83e7285463a8a2a81c728bc512806b01c6287c01f83f50bf619cc2ca83831d6e454c5118a290a161a8c2a484730b224cf417c83ae81c718145178a25007e038c0068eb906be28a401081f281c716fc21f80e3145507ce339881d0a1e288c27c84c1145503961c58116807f00fc5a7805301ca2c9201fc03f0b8a2eaa029c03f175612ac01f8bab0582489401f8bab0d060b0413b88c309622d8473c813b00a60a240f1c27b0a921c52029ce7902763c5c054403f8d16014c3a38b4f03c62c9409e8b9d1b7e1fdc8d4803f171611cc0f9403f807e2e549d182f7167507ce01681d11b7e1fe43ae8b0d09f6277459d41e38e8e) (q (ReplayFast.packedGroup 6 0x37943ae876d267d021e043808f0112023405d892d129606143a591a90c3e424c4a240bb810e022c04682e105b21d743b687610da602ea05fc089011a281c0c2896a8177023c046831112e2373c4b540878176021c06b80bf019e05dc92e40bf81ae02fc06740d785e24e4a067c90705de240a05fc089011a0b047f040bb810e00bc9a740b98c2a00fa043c02f24ea022c046907e805f02fc017808f01123f3a017c087005e037c21883050172035a017c02f010e02fc05d9103019e248c9ca80e8819f023404491031be2033a074d2310062044470f83ca81af02fc881937b017e00bc06b40bb810e376c05d8305017302e401780bf011602247de80e91f7d02ee0438ee8805f02fc0458089005e06547d7402f810e02fc2178681011e02246fd811d2462046c269802f0cd2149c044808f011a3f942198f87017622ca074c6c11f71035e044808d1fd63f9c3608fe2817728ec0f58fdc810f02ec05f81fd010e1a8c0c4936102b6057c18280d709aa0f140b08695156206c419540d7811e02247fe90030d821af4074861101ae25c2074c08b011a2514984896a81af0bbc4a540d592b6379449c40cd89562dda05fc0b70177033405f84b10175033e0c8868112d212942ab80df09f90336045808f011a257c4f189e71b9e1f8437c8de5166502fe05f843909d6022c0478089011a03344b88a07129617d46f283e90dae1d8a066c08b011e02240468db90f2a4c1c01b80c1928a37944b540bf8116023c0468955135a269c6e787e10df2379449940bb931225ec4ca803716c102e677483c0814f0e3400640a593be274204ec5c5118d010674c8dce806f023c044808d1b7237246e74029805200c418f8ee6804b09dc10882a9054500668cd871b052d005e16f8b2e8017002c1e680168017005c300868b0016006403081bd0ff21f2c282812f25fe07042b1833f004900660058017041a1a2c16381b68017002c532800b1e9a298a00bc06b0c0208342aa816500c21a2400c921325d61cb445881c1187604840eb82eb0366005c81482e126ca38643fc864d0f46120c8d88c94803305944ff801780c201ac3009342801705ac023860100160ba403081c1268613b49098b47037a200c37d88d1007d002e0b5804700c20ba430093c509da4d943fc87cb10e62e4a001c015058e000c00c84a9094e3f1c00e820d08b6432c86381a702e64312001c0150952129c163901900323f1c863800321920cbc020820d08b6432c07483dd014e1bd4969800b188a4762001c0150952000c1638019218e3f1c23e8d9f218a005c93590ca80070b1c001878d0665006600e86ad0952005400c8da3006e125405f4037802a0b1a00cc015058e007425480150d5a0064054803680331ab48f28c0f01a6050c00c401d8a0a007470b40758f0a01ca00ec12f0952000400a84a90a0a12ac163880f0302012c00ccfb100710056254801901fa12ac00a86e10b9e433a00ac46b0d1209dc07e8015003212ac00e842d1d1a0f840d88f950a820704767828708de000c37085cf01ca43a45ad813f1c3207ba00ec6e10b9e3b3c1314019802a073c13b801d0d1200645ec80750172050415e86090a060e9c01e80a480eb007400c86090a0611ac13b8e310d1200540d8885123ea033c1c9896313ed00662358277003a38c43448015036203f425584a706e601d424c8129109647d4067845d1096006414385d3013901d62358277003a38c405c80150d1201d4094884b050e035c0008305056901d600e868904ee13dc28284df08d638c407e8373094e02e47468541002a06c40e08001248a02ec06a885123ea024c0678007013e117403a80cd0182217c177885a80eb2d6c09f84bb00e903563448141065a064c15e40bb8122401c40291f91ca102e6235868901fa005400e82771c623a342cb80b90a0613dc05d84ab0b2e04d414582a104a6030e31b8038817706c402c8287186a000404f8212817309dc00e8e8d0b2e005423580010172126418482870122025c754809f102a084a05cc01d002a11ac07e9059000209dc718837323be02962558182803b005407e84ab08d61acc767813b014a00741438498814b005423586b31d9e04ec0528287053a4fdc24c40a58cba1a24040c6270b510076351865d0d120354061813b003a0a74150898c803b174c2d24015895209dc14780fd095609dc344846b002a1ac43048e8d003a06e404085c90aa61d34253845b1cf20292040c001002a09dc35884050611007600a86090d6203f413b846b003a38c480884a708b602042d19325275a0296038800c810303f425585d2803b03f413b80150d623a3434484ab0c121b842e486b9052604bc0008e790c4601940b780b9174a369c3e793b5014a03e200ac27713a6275c344846b0176005400e81b90c59007600e868904ee0af405d8e8d27722314249819b007a0c1200ac27701763a3400e8081092a03f425586890a9e231408187a90dc2173c87990a321ba42bc08b801521c9040e05d82771d1a153c01981ea8177020407e84ab00a9007624a80fd0956040c0bf80bb0d461acc0a7801d1856107a0a7c65d010204ec13182a127221b8205dc17f094e12ac344846b017616645ec40bb8176107a081c4ab026d03f613b8de304ee03f4746860703a2275c47d40fd8952197471c9245018902ee00e83448103) (ReplayFast.packedGroup 6 0x428b826926ba029409d8007017e02ec89c927d005a15b43448024817f0b042728a930772043c92e40a58ba215cc7aa4081a5360a3a003c0bf0582001c2e88007018202fc160827700021a1c06192ff01024ff40f3859700b609dc00085d3080a0aac0528113136d020616080010d0e0a742e9922f0a920202061c00104d2030c05f80c1000e033c09382771b06016c34385ab05824d7400080df0e9a3c5c717802d119205b401381e501ea1834175927d007e2d446018c2281bf09dc32f825101be4ff2067c05b0d0e0b049ae8001019e03a460d93af026600b42a4811324fa03fa074c05b0d0e09dc094848f01be0af404f82511571037e343827703ce080c2cb875f0ea619a2067c00104d1001e060935d04ee033c343800704c61d34147805b092a092a06bc74d0002441497f8f17202218b430489d6800f033c06080bf0582000400380d7220a4bfc0b982c100024bfc02d9105037e1a1c13b8d83038e202c3d9836f0ebe4e4403c929d02f1035e03080cf0d0e030405f82c126ba0004061825304d249f42c785490756181414140cf818209dc61f80c1017e0b049ae8277105a1a2405d8263019e03560f582bc819f20b413b8001013e0a3c1608689097209dc02d8827094a14e478b853125dd030e12f80c18d1202fc160935d04ee030408080c30ada035414e80cf0186000406a809f0e910356060827724820af2067c06d0cd1030e06080bf05820a1c06140cd83b21e2a061c6e102024d7406140c180ba02fc160935d04ee030406680550f65033606080bf002a017416081d70ba606fa065c05d000200ac92981d70c1227da060c0bf04ee15b42b993910b3e0a74060889f13461d6c03c8924818315b42b9859f282202fc2b6857327220a742cf81cd04ee03043e880eb00f1030605f856d0ae64e4414e8031018201e4218934c818315b438a40bf84ee000405f8687202e0adc04f828903ce1a1c9ae813b04ee25dc06081e307b5030613b8461005102fe13b828904ee490434482b8817701844a440ad86fe15240eb40a58c0e010c116409d8a3e1ad49ea408f96ce0d245ba408da4ee2c0a045c9d30b5d021e017811e80db195432e8263220200842d08da707b100de2fb8f48805f01b401780870616004401b802f010e0c2c008808b011a06f43fc875d019d01b601780870616004403689ed037a1fe438480bf0b2223ca036c02f010e0c2c008806d005e021c1858011037a1fe43ae80ca811317c426c4087805e021c90a8673005d021e44887f924d2021c3a2894b005e1fe40478709011202342c89213038223e417082250bee281a047c02f0b221d744a5809d011e232a04ec08b011a0b8416d82711241023e045808d1891021e3fc9269011e02346e788b880db00bc047808d1c1e06f201bc1bd196a32da017c09d112200dc01788c700da12bc474406d806e00bc036808b011a328439193071bca234a017c06d05ce231c0458089005e32840b888ab09e202b2017c6d50ee600bc442900100d900be03682e7006e231c017809d011602240468683007e09640c2826903f61dc418782eb058209dc84b8819056d01b6017884e806f01b401b88c7010e029406689cb013a257c173808b011e0224234834c815b12d445040a5810e00dc045808f011a02b43f087df0df21b7c05d80a50182139c61e80d505ce276469085f113e50356463809d09562562060c037013a022c04680d4814b00dc04388c70d9202b43f086ef005e029404e80c112b6035c298899e818300dc04388c7015a1f7c36f80bb0c3e0274045808f09ce30f42678645096a25644e182e70be2135a056c8c7006e022c047808d015a02ec6e789db096a30f44e140bb8116023c4ea8c3d094e26f2056c08f011a484405d80ad1b9e1d12056c037013a25ac4ea89ed05ce139c0568a0681771ed437c809d0116023406088c7011e02342f680de810f00bc047808d010e1ec4369886f1b9e21d2043c8c7006e00bc432808b011e30f4255886280db00dc017809d0116023c043885d10ca133405d87b110aa1b4c463802f00da21a465b886e810f00dc04e808b011e021c173895b099a1ec4369896b118e0274047808d196e17b44b080df829a22ca043c4ed006e0274045808f0112021c4ad87ad0999021e2768037118e022c047808d19421c8c36a92110ee61334043806d139e34844ea4087810e0c42020c66d1c4100de01b8a07006e027402080cb811602344a58de512e1010601b808f011a1d843698cb70bda22cc463814d13e500de017808f011a00dc065886f008203e2065c08b011e023427680cb19421ca439186d3260e373c067cde51289032e04e88c7011e0234496896b05c6032c69082f7019e01b44b04037811e023406f8dcf0fc21bbc37c80e901f2035c01b40f9805e0274045808d10b2379442e40e981d2231c01780a5013a25542ad895e81d3023c0468dcf0fc21be4463802f014a022c6f28b330ab624ca06fc09d118e00bc052808b011a21bc4a2896b13c637943b086bf096e265406f855b134d037e047808909e64b4206bc08b01120b9c2798170806f0274017885d09e617d446380a5011e02240468dcf006e1f7c4af86d70d9213d46db83eb20a210ec4c0402f918e0274257802e81770bc4045808f099a1ebc9d1408785e2244a017c02f0116023404388d911a6)))) (q (q (ReplayFast.packedGroup 6 0x4840c74011971a011c2c88b8500a22e245c68037002206f43fc87cb004221cc0e08e03001e016c03e808e80a32e343398037008e00440de87f924d21f2c010800f03962e22023cb8d007e00dc01080291b522e22021c2f5062500de01b8043171a04f401281bd0ff21f2c030804680872e3401b813d037a1fe43e580610086011e90981c110e6361a021cb8d006e04f42aa800f114e2e1c02392eb1016010a023cb8d006e003c5c4813d037a1fe43e5806110e6020c2c440438d0e1cb490988b100fe0bac8d84037970a2cc40238b8d00424d943fc92690eba010c5f88d8703ea27a40008037189601446c24047971a00840238b89171a00849b287f723521ffc371804317062c0c04d809e80a30afc00340478d9a0d5c5c440438b222e32007c0c10962011c5c684ab00020014006800f14da2e145a28b7506322c6c01c834702461dbc8004029811a2e2a007c0a903a2181c7488043071e06341b4839703b600a400280010262065c14a848f063e0f4407d852b001e1a5c0dd4043807e02a40e8804701420264021839b1e8216ac2e381151aba2e946d38d890cde02242f8849f0fce07c4033863a808702a40e88e91013207741448005008605342954043815202640218607017601440358001000a00340508b4516362e0c178839c8177000400285d11591026605480bb017e00340028001018602f404c8b74818716ac2da9105170d026633780a109b2206c05480c1029a026469b8c391092331a04cc66f08760d0c07189e104aa026450140c1808e2e3205fc04709622e3205ec5f10bf634e2054c047171a12c405440bb907234a42798ad08153028403bc001000a00fc58d8b45011a17745c4404780ee011c050803f160617f475b407780ee0c64052c4b300b5011e02380a9017617e40de88030df6329499f80a48153011c050823101520c6425980048177011c00280a90b22028405d82310966071205dc591193e011c0de88030df602ea023c591008d02a62c880a9008f011c5c240a98b2219ac0de87f910061bec0548c9f15ba0c5c92c80bba67e025466e40a9815206f440186fb267e2cc2054c0610ce6028405282311556484c0e0833c814b17e404a8ce0814329b41718b30813f00841708966812b484c0e889ef25d61cb404a8005095204ca04ad21303a217140e482bf25d61cb42f78277021e176411d813b05da018412e920d2772165c867408b89520012040c19f0faa1fc203cc22b016e1824229871f1816502c0d7407185be10d2036c4fb0c1202dc1e28351081d01a600982ca80bb09649d0405b8002001400840558e9a0b72017c1a310d9009630a85ad0a8617e414981bd0142207408c90290a4a1ffc20686d10dc64c6454c91db082e03bc012402986b603c2013c5fb190500960178a44801300bc37f40078b860022002c00d000e009416080050052016c02e828700d223f429e8027017601549ee85d100021f3c29d853704ee188c036905100e201949b287ff0dc61a242ba93171a2e08bc633803f17420c6c5b740718c46174425380da80db182c016927d08e901562f78001086e14c48dc848526ca1ffc371803f017a18e2013c02500ba00140348537050e0b040038027089e0154038862700da168a038c6872529009e014802500ba001403488fd00021f3c143805b0582001c01385d3005a181c93e817a804f01a4014805d0d0e0094143800511fa009c9a0859e804f00043e785510a9e152430581a10416009c6d1823680d3009402e828700b60b0400380710002174c09b802d0c0e49f413481ec80bb016c0148005004a001c13b80010102017447e80710f2e01a42a4826903da146498d814480bb0204012805d00b60b04003808b0ba6001c002805b0102009434480710a6e4d0403c408b8ae201c49a087648103001c01282c1000a1a2402e805b005209dc0008081039a1744038853711fa39442b589012636027c06a4081804a016c00382c10b9e039203cc5a30b3e01b61508f0280bb009416080f680b70094160800119a500a600980c4800b0094160800704ee00a41478e7901ca001422d80558696174a014cecf050e20ac22d8004804b001c0548ecf0fa5001e003827700024d7401286870052152402a82c1053e0a846fa806d0ae638bc3a6802d00b62ffc2478a3100ae232401392750465016e01480250d0e001c000935d00aa0a841be8df480ab15243438277027638bc91282770e9a145c2478a310fa61cac2b9809f26ce0252014c0250d0e4d74003827700020154014805d02760a3402d810f1e2e123c334825b1571017602e805480db19749fb8ad300f100a6014805d8582174a014c05d0d0e4d7413b813b0e9a0824211802903ca032c01a4055804a001c13b935d037e01b434380550e9a022c150939111c6020406b80151349020633182770101022e471828a80db12ac0a3402584ee01b41478277004a17349ae81d304c6001c05282a5134a032c05f81c9011610b205fc05d0b9a4d740e9826301990296912806d804a17349ae81d304c6001c13b80a5056201b2052c0250b9a4d740e98263000e09dc00080a5053e1e4c91782af1526118c2538f16814b09dc15d8007004a17349ae81d304c609dc152806d8e9a238a012d35d014a001c05f8025054201b414f827700024c6c2b6802d0c46369c20c8166804b) (q (ReplayFast.packedGroup 6 0x1fe433987f7235249a400f84490066332c70482cf1e2100ce18081bc802f06f43fc87a30f9601843458107006e01fa005c01f002206f43fc87cb00c2002c90981c100fe4bac090800903921cb413b80610aaa20ec0de87f90f9607042ae85410f46353c4d480251a961a1c1558eaf001d0046008801f16c90046019801f008609dc0048e2b002206f43fc87cb00c2005c03b921303820724439855d0a8226fc12e4017802e2d0a021c27700660024715801f002206f43fc92690f961fec030866b024a106c26c800f16ee0a9c6388b7d1c0621cc1ef81c118ca4b2c20281f102ae08cc19b4033803e00440de87f90f9601843358065038221cc0198bc309b100ce00f806500c206f43fc87cb038221cc3558052803f0594021805b09520024030808900de007c20192eb037a1fe43e5926904ee0d4403687fb0c1200cc2298f91001e011453a40338012059403081bd0ff21f2c934827700b612a4021835100da0224037801f08064bac335806b00cd007e1a886090a0e02dc97180af0f024a6419d801f006609dc09d825c80df00cc25482770c120a3c20180b7274d01b62f9854510e6070414785eb0805010e0b2805b095200240de87f924d21f2c03080430be615147018873067e07042f5884d041618249d392130f9a06d2022c4e70ce601147268b7c808b292c0368a5c80871a2c004816500c206f43fc805b011201cc25488030df618243358045008609b461880670d4e29d4887807880cf30c440186fb0ff61fe42aa84bf02a2478499f8cb88087016c022845309fe0024254868b02ca0184044807300d2019c05a80350c12010c20391ef1ca1010e02d804300110116004805b09521a2c0b28061011201cc03380b500861a2c004805b02ca0184044807300ce0024058805b095218243458045222613e43679213057e4bc474a810a808b01ac0de88010dda01143fc40678012016c254868b02ca01840de87f9011201cc03488010dda18249d3807b147a01ac03384f9008b01bc61881511b260114297406f801e01ac0de87f900de4baa033c609147a3bcc208911300ce115436782bf0b1a20a203dc009038206f440186fb0ff21e8c3e58061067e157c2b1864d0d4e02542408079992e4cfc66a4073870e09dc149860907aa08342aa816b0a0e02dc0b08e2b057e01ec22991e900f21a8c9b083d7006a0a1c0ce8073040248049ca938f270605f427e90670b96428c04b808127ce1e64055407b857e09dc71580b7011e01ec1664097a00a3e5c9f3891881033ffc77f8fdf049e03b4040408f816e141c0e4872e8113016c2548009037a1fe43e580610c12024c048809713ae1f140e0889b10e6251c7a6896d25d63ab402f91c480df04843d18eaf00a7325c56b87111ae1010e037813307ad00be27080a2801706f43fc87cb00c200ba004c009027a06f43fc87cb00c2002c017c04310e5002e02985f90016002409e81bd0ff21f2c03082930aaa1a2c909872d057e070461d81d70d3a28142b190a7033a06cc01791290b9602243a0938b011e1834786408f837a1ffc37181390efa4492044c1bd0ff21f2c502829303c1014e0058009027a06f43fc87cb00c2010c4398c0080870704909402b8826003a005c00b001204f40de87f72352155402d92130e5a010c77381d705d60bfc01584591bae0afc96784b31275010e3669213057e09dc1908c3b1dce0acc9f28f8c8013026404d810902ca06f43ff86e3001244f401f400982ca06f440186fb0ffe1b8c04c800b0a52023c1ea805b070e042404d808900a600fc8ce82590c32185c904844500861e6c4448008813702640b281bd0ff249a45a6803f02b22ca204ccafb01122be4084924e811f059405281bd10061bec3fc810904ee023c5a180d91681023e084803f011e234457f408f81b22c044978bac80a706f440186fb05de2eb4029408d895a016a044c165011223840128bb88113021c617882f02ca06f43fc827700c2036409685070ce61e8c3e586ab01120a3c6e08121024e1a44241800f08ce1a8c9ce8804811307044398bd2810f12a402d407f8bfe09f203ec591161101de03b81a900f71acc35893a724fe05f203bc0c5018e1acc35186af064a032419c40758d9e2f62036c66d0bbd01a60e4884c80a302dc000860900da22dc762936100a1019e226822080a301d401a402980f6003200ec4f9001d00462fc8326801f003c5a280290001003e00e8b8500520044007814d16060b9403b402989620042007c067163601441858b87007e212430a881f0dc6003c01481551605003e008800f00ae0eb40a48b670b560c34006406780220156258800480a32e1400ecb89001e0044033868304ee00747aa81cf02962fec160805524ba04845ba8b67038220fa00ec01d1636003c008855506161a0c5fd8f5524ba0b04095814b00a209a4014878b00fe12bc88a806b05d607cc1728b0280ab141c30480b700aa304c0b040679636007600e866d007e2c0c5988b8904e2061a00ec03f003a17e4178867b0cda2e243088e8f05be2cc200ec0110956137c00e801105e20a4c185806b0d922d9c25b830300d2477a00ec011003a13bc2558b74803b228c01f85ff07aa003c106867b003a023c0338087166219b416f84d909ae18cc3ac93070031019e00880dd007d014630085f917e1011e2da800c806f) (ReplayFast.packedGroup 6 0x44017801d004a19ec006800903a20914153804d00f201142d58615087a1f9417b8032801b0064000800d003e00440178349007e014c21e800f0072122402e804f0f4e1e8c03d80510d7e1efc03e83e713820ec4015400f803e00440178349007e10f43f48079003a0094029803305ee00e434280250cf6048c02885db007a01ec03e850b001d007600f8011005e006490981d100124bac09081c1107e0052008c099004e0ec40118069006e007402180570122004401080310102019a010c035106601fc0144011804600dc00e80270762008403a81c103a20024020815d067e0042020c1d10012070402b80b1012200640118069006e019400a8021000200fc21b844d18aa00cc9f78051076a010401282bf0b1a3ce44144057806e007401383b1004601a4010860900ea4e9c40a81c103a20cfc004801180da0042021c609039e144201bc03f002a184401383b10046182400c8001006e066422989df14721c5c06491e8806f008c03a803300a2007c0a982e3008a143c3904027807e008c010801900ea009c00a861100660b8c26381f70da600244d78036808300fc03a82e305ee0102013c0510047182400c8001007e0a9c03b815b016e141c011804302c2009c1a892e30762005426480448087024c02f403d8a5a07fc3634027810e0db2011c077007a0c74380828700b1006600f801900a2009c03a84c30eda01cc173831080330064029802700ea007c337807100650066019803f00320054011804300ae00249f78082804700540028eb90012016c30480b70c22020c4fb85ab0312008c73393a7034a070422992930e3e0cfc1d889b280b70054021c061004e00b43088042803300cc00c8026808319ec74786110029006601280190082014e01784ef003d010616f830300a601d41638eb50ea10066181805300ea022400c805b04d2178200cc2df00ea083402b8009049a19ec01f815100823a3c95a87590df2184400c40898606014c03580890c12015c4fb82c702c206ac2e98253229d022602d803f05be177400a400fa782003a03ac03f0be20052033cf3f011101663ec823e80530444044400d895a0112001c4ab001a00242548003011a00fa008c10d0029000e1e684ab0022022c1638e570005004600684a90956022c00085d300b609a42959138800700342558003094e01d2006c4ab0952022c29584a9095600342538de100ce2eca006c4ab0952022c04d836700220164295915d22b200a400683a922cd016604d801106ce12a4a0784ab012d004604f84a91cf215a4142809b0b0a12ac02c828703a2073409d80ad0021027e25484ab093a026e25583cd0952022c253845b00ce0b1c86540998cde007a04bc04704a6152403c402b8a1600aa023c047007d00361c4800c812b0e44006408f887e0032046c5bb0019003e220800e811310ac0074087878a003a040c479001d01fe23d800e80fb13ec007407b88e6003a032c6a3001d01762718508809f16dc90b93ce8087017417786410c96038201bc24500f1008601b84a7004100de02884f1003d008602180150c2201ac2548001000a019495c8021006d010e02784ed008500862768020801300245cf407980122e92039c009083101be00480f280db0024210406780120342032c00919c90186004816c80b7002493e40538012305a028c00914f1013e0048af4808b00245cb40438012365a01bc00918a100ce0048b3c805f00245b9402d80122c3a013c00916a100960048b2680430024547401f80122e0200bc5c3009900560048ba8802312a42e889fa8017247c0d68b6c8013021c0088529001201ac00a800b115e29c459a8b790ce648543fc801f002e0b7c1708b49160e00bc00780b300a1005e008852900d6005a00fc00916d60044339921510021bb43ff86e3007e20ec013843d13823d3417091db0b2a142c5a48b071732003c0e181c90d0a13ec3988473039e062c252804f101d002e008852900d616440198af9003e00cc6df87ff0dc60054012805b0d52002c30285071d720d7c59b8021007e0a4459c400b802236fc40086ed0ffe1b8c01681cd0016016c596803f087a27048ed85950a16010c59b4033802a00942c880330d520b8401b8aff007e36fc40086ed0ffe1b8c01681cd0016016c008843d1382476c2ca850b00fa010e0078731123e13ec02740379b7e1ffc371859100b618142838eb906be2c24010803f05222c2a019c6730b220044294806b0042123434740258b220044294806b075e297c00fc01f1d6d0056004816b002a0ebc171859116690056008852900d6002400a8b350b223adc57c801f8bfa00fa00ac03f002214a40358015002f10a475b401580220054294806b1d6e17ec00b8eb900b50056008852900d6002400a8b9900fa19cc6594015802219d42d980151115005e0048b6b0b222f8a00ac4290b221232008c05b001200fc0468b8f0b222c142fe84a900d63adc1708b3280170754016400982ca002c00a80088017059400f803326d2002400f80610aaa20ec0de87f90f960044019800b006e15740e080650d16005c3d182771c564bfc20281c70242120c7578467001e1a8c4028c8b004a321a01bc017003e15145b74033802206f43fb91a90ff249a43fd801f0aaa19ac41d800b0ce6005c5b78033097e0b7c6658e0905923c42019c061037a))) (q (ReplayFast.packedGroup 4 0x860028b4c803f0014134401d800a2d1a00dc0051695006634f8006802f001457d4015800a2ca2009c0051625003e04780488003001c02a8000800b17140034001800e12c4008800f000a3dac000914d012a452a000c007002a000c0078011002e452400c90a70cfe0004009800b0f9e116c1ff801b003a17046fa401d800e002c22d820507f6000c002813b20763d4c6d7401b801e3fcc89b81df21f90066003924903d2027410d40178022003c0028f6b014e452a00ac00f0022452c008800f000a3dac0008013001602545a58b3717220b7c001806b0091004e00480110b02003c009806322a1004e00780051ed616048a5809512864532008c0010605003e00382eb001e1b2c191400fa32a003602a8006801712bc0034005800e012c002800106063b3c1cc8e79248a0214009826700061a0400d80d302c60a3c333803b27c6002c742899d14bd002e10b810502d224a409181f8801312c4003c003006600fc007800d002a1844005800700220022003c0190bb20afc9098001001a001c311912b1d8201bc0f1400b807e005430880190002007403c801f0012002c00b401f807e00543088033001e0034008c0110059007633c8033001e003403a802d003e0094170866f092d00461708384801f0064153806a801b0064000803f00ea) (q (ReplayFast.packedGroup 2 0x188c8bc4013800601ac0094015800601ac023800500272cdc00d8b91001f0b7c0074011800600fc006801f00120044005806b000a004c4d88015001e2c1200ac2591d4e039a009c003004a004c00a8017003a215c010400180320002003c14d000d00160029194804f00145a44025800a2d0a011c0050605) (ReplayFast.packedGroup 1 0x4001803f002200340118009001601ac0098007000a43540468b8f004e003c59a4013807e0034004800b002a008c00280130172)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36674 : (runProg 6 (evenMask 217) (s36674,get4 s36674 0) p36674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h28 h63 h64 h76 h80 h84 h87 h90 h93 h94 h99 h107 h108 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36674 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R Z7016 u99 99),(R u1 Z5 1)⟩,⟨Z1049,(R Z4700 u120 120),Z1049,Z1049⟩,⟨Z1966,(R (R Z5307 u117 117) u120 120),Z1966,Z1966⟩,⟨(R u62 Z2790 62),Z6100,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4124 u20 20) u84 84),(R (R (R Z7297 u16 16) u28 28) u80 80),(R Z190 u84 84)⟩,⟨(R u90 Z1316 90),Z4927,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2157 u44 44),(R Z5532 u93 93),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6420,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4314 u93 93),(R Z7571 u99 99),(R u1 Z389 1)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5063 u20 20) u84 84),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u126 Z2390 126),(R Z5668 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3386,(R (R Z6733 u16 16) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4475,Z7810,(R (R Z704 u80 80) u94 94)⟩,⟨Z1788,(R (R Z5155 u20 20) u84 84),Z1788,Z1788⟩,⟨Z2613,(R Z5825 u120 120),Z2613,Z2613⟩,⟨Z3645,Z6855,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3885,(R (R Z7077 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z1098,(R (R (R Z4758 u20 20) u76 76) u84 84),Z1098,Z1098⟩,⟨(R u7 Z1993 7),Z5437,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6188,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z267,(R (R Z4151 u20 20) u84 84),(R (R Z7406 u16 16) u80 80),Z267⟩,⟨Z1375,(R (R Z4976 u93 93) u120 120),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5561 u93 93),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R Z3119 u122 122),Z6492,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z440,(R Z4359 u120 120),Z7641,Z440⟩,⟨(R Z1654 u94 94),(R (R Z5097 u20 20) u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u107 Z2434 107),Z5700,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3449,Z6766,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z817 1),Z4524,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1858 108),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2661,(R Z5858 u117 117),Z2661,Z2661⟩,⟨Z3707,Z6903,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4022 u76 76),Z7139,(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),(R (R Z4815 u76 76) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2048,Z5467,Z2048,Z2048⟩,⟨(R u57 Z2933 57),Z6264,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z298,(R (R (R Z4179 u20 20) u84 84) u120 120),(R (R Z7443 u16 16) u80 80),Z298⟩,⟨(R u90 Z1424 90),Z5000,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2306,(R Z5595 u120 120),Z2306,Z2306⟩,⟨(R u63 Z3231 63),(R Z6568 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4404 u93 93),Z7707,(R u107 Z535 107)⟩,⟨Z1720,(R (R Z5116 u20 20) u84 84),Z1720,Z1720⟩,⟨Z2507,(R Z5735 u120 120),Z2507,Z2507⟩,⟨Z3506,Z6795,Z3506,Z3506⟩⟩,⟨⟨Z864,(R Z4578 u120 120),Z864,Z864⟩,⟨Z1897,(R Z5228 u93 93),Z1897,Z1897⟩,⟨Z2694,Z5950,Z2694,Z2694⟩,⟨Z3760,(R (R Z6933 u16 16) u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z88,Z4076,(R (R Z7200 u16 16) u80 80),Z88⟩,⟨Z1206,(R (R Z4906 u20 20) u84 84),Z1206,Z1206⟩,⟨(R Z2080 u120 120),(R Z5510 u93 93),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2960 121),(R (R Z6329 u16 16) u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4212,(R (R (R Z7469 u16 16) u80 80) u99 99),(R (R u71 Z333 71) u87 87)⟩,⟨(R u62 Z1509 62),(R Z5033 u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2351 62),(R Z5629 u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3333,(R Z6652 u99 99),Z3333,Z3333⟩⟩,⟨⟨Z632,Z4447,(R Z7754 u28 28),Z632⟩,⟨Z1752,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1752,Z1752⟩,⟨Z2585,(R Z5770 u117 117),Z2585,Z2585⟩,⟨Z3594,Z6831,Z3594,Z3594⟩⟩,⟨⟨(R Z941 u20 20),Z4644,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1931,Z5262,Z1931,Z1931⟩,⟨Z2735,Z6020,Z2735,Z2735⟩,⟨Z3809,(R Z6972 u28 28),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,Z7036,(R u1 Z12 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4712 u117 117) u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1972,(R Z5419 u93 93),Z1972,Z1972⟩,⟨(R u126 Z2818 126),Z6124,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4133 u20 20) u84 84) u93 93),(R (R Z7302 u16 16) u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z4953,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2162 u44 44),(R (R Z5538 u93 93) u117 117),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6440,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4320,(R Z7588 u28 28),(R u1 Z402 1)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5068 u20 20) u84 84),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2396,(R Z5683 u117 117),Z2396,Z2396⟩,⟨Z3417,Z6743,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z720 7),Z4487,(R Z7822 u99 99),(R u7 Z720 7)⟩,⟨Z1819,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1819,Z1819⟩,⟨Z2629,(R Z5833 u117 117),Z2629,Z2629⟩,⟨Z3656,(R Z6863 u99 99),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3935,Z7090,(R u65 Z28 65)⟩,⟨Z1105,(R (R (R Z4763 u20 20) u76 76) u84 84),Z1105,Z1105⟩,⟨(R u71 Z2007 71),Z5443,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6212,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z271,(R (R Z4162 u20 20) u84 84),(R (R Z7415 u16 16) u80 80),Z271⟩,⟨Z1379,Z4981,Z1379,Z1379⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R Z5568 u93 93) u117 117),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u62 Z3192 62),Z6500,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u90 Z476 90),Z4364,(R Z7650 u28 28),(R u90 Z476 90)⟩,⟨Z1659,(R (R (R Z5102 u20 20) u84 84) u93 93),Z1659,Z1659⟩,⟨Z2454,Z5709,Z2454,Z2454⟩,⟨Z3455,(R (R Z6779 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z828 1),(R Z4540 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u108 Z1862 108),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2665 u99 99),(R Z5866 u120 120),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3713,Z6911,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4038 u76 76) u120 120),(R Z7153 u99 99),(R u1 Z44 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z4823 u76 76) u93 93) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2054,Z5483,Z2054,Z2054⟩,⟨(R u57 Z2940 57),Z6284,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4184 u20 20) u84 84),(R (R (R Z7447 u16 16) u28 28) u80 80),(R u7 Z314 7)⟩,⟨Z1449,Z5006,Z1449,Z1449⟩,⟨(R Z2316 u61 61),Z5601,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3302 126),Z6584,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R (R Z4410 u93 93) u120 120),(R Z7733 u28 28),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1729,(R (R Z5121 u20 20) u84 84),Z1729,Z1729⟩,⟨(R u121 Z2535 121),Z5741,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3524,Z6809,Z3524,Z3524⟩⟩,⟨⟨(R u90 Z895 90),Z4584,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1918 u117 117),(R Z5233 u93 93),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R Z2713 u120 120),Z5968,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3775,(R (R Z6937 u16 16) u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4099,Z7225,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z4910 u20 20) u84 84),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2089 57),(R Z5516 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6352,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z338 7),Z4227,(R (R Z7477 u16 16) u80 80),(R u7 Z338 7)⟩,⟨(R u62 Z1520 62),(R Z5039 u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2360 62),(R Z5640 u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3351,Z6680,Z3351,Z3351⟩⟩,⟨⟨(R Z651 u93 93),(R Z4454 u117 117),(R Z7768 u28 28),(R Z651 u93 93)⟩,⟨Z1756,(R (R Z5141 u20 20) u84 84),Z1756,Z1756⟩,⟨Z2590,(R Z5776 u120 120),Z2590,Z2590⟩,⟨Z3613,Z6838,Z3613,Z3613⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z4664 u120 120),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1948,(R Z5273 u117 117),Z1948,Z1948⟩,⟨(R Z2743 u61 61),Z6040,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3828,Z6980,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3877,(R (R Z7068 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z1078,(R Z4724 u120 120),Z1078,Z1078⟩,⟨Z1976,(R Z5426 u93 93),Z1976,Z1976⟩,⟨(R u63 Z2827 63),(R Z6144 u99 99),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4139 u20 20) u84 84),(R Z7322 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z4966 u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u108 Z2173 108),(R Z5544 u93 93),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6456 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4332,(R Z7613 u99 99),(R u65 Z418 65)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z5088 u20 20) u84 84) u93 93),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2405,(R Z5689 u117 117),Z2405,Z2405⟩,⟨Z3427,Z6755,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z742 71),Z4492,(R Z7832 u99 99),(R u71 Z742 71)⟩,⟨Z1825,(R (R Z5173 u20 20) u84 84),Z1825,Z1825⟩,⟨Z2634,(R Z5843 u117 117),Z2634,Z2634⟩,⟨Z3668,(R Z6868 u99 99),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3967,(R Z7121 u99 99),(R u65 Z32 65)⟩,⟨Z1114,(R (R Z4770 u76 76) u93 93),Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z5448,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2888,(R (R Z6236 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨Z289,(R (R Z4170 u20 20) u84 84),(R (R Z7425 u16 16) u80 80),Z289⟩,⟨Z1387,(R Z4987 u117 117),Z1387,Z1387⟩,⟨(R u108 (R u107 Z2276 107) 108),(R (R Z5574 u93 93) u120 120),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 Z3197 126),Z6524,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4376 u93 93),(R Z7671 u99 99),(R u90 Z486 90)⟩,⟨(R u1 Z1674 1),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z5714 u120 120),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3489,(R (R Z6785 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z845 65),Z4558,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z5210,Z1871,Z1871⟩,⟨Z2669,(R (R Z5894 u16 16) u80 80),Z2669,Z2669⟩,⟨Z3738,Z6918,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4052 u20 20) u84 84),Z7176,(R u65 Z65 65)⟩,⟨(R u7 Z1148 7),(R (R Z4846 u76 76) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2061,Z5492,Z2061,Z2061⟩,⟨(R u57 Z2947 57),(R (R Z6304 u16 16) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4198 u93 93),(R (R (R Z7452 u16 16) u28 28) u80 80),(R u71 Z319 71)⟩,⟨Z1459,Z5013,Z1459,Z1459⟩,⟨Z2325,Z5610,Z2325,Z2325⟩,⟨Z3318,(R Z6604 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z606,(R Z4416 u93 93),(R Z7740 u28 28),Z606⟩,⟨Z1739,(R (R Z5125 u20 20) u84 84),Z1739,Z1739⟩,⟨(R u121 Z2548 121),(R Z5748 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,Z6816,Z3545,Z3545⟩⟩,⟨⟨(R u90 Z908 90),Z4630,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1922 u117 117),Z5242,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2717 u84 84) u120 120),Z5984,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3782,(R (R Z6941 u16 16) u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z141,(R Z4108 u117 117),Z7266,Z141⟩,⟨(R u57 Z1248 57),(R (R Z4915 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),(R Z5521 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,Z6380,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z361 71),(R Z4238 u117 117),(R (R Z7486 u16 16) u80 80),(R u71 Z361 71)⟩,⟨(R u63 Z1560 63),(R Z5048 u120 120),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 Z2367 62),Z5653,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3372,Z6712,Z3372,Z3372⟩⟩,⟨⟨(R Z676 u16 16),(R Z4459 u120 120),(R Z7777 u99 99),(R Z676 u16 16)⟩,⟨Z1760,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1760,Z1760⟩,⟨Z2599,(R (R Z5783 u117 117) u120 120),Z2599,Z2599⟩,⟨Z3617,(R Z6843 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z1023,(R Z4682 u120 120),Z1023,Z1023⟩,⟨Z1953,(R Z5289 u120 120),Z1953,Z1953⟩,⟨(R u62 Z2774 62),Z6056,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3833,Z6991,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R (R (R Z7072 u16 16) u28 28) u80 80),(R u65 Z20 65)⟩,⟨Z1086,(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),Z1086,Z1086⟩,⟨(R u7 Z1986 7),Z5431,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2834 63),Z6168,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z247,(R (R Z4144 u20 20) u84 84),(R Z7360 u28 28),Z247⟩,⟨Z1369,(R Z4971 u93 93),Z1369,Z1369⟩,⟨(R Z2187 u122 122),(R (R Z5548 u93 93) u120 120),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u108 Z3107 108),Z6472,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z427 65),Z4350,Z7625,(R u65 Z427 65)⟩,⟨Z1639,(R (R Z5092 u20 20) u84 84),Z1639,Z1639⟩,⟨(R u63 Z2417 63),(R Z5694 u117 117),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3437,Z6759,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z749 71),(R Z4502 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1834,(R (R Z5178 u20 20) u84 84),Z1834,Z1834⟩,⟨Z2646,(R Z5853 u117 117),Z2646,Z2646⟩,⟨Z3677,Z6881,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3994 u76 76) u93 93),(R (R Z7130 u28 28) u99 99),(R u1 Z36 1)⟩,⟨(R Z1124 u94 94),(R Z4800 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2041,Z5456,Z2041,Z2041⟩,⟨(R Z2899 u64 64),Z6248,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z294,(R (R (R Z4175 u20 20) u84 84) u117 117),(R (R (R Z7437 u16 16) u80 80) u99 99),Z294⟩,⟨Z1391,Z4994,Z1391,Z1391⟩,⟨(R u108 (R Z2294 u76 76) 108),(R (R (R Z5581 u93 93) u117 117) u120 120),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R u126 Z3207 126),(R (R Z6544 u28 28) u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z499,(R Z4391 u93 93),(R Z7695 u28 28),Z499⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2486 108),(R Z5728 u117 117),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3500,(R (R Z6790 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z853 65),Z4572,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,(R Z5223 u93 93),Z1888,Z1888⟩,⟨Z2677,Z5918,Z2677,Z2677⟩,⟨Z3756,Z6923,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4067 u93 93),(R (R Z7194 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1197,(R (R Z4886 u76 76) u120 120),Z1197,Z1197⟩,⟨Z2074,(R Z5500 u120 120),Z2074,Z2074⟩,⟨(R u121 Z2956 121),(R (R Z6316 u16 16) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4203,(R (R Z7463 u16 16) u80 80),(R u71 Z326 71)⟩,⟨(R Z1471 u61 61),(R Z5018 u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2344,Z5615,Z2344,Z2344⟩,⟨Z3326,(R Z6632 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z621,Z4431,(R Z7746 u28 28),Z621⟩,⟨Z1744,(R (R Z5131 u20 20) u84 84),Z1744,Z1744⟩,⟨Z2572,(R Z5764 u117 117),Z2572,Z2572⟩,⟨Z3574,(R Z6822 u99 99),Z3574,Z3574⟩⟩,⟨⟨Z917,(R Z4638 u120 120),Z917,Z917⟩,⟨Z1926,Z5252,Z1926,Z1926⟩,⟨Z2725,Z6000,Z2725,Z2725⟩,⟨Z3803,Z6957,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z163,Z4116,Z7285,Z163⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4919 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2126 121),(R Z5526 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6404,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4243 u120 120),Z7513,(R u71 Z367 71)⟩,⟨(R u63 Z1569 63),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u126 Z2382 126),(R Z5660 u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3380,Z6720,Z3380,Z3380⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4470,Z7796,(R (R Z699 u80 80) u94 94)⟩,⟨Z1764,(R (R Z5151 u20 20) u84 84),Z1764,Z1764⟩,⟨(R Z2608 u122 122),(R Z5819 u117 117),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3632,Z6850,Z3632,Z3632⟩⟩,⟨⟨Z1041,Z4688,Z1041,Z1041⟩,⟨Z1957,(R Z5299 u117 117),Z1957,Z1957⟩,⟨(R u62 Z2783 62),(R Z6076 u99 99),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3859,(R Z6996 u28 28),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,Z7026,(R u1 Z6 1)⟩,⟨(R (R Z1070 u87 87) u93 93),Z4702,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z1968,(R Z5308 u117 117),Z1968,Z1968⟩,⟨(R u62 Z2792 62),(R (R Z6112 u16 16) u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4130 u20 20) u84 84),(R (R Z7298 u16 16) u80 80),(R (R Z191 u76 76) u84 84)⟩,⟨(R u90 Z1317 90),(R Z4933 u117 117),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2159 u44 44),(R Z5534 u93 93),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 Z3048 121),(R Z6424 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4315 u93 93),Z7577,(R u1 Z392 1)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5065 u20 20) u84 84),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u126 Z2391 126),(R Z5669 u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3388,(R Z6738 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z705,Z4476,Z7815,Z705⟩,⟨(R Z1790 u43 43),(R (R Z5165 u20 20) u84 84),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2619,(R Z5828 u117 117),Z2619,Z2619⟩,⟨Z3647,(R Z6856 u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3886,(R (R Z7079 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z1100,(R (R (R Z4760 u20 20) u76 76) u84 84),Z1100,Z1100⟩,⟨(R u7 Z1995 7),(R Z5439 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6192,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z268,(R (R Z4157 u20 20) u84 84),(R (R Z7409 u16 16) u80 80),Z268⟩,⟨Z1376,(R Z4977 u93 93),Z1376,Z1376⟩,⟨(R u108 (R u107 Z2225 107) 108),(R (R Z5562 u93 93) u117 117),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6493 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z453,(R Z4360 u120 120),Z7642,Z453⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R (R Z5098 u20 20) u84 84) u117 117),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u107 Z2438 107),(R (R Z5702 u117 117) u120 120),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3451,Z6770,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z823 1),Z4528,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1859 108),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2662 u99 99),(R Z5860 u120 120),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3708,Z6905,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4026 u76 76),Z7143,(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),(R (R Z4818 u76 76) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2049,(R Z5469 u117 117),Z2049,Z2049⟩,⟨(R u57 Z2935 57),(R Z6268 u99 99),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4180 u20 20) u84 84) u120 120),(R (R (R Z7444 u16 16) u28 28) u80 80),(R u7 Z304 7)⟩,⟨Z1427,Z5002,Z1427,Z1427⟩,⟨Z2308,Z5596,Z2308,Z2308⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6572,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4405 u93 93) u117 117),(R Z7713 u99 99),(R Z540 u76 76)⟩,⟨Z1723,(R (R Z5117 u20 20) u84 84),Z1723,Z1723⟩,⟨(R u57 Z2509 57),Z5736,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3517,Z6798,Z3517,Z3517⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z4579 u120 120),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1899,(R Z5230 u93 93),Z1899,Z1899⟩,⟨Z2695,Z5956,Z2695,Z2695⟩,⟨Z3762,(R (R Z6934 u16 16) u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4083,(R (R Z7201 u16 16) u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1207 u20 20),(R (R (R Z4907 u20 20) u84 84) u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2081 u120 120),(R Z5511 u93 93),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2961 121),(R (R Z6332 u16 16) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z334,Z4216,(R (R (R Z7471 u16 16) u80 80) u99 99),Z334⟩,⟨(R u62 Z1510 62),Z5034,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2354 62),(R Z5635 u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3335,Z6656,Z3335,Z3335⟩⟩,⟨⟨(R Z646 u93 93),Z4448,(R Z7757 u28 28),(R Z646 u93 93)⟩,⟨Z1753,(R (R Z5136 u20 20) u84 84),Z1753,Z1753⟩,⟨Z2586,(R Z5771 u120 120),Z2586,Z2586⟩,⟨Z3595,(R Z6832 u99 99),Z3595,Z3595⟩⟩,⟨⟨(R Z942 u20 20),(R Z4659 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1936,(R Z5264 u117 117),Z1936,Z1936⟩,⟨Z2738,Z6024,Z2738,Z2738⟩,⟨Z3823,Z6973,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3874,(R (R Z7038 u16 16) u80 80),(R u1 Z13 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z4714 u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1973,(R Z5420 u93 93),Z1973,Z1973⟩,⟨(R (R Z2821 u117 117) u120 120),Z6128,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4134 u20 20) u84 84) u93 93),(R (R Z7305 u16 16) u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z4954,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u108 Z2164 108),(R (R Z5539 u93 93) u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3071,Z6444,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z404 1),Z4322,(R Z7595 u28 28),(R u1 Z404 1)⟩,⟨Z1606,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1606,Z1606⟩,⟨Z2401,(R Z5684 u120 120),Z2401,Z2401⟩,⟨Z3422,Z6746,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),Z4488,(R Z7825 u99 99),(R u7 Z722 7)⟩,⟨Z1821,(R (R (R Z5169 u20 20) u84 84) u120 120),Z1821,Z1821⟩,⟨Z2630,(R Z5839 u117 117),Z2630,Z2630⟩,⟨Z3661,(R Z6864 u99 99),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3959 u117 117),Z7102,(R u65 Z29 65)⟩,⟨Z1106,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z1106,Z1106⟩,⟨(R u71 Z2012 71),Z5444,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6216,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z272,(R (R Z4163 u20 20) u84 84),(R (R (R Z7416 u16 16) u80 80) u99 99),Z272⟩,⟨Z1381,Z4983,Z1381,Z1381⟩,⟨(R u108 (R u107 Z2271 107) 108),(R (R Z5569 u93 93) u120 120),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u62 Z3193 62),(R Z6508 u99 99),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4370 u93 93),(R Z7651 u28 28),(R u90 Z483 90)⟩,⟨(R u1 Z1663 1),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2456,Z5710,Z2456,Z2456⟩,⟨Z3456,(R (R Z6780 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z830 1),(R Z4542 u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1863,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1863,Z1863⟩,⟨Z2666,(R (R Z5869 u117 117) u120 120),Z2666,Z2666⟩,⟨Z3715,Z6912,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4042 u76 76),Z7158,(R u65 Z62 65)⟩,⟨(R u7 Z1143 7),(R (R Z4834 u76 76) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2055,(R Z5485 u120 120),Z2055,Z2055⟩,⟨(R u57 Z2941 57),Z6292,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4195,(R (R (R Z7448 u16 16) u28 28) u80 80),(R u7 Z315 7)⟩,⟨Z1450,(R Z5008 u117 117),Z1450,Z1450⟩,⟨(R Z2318 u61 61),(R Z5605 u120 120),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3303 126),Z6592,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z4411 u93 93) u120 120),(R (R Z7734 u28 28) u99 99),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1732,(R (R Z5122 u20 20) u84 84),Z1732,Z1732⟩,⟨(R u121 Z2541 121),(R Z5743 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3527,Z6810,Z3527,Z3527⟩⟩,⟨⟨Z897,Z4623,Z897,Z897⟩,⟨Z1919,Z5236,Z1919,Z1919⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z5972 u16 16) u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3776,(R (R Z6938 u16 16) u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4100,Z7227,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z4911 u20 20) u84 84),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5517 u93 93) u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6360,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4228,(R (R Z7480 u16 16) u80 80),(R u7 Z340 7)⟩,⟨Z1553,Z5040,Z1553,Z1553⟩,⟨(R u62 Z2362 62),Z5641,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3352,Z6684,Z3352,Z3352⟩⟩,⟨⟨Z652,(R Z4455 u117 117),(R Z7769 u99 99),Z652⟩,⟨Z1757,(R (R Z5142 u20 20) u84 84),Z1757,Z1757⟩,⟨Z2593,Z5777,Z2593,Z2593⟩,⟨Z3614,(R Z6839 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z4668,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1949,(R Z5274 u120 120),Z1949,Z1949⟩,⟨(R Z2744 u61 61),(R (R Z6044 u16 16) u80 80),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3829,Z6981,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3878,(R (R Z7069 u16 16) u80 80),(R u1 Z17 1)⟩,⟨Z1079,(R (R (R Z4733 u20 20) u76 76) u84 84),Z1079,Z1079⟩,⟨Z1977,(R (R Z5427 u93 93) u117 117),Z1977,Z1977⟩,⟨Z2829,Z6148,Z2829,Z2829⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4140 u20 20) u84 84),(R Z7325 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1341,(R Z4967 u93 93),Z1341,Z1341⟩,⟨(R u108 Z2175 108),(R Z5545 u93 93),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3102,Z6460,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z421 65),Z4339,(R Z7617 u99 99),(R u65 Z421 65)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5089 u20 20) u84 84),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u63 Z2409 63),(R Z5690 u120 120),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3428,Z6756,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z745 71),Z4494,Z7842,(R u71 Z745 71)⟩,⟨Z1828,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1828,Z1828⟩,⟨Z2635,(R (R Z5847 u117 117) u120 120),Z2635,Z2635⟩,⟨Z3670,Z6872,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3978 u20 20) u76 76) u84 84),Z7123,(R u65 Z33 65)⟩,⟨Z1115,(R (R Z4780 u76 76) u117 117),Z1115,Z1115⟩,⟨(R u71 Z2023 71),(R Z5450 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2890,Z6240,Z2890,Z2890⟩⟩,⟨⟨Z291,(R (R Z4171 u20 20) u84 84),(R (R Z7432 u16 16) u80 80),Z291⟩,⟨Z1388,(R Z4988 u120 120),Z1388,Z1388⟩,⟨(R u108 Z2279 108),(R Z5575 u93 93),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3198 126),Z6532,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4379 u93 93),(R Z7672 u99 99),(R Z488 u76 76)⟩,⟨(R u65 Z1692 65),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),Z5715,(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3491,(R (R (R Z6786 u16 16) u80 80) u99 99),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z847 65),Z4560,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1876,Z5212,Z1876,Z1876⟩,⟨Z2671,Z5898,Z2671,Z2671⟩,⟨Z3739,Z6920,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4056,(R Z7178 u28 28),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),(R Z4852 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2067,(R Z5495 u117 117),Z2067,Z2067⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6308 u16 16) u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4199 u93 93),(R (R Z7456 u16 16) u80 80),(R u71 Z320 71)⟩,⟨Z1461,Z5014,Z1461,Z1461⟩,⟨Z2334,Z5612,Z2334,Z2334⟩,⟨Z3319,Z6612,Z3319,Z3319⟩⟩,⟨⟨Z609,Z4422,(R (R Z7741 u28 28) u99 99),Z609⟩,⟨Z1740,(R (R Z5127 u20 20) u84 84),Z1740,Z1740⟩,⟨(R Z2556 u117 117),(R Z5750 u120 120),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3546,Z6817,Z3546,Z3546⟩⟩,⟨⟨Z909,Z4632,Z909,Z909⟩,⟨(R Z1923 u117 117),(R Z5243 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2718 u84 84) u120 120),Z5988,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3784,(R (R Z6944 u16 16) u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z156,(R Z4110 u120 120),Z7267,Z156⟩,⟨(R u57 Z1253 57),(R (R Z4916 u20 20) u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5522 u93 93),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6384,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4239 u117 117),(R (R Z7488 u16 16) u80 80),(R u71 Z363 71)⟩,⟨(R u63 Z1562 63),(R (R Z5051 u117 117) u120 120),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u62 Z2368 62),Z5655,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3373,(R (R Z6716 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z677,(R Z4460 u120 120),(R Z7780 u99 99),Z677⟩,⟨Z1761,(R (R Z5146 u20 20) u84 84),Z1761,Z1761⟩,⟨Z2602,(R Z5784 u117 117),Z2602,Z2602⟩,⟨Z3618,(R Z6846 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z1027,(R Z4683 u120 120),Z1027,Z1027⟩,⟨Z1954,(R Z5294 u117 117),Z1954,Z1954⟩,⟨(R u62 Z2777 62),Z6060,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3835,(R Z6992 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R (R Z7073 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z1087,(R (R (R Z4755 u20 20) u76 76) u84 84),Z1087,Z1087⟩,⟨(R u7 Z1987 7),Z5432,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2836 63),(R (R Z6176 u16 16) u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z261,(R (R Z4146 u20 20) u84 84),(R (R Z7398 u16 16) u80 80),Z261⟩,⟨Z1370,(R Z4973 u93 93),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5549 u93 93),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u108 Z3114 108),Z6476,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z430 65),Z4352,Z7626,(R u65 Z430 65)⟩,⟨Z1641,(R (R Z5094 u20 20) u84 84),Z1641,Z1641⟩,⟨(R Z2423 u43 43),(R Z5695 u120 120),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3441,Z6761,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z751 71),(R Z4504 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1837,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1837,Z1837⟩,⟨Z2652,(R Z5854 u120 120),Z2652,Z2652⟩,⟨Z3689,Z6883,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4006 u76 76),(R Z7132 u28 28),(R u1 Z37 1)⟩,⟨(R Z1126 u94 94),(R Z4801 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2042,Z5459,Z2042,Z2042⟩,⟨(R Z2900 u64 64),Z6252,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z295,(R (R (R Z4176 u20 20) u84 84) u117 117),(R (R Z7438 u16 16) u80 80),Z295⟩,⟨Z1392,Z4996,Z1392,Z1392⟩,⟨Z2295,(R (R Z5582 u93 93) u117 117),Z2295,Z2295⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6548 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z514,(R Z4392 u93 93),(R Z7696 u28 28),Z514⟩,⟨(R u65 Z1704 65),(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2491 108),(R Z5729 u120 120),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3501,(R (R Z6791 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z854 65),(R Z4574 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R Z5224 u93 93),Z1893,Z1893⟩,⟨Z2678,(R Z5926 u99 99),Z2678,Z2678⟩,⟨Z3757,Z6926,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4068 u93 93),(R (R (R Z7195 u16 16) u80 80) u99 99),(R u65 Z70 65)⟩,⟨Z1202,(R (R Z4891 u76 76) u120 120),Z1202,Z1202⟩,⟨(R Z2077 u120 120),(R (R Z5503 u117 117) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2957 121),(R (R Z6320 u16 16) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4204,(R (R Z7465 u16 16) u80 80),(R u71 Z327 71)⟩,⟨(R Z1472 u61 61),Z5019,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2345,Z5625,Z2345,Z2345⟩,⟨Z3327,(R Z6636 u99 99),Z3327,Z3327⟩⟩,⟨⟨Z623,Z4439,(R (R Z7749 u28 28) u99 99),Z623⟩,⟨Z1746,(R (R Z5132 u20 20) u84 84),Z1746,Z1746⟩,⟨Z2581,(R Z5765 u120 120),Z2581,Z2581⟩,⟨Z3589,Z6827,Z3589,Z3589⟩⟩,⟨⟨Z932,(R Z4639 u120 120),Z932,Z932⟩,⟨Z1927,(R Z5254 u117 117),Z1927,Z1927⟩,⟨Z2726,(R Z6004 u99 99),Z2726,Z2726⟩,⟨Z3805,(R Z6964 u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4121 u20 20) u84 84),Z7292,(R Z164 u20 20)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4922,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2128 121),(R (R Z5528 u93 93) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6408,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4244 u120 120),Z7520,(R u71 Z370 71)⟩,⟨(R u63 Z1571 63),(R (R Z5060 u20 20) u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u126 Z2384 126),Z5661,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3382,Z6722,Z3382,Z3382⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4471,(R Z7798 u99 99),(R (R Z701 u80 80) u94 94)⟩,⟨Z1768,(R (R Z5152 u20 20) u84 84),Z1768,Z1768⟩,⟨(R Z2610 u122 122),(R Z5820 u120 120),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3633,Z6851,Z3633,Z3633⟩⟩,⟨⟨Z1044,(R Z4694 u117 117),Z1044,Z1044⟩,⟨Z1961,(R Z5300 u120 120),Z1961,Z1961⟩,⟨(R u62 Z2786 62),Z6080,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3860,(R Z6999 u28 28),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,Z7029,(R u1 Z7 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z4710 u117 117) u120 120),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1969,(R Z5310 u120 120),Z1969,Z1969⟩,⟨(R u126 Z2815 126),Z6116,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4131 u20 20) u84 84),(R (R Z7299 u16 16) u80 80),(R (R Z192 u76 76) u84 84)⟩,⟨(R u90 Z1322 90),(R Z4934 u120 120),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2160 u44 44),(R Z5535 u93 93),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6428,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4316 u93 93),(R Z7581 u99 99),(R u1 Z398 1)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5066 u20 20) u84 84),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u126 Z2393 126),Z5670,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3390,Z6740,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z716 7),Z4484,Z7817,(R u7 Z716 7)⟩,⟨(R Z1791 u43 43),(R (R Z5166 u20 20) u84 84),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2620,(R Z5829 u120 120),Z2620,Z2620⟩,⟨Z3649,Z6858,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3895 u76 76),(R (R Z7080 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z1101,(R (R (R Z4761 u20 20) u76 76) u84 84),Z1101,Z1101⟩,⟨(R u7 Z1996 7),(R Z5440 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6200,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨Z269,(R (R Z4158 u20 20) u84 84),(R (R Z7412 u16 16) u80 80),Z269⟩,⟨Z1377,Z4979,Z1377,Z1377⟩,⟨(R u107 (R Z2241 u99 99) 107),(R (R Z5563 u93 93) u120 120),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R u62 Z3189 62),(R Z6496 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R Z465 u26 26),Z4362,(R (R Z7645 u28 28) u99 99),(R Z465 u26 26)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R (R Z5099 u20 20) u84 84) u120 120),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u107 Z2440 107),(R Z5703 u117 117),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3452,(R Z6772 u99 99),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z825 1),Z4530,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1860,(R (R Z5185 u20 20) u84 84),Z1860,Z1860⟩,⟨(R Z2663 u99 99),(R (R Z5863 u117 117) u120 120),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3710,Z6906,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4030 u76 76),(R Z7145 u99 99),(R u1 Z42 1)⟩,⟨(R u7 Z1137 7),(R (R Z4819 u76 76) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,(R Z5470 u120 120),Z2052,Z2052⟩,⟨(R u57 Z2936 57),Z6272,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4182 u20 20) u84 84),(R (R (R Z7445 u16 16) u28 28) u80 80),(R u7 Z305 7)⟩,⟨(R u90 Z1433 90),Z5004,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2310,Z5598,Z2310,Z2310⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6576 u99 99),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4407 u93 93) u117 117),Z7725,Z548⟩,⟨Z1724,(R (R Z5119 u20 20) u84 84),Z1724,Z1724⟩,⟨(R u57 Z2512 57),(R Z5739 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3519,Z6804,Z3519,Z3519⟩⟩,⟨⟨(R Z887 u20 20),(R Z4580 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1902,(R (R Z5231 u93 93) u117 117),Z1902,Z1902⟩,⟨Z2700,Z5960,Z2700,Z2700⟩,⟨Z3763,(R (R Z6935 u16 16) u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4091,Z7203,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1222,(R (R Z4908 u20 20) u84 84),Z1222,Z1222⟩,⟨(R Z2082 u120 120),(R Z5513 u93 93),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2962 121),(R (R Z6340 u16 16) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4224,(R (R (R Z7472 u16 16) u80 80) u99 99),(R u7 Z335 7)⟩,⟨(R u62 Z1515 62),Z5036,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2356 62),Z5636,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3337,Z6664,Z3337,Z3337⟩⟩,⟨⟨(R Z649 u93 93),Z4450,(R Z7760 u28 28),(R Z649 u93 93)⟩,⟨Z1754,(R (R Z5138 u20 20) u84 84),Z1754,Z1754⟩,⟨Z2587,Z5772,Z2587,Z2587⟩,⟨Z3596,Z6834,Z3596,Z3596⟩⟩,⟨⟨Z943,(R Z4660 u117 117),Z943,Z943⟩,⟨Z1937,(R Z5265 u120 120),Z1937,Z1937⟩,⟨(R Z2740 u61 61),Z6028,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3826,Z6976,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,Z7048,(R u1 Z14 1)⟩,⟨Z1076,(R Z4716 u117 117),Z1076,Z1076⟩,⟨Z1974,(R Z5421 u93 93),Z1974,Z1974⟩,⟨Z2825,Z6136,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4136 u20 20) u84 84) u93 93),Z7308,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z4961,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u108 Z2166 108),(R Z5540 u93 93),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6448,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4324,(R Z7596 u28 28),(R u1 Z405 1)⟩,⟨Z1608,(R (R (R Z5070 u20 20) u84 84) u120 120),Z1608,Z1608⟩,⟨Z2403,Z5685,Z2403,Z2403⟩,⟨Z3424,(R (R Z6749 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),Z4490,(R Z7826 u99 99),(R u7 Z723 7)⟩,⟨Z1822,(R (R Z5170 u20 20) u84 84),Z1822,Z1822⟩,⟨Z2632,(R Z5840 u120 120),Z2632,Z2632⟩,⟨Z3663,(R Z6866 u99 99),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3963 u120 120),(R Z7108 u28 28),(R u65 Z30 65)⟩,⟨Z1108,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z1108,Z1108⟩,⟨(R u71 Z2013 71),Z5446,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2884,Z6224,Z2884,Z2884⟩⟩,⟨⟨Z287,(R (R Z4166 u20 20) u84 84),(R (R Z7418 u16 16) u80 80),Z287⟩,⟨Z1384,Z4984,Z1384,Z1384⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5570 u93 93),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6512,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z484,(R Z4371 u93 93),Z7659,Z484⟩,⟨(R u1 Z1666 1),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5711,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3458,(R (R Z6782 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z840 65),(R Z4543 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z1864 108),(R Z5208 u93 93),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2667,Z5874,Z2667,Z2667⟩,⟨Z3733,Z6915,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4050 u20 20) u84 84),Z7165,(R u65 Z63 65)⟩,⟨(R u7 Z1145 7),(R Z4838 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2057,Z5488,Z2057,Z2057⟩,⟨(R u57 Z2945 57),(R (R Z6296 u16 16) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4196,(R (R (R Z7450 u16 16) u28 28) u80 80),(R u7 Z317 7)⟩,⟨Z1455,(R Z5009 u120 120),Z1455,Z1455⟩,⟨(R Z2319 u61 61),Z5606,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3306 126),Z6596,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z599,(R (R Z4412 u93 93) u120 120),(R Z7736 u28 28),Z599⟩,⟨Z1734,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1734,Z1734⟩,⟨(R u121 Z2542 121),(R Z5744 u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3528,(R Z6811 u99 99),Z3528,Z3528⟩⟩,⟨⟨(R u90 Z899 90),Z4624,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1920 u117 117),Z5237,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2715 u84 84) u120 120),Z5976,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3778,(R (R (R Z6939 u16 16) u80 80) u99 99),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4102,(R Z7255 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z4913 u20 20) u84 84),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u121 Z2115 121),(R (R Z5518 u93 93) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6368,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4234,(R (R Z7481 u16 16) u80 80),(R u7 Z341 7)⟩,⟨Z1554,(R Z5043 u117 117),Z1554,Z1554⟩,⟨(R u62 Z2364 62),(R (R Z5647 u117 117) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3353,Z6688,Z3353,Z3353⟩⟩,⟨⟨Z657,(R Z4456 u117 117),Z7771,Z657⟩,⟨Z1758,(R (R Z5143 u20 20) u84 84),Z1758,Z1758⟩,⟨Z2596,(R Z5779 u117 117),Z2596,Z2596⟩,⟨Z3615,(R Z6840 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R Z967 u84 84),(R Z4679 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1950,Z5275,Z1950,Z1950⟩,⟨(R Z2745 u61 61),Z6048,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3830,Z6983,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R (R Z7070 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z1081,(R (R (R Z4751 u20 20) u76 76) u84 84),Z1081,Z1081⟩,⟨(R u7 Z1981 7),(R (R Z5428 u93 93) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2830 63),Z6149,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4142 u20 20) u84 84),(R Z7333 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1358,(R Z4968 u93 93),Z1358,Z1358⟩,⟨(R u108 Z2177 108),(R Z5546 u93 93),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3104,Z6464,Z3104,Z3104⟩⟩,⟨⟨(R u65 Z422 65),Z4340,Z7621,(R u65 Z422 65)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5090 u20 20) u84 84),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u63 Z2411 63),Z5691,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3430,(R Z6757 u99 99),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z746 71),(R Z4499 u117 117),Z7846,(R u71 Z746 71)⟩,⟨Z1830,(R (R (R Z5175 u20 20) u84 84) u120 120),Z1830,Z1830⟩,⟨Z2640,(R Z5848 u117 117),Z2640,Z2640⟩,⟨Z3671,Z6875,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z3980 u20 20) u76 76) u84 84),Z7126,(R u65 Z34 65)⟩,⟨Z1118,(R (R Z4781 u76 76) u120 120),Z1118,Z1118⟩,⟨(R Z2024 u99 99),(R Z5451 u120 120),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2894,Z6244,Z2894,Z2894⟩⟩,⟨⟨Z292,(R (R Z4172 u20 20) u84 84),(R (R (R Z7434 u16 16) u28 28) u80 80),Z292⟩,⟨Z1389,Z4989,Z1389,Z1389⟩,⟨(R u108 Z2280 108),(R (R Z5577 u93 93) u117 117),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3201 126),(R Z6533 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z493,(R Z4380 u93 93),Z7680,Z493⟩,⟨(R u65 Z1694 65),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2481 108),Z5725,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3493,(R (R Z6787 u16 16) u80 80),Z3493,Z3493⟩⟩,⟨⟨(R u65 Z849 65),Z4564,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,Z5215,Z1879,Z1879⟩,⟨Z2672,Z5902,Z2672,Z2672⟩,⟨Z3741,Z6921,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4063,(R (R Z7189 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1182,(R (R Z4855 u76 76) u117 117),Z1182,Z1182⟩,⟨Z2069,(R Z5496 u120 120),Z2069,Z2069⟩,⟨(R u121 Z2954 121),(R (R (R Z6309 u16 16) u28 28) u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4200 u93 93),(R (R Z7459 u16 16) u80 80),(R u71 Z322 71)⟩,⟨(R Z1469 u61 61),Z5015,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2339,(R Z5613 u117 117),Z2339,Z2339⟩,⟨Z3322,Z6620,Z3322,Z3322⟩⟩,⟨⟨Z615,Z4427,(R Z7742 u28 28),Z615⟩,⟨Z1741,(R (R Z5128 u20 20) u84 84),Z1741,Z1741⟩,⟨Z2560,Z5761,Z2560,Z2560⟩,⟨Z3550,Z6818,Z3550,Z3550⟩⟩,⟨⟨(R u90 Z910 90),(R Z4635 u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1924,(R Z5244 u120 120),Z1924,Z1924⟩,⟨Z2722,(R Z5992 u28 28),Z2722,Z2722⟩,⟨Z3789,(R (R Z6945 u16 16) u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z159,(R Z4111 u120 120),(R Z7273 u99 99),Z159⟩,⟨(R u57 Z1254 57),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5524 u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3020 57),Z6392,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4240 u117 117),Z7503,(R u71 Z364 71)⟩,⟨(R u63 Z1563 63),(R Z5054 u120 120),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u126 Z2377 126),Z5657,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3375,Z6717,Z3375,Z3375⟩⟩,⟨⟨(R Z678 u16 16),Z4462,(R Z7781 u99 99),(R Z678 u16 16)⟩,⟨Z1762,(R (R Z5149 u20 20) u84 84),Z1762,Z1762⟩,⟨Z2605,(R Z5786 u120 120),Z2605,Z2605⟩,⟨Z3619,Z6848,Z3619,Z3619⟩⟩,⟨⟨Z1032,(R Z4684 u120 120),Z1032,Z1032⟩,⟨Z1955,(R Z5295 u120 120),Z1955,Z1955⟩,⟨(R u62 Z2780 62),Z6068,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3854,(R Z6993 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R (R Z7074 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z1088,(R (R (R Z4756 u20 20) u76 76) u84 84),Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z5433,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2839 63),Z6180,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z264,(R (R Z4148 u20 20) u84 84),(R (R Z7403 u16 16) u80 80),Z264⟩,⟨Z1372,(R Z4974 u93 93),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5559 u93 93),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u108 Z3116 108),Z6484,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4355 u117 117),Z7632,(R u65 Z431 65)⟩,⟨Z1650,(R (R Z5095 u20 20) u84 84),Z1650,Z1650⟩,⟨(R u107 Z2428 107),Z5696,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3443,Z6762,Z3443,Z3443⟩⟩,⟨⟨Z811,Z4516,Z811,Z811⟩,⟨(R Z1844 u44 44),(R (R (R Z5180 u20 20) u84 84) u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2657,Z5855,Z2657,Z2657⟩,⟨Z3691,(R (R Z6886 u16 16) u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4010 u76 76),Z7137,(R u1 Z38 1)⟩,⟨(R Z1127 u94 94),(R (R Z4813 u76 76) u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2044,(R Z5460 u117 117),Z2044,Z2044⟩,⟨(R Z2902 u64 64),(R Z6256 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z296,(R (R (R Z4177 u20 20) u84 84) u120 120),(R (R Z7439 u16 16) u80 80),Z296⟩,⟨Z1393,(R Z4998 u117 117),Z1393,Z1393⟩,⟨Z2299,(R (R Z5584 u93 93) u120 120),Z2299,Z2299⟩,⟨(R u63 Z3229 63),(R Z6552 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4400 u93 93),Z7702,(R Z515 u43 43)⟩,⟨(R Z1706 u99 99),(R (R (R Z5113 u20 20) u84 84) u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u108 Z2497 108),Z5732,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3503,(R (R Z6792 u16 16) u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z856 65),(R Z4575 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,(R Z5225 u93 93),Z1894,Z1894⟩,⟨Z2680,Z5930,Z2680,Z2680⟩,⟨Z3758,Z6929,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4071,(R (R Z7197 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z1203 u20 20),(R (R (R Z4898 u76 76) u117 117) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2078,(R Z5506 u120 120),Z2078,Z2078⟩,⟨(R u121 Z2958 121),(R (R (R Z6324 u16 16) u80 80) u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4208,(R (R Z7466 u16 16) u80 80),(R u71 Z329 71)⟩,⟨(R Z1473 u61 61),Z5030,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2346,Z5626,Z2346,Z2346⟩,⟨Z3328,(R Z6644 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z625,Z4440,(R (R Z7752 u28 28) u99 99),Z625⟩,⟨Z1749,(R (R Z5133 u20 20) u84 84),Z1749,Z1749⟩,⟨Z2582,Z5766,Z2582,Z2582⟩,⟨Z3591,Z6828,Z3591,Z3591⟩⟩,⟨⟨(R Z938 u20 20),(R Z4640 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1928,(R Z5255 u120 120),Z1928,Z1928⟩,⟨Z2729,Z6008,Z2729,Z2729⟩,⟨Z3806,Z6965,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4122 u20 20) u84 84),(R (R Z7294 u16 16) u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨(R u121 Z1276 121),(R Z4923 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,(R (R Z5529 u93 93) u120 120),Z2136,Z2136⟩,⟨(R u57 Z3033 57),(R Z6412 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z386 u80 80),Z4246,(R Z7522 u28 28),(R Z386 u80 80)⟩,⟨Z1574,(R (R Z5061 u20 20) u84 84),Z1574,Z1574⟩,⟨(R u126 Z2386 126),Z5664,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3384,Z6723,Z3384,Z3384⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4472,(R Z7801 u99 99),(R (R Z702 u80 80) u94 94)⟩,⟨Z1771,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1771,Z1771⟩,⟨(R Z2611 u122 122),Z5821,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3642,Z6853,Z3642,Z3642⟩⟩,⟨⟨Z1046,(R Z4696 u117 117),Z1046,Z1046⟩,⟨Z1962,(R Z5303 u117 117),Z1962,Z1962⟩,⟨(R u62 Z2787 62),Z6084,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3861,Z7003,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3868,Z7030,(R u1 Z11 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z4711 u117 117) u120 120),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z1971,(R Z5418 u93 93),Z1971,Z1971⟩,⟨(R u126 Z2816 126),Z6120,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z194,(R (R Z4132 u20 20) u84 84),(R (R (R Z7300 u16 16) u80 80) u99 99),Z194⟩,⟨(R u90 Z1328 90),(R Z4952 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2161,(R Z5537 u93 93),Z2161,Z2161⟩,⟨(R u121 Z3059 121),Z6432,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4319,Z7587,(R u1 Z401 1)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5067 u20 20) u84 84),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u126 Z2394 126),Z5681,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3413,(R Z6741 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z719 7),Z4486,(R Z7821 u99 99),(R u7 Z719 7)⟩,⟨Z1818,(R (R Z5167 u20 20) u84 84),Z1818,Z1818⟩,⟨Z2623,(R (R Z5832 u117 117) u120 120),Z2623,Z2623⟩,⟨Z3651,Z6861,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3914,Z7084,(R u65 Z27 65)⟩,⟨Z1103,(R (R (R Z4762 u20 20) u76 76) u84 84),Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z5441,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6208 u99 99),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z270,(R (R Z4160 u20 20) u84 84),(R (R (R Z7413 u16 16) u28 28) u80 80),Z270⟩,⟨Z1378,Z4980,Z1378,Z1378⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5566 u93 93),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u62 Z3191 62),Z6497,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u90 Z472 90),Z4363,(R Z7646 u28 28),(R u90 Z472 90)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5100 u20 20) u84 84),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R Z2451 u127 127),(R Z5705 u120 120),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3454,Z6777,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z827 1),(R Z4539 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u108 Z1861 108),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2664 u99 99),(R Z5864 u117 117),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3712,Z6909,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4036 u76 76) u117 117),Z7147,(R u1 Z43 1)⟩,⟨(R u7 Z1139 7),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2053,Z5471,Z2053,Z2053⟩,⟨(R u57 Z2939 57),Z6276,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4183 u20 20) u84 84),(R (R (R (R Z7446 u16 16) u28 28) u80 80) u99 99),(R u7 Z311 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5005,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2313,Z5600,Z2313,Z2313⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6580,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4408 u93 93) u117 117),Z7732,(R (R Z570 u28 28) u44 44)⟩,⟨Z1726,(R (R Z5120 u20 20) u84 84),Z1726,Z1726⟩,⟨(R u57 Z2518 57),(R Z5740 u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3521,Z6806,Z3521,Z3521⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z4582,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1908,(R (R Z5232 u93 93) u120 120),Z1908,Z1908⟩,⟨Z2706,Z5964,Z2706,Z2706⟩,⟨Z3764,(R (R (R Z6936 u16 16) u28 28) u80 80),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4092,Z7204,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z4909 u20 20) u84 84),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2083,(R Z5515 u93 93),Z2083,Z2083⟩,⟨(R u121 Z2963 121),(R (R Z6348 u16 16) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4226,(R (R Z7474 u16 16) u80 80),(R u7 Z337 7)⟩,⟨(R u62 Z1516 62),(R Z5038 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2358 62),(R Z5639 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3341,Z6672,Z3341,Z3341⟩⟩,⟨⟨(R Z650 u93 93),Z4452,(R Z7761 u28 28),(R Z650 u93 93)⟩,⟨Z1755,(R (R Z5140 u20 20) u84 84),Z1755,Z1755⟩,⟨Z2589,(R Z5775 u117 117),Z2589,Z2589⟩,⟨Z3610,Z6837,Z3610,Z3610⟩⟩,⟨⟨Z958,(R Z4663 u120 120),Z958,Z958⟩,⟨Z1945,Z5272,Z1945,Z1945⟩,⟨(R Z2741 u61 61),Z6036,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3827,Z6979,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R (R Z7053 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z1077,(R Z4722 u120 120),Z1077,Z1077⟩,⟨Z1975,(R Z5423 u93 93),Z1975,Z1975⟩,⟨Z2826,Z6140,Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4138 u20 20) u84 84),Z7309,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z4964,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2171,(R Z5543 u93 93),Z2171,Z2171⟩,⟨(R (R Z3093 u28 28) u64 64),Z6452,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4328,(R Z7612 u99 99),(R u65 Z415 65)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5071 u20 20) u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u63 Z2404 63),Z5687,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3425,Z6751,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),Z4491,(R Z7830 u99 99),(R u7 Z725 7)⟩,⟨Z1824,(R (R Z5172 u20 20) u84 84),Z1824,Z1824⟩,⟨Z2633,Z5841,Z2633,Z2633⟩,⟨Z3665,(R Z6867 u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3966,Z7120,(R u65 Z31 65)⟩,⟨Z1112,(R (R (R Z4766 u20 20) u76 76) u84 84),Z1112,Z1112⟩,⟨(R u71 Z2018 71),Z5447,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2885,Z6232,Z2885,Z2885⟩⟩,⟨⟨Z288,(R (R Z4168 u20 20) u84 84),(R (R Z7421 u16 16) u80 80),Z288⟩,⟨Z1386,Z4985,Z1386,Z1386⟩,⟨(R u108 (R u107 Z2274 107) 108),(R (R Z5573 u93 93) u117 117),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3195 126),Z6516,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4372 u93 93),Z7665,(R u90 Z485 90)⟩,⟨(R u1 Z1672 1),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R Z5713 u117 117),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3488,(R (R (R Z6783 u16 16) u28 28) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z843 65),Z4548,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1867 u99 99),Z5209,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2668,Z5878,Z2668,Z2668⟩,⟨Z3735,(R (R Z6917 u16 16) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4051 u20 20) u84 84),(R (R Z7173 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u7 Z1146 7),(R Z4842 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2058,(R Z5491 u120 120),Z2058,Z2058⟩,⟨(R u57 Z2946 57),(R (R Z6300 u16 16) u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4197 u93 93),(R (R (R Z7451 u16 16) u28 28) u80 80),(R u71 Z318 71)⟩,⟨Z1458,Z5010,Z1458,Z1458⟩,⟨(R Z2320 u61 61),Z5609,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6600,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z603,(R Z4414 u93 93),(R Z7739 u28 28),Z603⟩,⟨Z1735,(R (R (R Z5124 u20 20) u84 84) u120 120),Z1735,Z1735⟩,⟨(R u121 Z2547 121),(R (R Z5747 u117 117) u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3531,Z6812,Z3531,Z3531⟩⟩,⟨⟨(R u90 Z907 90),Z4627,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1921 u117 117),Z5240,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2716 u84 84),Z5980,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3780,(R (R Z6940 u16 16) u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4107 u117 117),(R Z7265 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z4914 u20 20) u84 84),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u121 Z2117 121),(R Z5519 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6376 u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4236,(R (R Z7482 u16 16) u80 80),(R u7 Z344 7)⟩,⟨(R u63 Z1557 63),(R Z5047 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u62 Z2365 62),(R Z5648 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3357,Z6708,Z3357,Z3357⟩⟩,⟨⟨(R Z675 u16 16),(R Z4458 u120 120),Z7774,(R Z675 u16 16)⟩,⟨Z1759,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1759,Z1759⟩,⟨Z2598,(R Z5780 u120 120),Z2598,Z2598⟩,⟨Z3616,(R (R Z6841 u28 28) u99 99),Z3616,Z3616⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z4680 u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1951,(R Z5288 u117 117),Z1951,Z1951⟩,⟨Z2772,Z6052,Z2772,Z2772⟩,⟨Z3831,Z6990,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R (R Z7071 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z1082,(R (R (R Z4753 u20 20) u76 76) u84 84),Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R Z5429 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2833 63),Z6152,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4143 u20 20) u84 84),(R Z7343 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1363 u28 28),(R Z4969 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2180,(R (R Z5547 u93 93) u117 117),Z2180,Z2180⟩,⟨Z3106,(R Z6468 u99 99),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z424 65),Z4344,Z7622,(R u65 Z424 65)⟩,⟨Z1637,(R (R Z5091 u20 20) u84 84),Z1637,Z1637⟩,⟨(R u63 Z2415 63),Z5693,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3434,Z6758,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z748 71),(R Z4500 u117 117),Z7848,(R u71 Z748 71)⟩,⟨Z1831,(R (R Z5176 u20 20) u84 84),Z1831,Z1831⟩,⟨Z2643,(R Z5850 u120 120),Z2643,Z2643⟩,⟨Z3675,Z6876,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z35,(R Z3990 u76 76),Z7127,Z35⟩,⟨(R Z1123 u94 94),(R (R Z4799 u76 76) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2030,Z5452,Z2030,Z2030⟩,⟨Z2897,Z6245,Z2897,Z2897⟩⟩,⟨⟨Z293,(R (R (R Z4174 u20 20) u84 84) u117 117),(R (R Z7436 u16 16) u80 80),Z293⟩,⟨Z1390,Z4992,Z1390,Z1390⟩,⟨(R u108 Z2285 108),(R (R Z5578 u93 93) u120 120),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u126 Z3202 126),(R Z6536 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z496,(R Z4390 u93 93),(R Z7688 u28 28),Z496⟩,⟨(R u65 Z1695 65),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2485 108),Z5727,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3498,(R (R Z6788 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z851 65),Z4570,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1885,(R Z5222 u93 93),Z1885,Z1885⟩,⟨Z2674,Z5906,Z2674,Z2674⟩,⟨Z3754,(R Z6922 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,(R (R (R Z7192 u16 16) u28 28) u80 80),(R u65 Z68 65)⟩,⟨Z1191,(R (R Z4856 u76 76) u120 120),Z1191,Z1191⟩,⟨Z2071,(R Z5499 u117 117),Z2071,Z2071⟩,⟨(R u121 Z2955 121),(R (R (R Z6312 u16 16) u28 28) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4202,(R (R (R Z7461 u16 16) u80 80) u99 99),(R u71 Z324 71)⟩,⟨(R Z1470 u61 61),(R Z5017 u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2342,(R Z5614 u120 120),Z2342,Z2342⟩,⟨Z3325,Z6628,Z3325,Z3325⟩⟩,⟨⟨Z620,Z4428,(R Z7743 u28 28),Z620⟩,⟨Z1743,(R (R Z5130 u20 20) u84 84),Z1743,Z1743⟩,⟨Z2566,Z5762,Z2566,Z2566⟩,⟨Z3572,Z6820,Z3572,Z3572⟩⟩,⟨⟨(R Z913 u84 84),(R Z4636 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1925,Z5245,Z1925,Z1925⟩,⟨Z2723,Z5996,Z2723,Z2723⟩,⟨Z3801,Z6950,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4112 u120 120),Z7278,(R Z162 u20 20)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5525 u93 93),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3022 57),Z6400,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4242 u120 120),Z7510,(R u71 Z366 71)⟩,⟨(R u63 Z1566 63),(R (R Z5058 u20 20) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2380 126),(R Z5659 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3376,Z6719,Z3376,Z3376⟩⟩,⟨⟨Z683,Z4464,Z7789,Z683⟩,⟨Z1763,(R (R Z5150 u20 20) u84 84),Z1763,Z1763⟩,⟨(R Z2607 u122 122),Z5817,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3620,(R Z6849 u99 99),Z3620,Z3620⟩⟩,⟨⟨Z1038,Z4686,Z1038,Z1038⟩,⟨Z1956,Z5296,Z1956,Z1956⟩,⟨(R u62 Z2781 62),Z6072,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3858,(R Z6995 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R (R (R Z7075 u16 16) u80 80) u99 99),(R u65 Z23 65)⟩,⟨Z1090,(R (R (R Z4757 u20 20) u76 76) u84 84),Z1090,Z1090⟩,⟨(R u7 Z1992 7),Z5435,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2842 63),Z6184,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z265,(R (R Z4150 u20 20) u84 84),(R (R (R Z7404 u16 16) u80 80) u99 99),Z265⟩,⟨Z1373,(R (R Z4975 u93 93) u117 117),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5560 u93 93),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u108 Z3117 108),Z6488,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z436,(R Z4356 u117 117),Z7634,Z436⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5096 u20 20) u84 84),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u107 Z2432 107),(R Z5699 u120 120),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3446,(R (R Z6764 u16 16) u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z814 1),Z4523,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z1855 108),(R (R Z5181 u20 20) u84 84),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2660 u99 99),(R (R Z5857 u117 117) u120 120),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3696,Z6896,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4018 u76 76),(R Z7138 u99 99),(R u1 Z39 1)⟩,⟨(R Z1128 u94 94),(R (R Z4814 u76 76) u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2047,(R Z5461 u120 120),Z2047,Z2047⟩,⟨(R Z2904 u64 64),Z6260,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z297,(R (R (R Z4178 u20 20) u84 84) u120 120),(R (R Z7442 u16 16) u80 80),Z297⟩,⟨(R u90 Z1421 90),(R Z4999 u120 120),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2304,(R Z5594 u117 117),Z2304,Z2304⟩,⟨(R u63 Z3230 63),(R Z6560 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4402 u93 93),(R Z7705 u99 99),(R Z519 u43 43)⟩,⟨Z1712,(R (R Z5115 u20 20) u84 84),Z1712,Z1712⟩,⟨(R Z2504 u80 80),(R Z5734 u117 117),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3505,Z6794,Z3505,Z3505⟩⟩,⟨⟨Z859,(R Z4576 u117 117),Z859,Z859⟩,⟨Z1895,(R Z5227 u93 93),Z1895,Z1895⟩,⟨Z2683,Z5934,Z2683,Z2683⟩,⟨Z3759,Z6931,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z87,Z4072,(R (R Z7199 u16 16) u80 80),Z87⟩,⟨(R Z1205 u20 20),(R (R Z4904 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2079 u120 120),(R Z5509 u93 93),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2959 121),(R (R Z6328 u16 16) u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4210,(R (R Z7467 u16 16) u80 80),(R u71 Z331 71)⟩,⟨(R u62 Z1504 62),(R Z5032 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2348,(R Z5628 u117 117),Z2348,Z2348⟩,⟨Z3331,(R Z6648 u99 99),Z3331,Z3331⟩⟩,⟨⟨Z629,Z4443,(R (R Z7753 u28 28) u99 99),Z629⟩,⟨Z1750,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1750,Z1750⟩,⟨Z2584,Z5768,Z2584,Z2584⟩,⟨Z3593,Z6830,Z3593,Z3593⟩⟩,⟨⟨(R Z940 u20 20),Z4642,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1929,Z5256,Z1929,Z1929⟩,⟨Z2731,Z6012,Z2731,Z2731⟩,⟨Z3808,Z6969,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4123 u20 20) u84 84),(R (R Z7295 u16 16) u80 80),(R Z189 u76 76)⟩,⟨(R u121 Z1277 121),Z4924,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2141,(R Z5530 u93 93),Z2141,Z2141⟩,⟨(R u121 Z3046 121),Z6416,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,Z4248,Z7566,Z387⟩,⟨Z1585,(R (R Z5062 u20 20) u84 84),Z1585,Z1585⟩,⟨(R u126 Z2388 126),Z5666,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3385,Z6729,Z3385,Z3385⟩⟩,⟨⟨(R Z703 u94 94),Z4474,Z7806,(R Z703 u94 94)⟩,⟨(R Z1787 u43 43),(R (R (R Z5154 u20 20) u84 84) u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2612 u122 122),(R Z5824 u117 117),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3644,Z6854,Z3644,Z3644⟩⟩,⟨⟨Z1047,(R Z4698 u120 120),Z1047,Z1047⟩,⟨Z1963,(R Z5304 u120 120),Z1963,Z1963⟩,⟨(R u62 Z2789 62),Z6092,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3862,Z7007,Z3862,Z3862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36674 ok36674)
