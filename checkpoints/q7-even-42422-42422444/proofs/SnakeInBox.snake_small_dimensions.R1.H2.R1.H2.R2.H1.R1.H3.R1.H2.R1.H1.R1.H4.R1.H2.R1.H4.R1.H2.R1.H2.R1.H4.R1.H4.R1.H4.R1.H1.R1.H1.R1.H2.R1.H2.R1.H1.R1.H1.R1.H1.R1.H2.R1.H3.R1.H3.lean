import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s36839 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473785) (lf 7305793463174249873470) (lf 155653)) (node (lf 55528088969251) (lf 7379562404179991855128) (lf 55528088969251) (lf 55528088969251)) (node (lf 936859236700815496) (lf 7379562415175108132908) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9150666052579048063176) (lf 8265123241897275113548) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1663115) (lf 112155286634503) (lf 1663115) (lf 1663115)) (node (lf 129753983303820) (lf 7527046286976412385308) (lf 129753983303820) (lf 129753983303820)) (node (lf 16040730831) (lf 8855274924974350483510) (lf 16040730831) (lf 16040730831)) (node (lf 132507192107217) (lf 9150666053121420951658) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161240211) (lf 918839882200645639) (lf 14161240211) (lf 14161240211)) (node (lf 2039991) (lf 9150548916650155622428) (lf 2039991) (lf 2039991)) (node (lf 118211594469526) (lf 7527172404258653405242) (lf 118211594469526) (lf 118211594469526)) (node (lf 3244303) (lf 91268860657676) (lf 3244303) (lf 3244303))) (node (node (lf 14832378013) (lf 1080990363466727526) (lf 14832378013) (lf 14832378013)) (node (lf 13624713411) (lf 918844280247222312) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976714698912) (lf 8412679173491640680512) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375445) (lf 104464342564896) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1204363) (lf 819738704125280280) (lf 1071984267817238596) (lf 1204363)) (node (lf 127005875364007) (lf 8633977029991542095896) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314768067) (lf 8633977040986658373676) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962027) (lf 9150621000632472748108) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7527046286980976582794) (lf 864785695515344940) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 8412535038512355262492) (lf 11745452199) (lf 11745452199)) (node (lf 53331750363153) (lf 8486403093894271664182) (lf 53331750363153) (lf 53331750363153)) (node (lf 974899) (lf 792708304429416456) (lf 974899) (lf 974899))) (node (node (lf 84023517546408279848181766) (lf 1080969473014235200) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 32439015923739) (lf 9150620974244193681436) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066907) (lf 9150503897146556252218) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178789) (lf 15570403340) (lf 3178789) (lf 3178789))) (node (node (lf 10671579287) (lf 8855139800492854706200) (lf 10671579287) (lf 10671579287)) (node (lf 97926681079912863791333380) (lf 1008923970718318632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772442787) (lf 8486529200181396406336) (lf 15772442787) (lf 15772442787)) (node (lf 3539291) (lf 11811553316) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1155205) (lf 819740903148535836) (lf 1155205) (lf 1155205)) (node (lf 90068884478223274941366282) (lf 8412724187497681911832) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301387) (lf 8855401020266358947884) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676909) (lf 8855473100950141190230) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695919) (lf 1116987274916986924) (lf 1695919) (lf 1695919)) (node (lf 91880723694654925561987088) (lf 7379562406379015110684) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085524113) (lf 8634040096878999814198) (lf 123709085524113) (lf 123709085524113)) (node (lf 25233924214) (lf 107761266884616) (lf 25233924214) (lf 25233924214))) (node (node (lf 153933775577096) (lf 981896878281670732) (lf 153933775577096) (lf 153933775577096)) (node (lf 35738356244535) (lf 837769590141796392) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034775) (lf 8634085135074296856634) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 1044931880639922198) (lf 3178801) (lf 3178801))) (node (node (lf 53330676293649) (lf 6862963498122637312024) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630687899719) (lf 1053967664244621352) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808365639) (lf 8855355999663247949896) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359079) (lf 8781442903887011250214) (lf 3359079) (lf 3359079)))) (node (node (node (lf 79791760533807327459983364) (lf 1035913685262712860) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 837755296490520604) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 9150611975841031946284) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192058063) (lf 8634103170363527299168) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14026940557) (lf 1080963975187660854) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 8855337961075482624028) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 8634112154473037873206) (lf 14430134419) (lf 14430134419)) (node (lf 3318163) (lf 6272568601973985820684) (lf 3318163) (lf 3318163))) (node (node (lf 120409073885339) (lf 1080981567373705302) (lf 120409073885339) (lf 120409073885339)) (node (lf 7084410014100092207262) (lf 981886979388424232) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967070879) (lf 8265042170506912530496) (lf 14967070879) (lf 14967070879)) (node (lf 3178821) (lf 96767358402586) (lf 3178821) (lf 3178821))) (node (node (lf 123708011454609) (lf 8264961083723387158552) (lf 123708011454609) (lf 123708011454609)) (node (lf 1646665) (lf 8412535047308448284716) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 9150593976835685220424) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408241) (lf 111062083518506) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 286739) (lf 3219847) (lf 114361960628286) (lf 286739)) (node (lf 10773096719422698307588) (lf 8265006119719660945432) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1044949476249731208) (lf 8265006130714777223212) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1117024664621465800) (lf 8855419052257054507084) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 81000833945388945089052676) (lf 119855827861544) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 8412490002516081475612) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 7896071254737473241142) (lf 14966972615) (lf 14966972615)) (node (lf 132507191877809) (lf 6493884492663606050824) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1253509) (lf 963875882702389312) (lf 1253509) (lf 1253509)) (node (lf 1581209) (lf 9150566931048665137180) (lf 1581209) (lf 1581209)) (node (lf 52232909905947) (lf 8412616119798322495546) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227927) (lf 1044928581433901068) (lf 3227927) (lf 3227927))) (node (node (lf 2214846491) (lf 1117021359509012586) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 1053952271081603112) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 9150548936441364922432) (lf 6913040483) (lf 6913040483)) (node (lf 3490133) (lf 108862389141536) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597587) (lf 918817895927611416) (lf 15570878534) (lf 1597587)) (node (lf 1035927981531652230) (lf 8412634115505134338072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058123378647646346) (lf 8043699245025388494892) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1071986469458690218) (lf 8412697199984778100822) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187975) (lf 963864887317676076) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 9150404801462079504412) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 7896125297933001785398) (lf 123709085573325) (lf 123709085573325)) (node (lf 1666396739890462770) (lf 6272640657369000624136) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 118209782145171) (lf 963880280480464968) (lf 118209782145171) (lf 118209782145171)) (node (lf 12752216218) (lf 837764092583575592) (lf 12752216218) (lf 12752216218)) (node (lf 999920078253867162) (lf 8486466146488078221370) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211559) (lf 1044919786011836438) (lf 3211559) (lf 3211559))) (node (node (lf 14966579351) (lf 864774695634141208) (lf 14966579351) (lf 14966579351)) (node (lf 125907840344261) (lf 1080981565829988392) (lf 125907840344261) (lf 125907840344261)) (node (lf 195719848542244) (lf 8634112159970596012096) (lf 195719848542244) (lf 195719848542244)) (node (lf 3408225) (lf 127556502716452) (lf 3408225) (lf 3408225)))) (node (node (node (lf 73735) (lf 900805696441352220) (lf 73735) (lf 73735)) (node (lf 129204227498147) (lf 9150593950447406153752) (lf 129204227498147) (lf 129204227498147)) (node (lf 130305886871749) (lf 8486484153190006341676) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856929895) (lf 9150666042126304673878) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214731789) (lf 900819990092513334) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849709) (lf 8412580074508629049372) (lf 132503030849709) (lf 132503030849709)) (node (lf 8265082710607389065360) (lf 8634058111277509328950) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1933532) (lf 111059801817096) (lf 1933532) (lf 1933532))) (node (node (lf 10805780617) (lf 1035940071326973963) (lf 10805780617) (lf 10805780617)) (node (lf 106115691405495) (lf 963870381587218472) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913153249393756520478) (lf 8634103149472806371386) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3359031) (lf 7453367393773962166294) (lf 3359031) (lf 3359031))) (node (node (lf 87046201075363972919787536) (lf 7895981166252251250712) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 98531217785703672605851654) (lf 1080990361923141672) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400242012121219142) (lf 8412679177889687191624) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539303) (lf 111061815083046) (lf 3539303) (lf 3539303)))) (node (node (node (lf 7379382255801213173892) (lf 1080949681536499740) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 24741897609229) (lf 963856087935942684) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 8855491092258906521644) (lf 5436465223) (lf 5436465223)) (node (lf 16040943823) (lf 8855473106447699329120) (lf 16040943823) (lf 16040943823))) (node (node (lf 11879587985) (lf 981886982677020730) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 8265060165114212745244) (lf 34638307581975) (lf 34638307581975)) (node (lf 22817685572) (lf 9150639002936354357302) (lf 22817685572) (lf 22817685572)) (node (lf 3547567) (lf 7674521151578461880332) (lf 3547567) (lf 3547567))) (node (node (lf 8043618172539944263818) (lf 1035947767908483083) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1441187619047604256) (lf 1053944574500093992) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843297) (lf 8855337980866691924032) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 108861986488346) (lf 3293511) (lf 3293511))) (node (node (lf 8265006124671624773776) (lf 9150404799263056248856) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535120437257) (lf 9150404810258172526636) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071984270166769830) (lf 9150611991234194735176) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3506545) (lf 107763951239216) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1138821) (lf 117656804573195) (lf 111063828348996) (lf 1138821)) (node (lf 30239724216359) (lf 8855301930079440338968) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 8855301941074556616748) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545429098570) (lf 8634085144969901506636) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112710479126669) (lf 128651921014824) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 9150359765465805717532) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 8633941017687197483062) (lf 1712209) (lf 1712209)) (node (lf 132506789224625) (lf 1044917586049024008) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 30238247673875) (lf 1026926277217255488) (lf 30238247673875) (lf 30238247673875)) (node (lf 136352328237208) (lf 8855446047466539712540) (lf 136352328237208) (lf 136352328237208)) (node (lf 1558297154224209946) (lf 9150485882748046737466) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408153) (lf 7453340366678639755276) (lf 3408153) (lf 3408153))) (node (node (lf 2080595991) (lf 6862891440528599253016) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 981896874993221672) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 8634058116775067467840) (lf 15504023779) (lf 15504023779)) (node (lf 3424599) (lf 15570567200) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483101701) (lf 1008889888743620632) (lf 15570960464) (lf 2483101701)) (node (lf 26940786647049) (lf 9150503878454858579992) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921869) (lf 8633995055385167888428) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177963) (lf 9150566962934502342742) (lf 16175177963) (lf 16175177963))) (node (node (lf 1302667) (lf 1008900883591462956) (lf 1302667) (lf 1302667)) (node (lf 35737416605737) (lf 7896044218846057807900) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353743) (lf 8486421108292781178934) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147479) (lf 6494019600652427411464) (lf 8121147479) (lf 8121147479))) (node (node (lf 7896026202252887867526) (lf 1026930675532202056) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 532539) (lf 963864884028997672) (lf 532539) (lf 532539)) (node (lf 15101305051) (lf 8265123232001670463546) (lf 15101305051) (lf 15101305051)) (node (lf 3408169) (lf 792716001010810902) (lf 3408169) (lf 3408169))) (node (node (lf 18144022470681) (lf 981868287690604568) (lf 18144022470681) (lf 18144022470681)) (node (lf 1026932878649893058) (lf 1053962166686400552) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108474425541) (lf 9150639008433912496192) (lf 128108474425541) (lf 128108474425541)) (node (lf 3514795) (lf 127557308121124) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122439) (lf 918820095219302428) (lf 1122439) (lf 1122439)) (node (lf 129205167055019) (lf 9150611964845915668504) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912724033677) (lf 8412724198492798189612) (lf 114912724033677) (lf 114912724033677)) (node (lf 110620845065368920025317422) (lf 9150593986731289870426) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288473609) (lf 1008906381149601846) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 9150449837458353291292) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609772716176) (lf 8486511180285328752694) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1818814) (lf 122054918258696) (lf 1818814) (lf 1818814))) (node (node (lf 50031738724379) (lf 1117004865827602443) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575607) (lf 1035927976698888232) (lf 12953575607) (lf 12953575607)) (node (lf 123710025195679) (lf 8855473085556978401338) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506491) (lf 7674755344256643710998) (lf 3506491) (lf 3506491))) (node (node (lf 123708011454623) (lf 8486276976612030644248) (lf 123708011454623) (lf 123708011454623)) (node (lf 127007486189767) (lf 1117024657037197352) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608643271) (lf 8265123239698251857992) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457387) (lf 122056931524646) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1138699) (lf 94567328481320) (lf 1138699) (lf 1138699)) (node (lf 3020201997) (lf 1035913683047612444) (lf 3020201997) (lf 3020201997)) (node (lf 6375989323) (lf 7379535399074901999670) (lf 6375989323) (lf 6375989323)) (node (lf 8855513644349823500462) (lf 9150666047623862812768) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1204243) (lf 1026922976333217803) (lf 1204243) (lf 1204243)) (node (lf 11437512780695877238806) (lf 8855355975473992138780) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641372183) (lf 7896071256936496496698) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260681) (lf 7010456379322219577356) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236557) (lf 1035951068658057312) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953460897) (lf 918839882200645672) (lf 12953460897) (lf 12953460897)) (node (lf 1585320401457250336) (lf 8265060184905422045248) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490121) (lf 10737713184) (lf 3490121) (lf 3490121))) (node (node (lf 2617548835) (lf 7896044216647034552344) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614661) (lf 7896044227642150830124) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608659657) (lf 8855491107652069310536) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473779) (lf 111062486171696) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1138823) (lf 702645113813434392) (lf 122058944790596) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 8043681219631762702360) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 8043681230626878980140) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407546245323) (lf 8855464088253328293964) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 112711552966797) (lf 819749699241558060) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702699) (lf 7527091322972686172188) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 7896107283534492270646) (lf 53331750395977) (lf 53331750395977)) (node (lf 1085498367650955440) (lf 6493974564656153624584) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 47832446984211) (lf 1053947874981527616) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959840795) (lf 8855464061865049227292) (lf 3959840795) (lf 3959840795)) (node (lf 122610379350219) (lf 8412634134196832010298) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277083) (lf 1044942875085275148) (lf 3277083) (lf 3277083))) (node (node (lf 10805829787) (lf 8264843990133075312664) (lf 10805829787) (lf 10805829787)) (node (lf 55530505183301) (lf 1053954470104891432) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772475619) (lf 8486511185782886891584) (lf 15772475619) (lf 15772475619)) (node (lf 3391835) (lf 11140382756) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630814725) (lf 1080947482513244184) (lf 4630814725) (lf 4630814725)) (node (lf 1333091880732491784) (lf 9150548914451132366872) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1495239061920104460) (lf 8265105209906579554348) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175177957) (lf 8634103164865969160278) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433735) (lf 1035922479140667403) (lf 1433735) (lf 1433735)) (node (lf 62125695672337) (lf 8486340029205837201436) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353741) (lf 8043744286519220420662) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986667575) (lf 8191147077034557440008) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619768329) (lf 1080973870792310856) (lf 18143619768329) (lf 18143619768329)) (node (lf 532509) (lf 1035922479140667432) (lf 532509) (lf 532509)) (node (lf 15101304989) (lf 8855419042361449857082) (lf 15101304989) (lf 15101304989)) (node (lf 3195179) (lf 91269531746326) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293661) (lf 1053925882802274328) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026932878448541828) (lf 1053965465221333032) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 127558718603460) (lf 8265060189303468556360) (lf 127558718603460) (lf 127558718603460)) (node (lf 3424613) (lf 127558247759908) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122313) (lf 1026906483658555399) (lf 1122313) (lf 1122313)) (node (lf 8633913991695816810634) (lf 9150638986443679940632) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130305886822541) (lf 9150593961442522431532) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194347) (lf 9150621008329054142554) (lf 16175194347) (lf 16175194347))) (node (node (lf 5436219409) (lf 1053942375476805639) (lf 5436219409) (lf 5436219409)) (node (lf 1080961229026328720) (lf 8265042150715703230492) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 679955) (lf 8486529194683838267446) (lf 679955) (lf 679955)) (node (lf 3187075) (lf 1071984263790706696) (lf 3187075) (lf 3187075))) (node (node (lf 102815008792731) (lf 1026938371845161046) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325103) (lf 864793387331960872) (lf 12819325103) (lf 12819325103)) (node (lf 15101321375) (lf 9150666026733141884986) (lf 15101321375) (lf 15101321375)) (node (lf 3350935) (lf 15570485270) (lf 3350935) (lf 3350935))) (node (node (lf 123705863938193) (lf 6863008534118911098904) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486430125394151096454) (lf 7527091331768779194412) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608413863) (lf 9150566955237920948296) (lf 128108608413863) (lf 128108608413863)) (node (lf 3285391) (lf 1044931881982099498) (lf 3285391) (lf 3285391)))) (node (node (node (lf 614411) (lf 105562176487464) (lf 614411) (lf 614411)) (node (lf 130304007577741) (lf 6715389547731715719196) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 8264979114614571089974) (lf 7449862223) (lf 7449862223)) (node (lf 202317723713584) (lf 9150639028225121796196) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1269907) (lf 1116994971229945914) (lf 1269907) (lf 1269907)) (node (lf 12282290327) (lf 8412679153700431380508) (lf 12282290327) (lf 12282290327)) (node (lf 122609976631495) (lf 8486367067296275890234) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244301) (lf 6272613637970259607564) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682651) (lf 1117015861950873696) (lf 121506840682651) (lf 121506840682651)) (node (lf 5570601027) (lf 1026926274868150312) (lf 5570601027) (lf 5570601027)) (node (lf 123710025113761) (lf 8855355995265201438784) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391821) (lf 1044926383752790048) (lf 3391821) (lf 3391821))) (node (node (lf 15235080355) (lf 8486340027006813945880) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035269) (lf 8486340038001930223660) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803301) (lf 8412679180088710447180) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375481) (lf 122057602613296) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 107764890763326) (lf 286725)) (node (lf 24741763391493) (lf 7527136356769936703512) (lf 24741763391493) (lf 24741763391493)) (node (lf 8560226109437932765320) (lf 7527136367765052981292) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117024664621465828) (lf 8412697194487219961932) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1155085) (lf 112159246352424) (lf 1155085) (lf 1155085)) (node (lf 129754184654988) (lf 7895981168451274506268) (lf 129754184654988) (lf 129754184654988)) (node (lf 13893198023) (lf 9150422830154240180278) (lf 13893198023) (lf 13893198023)) (node (lf 132507192107185) (lf 5903588682303826657288) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1253523) (lf 918839886160166976) (lf 1253523) (lf 1253523)) (node (lf 12953510041) (lf 8412697168098940895260) (lf 12953510041) (lf 12953510041)) (node (lf 122060220711062) (lf 7896107285733515526202) (lf 122060220711062) (lf 122060220711062)) (node (lf 3293455) (lf 1044926382410612748) (lf 3293455) (lf 3293455))) (node (node (lf 14832345229) (lf 1080990361923141643) (lf 14832345229) (lf 14832345229)) (node (lf 14161584323) (lf 963880277192015912) (lf 14161584323) (lf 14161584323)) (node (lf 123709957996704) (lf 8486466149786613104704) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391829) (lf 7674728328156437577760) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335435) (lf 837753102634795032) (lf 111063962566726) (lf 1335435)) (node (lf 819750800901554310) (lf 8855337958876459368472) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8043708269824413548682) (lf 8855337969871575646252) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411765419) (lf 9150639015030982262860) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7527046286980775231620) (lf 864785695783780396) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 8486322014807327686684) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192721) (lf 8633977046484216512566) (lf 62128917192721) (lf 62128917192721)) (node (lf 811091) (lf 882780298319003656) (lf 811091) (lf 811091))) (node (node (lf 84023517546408279781031942) (lf 1116998269764829248) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11584834533905444192282) (lf 9150638988642703196188) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610245001371) (lf 8043744288718243676218) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195173) (lf 130851279847436) (lf 3195173) (lf 3195173))) (node (node (lf 12819095707) (lf 9150287705672744402968) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342723) (lf 1026938369496236072) (lf 112713432342723) (lf 112713432342723)) (node (lf 8634112179769926238370) (lf 8634103152771341254720) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3318163) (lf 127555160375332) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 819740903416971292) (lf 13221601413) (lf 13221601413)) (node (lf 102816082665643) (lf 8486511163792654336024) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323595) (lf 9150548925446248644652) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906480301) (lf 9150621006130030886998) (lf 15906480301) (lf 15906480301))) (node (node (lf 7600842271574581133446) (lf 837769595309211702) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91882494582086001678942224) (lf 7527136358968959959068) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178546321) (lf 8855401025763917086774) (lf 132505178546321) (lf 132505178546321)) (node (lf 3080313) (lf 1044942874816839688) (lf 3080313) (lf 3080313))) (node (node (lf 10805780631) (lf 1008918475777507404) (lf 10805780631) (lf 10805780631)) (node (lf 35738356211759) (lf 864791188308672552) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034767) (lf 8855446063959214129210) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211569) (lf 8781442895090918227990) (lf 3211569) (lf 3211569))) (node (node (lf 87045020344130017658339344) (lf 7084324427007554584600) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 56630687883331) (lf 1080989262411497512) (lf 56630687883331) (lf 56630687883331)) (node (lf 56631493189671) (lf 9150503904843137646664) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408231) (lf 7305793449980110340134) (lf 3408231) (lf 3408231)))) (node (node (node (lf 79791760605864921497911300) (lf 1035913683047514123) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288703019) (lf 864776894657396764) (lf 3288703019) (lf 3288703019)) (node (lf 8707854107422429315212) (lf 8634112148975479734316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194319) (lf 8855464099248444571744) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805715081) (lf 1080963975456096310) (lf 10805715081) (lf 10805715081)) (node (lf 3691405347) (lf 9150485866255372320796) (lf 3691405347) (lf 3691405347)) (node (lf 14698569923) (lf 8855473083357955145782) (lf 14698569923) (lf 14698569923)) (node (lf 3326211) (lf 6493929530858903093260) (lf 3326211) (lf 3326211))) (node (node (lf 120409073868947) (lf 1080981567642140758) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581121) (lf 1008908577555300392) (lf 1581121) (lf 1581121)) (node (lf 14967038159) (lf 8412616123096857378880) (lf 14967038159) (lf 14967038159)) (node (lf 3162439) (lf 1044931880908357658) (lf 3162439) (lf 3162439))) (node (node (lf 7084274890716363292816) (lf 8412535036313332006936) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 44535120453701) (lf 8486322023603420708908) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071984270166999238) (lf 8486529204579442917448) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3441009) (lf 114360618450986) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548899) (lf 3416479) (lf 15570812990) (lf 548899)) (node (lf 88255274378863047984037892) (lf 8412580072309605793816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 8412580083304722071596) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449416) (lf 9150566957436944203852) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 81000834017446539126980612) (lf 123154362794024) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 8486276978811053899804) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 8043645207327418089526) (lf 16040714439) (lf 16040714439)) (node (lf 132507057856721) (lf 76974940848136) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1286277) (lf 981890280943468608) (lf 1286277) (lf 1286277)) (node (lf 2040001) (lf 8412724189696705167388) (lf 2040001) (lf 2040001)) (node (lf 52232909840411) (lf 8486403096093294919738) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 7305703363693911605260) (lf 3277079) (lf 3277079))) (node (node (lf 2214846487) (lf 1117024658043895920) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 1080973869248479272) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 8265123235300205346880) (lf 7181475939) (lf 7181475939)) (node (lf 3539285) (lf 111061412429856) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597603) (lf 963853892201398296) (lf 130855172161606) (lf 1597603)) (node (lf 26940786663461) (lf 8486421091800106762264) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478159274122) (lf 8265060173910305767468) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071986469458493610) (lf 8486484176279750525014) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302673) (lf 963864887586111532) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 7084387479601361141788) (lf 16040583343) (lf 16040583343)) (node (lf 132505178595533) (lf 8043699250522946633782) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859795) (lf 7305658325498614562824) (lf 1859795) (lf 1859795))) (node (node (lf 118209782210711) (lf 981894678989979720) (lf 118209782210711) (lf 118209782210711)) (node (lf 104466155389082) (lf 864785690750451752) (lf 104466155389082) (lf 104466155389082)) (node (lf 999920078253801626) (lf 8634040099078023069754) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227943) (lf 87970996813846) (lf 3227943) (lf 3227943))) (node (node (lf 14966841503) (lf 900803493189976088) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342661) (lf 1117010363385823272) (lf 112713432342661) (lf 112713432342661)) (node (lf 1603336999258325028) (lf 8855473088855513284672) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440993) (lf 13288128548) (lf 3440993) (lf 3440993)))) (node (node (node (lf 188423) (lf 900805692213133323) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 8486529178191163850776) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713566560397) (lf 8634058105779951190060) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929839) (lf 8412724223781565628506) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288473613) (lf 918834388602028086) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607919) (lf 8486367050803601473564) (lf 132504104607919) (lf 132504104607919)) (node (lf 8855378520966094717072) (lf 8855419040162426601526) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16040845503) (lf 114358336749576) (lf 16040845503) (lf 16040845503))) (node (node (lf 1319065) (lf 1080976069815566412) (lf 1319065) (lf 1319065)) (node (lf 106115691405487) (lf 981884780365135912) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195735) (lf 8855464078357723643962) (lf 123710025195735) (lf 123710025195735)) (node (lf 3408183) (lf 7674728322658879438870) (lf 3408183) (lf 3408183))) (node (node (lf 106113677910173) (lf 8043555118842196099096) (lf 106113677910173) (lf 106113677910173)) (node (lf 113812943986883) (lf 1117019159478976552) (lf 113812943986883) (lf 113812943986883)) (node (lf 13208400242012121219110) (lf 8486466154184659615816) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359083) (lf 1044946175365038118) (lf 3359083) (lf 3359083)))) (node (node (node (lf 900799099506311300) (lf 1080949681804935196) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3020251149) (lf 981870486713860124) (lf 3020251149) (lf 3020251149)) (node (lf 6376005711) (lf 9150638997438796218412) (lf 6376005711) (lf 6376005711)) (node (lf 16040943791) (lf 9150621011627589025888) (lf 16040943791) (lf 16040943791))) (node (node (lf 14027071633) (lf 1008908580172857402) (lf 14027071633) (lf 14027071633)) (node (lf 11437260579116744491030) (lf 8412634117704157593628) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2785362) (lf 9150666024534118629430) (lf 2785362) (lf 2785362)) (node (lf 3178761) (lf 82472767504396) (lf 3178761) (lf 3178761))) (node (node (lf 8043618171440365453450) (lf 1080983766396960858) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575601) (lf 1080966172666970152) (lf 12953575601) (lf 12953575601)) (node (lf 53332689952801) (lf 9150485886046581620800) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342663) (lf 15570518042) (lf 3342663) (lf 3342663))) (node (node (lf 8265006124671624741008) (lf 7084387477402337886232) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1477224663142154308) (lf 7084387488397454164012) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1071983720075411622) (lf 8634112164368642523208) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359091) (lf 1044942877501194288) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204357) (lf 123154362793995) (lf 1044946177378304068) (lf 1204357)) (node (lf 56628540153895) (lf 9150449835259330035736) (lf 56628540153895) (lf 56628540153895)) (node (lf 99739700883462732043010058) (lf 9150449846254446313516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545429098538) (lf 8855446073854818779212) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112711552868493) (lf 131950455947304) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 6863008536317934354460) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412361) (lf 8855301946572114755638) (lf 53331750412361) (lf 53331750412361)) (node (lf 1085498367919587536) (lf 84671522357256) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 30238650343447) (lf 1026926277485690944) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 9150593952646429409308) (lf 1531963) (lf 1531963)) (node (lf 1558295504352788506) (lf 7896125300132025040954) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424537) (lf 104463000387596) (lf 3424537) (lf 3424537))) (node (node (lf 4228112411) (lf 7084252369413516525592) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 1008918473160097832) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 8855419045659984740416) (lf 15772459235) (lf 15772459235)) (node (lf 3473751) (lf 130852622024736) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4630585349) (lf 1026904286984699928) (lf 15571075166) (lf 4630585349)) (node (lf 1333091880732508196) (lf 8265105198911463276568) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 42336231399437) (lf 8855355984270085161004) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726117) (lf 8412724221582542372950) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433739) (lf 1008900883859898412) (lf 1433739) (lf 1433739)) (node (lf 26941055115281) (lf 8043618171436002656284) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085556937) (lf 8633995060882726027318) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147447) (lf 93467615510536) (lf 8121147447) (lf 8121147447))) (node (node (lf 7896026205551489900678) (lf 1035937874518523976) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 483373) (lf 981879282806915112) (lf 483373) (lf 483373)) (node (lf 14832853197) (lf 8412697184591615311930) (lf 14832853197) (lf 14832853197)) (node (lf 3424553) (lf 10066624534) (lf 3424553) (lf 3424553))) (node (node (lf 53328528793625) (lf 1008889885857480728) (lf 53328528793625) (lf 53328528793625)) (node (lf 918844288368394372) (lf 1080983764853276712) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 130307766132933) (lf 9150666030031676768320) (lf 130307766132933) (lf 130307766132933)) (node (lf 3539297) (lf 14898937892) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1237127) (lf 963856091224653852) (lf 1237127) (lf 1237127)) (node (lf 129205167022243) (lf 8634112137980363456536) (lf 129205167022243) (lf 129205167022243)) (node (lf 121510062301325) (lf 8486511174787770613804) (lf 121510062301325) (lf 121510062301325)) (node (lf 13503521126143398363182) (lf 8486529214475047567450) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5435957257) (lf 1026920779659116598) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607889) (lf 7527172387765978988572) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728595) (lf 8634085132875273601078) (lf 1728595) (lf 1728595)) (node (lf 15973728446) (lf 15570370568) (lf 15973728446) (lf 15973728446))) (node (node (lf 50031738740763) (lf 1117004867103031372) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575599) (lf 1053942375476805672) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 9150620990736868098106) (lf 15101321431) (lf 15101321431)) (node (lf 3522875) (lf 111060741341206) (lf 3522875) (lf 3522875))) (node (node (lf 106113677893785) (lf 8633850929201975492632) (lf 106113677893785) (lf 106113677893785)) (node (lf 127008023060679) (lf 6863008545114027376684) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608643239) (lf 8412697192288196706376) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506539) (lf 15570616358) (lf 3506539) (lf 3506539)))) (node (node (node (lf 106507) (lf 100064618266664) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 1053928081825529884) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 7527109351664846848054) (lf 7449731147) (lf 7449731147)) (node (lf 1974385) (lf 8855473108646722584676) (lf 1974385) (lf 1974385))) (node (node (lf 1812127763) (lf 1035930175722176523) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503480342) (lf 9150503880653881835548) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12618104422856248672326) (lf 8043645209526441345082) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293449) (lf 7305604284502109274124) (lf 3293449) (lf 3293449))) (node (node (lf 2214830107) (lf 1035951066443415563) (lf 2214830107) (lf 2214830107)) (node (lf 106115624206496) (lf 963875879145439272) (lf 106115624206496) (lf 106115624206496)) (node (lf 193520556703776) (lf 8412634137495366893632) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195211) (lf 127554086535200) (lf 3195211) (lf 3195211))) (node (node (lf 2885984291) (lf 8043618169236979400728) (lf 2885984291) (lf 2885984291)) (node (lf 128106595147973) (lf 8043618180232095678508) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803303) (lf 9150639012831959007304) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506547) (lf 1044946176036126768) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1204359) (lf 83571943735320) (lf 15570862148) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 8265042148516679974936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129206375243971) (lf 8265042159511796252716) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407546245291) (lf 9150611993433217990732) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 6346382602072256233604) (lf 819749699509993516) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 7896026204447548293148) (lf 11879702695) (lf 11879702695)) (node (lf 62127843418185) (lf 8043681236124437119030) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085497268139327664) (lf 87970057289736) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 47832447049751) (lf 1053947873035026443) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959775259) (lf 9150611967044938924060) (lf 3959775259) (lf 3959775259)) (node (lf 122610379350171) (lf 8486421110491804434490) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178785) (lf 108861046964236) (lf 3178785) (lf 3178785))) (node (node (lf 10805829783) (lf 8412417942723020161048) (lf 10805829783) (lf 10805829783)) (node (lf 6778593349) (lf 1080976068271767592) (lf 6778593349) (lf 6778593349)) (node (lf 15504007363) (lf 8634085138372831739968) (lf 15504007363) (lf 15504007363)) (node (lf 3440987) (lf 127554489204772) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9463472261) (lf 1116976279532273688) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 8265123213309972791320) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 8412679162496524402732) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177933) (lf 8855464093750886432854) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695879) (lf 1053936879865249836) (lf 1695879) (lf 1695879)) (node (lf 62126769446953) (lf 8633913981795782049820) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085556881) (lf 8265105215404137693238) (lf 123709085556881) (lf 123709085556881)) (node (lf 2039929) (lf 1044931879700398088) (lf 2039929) (lf 2039929))) (node (node (lf 1261025489527685128) (lf 1080973871060746312) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 368669) (lf 1053936877918584872) (lf 368669) (lf 368669)) (node (lf 14832738461) (lf 9150566947541339553850) (lf 14832738461) (lf 14832738461)) (node (lf 3244331) (lf 6494019608349008805910) (lf 3244331) (lf 3244331))) (node (node (lf 35736342700049) (lf 1080947480969150488) (lf 35736342700049) (lf 35736342700049)) (node (lf 1026932878649892996) (lf 1080987063388209192) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 129757741859012) (lf 8412634141893413404744) (lf 129757741859012) (lf 129757741859012)) (node (lf 3457381) (lf 7305703377987562766374) (lf 3457381) (lf 3457381)))) (node (node (node (lf 40133852274697) (lf 1026906486007955484) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633913990596238000266) (lf 9150666008041444212760) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898132676) (lf 8486529189186280128556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192090831) (lf 9150639022727563657306) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9731940489) (lf 1053942377423388726) (lf 9731940489) (lf 9731940489)) (node (lf 8855301943827497320592) (lf 8412616103305648078876) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107619411) (lf 8634103147273783115830) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 5682272791614206427148) (lf 3195139) (lf 3195139))) (node (node (lf 120407194837147) (lf 1035945571099918422) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325087) (lf 900822184887795752) (lf 12819325087) (lf 12819325087)) (node (lf 14967070935) (lf 7527172407557188288576) (lf 14967070935) (lf 14967070935)) (node (lf 3408193) (lf 87971265249306) (lf 3408193) (lf 3408193))) (node (node (lf 123708011454621) (lf 7379517368183718068248) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486466154191170060422) (lf 7896026213243641315372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143526599) (lf 8412724213885960978504) (lf 131407143526599) (lf 131407143526599)) (node (lf 3309935) (lf 107763548586026) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1155211) (lf 109960223064104) (lf 1155211) (lf 1155211)) (node (lf 96768634470540) (lf 6862963500321660567580) (lf 96768634470540) (lf 96768634470540)) (node (lf 14027448523) (lf 8412553067204515938358) (lf 14027448523) (lf 14027448523)) (node (lf 1657386792661942320) (lf 9150666049822886068324) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1728659) (lf 1116994971498381370) (lf 1728659) (lf 1728659)) (node (lf 104465886920854) (lf 8486466129995403804700) (lf 104465886920854) (lf 104465886920854)) (node (lf 122609976631447) (lf 8633941019886220738618) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293453) (lf 87970325725196) (lf 3293453) (lf 3293453))) (node (node (lf 10537361549) (lf 1035953265466703883) (lf 10537361549) (lf 10537361549)) (node (lf 5033746499) (lf 1053947873035026472) (lf 5033746499) (lf 5033746499)) (node (lf 123709890896033) (lf 9150503900445091135552) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457357) (lf 93469226123296) (lf 3457357) (lf 3457357))) (node (node (lf 15235113123) (lf 8633913979596758794264) (lf 15235113123) (lf 15235113123)) (node (lf 128106595131529) (lf 8633913990591875072044) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 8486466156383682871372) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408249) (lf 15570698288) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 1044942878440718398) (lf 548869)) (node (lf 55528357437477) (lf 7896071238244798824472) (lf 55528357437477) (lf 55528357437477)) (node (lf 1044945627757707400) (lf 7896071249239915102252) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080992019110461640) (lf 8486484170782192386124) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42334217805837) (lf 112155286634507) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 8043555121041219354652) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 7379562420672666271798) (lf 14966972619) (lf 14966972619)) (node (lf 132507192074449) (lf 630578717038575624) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1286291) (lf 918839882200645643) (lf 1286291) (lf 1286291)) (node (lf 16711688375) (lf 8486484144393913319452) (lf 16711688375) (lf 16711688375)) (node (lf 999917328870719638) (lf 8043681238323460374586) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326223) (lf 7453250294686092181516) (lf 3326223) (lf 3326223))) (node (node (lf 990879889489084556) (lf 1117019160485757030) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235326147) (lf 1026930672914726952) (lf 15235326147) (lf 15235326147)) (node (lf 123709823778976) (lf 8634040102376557953088) (lf 123709823778976) (lf 123709823778976)) (node (lf 3424597) (lf 107762877497376) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597579) (lf 864774700399067160) (lf 114362497499206) (lf 1597579)) (node (lf 1035923583015338118) (lf 9150485864056349065240) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634004080183119200394) (lf 9150485875051465343020) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 129207851638955) (lf 9150666036628746534988) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81605370723245044590002182) (lf 900814492534374444) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 8633895967397272535068) (lf 16040452267) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 8855337975369133785142) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 9127100424) (lf 811059) (lf 811059))) (node (node (lf 118207768879251) (lf 1116998270033264704) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911211163) (lf 9150666010240467468316) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 8265105217603160948794) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227941) (lf 7453178242589612261398) (lf 3227941) (lf 3227941))) (node (node (lf 14966579355) (lf 774702701744554008) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 1035945568885194792) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876069) (lf 8855464081656258527296) (lf 1876069) (lf 1876069)) (node (lf 3342687) (lf 12751192100) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1613957) (lf 837755301926486044) (lf 1613957) (lf 1613957)) (node (lf 129204361732267) (lf 8634085116382599184408) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082829) (lf 8265123224305089069100) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855504637150434525356) (lf 8855491115348650704982) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1187857) (lf 837769595577647158) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491159056) (lf 7896071240443822080028) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 132506252353681) (lf 9150548930943806783542) (lf 132506252353681) (lf 132506252353681)) (node (lf 2040040) (lf 108860778528776) (lf 2040040) (lf 2040040))) (node (node (lf 1253527) (lf 1026932874287022156) (lf 1253527) (lf 1253527)) (node (lf 35738356211743) (lf 900819985864507432) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690034719) (lf 9150593969139103825978) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244337) (lf 104463671476246) (lf 3244337) (lf 3244337))) (node (node (lf 87046200935750735069642768) (lf 7379472332187444281368) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 56630687948871) (lf 1117018059967332392) (lf 56630687948871) (lf 56630687948871)) (node (lf 65428391780423) (lf 8043744296414825070664) (lf 65428391780423) (lf 65428391780423)) (node (lf 3424615) (lf 107763280150566) (lf 3424615) (lf 3424615)))) (node (node (node (lf 110511187435657) (lf 1053928081825431563) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131661) (lf 900805692213231644) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 8855473077860397006892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194287) (lf 9150612004428334268512) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879456905) (lf 1116992772206690358) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 7896125283639350624284) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 9150620988537844842550) (lf 14698569875) (lf 14698569875)) (node (lf 3482023) (lf 7231799293808627335180) (lf 3482023) (lf 3482023))) (node (node (lf 6862900449933387776138) (lf 1117010364392734806) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356162593) (lf 1026922976333217832) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967038111) (lf 8486403099391829803072) (lf 14967038111) (lf 14967038111)) (node (lf 3211591) (lf 7305793443383040573466) (lf 3211591) (lf 3211591))) (node (node (lf 8264866511433774596240) (lf 8633895965198249279512) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 40136939708425) (lf 8633895976193365557292) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071984270166999206) (lf 8634103157169387765832) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3457393) (lf 15570649130) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 108864805060676) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 8486367048604578218008) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 50033081294923) (lf 8486367059599694495788) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925227) (lf 8412724216084984234060) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743109) (lf 125353386082344) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449485359) (lf 8633850931400998748188) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 8265006136212335362102) (lf 16040845519) (lf 16040845519)) (node (lf 132507057856689) (lf 6124994647185017716744) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 85772108710020) (lf 981890281211904064) (lf 85772108710020) (lf 85772108710020)) (node (lf 2039961) (lf 8486511165991677591580) (lf 2039961) (lf 2039961)) (node (lf 1558297154224275530) (lf 8633977048683239768122) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293463) (lf 96766418878476) (lf 3293463) (lf 3293463))) (node (node (lf 4228128799) (lf 702645107438092312) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 1117002666804314152) (lf 14161633475) (lf 14161633475)) (node (lf 6778806339) (lf 8412697187890150195264) (lf 6778806339) (lf 6778806339)) (node (lf 3359063) (lf 114359947362336) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7158066364012550996100) (lf 981868290710913048) (lf 15570911306) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 8633995044390051610648) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 8412634126500250615852) (lf 1679437) (lf 1679437)) (node (lf 1062978719843958954) (lf 8634058128869695373398) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433745) (lf 981879285827190828) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 7379535384781250838556) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 8265060179407863906358) (lf 123709085573321) (lf 123709085573321)) (node (lf 1851602) (lf 91268592222216) (lf 1851602) (lf 1851602))) (node (node (lf 6715326495144419672198) (lf 1008916276754251848) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550750362) (lf 900814488306286632) (lf 12550750362) (lf 12550750362)) (node (lf 990912328639266970) (lf 8855401027962940342330) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3309863) (lf 747680004066017302) (lf 3309863) (lf 3309863))) (node (node (lf 8191210140627843104918) (lf 918817891967893528) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907571875973) (lf 1008926169741606952) (lf 125907571875973) (lf 125907571875973)) (node (lf 195719848296484) (lf 9150620994035402981440) (lf 195719848296484) (lf 195719848296484)) (node (lf 3473761) (lf 13556596772) (lf 3473761) (lf 3473761)))) (node (node (node (lf 319495) (lf 918820094950866972) (lf 319495) (lf 319495)) (node (lf 102816082649251) (lf 8634103130781108699160) (lf 102816082649251) (lf 102816082649251)) (node (lf 121510062301381) (lf 8855419034664868462636) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856897071) (lf 8486511200076538052698) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5435957261) (lf 963870384875814966) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 8633941003393546321948) (lf 106114751766673) (lf 106114751766673)) (node (lf 8855446076609906966672) (lf 9150566945342316298294) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1949918) (lf 8191291192222633558024) (lf 1949918) (lf 1949918))) (node (node (lf 1253513) (lf 1117004865827602439) (lf 1253513) (lf 1253513)) (node (lf 106115691405471) (lf 1008906378532012072) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025195727) (lf 9150611983537613340730) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424567) (lf 107762206408726) (lf 3424567) (lf 3424567))) (node (node (lf 123705863954589) (lf 8264916047727113371672) (lf 123705863954589) (lf 123705863954589)) (node (lf 127007083520195) (lf 1080992560946429992) (lf 127007083520195) (lf 127007083520195)) (node (lf 13208400238163494748198) (lf 8634040106774604464200) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391851) (lf 114360350015526) (lf 3391851) (lf 3391851)))) (node (node (node (lf 900803497552822404) (lf 1116978478555529244) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288703013) (lf 1008892084880736284) (lf 3288703013) (lf 3288703013)) (node (lf 7449747535) (lf 9150666019036560490540) (lf 7449747535) (lf 7449747535)) (node (lf 16040911055) (lf 8855491120846208843872) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027202705) (lf 1008908580441292858) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578662) (lf 8486421093999130017820) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2785348) (lf 7379562422871689527354) (lf 2785348) (lf 2785348)) (node (lf 3211529) (lf 1044917586317459468) (lf 3211529) (lf 3211529))) (node (node (lf 8043618172539877081226) (lf 1117012563415990362) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575585) (lf 1116994970222805032) (lf 12953575585) (lf 12953575585)) (node (lf 193520556818512) (lf 7896125303430559924288) (lf 193520556818512) (lf 193520556818512)) (node (lf 3408201) (lf 747685501624156192) (lf 3408201) (lf 3408201))) (node (node (lf 8265006124671490523280) (lf 7379535382582227583000) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1477224663142154248) (lf 7379535393577343860780) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 132506789404901) (lf 8855473093253559795784) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391859) (lf 108863462883376) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335429) (lf 126452897726475) (lf 114362363281476) (lf 1335429)) (node (lf 56628540137507) (lf 7527172385566955733016) (lf 56628540137507) (lf 56628540137507)) (node (lf 120410416455883) (lf 7527172396562072010796) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545428901930) (lf 9150593979034708475980) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112710479093893) (lf 131950724382760) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243495) (lf 7084369465202851627036) (lf 4228243495) (lf 4228243495)) (node (lf 62127843434569) (lf 9150449851752004452406) (lf 62127843434569) (lf 62127843434569)) (node (lf 1085498367919587504) (lf 720650709586149384) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 47830836387863) (lf 1035933476472012864) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341803) (lf 8486529180390187106332) (lf 4228341803) (lf 4228341803)) (node (lf 12765570287405265141786) (lf 8043699252721969889338) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3490073) (lf 7453367388276404027404) (lf 3490073) (lf 3490073))) (node (node (lf 4228112407) (lf 7379400274593406222360) (lf 4228112407) (lf 4228112407)) (node (lf 6778560579) (lf 1026932871938015272) (lf 6778560579) (lf 6778560579)) (node (lf 15369789635) (lf 9150566950839874437184) (lf 15369789635) (lf 15369789635)) (node (lf 3490135) (lf 891803990382395428) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483134469) (lf 1035911486239457304) (lf 2483134469) (lf 2483134469)) (node (lf 1333088032240467976) (lf 8412679151501408124952) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 44535388872717) (lf 9150503889449974857772) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726093) (lf 9150593984532266614870) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695883) (lf 1026915282100977708) (lf 1695883) (lf 1695883)) (node (lf 62125695672361) (lf 8264979100320919928860) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178579145) (lf 8855355989767643299894) (lf 132505178579145) (lf 132505178579145)) (node (lf 7986798679) (lf 7674638242969750470664) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026205551422750854) (lf 1035937872303685643) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 483357) (lf 1008900880973791272) (lf 483357) (lf 483357)) (node (lf 14832853149) (lf 8486484160886587736122) (lf 14832853149) (lf 14832853149)) (node (lf 3457321) (lf 6272640665065582018582) (lf 3457321) (lf 3457321))) (node (node (lf 35736342732825) (lf 1026904284635398168) (lf 35736342732825) (lf 35736342732825)) (node (lf 8412634141899923931268) (lf 1117012562409111592) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1062977070778040516) (lf 7896125307828606435400) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3375461) (lf 1900580) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1368199) (lf 981870489734168604) (lf 1368199) (lf 1368199)) (node (lf 6862972516324592599178) (lf 8855473066865280729112) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323533) (lf 8634085127377715462188) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503516619794991923246) (lf 8855464095949909688410) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288604689) (lf 1035927978913873974) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 7896107269240841109532) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 712787) (lf 8855446061760190873654) (lf 712787) (lf 712787)) (node (lf 15973728446) (lf 130851011411976) (lf 15973728446) (lf 15973728446))) (node (node (lf 50031738707987) (lf 981902375571374166) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953575583) (lf 1080963973643681832) (lf 12953575583) (lf 12953575583)) (node (lf 123710025162911) (lf 8855491099955487916090) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195197) (lf 114359276273686) (lf 3195197) (lf 3195197))) (node (node (lf 123705863938201) (lf 8855211858086892765208) (lf 123705863938201) (lf 123705863938201)) (node (lf 127008023044291) (lf 7084369473998944649260) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777095) (lf 8486484168583169130568) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162479) (lf 1044957170481479718) (lf 3162479) (lf 3162479)))) (node (node (node (lf 221195) (lf 102263641554984) (lf 221195) (lf 221195)) (node (lf 130304007577771) (lf 1080949679992406044) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989319) (lf 7896044233139708969014) (lf 6375989319) (lf 6375989319)) (node (lf 62129856716849) (lf 9150621013826612281444) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5570224147) (lf 1080966174210916410) (lf 5570224147) (lf 5570224147)) (node (lf 12819292327) (lf 8043744272225569259548) (lf 12819292327) (lf 12819292327)) (node (lf 12618104422856248672278) (lf 8265006138411358617658) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178765) (lf 7453178237092054122508) (lf 3178765) (lf 3178765))) (node (node (lf 10805813403) (lf 1053965467167572064) (lf 10805813403) (lf 10805813403)) (node (lf 4765294659) (lf 981890277923356712) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 8486421113790339317824) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260747) (lf 6494001599448057430048) (lf 3260747) (lf 3260747))) (node (node (lf 2886000675) (lf 8264979098121896673304) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035271) (lf 8264979109117012951084) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 9150666034429723279432) (lf 132506789404873) (lf 132506789404873)) (node (lf 3539315) (lf 114361021104176) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1335431) (lf 83572212170776) (lf 130855037943876) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 8412616101106624823320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314784459) (lf 8412616112101741101100) (lf 129207314784459) (lf 129207314784459)) (node (lf 130307900137643) (lf 8634112166567665778764) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 7526974222789667537028) (lf 837764092583575559) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 8043600157037493141532) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192781) (lf 8265042165009354391606) (lf 62128917192781) (lf 62128917192781)) (node (lf 974947) (lf 1044923083607244808) (lf 974947) (lf 974947))) (node (node (lf 84022336846697872777953286) (lf 1053947875249963072) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576115739) (lf 8634112140179386712092) (lf 34638576115739) (lf 34638576115739)) (node (lf 121510733373595) (lf 8633995063081749282874) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244321) (lf 111060070252556) (lf 3244321) (lf 3244321))) (node (node (lf 12819112095) (lf 8486204919017992585240) (lf 12819112095) (lf 12819112095)) (node (lf 6778626117) (lf 1117004865827602472) (lf 6778626117) (lf 6778626117)) (node (lf 15504007331) (lf 8855446067257749012544) (lf 15504007331) (lf 15504007331)) (node (lf 3473755) (lf 11408850980) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122437) (lf 85770966990876) (lf 1122437) (lf 1122437)) (node (lf 58827831877675) (lf 8486484142194890063896) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920055308) (lf 8486466138791496826924) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175177901) (lf 9150611998930776129622) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433759) (lf 1080958477629521964) (lf 1433759) (lf 1433759)) (node (lf 62125695639569) (lf 8855274910680699322396) (lf 62125695639569) (lf 62125695639569)) (node (lf 132505178579089) (lf 8412679167994082541622) (lf 132505178579089) (lf 132505178579089)) (node (lf 25233924214) (lf 8781442887394336833544) (lf 25233924214) (lf 25233924214))) (node (node (lf 153933775577110) (lf 1117002667811340360) (lf 153933775577110) (lf 153933775577110)) (node (lf 1423172670513840156) (lf 1080958476085461032) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 1008927827197264028) (lf 8412724206189379584058) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3309867) (lf 93468555034646) (lf 3309867) (lf 3309867))) (node (node (lf 53328528744465) (lf 1116976278524985368) (lf 53328528744465) (lf 53328528744465)) (node (lf 1630279) (lf 1117015860944044072) (lf 1630279) (lf 1630279)) (node (lf 129757943210180) (lf 8486421118188385828936) (lf 129757943210180) (lf 129757943210180)) (node (lf 3506533) (lf 96768163708966) (lf 3506533) (lf 3506533)))) (node (node (node (lf 40134926082057) (lf 1026906483658555403) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633913991695749628042) (lf 774704900767809564) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8117504253868195217548) (lf 8634103141776224976940) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090799) (lf 9150666044325327929434) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10805715085) (lf 1053942375476805643) (lf 10805715085) (lf 10805715085)) (node (lf 1080969475564880016) (lf 8486403079600620503068) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14698602707) (lf 8855464076158700388406) (lf 14698602707) (lf 14698602707)) (node (lf 3227907) (lf 675616912335618060) (lf 3227907) (lf 3227907))) (node (node (lf 102814874558611) (lf 1035945568885194763) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292335) (lf 918836583665713192) (lf 12819292335) (lf 12819292335)) (node (lf 122610245099679) (lf 7896107289032050409536) (lf 122610245099679) (lf 122610245099679)) (node (lf 3522881) (lf 91269800181786) (lf 3522881) (lf 3522881))) (node (node (lf 123705863905425) (lf 7527091320773662916632) (lf 123705863905425) (lf 123705863905425)) (node (lf 8486466157489772093574) (lf 8043600165833586163756) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143526567) (lf 8486511190180933402696) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342703) (lf 1044942877098541098) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1269899) (lf 109955994943499) (lf 1269899) (lf 1269899)) (node (lf 129754184655018) (lf 7084324429206577840156) (lf 129754184655018) (lf 129754184655018)) (node (lf 14027448519) (lf 8486340043499488362550) (lf 14027448519) (lf 14027448519)) (node (lf 202317723467824) (lf 9150639029324633423974) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10403111059) (lf 900825487650652224) (lf 10403111059) (lf 10403111059)) (node (lf 1581239) (lf 8634040082585348653084) (lf 1581239) (lf 1581239)) (node (lf 122060220809414) (lf 8855301948771138011194) (lf 122060220809414) (lf 122060220809414)) (node (lf 3162383) (lf 9395535884) (lf 3162383) (lf 3162383))) (node (node (lf 14832345243) (lf 1080989263955099748) (lf 14832345243) (lf 14832345243)) (node (lf 6644359235) (lf 1080969471201902632) (lf 6644359235) (lf 6644359235)) (node (lf 123709958095056) (lf 8043744292016778559552) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490125) (lf 96767761055776) (lf 3490125) (lf 3490125))) (node (node (lf 124256223805603) (lf 8855274908481676066840) (lf 124256223805603) (lf 124256223805603)) (node (lf 128107132035209) (lf 8855274919476792344620) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899593) (lf 8855401037858544992332) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424633) (lf 130853695766576) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155659) (lf 3187075) (lf 108864402407486) (lf 155659)) (node (lf 55528088969221) (lf 8043645190834743672856) (lf 55528088969221) (lf 55528088969221)) (node (lf 1044949476249747592) (lf 8043645201829859950636) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1117020816129425608) (lf 8634058123372137234508) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 80999653353768227677749252) (lf 117656804573224) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 8264916049926136627228) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 7527136373262611120182) (lf 16040714443) (lf 16040714443)) (node (lf 132507192074417) (lf 6272523563778688778248) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1286297) (lf 963875882433953856) (lf 1286297) (lf 1286297)) (node (lf 16711606425) (lf 8634058096983858167836) (lf 16711606425) (lf 16711606425)) (node (lf 1794139) (lf 8265042167208377647162) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 93467883945996) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 1080992562489983082) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 1035937872303685672) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 8855401031261475225664) (lf 1859683) (lf 1859683)) (node (lf 3473749) (lf 1044942876427452448) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335443) (lf 900803497418096664) (lf 122059079008326) (lf 1335443)) (node (lf 1035927981061849222) (lf 8265060162915189489688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478226456714) (lf 7896125292435443646508) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1071986469458690250) (lf 8265123247394833252438) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187979) (lf 900814492802809900) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 8855256896282189807644) (lf 12819226791) (lf 12819226791)) (node (lf 114912858317001) (lf 9150485880549023481910) (lf 114912858317001) (lf 114912858317001)) (node (lf 679987) (lf 127552475922440) (lf 679987) (lf 679987))) (node (node (lf 118209782161559) (lf 918844284206678088) (lf 118209782161559) (lf 118209782161559)) (node (lf 12752216234) (lf 819749693805658152) (lf 12752216234) (lf 12752216234)) (node (lf 999920078253867210) (lf 8412679170193105797178) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162407) (lf 84672461881366) (lf 3162407) (lf 3162407))) (node (node (lf 12819095703) (lf 837753097467265048) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311491) (lf 1053959967663112232) (lf 125907840311491) (lf 125907840311491)) (node (lf 195719848542276) (lf 9150611986836148224064) (lf 195719848542276) (lf 195719848542276)) (node (lf 3375457) (lf 13153894436) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1105927) (lf 900805692213133319) (lf 1105927) (lf 1105927)) (node (lf 102815948431523) (lf 8855446045267516456984) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793849541) (lf 8412697176895033917484) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 9150639020528540401750) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 864791193073483830) (lf 1140957193) (lf 1140957193)) (node (lf 106114751783085) (lf 8043645193033766928412) (lf 106114751783085) (lf 106114751783085)) (node (lf 8855446076609906966728) (lf 8412697182392592056374) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1941725) (lf 1044943974328483848) (lf 1941725) (lf 1941725))) (node (node (lf 10805780631) (lf 1035940073541779532) (lf 10805780631) (lf 10805780631)) (node (lf 34638576148527) (lf 918834384642424872) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690001951) (lf 8486529196882861523002) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260721) (lf 7305793441184017317910) (lf 3260721) (lf 3260721))) (node (node (lf 87046201075363972919820304) (lf 7527046284777389129752) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98530627489893313900199942) (lf 1053968763756265512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808136231) (lf 8265105225299742343240) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457383) (lf 108862791794726) (lf 3457383) (lf 3457383)))) (node (node (node (lf 684626317392527492) (lf 1053928084040663068) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3020251173) (lf 918820090991149084) (lf 3020251173) (lf 3020251173)) (node (lf 5436465227) (lf 9150620983040286703660) (lf 5436465227) (lf 5436465227)) (node (lf 16040943847) (lf 8634112177562782056544) (lf 16040943847) (lf 16040943847))) (node (node (lf 14026940553) (lf 963872584167505978) (lf 14026940553) (lf 14026940553)) (node (lf 30239992635415) (lf 8043699236229295472668) (lf 30239992635415) (lf 30239992635415)) (node (lf 981902380672499858) (lf 8855491097756464660534) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3514795) (lf 7453160222693544607756) (lf 3514795) (lf 3514795))) (node (node (lf 8043492070650799079562) (lf 1008926172358901850) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362477601) (lf 1035930175722176552) (lf 4362477601) (lf 4362477601)) (node (lf 8265145767599913156766) (lf 8633977051981774651456) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3227975) (lf 1044942876024799258) (lf 3227975) (lf 3227975))) (node (node (lf 8265006124671624773784) (lf 8855256894083166552088) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 44535120453641) (lf 8855256905078282829868) (lf 44535120453641) (lf 44535120453641)) (node (lf 1044962122311188646) (lf 8855464086054305038408) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3482023) (lf 104465416306736) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 9060024331) (lf 1044943978355015748) (lf 1106053)) (node (lf 1368103) (lf 8633941001194523066392) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 8633941012189639344172) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 8486511192379956658252) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293082253) (lf 126452897726504) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 8855211860285916020764) (lf 3154468903) (lf 3154468903)) (node (lf 8781650092566125297862) (lf 8412580088802280210486) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057660081) (lf 82472499068936) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237015) (lf 1008911878707740736) (lf 1237015) (lf 1237015)) (node (lf 16711688345) (lf 8634085118581622439964) (lf 16711688345) (lf 16711688345)) (node (lf 1558297154224275482) (lf 8855337977568157040698) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326231) (lf 1044931879968833548) (lf 3326231) (lf 3326231))) (node (node (lf 6375612447) (lf 6346382606463792283672) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 963882476215304232) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 8486484164185122619456) (lf 7181492323) (lf 7181492323)) (node (lf 3408215) (lf 122056528871456) (lf 3408215) (lf 3408215)))) (node (node (node (lf 872488965) (lf 1008889888475185176) (lf 122059750096976) (lf 872488965)) (node (lf 26940786663433) (lf 8855355973274968883224) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 8486421102795223040044) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071985919098699946) (lf 8855419057754612645974) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695889) (lf 981879286095626284) (lf 1695889) (lf 1695889)) (node (lf 62125695688745) (lf 7527109337371195686940) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178595529) (lf 8412634131997808754742) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121147495) (lf 1044926382142177288) (lf 8121147495) (lf 8121147495))) (node (node (lf 7895918115861830975622) (lf 1026930675263766600) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 104466155389082) (lf 918828887084204072) (lf 104466155389082) (lf 104466155389082)) (node (lf 999919527894007962) (lf 9150548933142830039098) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326247) (lf 765694402843934742) (lf 3326247) (lf 3326247))) (node (node (lf 1318945) (lf 963853888912687128) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 1026940568519524392) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307766132963) (lf 8855491103254022799424) (lf 130307766132963) (lf 130307766132963)) (node (lf 3490145) (lf 13959299108) (lf 3490145) (lf 3490145)))) (node (node (node (lf 581639) (lf 918820090991050763) (lf 581639) (lf 581639)) (node (lf 129204361715875) (lf 8855464059666025971736) (lf 129204361715875) (lf 129204361715875)) (node (lf 130306155323589) (lf 9150566939844758159404) (lf 130306155323589) (lf 130306155323589)) (node (lf 61030076833839) (lf 8855446081551400173658) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 2214731785) (lf 981884783385329718) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607917) (lf 8855301932278463594524) (lf 132504104607917) (lf 132504104607917)) (node (lf 8855446076609906933904) (lf 8412724203990356328502) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1949886) (lf 1044949471886704648) (lf 1949886) (lf 1949886))) (node (node (lf 1269787) (lf 1117004866834595916) (lf 1269787) (lf 1269787)) (node (lf 12953575611) (lf 1026920777309929512) (lf 12953575611) (lf 12953575611)) (node (lf 15101321435) (lf 8634112156672061128762) (lf 15101321435) (lf 15101321435)) (node (lf 3522871) (lf 108861718052886) (lf 3522871) (lf 3522871))) (node (node (lf 123705863954585) (lf 8412490000317058220056) (lf 123705863954585) (lf 123705863954585)) (node (lf 118211393167559) (lf 1117021358502264872) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407277777123) (lf 9150548940839411433544) (lf 131407277777123) (lf 131407277777123)) (node (lf 3441003) (lf 1044949473899970598) (lf 3441003) (lf 3441003)))) (node (node (node (lf 900803498022609030) (lf 94567060045864) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26941055082509) (lf 1026906483658653724) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 7084387493895012302902) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 9150639026026098540640) (lf 16040911023) (lf 16040911023))) (node (node (lf 7674638256168252833928) (lf 1026922976333217799) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503578646) (lf 8633995046589074866204) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1761367) (lf 7527136375461634375738) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 6125012663782550487052) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 1026943869403299936) (lf 1286173) (lf 1286173)) (node (lf 106115691323553) (lf 900825483422728232) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556818464) (lf 8043699256020504772672) (lf 193520556818464) (lf 193520556818464)) (node (lf 3457353) (lf 792721498568949792) (lf 3457353) (lf 3457353))) (node (node (lf 1335331) (lf 7527109335172172431384) (lf 1335331) (lf 1335331)) (node (lf 1477224663142137864) (lf 7527109346167288709164) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 136904835916005) (lf 9150620998433449492552) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424627) (lf 7674755358550294872112) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1597573) (lf 136348502523915) (lf 1044949475913236548) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 7896107267041817853976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206509478091) (lf 7896107278036934131756) (lf 129206509478091) (lf 129206509478091)) (node (lf 1630361895557480490) (lf 8486529206778466173004) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112711552835717) (lf 136348502523944) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468967) (lf 7379517370382741323804) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192783) (lf 7527172402059630149686) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367919390896) (lf 6125039683181291503624) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 47832447000599) (lf 1035933474257109003) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341787) (lf 8634103132980131954716) (lf 4228341787) (lf 4228341787)) (node (lf 122610379350227) (lf 8265060181606887161914) (lf 122610379350227) (lf 122610379350227)) (node (lf 3522841) (lf 107761535320076) (lf 3522841) (lf 3522841))) (node (node (lf 6375596055) (lf 7895909108658213191704) (lf 6375596055) (lf 6375596055)) (node (lf 5167980613) (lf 1035940071326973992) (lf 5167980613) (lf 5167980613)) (node (lf 15369789603) (lf 8412724209487914467392) (lf 15369789603) (lf 15369789603)) (node (lf 3359067) (lf 909818389160312868) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630618117) (lf 1053925884748972056) (lf 4630618117) (lf 4630618117)) (node (lf 1333091880732508168) (lf 8486466127796380549144) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1495239061920104516) (lf 8043744281021662281772) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906726061) (lf 8486529212276024311894) (lf 15906726061) (lf 15906726061))) (node (node (lf 1302663) (lf 1035922479140667399) (lf 1302663) (lf 1302663)) (node (lf 62126769446957) (lf 8412553052910864777244) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724066449) (lf 9150503894947532996662) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986798647) (lf 96766150443016) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253401) (lf 1053952273028038728) (lf 1253401) (lf 1253401)) (node (lf 532525) (lf 1026915279751708712) (lf 532525) (lf 532525)) (node (lf 15101305037) (lf 8634058113476532584506) (lf 15101305037) (lf 15101305037)) (node (lf 3522857) (lf 6494001593950499291158) (lf 3522857) (lf 3522857))) (node (node (lf 53328528777241) (lf 1035911484024356888) (lf 53328528777241) (lf 53328528777241)) (node (lf 1026930679425286276) (lf 1026943867054456872) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 129757943210210) (lf 8043699260418551283784) (lf 129757943210210) (lf 129757943210210)) (node (lf 3391845) (lf 15972810788) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1630343) (lf 1008892087498440732) (lf 1630343) (lf 1630343)) (node (lf 8633859947400709554314) (lf 9150620972045170425880) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793800333) (lf 8855446056262632734764) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192090855) (lf 9150612001129799385178) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5436088337) (lf 1035927976698888203) (lf 5436088337) (lf 5436088337)) (node (lf 1080969475564880044) (lf 8043681221830785957916) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 745555) (lf 9150593966940080570422) (lf 745555) (lf 745555)) (node (lf 3162371) (lf 1044957168468213768) (lf 3162371) (lf 3162371))) (node (node (lf 85232590831888008332066826) (lf 1008923973335646294) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325111) (lf 1116992771199516712) (lf 12819325111) (lf 12819325111)) (node (lf 15101321423) (lf 9150639005135377612858) (lf 15101321423) (lf 15101321423)) (node (lf 3326269) (lf 122055857782806) (lf 3326269) (lf 3326269))) (node (node (lf 106113677893777) (lf 9150359763266782461976) (lf 106113677893777) (lf 106113677893777)) (node (lf 7896134315035445444742) (lf 7379517379178834346028) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777063) (lf 8855419050058031251528) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244399) (lf 96768432144426) (lf 3244399) (lf 3244399)))) (node (node (node (lf 352267) (lf 102263909990440) (lf 352267) (lf 352267)) (node (lf 130303739125901) (lf 1116978477548240924) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 8043618185729653817398) (lf 7449731143) (lf 7449731143)) (node (lf 202317723713616) (lf 8855491123045232099428) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1237139) (lf 1080966174479351866) (lf 1237139) (lf 1237139)) (node (lf 12819292311) (lf 8265105201110486532124) (lf 12819292311) (lf 12819292311)) (node (lf 12618104419007622332438) (lf 8412580091001303466042) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195149) (lf 8191048000041778364428) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397517) (lf 1080987064931844192) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 1008911876090232872) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212065) (lf 8633995066380284166208) (lf 123710025212065) (lf 123710025212065)) (node (lf 3342667) (lf 91270202834976) (lf 3342667) (lf 3342667))) (node (node (lf 11476983971) (lf 8412553050711841521688) (lf 11476983971) (lf 11476983971)) (node (lf 128106595147913) (lf 8412553061706957799468) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915977) (lf 8043744298613848326220) (lf 136904835915977) (lf 136904835915977)) (node (lf 3252619) (lf 1044949474571059248) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597575) (lf 774702707851493400) (lf 1044957172494745668) (lf 1597575)) (node (lf 127005875298467) (lf 8486403077401597247512) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416439491) (lf 8486403088396713525292) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411962059) (lf 8855473095452583051340) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7527046280383705464964) (lf 837764098019508268) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 8264961085922410414108) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192777) (lf 8412616117599299239990) (lf 62128917192777) (lf 62128917192777)) (node (lf 974931) (lf 765686706262540296) (lf 974931) (lf 974931))) (node (node (lf 84023517438318590189256710) (lf 1080969472745799744) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576050203) (lf 8855473069064303984668) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 8855355991966666555450) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277089) (lf 114358605185036) (lf 3277089) (lf 3277089))) (node (node (lf 14966595743) (lf 8633778871607937433624) (lf 14966595743) (lf 14966595743)) (node (lf 6778560517) (lf 981902372551442472) (lf 6778560517) (lf 6778560517)) (node (lf 15772442819) (lf 9150593972437638709312) (lf 15772442819) (lf 15772442819)) (node (lf 3490139) (lf 127554757672996) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221568645) (lf 774704907143184412) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 9150566928849641881624) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 8634040091381441675308) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 8634112172065223917654) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695903) (lf 1116987274648551468) (lf 1695903) (lf 1695903)) (node (lf 62126769446929) (lf 9150422815860589019164) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353737) (lf 8486466144289054965814) (lf 132506252353737) (lf 132506252353737)) (node (lf 25233924214) (lf 104462731952136) (lf 25233924214) (lf 25233924214))) (node (node (lf 153933305790472) (lf 963882479503720524) (lf 153933305790472) (lf 153933305790472)) (node (lf 1564735) (lf 1116987273641295912) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 8486511182484352008250) (lf 1826911) (lf 1826911)) (node (lf 3326251) (lf 96767089967126) (lf 3326251) (lf 3326251))) (node (node (lf 53330676293657) (lf 6715389545532692463640) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630151028807) (lf 1035953265466703912) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 8633995070778330677320) (lf 1892455) (lf 1892455)) (node (lf 3539301) (lf 1044931881713664038) (lf 3539301) (lf 3539301)))) (node (node (node (lf 79790579942186610048679940) (lf 1026906486276390940) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 819740897712603164) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 8855464070661142249516) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194343) (lf 8486529217773582450784) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456909) (lf 1053942377691824182) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564863632) (lf 8633977032190565351452) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14430134467) (lf 9150611981338590085174) (lf 14430134467) (lf 14430134467)) (node (lf 3260675) (lf 6124994649384040972300) (lf 3260675) (lf 3260675))) (node (node (lf 120407060603027) (lf 1053959969609433174) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292319) (lf 963872580610506792) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 8043681241621995257920) (lf 14967070927) (lf 14967070927)) (node (lf 3547567) (lf 1044926383350136858) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454617) (lf 7896026202248525037592) (lf 123708011454617) (lf 123708011454617)) (node (lf 8486466157489704943750) (lf 8264961094718503436332) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 127008828350631) (lf 8634085142770878251080) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375473) (lf 108863060230186) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1400971) (lf 109960491499560) (lf 1400971) (lf 1400971)) (node (lf 1062946280693907596) (lf 7379472334386467536924) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966989007) (lf 8633913996089433210934) (lf 14966989007) (lf 14966989007)) (node (lf 132507192107241) (lf 9150666050922397696102) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 900825487919087680) (lf 14161207443) (lf 14161207443)) (node (lf 1499289) (lf 8855401011470265925660) (lf 1499289) (lf 1499289)) (node (lf 122060220809366) (lf 9150449853951027707962) (lf 122060220809366) (lf 122060220809366)) (node (lf 3211535) (lf 127552744357900) (lf 3211535) (lf 3211535))) (node (node (lf 10805813389) (lf 1053968763756265483) (lf 10805813389) (lf 10805813389)) (node (lf 13356277955) (lf 1116998268757737512) (lf 13356277955) (lf 13356277955)) (node (lf 123709958095008) (lf 8265105220901695832128) (lf 123709958095008) (lf 123709958095008)) (node (lf 3244369) (lf 1044931881311010848) (lf 3244369) (lf 3244369))) (node (node (lf 24741763391523) (lf 9150422813661565763608) (lf 24741763391523) (lf 24741763391523)) (node (lf 1044949476249747652) (lf 9150422824656682041388) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136905372803273) (lf 9150548943038434689100) (lf 136905372803273) (lf 136905372803273)) (node (lf 3449251) (lf 1044957171152568368) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p36839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6438f46e390121b8a36dc8090db51c8e40487228d531fd435447eb8fe61aa23abc7f10d511d563f586a8867b1d5c19e46e38eaa0cf2006c6e300191b7e36f800c8dbb1b7400646db8db6003236bc6d7001943c6067804921e1453e06d803b21ed446602a9118a14301fc850509980fe426284dc07f213541ce07590728847020421140a380f6028a04fc07b013d088e02a8222884b02042124429810210a2113c055044d089602a822484530154114425d80fe097212ac07f04a9095e03f825684b301fc12c505980fe416212dc07f04b5417603f905c87b3015c1ec412d80a604b2099c053026504d6029813480d30144034406f80a201ba04ec07b0139026e03d809a814301ec050413180a604c2097c053025d01ae028806aa09301f4824416780fa059a0b2c07d02c905ae03e816a87b7015c1ed43dd80ae0f721ebc05707ad44960a29124a0fb0e1c83e514d855643fa8a5c63f0d914486029819b028e04b2878d12100bd050e0cd8053028643c28a4c59f0059451e22a906aa28b037403d809d0136414c0f251438c8609f28a0c28b01aa0d9416043df80ae0f7a89fc6590da544f607584ca8eef1d643bb513b80fa069489b513987a6140282dc07f20b544de076913588fe030a899c4f11bed1b86370808aa2631d8c37547738eca20243b9512f80fe0a6406144278102109a87dc2d10185029605290fb023d10ae040842aa25b015414d80c2a257064c03a912a80130ba4004512b81e60ba40915129815e0b72882c02f01151c0638080a4a1d343a405247018e021bbc03147058e0a0292877c0490272047a37ec6fd014943968728218a113422416247ed90161fb4354472d8d220b72386c049045a00c402f46f38dde1d12004c0490de61e8c39682170012000c87746f380921bcc3869104a1eb003405290f50db5449e343906ea24b03dc39c476b8eb21daa891c68705b91b8637080a48dff1bfc05251218e3a070a88fc049018e021c030911d8dde1be211fc31f047d446e26d85410a1d1cf603b823e8df71cf43d186fa83bf077c2c251198536088a39ac7e70e69445e18489e480cf02ac05b8066a22b135c86b46e78dce1e22889c4d10add1e6640587988ffb1ffc3fe47038e0602923c1c80b0f05444624e8d1ca21f076c1b947e581ba1f9287fc48101851ce602981a705ee04b2395c7f70e551c7638e86ef8fee1bba091c04b014a43ec09142c38e7243fc16146f790121bda875c6a921d61ed2883c077009a07d488382410e521c9e40487388dc31bf440386f48db3032c13782c2800b1c9c39686d90dc21bac3b48004a21b1c040524005800a018a885c0a507921c043b3c7f70ecd442639687a30ed1441e0fa8218979b2f3411e8b6aa20b017c000811ca207021c16091018dee43fe404874280cf00f403350fda1f60292384c7f70e1143ee38487f70e01001600283c88fcb01ec0bf87e48e0f201c38350f9809600c4067813921c3017c05290e10dd51c663ec8718a1db43b439350f780a2019a3b1c8070ec543d640486fe8e37035438d50e9a1d21c0a38dc1c3014a438438d416980fa05a2879c0ab05a943c607b812ca1df047402f870721db201c37550eb901a1faa871c07f21c543a610b90e78dc21cb23e6c80b0f99439639680a50dc21c0a871c2a304b11d0616080a50e82438640386fc8fcb010404d406d80a201b2372c6e50fc9437e248845a82db01f40b6474f8cbe1b3a374c6e90e9d07e60fc86aca13f14ec84f50dd822e436e1098f38a1b317dc36250d789d61b063c486c10dcf1b9c40150d5836e15ba869c6af0d79434635a83c109e5433e2b790cd89aa432e3d590c98f0a13aa863c2bb18bd1d264068748a18b17fc34950c38ada1e0c40587a8a18314cc36450bf822e0bba3f7c7ef0d5142f625e86968f0b1ffc3c250bb8aae429a85cc11702791c563738714a16f017474747518f3e1ec43a850b58f021e5e4068796a16717cc36250b18bfe1b12857c50f0d521e6c3ff87eea15b13cc855c7810f1b20343c650a9a14a1ab2853c2d30596030a852c0270052168a851c53b012207640c250a183f60a9412b509f83ae02440c2509d8d72045c27a509b8546095284cc2a104ad425e31a8533083a116a84ac6bd0ada13463fe87ff0f55131e26380af09a1424e26a84e8a123004c01483b2a11f3c5c1378fe8a11b0d3c194506d870e41b2845c08109060e1c21550898e4e201c3a05087815602bc2808566a10b02bc05f81e48e171f64385508387b242062e886aca0ff02d405d802ca0fb015c24183d6a0f703ec27350798a6e118283bc6ab09fd07b629b846483d302a405b81e883cf07b405581e6a0eb190c36450738af241c623f84cea0df03a41b882dca0db02042418422a0d715ec36450698aea1b22833c19f03ca15dc364506381020e04831506588fa015c1f8837f07b1418e21f847b08454186321905f8a761b2282ec61b20b70a9412c505983ee095282bc40f0c291afe35f85a920ab1fec3dbc80b0f6d414e32190518a6e1b22827c40f0a25413625684c10185412e35886c0a09304040b350478d56179c2f182a90445411635986c0a087410c19883391579410e567833519f9410619c833b182140fe5678337151d40f615b867ca077150426d850ca06b126481a5039842608ca81bc49b093e385281ac3c107d5) (ReplayFast.packedGroup 6 0x30c77b8ef303ba13c40978eda9e0b139436686630cca1b4429281a323f6030c0b284c5064a16048ec8f04a3f7199433180c3117213142c051f58cca030a45cc1d9039a030a3d0c935064625cc28a87530d921e8431e8969117214a4199833b11e6058443151e78ffa411228ac07500f214fc2a7855312d2257426d851492f70aac3384935864625cc3a987a112d2153c49a852b0da21b34155897b03460aac1918973102a01c403c807300ee19a406186c90c363c1407091d90b0124d619189730a9e24d28f1c67113070aac368497b8ce22526240857c926b1b4436682ab090e19c430c86c88f4301d403c91dc8ea701d403c85310ea51e7e16783728873092c3144323a3c61b248f1807500f20c8c3e9877d0f3e10e43a9d1dd12d110e603c80730a6a14cc431894906720cec8f384390876245c45c8983092212641ce82cf126a1a6a191d1f512fe478c03a807900ee185430b91ef0c8e161c352897b0d9a1b3c29f833f23fa25a428887a10ea60c8c479834f122e0ce4431853b23f616dc2dd8983021617ec8d351fd8a2e1ab28fad1e30d92478c03a807900e647d443185350a7647ec4b489491306477432c879d0ef610e421d849109320e748fe51f5a3ea0ce448b51fd8d2624d649a85fb12f547d68fa88f3069e1b3c32c898323f647e443151fb80ea01e429a853b12d225248ee91e70ef61e728fcc33b117247de1258326a3eb478c03a807900e60ccc19a88b910c614d429d8969129247743ce877b23ce10e44c184910cb247a61678696a3c701e403991e91306478c31d86390fa625244bd877d073a10ea8f4d1e923e5479e03c807323cd47ce03c807723e625ec3208633117225fc30a86470d9e0ccc19b88f3069e245a8f9d1ef12fe47c631b88b906660cdc4798917069e1b3c30d8326a3df01e403b91e0a3d319cc03c80730fa61df48f486430c6a22e4199833711e6245c8f6c34f0da21b3c19382a5091a19c28f5c6bd0ffa1f3a8f4c94923cf127421c48d78ffa1af23a8c07500f201dc36686cf0a7e153c2a9833f06a20d3c4b4895d11ae23cc26d82e106461d4428a51e588fe131406151e380f201dc31c863112f625fc8f0c58b0c2d477e2438670a3bb135c28951db80f211cc37e51d980f6037406151d78a76427c061807b03094756299852ca3a7172c3e38756a3a3010c04e41ed884e10ac1c081ec8ecb1bdc3b25131879244c40315135833e03ac89a51cf8b32189a8e6c0cb086600dc37051cb9fda47261f28fe8a38f0a741b5872ca38b00ec04e51c3853e1a242408670a38301f42ab854f0186006c0b351bf89ba149a8dec1a101fa05928ddc64308c546e62909048a36f06848dac145025946ce26e85310a96149a8d8c0cd006e10d4045516b8c6645aa0b4c16502d2040429342c384c207cc16151af85b2030426551498b4245222edc5db0d5946b634482dca357154c2be51a987160e24356476b8ed60f1a8d3c3850765469623e83d8a3471f143cd850ca343198c366519f80ae030a396c0ed0e59467624483dea3370fcc1ec51998af207aa8cbc5530da146560d4812ca32718d431651918c6a417a8c7c6690d994636072915ea31711b437f51898c62461e32c862aa2bf00f48af5185853e1a1c16c518388a61b22347c68f0d91460606084c8a2ff03a426484cb0d1e41aa8bec1ab06c145ee31d86c8a2f318f41405177869a030a8bac29d035644da8b9c63b20bd45c62cc862ca2df0dd41e3465b8cb6030a8a6c1a700a645328b6c385076d43c6017817121e145ae2c9862ca2d318c431651678f2e1e9c2b65083a1061be2385c47d07ad1b7e38586de9013458c404516588fa1322404c0dd1011458e34586c8900f0674403516181c2060c229809ca2bf053487b515d86fe0f7a8adc48b06fe0f628acc36105561b3287cc2f721f1455e1ba83c8a2ab11f41ef51538c6e09f28a8c1a7228f03dc0965145897e1a6a895c48b01850b0e14382c30481447e31a86c8a21318fc82f47958f2a1faa883c7970a1944160708451013d440e07581e4870b0e141c186ac900f052c40350f982660cb4877c361055643962a986cca1071c94104504181c6052401e90f6a07f0a2411587f7819600d413787f6901b03ac264480b872e13a2404c4cf228e132a403c04102fe45123ffd10907911fde03991028dc301cc37047f5809a43923f9c0572105001602780048fe3062c87c423f80ee08fa3f7c29522551f9e039911e8fbb062c87747db80e644123ecc28f220d018e024806280bf012402f40618092018210bc04d042d022e039808a848301dc120415780ea055a1e4c04f0791021e0398086878f013c1e3421b809a086a10ec04d043908660268218823f012c08f41218096048208ec04b0239104e03c8412811301cc04447d5a08240fa3e2c7ff0fdd1ee63ff87c48f231ffc3c8474d8ffe1d32399c7ff0e651c4e3ff87128f631ffc3dc477990161de236ec7f70db91c963fb87248dfb201c37e46d7900e1b5a3afc8070fa91d763af875c8ea71d7c3a947378ebe1cda38bc75f0e2d1ebe3d887ae8f3f1ec43cf47958f621e523c4c7b10f111df63d8877c8ee31ec43b847d18fce1f423e3c7e70f8d1dee3f3877a8edf1f9c3b747bb8fce1eea3aac80d0ea91f2e40687ca8f8320343e047598eb21f723d2c7590f491e8e3d187da8e3f)) (q (ReplayFast.packedGroup 6 0x1acc66192cf1b0e258c1ab8e45866234b2720c8b92575258e358869f0d661abc9678d871c82330c36886cf0ab2155c323866f0cce0cc46968e450a0e258c4b08327065208ec0a790791bfa413c82b92d18fa21e7283cc0c309764b4412b80930c8641e2968c027043e0bec0a2812ea0f307b483c52cf85fa330a966c12f05f51186965919721ca0aac323891f1b562484649866d0cce0d7c1ab80c31b5e33f43088613081e102c11e8d79182214dc25d80930c861182965d0e50c8e465c96683511b56364c33391b3259636ba966d0e50c8e338c66586672366339c965c40b0c214b2602a82250046030a963c7fb0f6e169a857c2e102a242ba70bc58b0b1e385a962c6cf0cfe1b12961c65f0d994556202915508114b0601e806ca57f0e6c95ec58b0b4d4aee29c8580a5730d4436852b789ba149c8fe8504a56b0e642d352b3833a487a958c39b21f54abe3f0867ca55b1b1c955c1850082027a231c41d08c54a762c8929ca5531df43de52a78c92163c30852a58c86026413f52a3874a0eb40165171810201fc8b852a18f621f8a94fc7810f1a13d294ec5f10b693d2e10285ac9dd319c43664ee59e963ba42178ee49e9710c42198f4aa1e30624878529b86f643d294cc685099d4a5e0118222a52b12cc2c252938a7e49fe32386d2a30f18c48c3527b873a169a93cc39d24df1fac3c484e89e231e243f54edb8c721b22462c53b08c122ce1ce84e8915f1fec361489b8b32199c31748678c8e214619f86ce908b1e0c2754843a36a0c2c93d8845118a210c4288335107d214644d86b311d222cc35e87fb10061e0c3d788af035e15bc29f8867010201f42958850915f01ec03e818510cf14d4428d27d115d210e42892791085217e32386ce90a349bc93f80b30046088c1b582ad251249e494586430c6e0cd4359808100f601f442f885110ce1af42c587fb10021edc37285a70cfa10d478883171db54a2e03d807f05014a2603d807f0c820a0293fc07b00fe0a04473837100f601f43638185066a21aa937c07b00fe09ea473c07b00fe0b3c93748c5908a227c93c927e908b0c2c93d8333118a211482288e70ff523a603d807d2511239e3c186b311ce445447448e78a6a494c90488e6908b0cec4224ef18a624a2a329c6531ddf1e8c3814edb9db63bbc1748ef0a52314c40f2528f845a08ac758528d840a4992945c08100fa153c29552898a72076c0c252878a7e1b42942c40f0c214a0e207850ca50315047ab50bf8d7242fa93dc8fb24f649fa855c6b9022e13d485584eaa4ff00840088309021949f626b84eaa4f749e419988c0a4f301ec03f807d04f60a041b892778d8e061293ac5f90d8949ce2e786aca4e318dc364526f8c7a09fa936c7bb0b4d49ae102920aa4d309fc05980a705b9499e91586bca49b020403e924ca30f020403f9186a4cb162c2d452638ffa1b0a930c33f0da1497e170925d8d660bbc35e86e91009210e19a8842a4b7135c92cc4eb24af1e244019044a4ab154c2bf5253810201f426e852ca4a31b9c275524f8cb21a5a8dac021016246d2926c4dd0ab614ba925c2a103ee0892924c1fb0d59491e35681fb0659491681d85410f32490e3d4856ea4830e0c1dc85f1076548fe07684cca3370dfc8cd4e8381960354741523d845a07c41044f11885e10d4788523ba03215ac7c2523981d20674061510d81d2067c061421d89160f72091c0f30322012c37f910d02461b6c39583c3043948de014810ca46b162c35f52338b5a48c682a86bca44b014c912522f89ba2572916c58b0b55251690f80c300fa0cb2493d22d124e0e6c4a2522d873a0e5c497522b8cf248a63728800a4471e143e7519f8b12163c66d46a18d42488c0ce81eb03c614e4196807d02ba44848cf52278c5e18d4211519f86b2154c366857d0a0612048cf46a1833a07ac0f1853900fe154c366857d229a1a84912c0570a051a860ce81eb243e154c28182f389161b32175c2eb0d420bca911c19d06c243bc05681eaa4430a741b0521f80fe0a8c061521d854e088a90dc55309fd486636d86ec814b012c05252178b361ab290ac2cd0c86024c13f4135834203f409a51fd890647f287ec18b21fa0482909c1a3064a0a8c1b05211864a426a907c8630ad90b7e13c80df013d0b5e16f80ad05ad48361a48326a41716242d4520989aa13aa903c7c10f69481629c857ea4071374294520181f205928ffc6310d9147f61c383d8a3f3126c80a51f38f621f3a1ddc6390d350ec61d88017077547c6070809ea1f71e0c3db85a70d4613a2864c5fb0b693c1625f85849def092c1964ef38b26189a4bfc533083a149a4b9c53512b925a63d4856c92bb058429444d189a21af249ac5970059245e864879a91e71fec35e48638f521eac3c187fd09d61a7c35e47a18b2e165401647518d3a1af228ac6470d990c8e29886c880e30c8c36480710f3a1f448f943238a2a0c8c4b9853910c60c8c4b983390ea2245a28ac0710f3a1f4419189730c8e14544bf87a10a72218c19c8335122e23cc1a791f88f4301c43ce87d10c8e14544bf91f10d911d4e29b911e8a2b01e403b86148a270b2487d407180ea01e43d084d300e2144c4b44071926a0c8c4b985150f421b3432c86630cca1b443a9881500e201d403c807300ee138c26e84e507be2574782852b084a12e42c0819d23b2) (q (ReplayFast.packedGroup 6 0x262c4be87078b164b1c361428f883a189a003d30d07d2194c24984a107c20f0c003930110750486174829521f9001e2778057003e003c0a5900d1f120edc02980571e9e062c02a8fc7003a16947d5822d00621c340f886eb0dda1c1c39187dd0242082c00380f305d2097c3f88f69200e0a3c9088fdea61b194c985c05100ae3b12984c64301321192329c49f07860f8c329898b26031b0c3fd878309d94be61b681eaa5e70144769465387ce01443298ed2a2271b24874c01f001e18ec31c83b48ca70f8c1f380510ca63b0240ac37b0825203e05b801b20be059a329c01f001e0f841db85ed07ce124c250849f078601449828ea500a2015475680531d1e203c36583f9102a261432986c30316444a407c05500a23ab40f880531d1e011c75f86cf032a0ba414a86871d6e08ac40790e88ca701540288ead008e3b541fc82970ca54a7e31d8631084944c635c84d5253e13a2005c00b000644c2971c6cb05f54b8631d8635130d044e089811121e93e563b280889f03190436443c386160f0a4adc22d045e4c041b88fa08787256c18683c3092202e405b80a900ae014c02881eb06023e5440d887310f646b497b84070bfe3cac7c782dd11260ba47be86751f021b2c7c94f95860202dc18680a903d64b8c4ad86c525c2209c7ca91aca5c302e405480530bfe17dc16e92e1235a08bc79f81391ef94b8605480b905ba0154412912325c220e2971c95b061a02e405b80a900aa014475686c5061607ac74d92f10bfe17dc16e8eb70602448c97c92e325ed256e18683c30d8a0c2c18080b7015207ac1f0805700aa014400f800f260e3b147568e9b07c63b0497992f712b60eda983c05700aa0f9c9818fc725e74bcc8599122a60b015c0288ed107ce409a981c05700a60f9c7a781391f114bce417849f10714b8615d8fbc9f2b02e4054822d045e3e8497082dc930317dc203495b8bde17e4979895b093e238410989809d57015c02a80511d563e541188fbaa5c342cc85892e0a5e717bc2fe92e0a5c7260415d891487870c341e14571845608b475b43f980ae014476a85c71d890f0e18583c30ae2015418092e307f23f347e98055103602e43968fbd04623e621fcc81b017202a4891822f21660b747fd83f91fe94b8e410805700aa014c0288e8f1d963ab417491231d7e0fe436585e88ae302dc18580a903d6014c0288301235a15c47478ecb1d364bdc97982e91d7e4c041158eb7238e3b4a2b8c0b7015207ac8d6857125ee08b49804571a35a015c0298f2b260208b444592e30ae214043d484d310894c06029805125ff3ccc75281391ee146b602a805300a23ab4817cf3902723dda4adc8d1042625c21fcc0bb015242cc2fb84ce87870c2c0298f57205e3b3405b80a9078607ac7c7813900aa3f4405c930110350f0e02b902700aa3f440298f57205e256c76680b9008e0c1c980880f10e6046c08c92ff0d9a1b148d685f707f23fe444790190512034410a83c5078600cc87a52ff80ae409c4ad92ff216621ec1e0888ea60308bc819872d1ff14bb646889710426222a891c81b25da2082766c0511da1256e02a8fd100a6015c28188870da2256c76686c50d9a02e4054822f22463fe2766c05300ae140c1b588871d7308bc7fc495b8d8a1b44366805300ae140c0288ecd25321a148e385f712c23ae4443895b0576084c483830511994bfe05d80a9099e40ba97ec0bb0152132486092fb817602a4267863b09914be6979821325ef222c0df8878a5eb08ac75d52f391a206fc46352f1925a209c0df88fca5df015c02a865f0bd14bb61098834a5d7113436451ad817202a48d648f591ea3a72974c34f06e54b9e29a86c8a5cb0154029835705f54b8e40d8887022e21ca970c8c9042624ca96fc22d1d9d4b7602b805525b716442f34969a56225a2967c4d521a215b43c687a6a53302ec0549298a50b0a243fa4005800a086283cc6ab03f93bbe194825c99c707c44b1c2970431248601d80db00d123de24583d891eb3dfc1178f7891c7112c1c084228fb314840b6473f83f2088a381c04b032e1c0a397c36d064d1c9e26f8651871e1ab215cc0db00d50ace02785c7048301e430781f504821fd410c87d90e5e0ae43ac865084830acc120873f0e4e1d6437f82bd0ca10ace15a82b31dde1942230c6af0d66258c8cb90e50aa60aac2308921250a238c6a88c810cda0d7c47b88f5018633f419b904317fa22e4047858125aa12ec26e90792365238e4b186b30d5e465c87284610aa6248494282ab06ae0d6c67188e311c2324c33680c3066e0ce45f38aa7011e22e40c28581242603b413d52858a72410c1ab8aa70672324a490d2b9069e3202230c963232e1acc189833508c214e455383512085118619a833112420ccc18989630aa643948cb86af0d661184942907518214a1615592b906aa338c470866d25b511861988963232e1acc2308cb506a235e2230c6b312c6465c19883351242439415585530d5e1a7c34e84610f9e1e142bf819d2596202c94252cb8afa48948264921924223a44355285994a0d446b44461a1ca191c2a992cb08c24ae494292cea5b714dc1b080c325b3078425d8580a5af03ac2bf52d5830a4b4e07c816ca59f338c3338ce6a0f31ab4722c4870c3e0e3c21249638d621acc66189631c5e153c36892b906ae39146c349638d62) (ReplayFast.packedGroup 6 0x324985920f204a3e242b59210819314fc00480a50a7e489402a805305b60f9c7e68f5509e23ebc1168886814b02dc054818102960792004c01b001e160c29c814b02190006003853f244a0154029805101920024000930b08ea3adc7658e8f1d5a036414484f110221c0c75290e703e208ac10b82e91d7e15f405b80a905b6052c97c40018002015c907853f00a640947f68f4f08d608bc1448fab0afa4c0c7c4856b10261fc2000c53f244a015402983e71f9a3d547fa80011f5e15f43ee40098192001c1f080bb0152014c02381c9014a00241f283f9061e3cfc7a68f5901a208bc227916320d63ccc2658f2b006210b4228818f077e3baa187c00700120f8406481c907ca0fe427883e10a7e4894874830f23910fe602a90e91f89002602b80551f8e015c0298f4f019207241f08057001243a48e54009800e065c06481c9014a0f8405d80b90152015c023801d0512002409c8f8920d6113c814900d22c6202497084cb23763c6c811863508e2095c8e682651fbd002614481c9045e034400381970192029429f800907c2015c803857f0d92052c1b6882507f21a2c81443f9817602a42658643262220e2052c3e10fee0fe2000c475008e065c278881101a208bc14486fd014a1bac000805e87f314fc912805500a6194c7fd8fd31eb213c4187c22f110d072606480070a7e48941f080bb017202a402b805300a2007475b8ec51d1e13c4979916309961b24321863508aa22a412b930f1d150326064800682430f9480d40c98a7e0f8402b86c9019215fc97d812126021a3481481c505b504861f092fb06d6072409082db8a7e489402980511d363b2c747856b09e2255a090c4750a7e489402a8053008e0f9c7c68fcd1eaa4024067813909e2204409041c987c24bec02b930b205225f41878305260e40920e2c3e72061032636480bb017202dc054814b06e207ac2be917f0d1e190c16d400787c202e41fc80c9000e0f9c1f281c9038a111480a8585222641ba222c3e107ce0f940e490e9017602e4054901b0d224c4c26541c99d9a40642ba9014838b032400383f9038a0f941f080bb017202a402a8053008e0074364844f20323d3480d8fc5239215e48b192e101a20a247c284cb2022062c21686430c6a115423782571e2e4c147ed41c587ca0f9c1f0901525321b22003c3f90192001c02b83e1204a0fa4800900c800f015c81480c900a6015c7a783f9204e15e47c48139019e01547e38007038a1c347d541c580a6015c7a785791f12062c09c80cf00aa3f1c05d80b9016e02a4023801f0dd61bc438f81c5039205bc1b1872d1fda0a241b290070d96153c8e0902b1ed2476c0b890231e36111421150e98d92113e05d80a9089e43a42655313a0ea0b62982c02f26094c4615b881ea04f015c81340c987f2015c02880c91d8a01441f08ecb07c63b04800cecd0b0a052c00f800f20013b3600f800f0a6e0eca064c3f91d9a032498847438e461d0a988c0a907c202ec265857500a2458c7694ea98c7a1b22064c3f91d9a4c4406443bf851207c413786e101160efc37c872b0431032625c842d0af215d41f080b90152015c0298051008e00747628e8f1d363a94760818b00723b4c36492e10c8618d422a8ec905b2095c745846f1d6e3aa4064930f0dc14a1611592849d5301540288289050e3aa2988c44f07f241a4766530f84ca09bc74f530d8cce1b3a982c2650dc14c0605c80a905b94bd60b08328a5c302ec054868b0886132a94cc01f001e0edc31f83b2a0030edc1d9863f02390fe6970800707c202ec054805500a2400475692991d820f8c1cd8ecb1da625bc1fc84cea533001c1e1897921fb0e4c98043f9a53217b41fc8970a003001c97083e1003e003c1f390fd076e0ecc31f900125d640c2800c0bb0152015497a84cf1f9a40047d752f580aa4bd287ec3e507ce0f8405d80a900aa406c80a8fc5099e1a4487e91c8a60702dc0548057029607940f5816f02fe0d8c81f8f1aa5eb1c2444552e1800e483c02b80511d8a48468008faaa41f015c02a8fc6a1fb08bc4455001845a222a044c1710111124e35e87550ff1001e2b480070926014475240078926001c9794fc38b2216da7a3c6ab0a013abe97a8eae823b006c007905f0219001e05d80a907c2124c7a384cf0d22001c1e1805500a23ab475b822b02393d9643681b912453d1e00380511d953c7e30586090b2216ea4bec0b901521a34305864105b11fde05d80a922c6133a249c007241e124a3f7c5890b4d124e00383e1078602ec05480550926133c7e68faf045a225a3eec0551f9a0a2411680531eaa02dc054813702723e340f281eb02de05fc1b187f71e3d124e24980070786015444b87098e1208b41188fcd0d223ef2384cf991f5e08bc3488fa08927124c329c0572051124e1f2849320351286365900489270f8405d80a9000e40c426492fb25d504769078896811301cc01780890df21bd437787090dfa017c108811c800f001c05d80b7261a4c142b3849f0932194c1f484930a660f0c25087dd0d91128605d80b70ace14cc4be449380ae01547e38fab045a220a003d30d07d2194c24984990942127c1f084ef000e04dc98183c3016e02a402b805500a6007c00781e503d605d40c0836d12fa1b243ee83b51e8e3f0c80087ef1ec925f6364863f0c72252a3eec63b25c2)))) (q (q (ReplayFast.packedGroup 6 0x4f86827911b1bfd4f7e14c8256a79b06949e653dd854a1b3a65dc6b10d6632ea9dec357277a0bea9edc6470f9a415a9ecc32721421ab29ebc38108494f562cb86aca07715048b3903aa7a7103c71053d183ae0dca1a4c34905f60c0c09753cf89160f5a9e6c1ab06514a7631f929c860f0c9c19487f102b2057418353cb86ae0ca29e4c357064d4f1e31f85ba8f231e6c3c8909ca78b1e443cd53c3825a1412183c2fb060e04ba9e0c1bf277f01740a053bd8fe20c9a9ddc32d06520a8c12b53b9893215b21dac04507694ede31c85910bda16d29d1d3a304ad47a631e91e8a76b191c1568696a76748c495e53b1a6864af29d7c4d5275b0e6c9a192bea757135c26a8e30a7530e7485a47a389ae31223b4c7a30ed14e9e11185eaa74b0e741cd8dbea747165c2dd53a1873613a29cdc47b27354e7e1ce90faa73b081435f539b8972109a9bec4bf0d313f7e363929112ba1f4e24386cc8f6308ec8f0477da6fa1ef221dc39d0f9e1f4c3d8877d1fbe09c421d53998d3217a42ce9118a72f0d6c36853958f821fe29c9c7fb21a524d62de85b7075e24d29c8c0bd03c54e3e3c5871702814e3608b878b0e2e04f29c5c3d309f94e2625a85f50d25431625a90c4a55310ec95485aaa70f1b343238610a70b0e34328538389a613aa9c0c5bb0b6e17ec1d9537f81c202729bec78909d94dee2c885ed0b6d4c9623d9324a6f311ec2125377873a1b9a9bac3570da14dce2f985e2a6e30e1c2418424a6df0ffc01f8406a6db135c26a8e28a6d7135c9a35369800224b29b1c0ab26c54cfe05680af267d4d9e0dc81b514814c0e9818ac8a6cb06e44cf44d189a215ba9b1c167015e00a421553618f9e1ec495e535f800224f247ec00111f924de0008936a6bb0a6412e5251a4a21b0a9adc7d123c14d66013816ca6af127c33b5355896e030a9a9c4df00594d461c7842aa69f0d5c36a534d81d606129a5c5130d2d4d262488676a68f163c3578492a68b16442f5534389d24d063c487bca67f0974015842aa3d71abc8f592a6a67b1aac27e529d87524a7299dc1a101fa059a99cc3930b754cde07584cea66b0d3c36853338c2e498c3e75223a44613aa393c72708554cc61c984e8a65f1f343f08676a65b03b416e532ba0f61ab2994c02d264f138435650b589ae477485a84e88f4f1e5c3d35325890e1a5a991c3d3204d4c869058d3ea63f007405c825ca63b218c2b9531b8782172298cc6c124114c5e3e287cf0c2d4c561cd9092a62717ac2f285f707ad3c462c48f10a623124434b530f896615f2985c3a90b754c2625a85fb0752100a983d1f30b514c1614c82dca60706dc50552fd8002212297dc6b111ad4be60fb82a104b94bce0dc8db285670a1c15952d58a724b528e0c1a5238105e60cc81788e1b18dc38640c9806a03220e4c04d03910486090902888c714cc23152e183aa481291cc29d247142ae26a90aa847f0a4411f47e7805e1f9a94cc5352531104e23384128fbb06643ee47a585361e921fcc1a507f148be29d9308a24f0a7c8934e8381a23a0a8dbc535245d3bce07e91b68fb7031c3ed47038c663bca080c1a502010ae62e98702807700ec15c51b9834a46e28b0c04122c1428631090a0a0b30a8482c52c7a50a4b1c04f495d884e1094015838d12ba096a963c015002e095c0608424800b171c002529982c214aa948c16106594a1605680af04ae00ac212523d891a0a940615227893a15b2908c1db2575483e2f786c4a3b71ec42d451c9869e1b3a8e2c3510d9d45fe14d8228a227081411a920b0f6e1cc2874d1a92349439e2c986330b6d42669138628a0df19f491486c28d430db4350502b86e21c8a005c487054a188c338400580160012813c4dd0ab613f2811c55b24054006198833515893f7e1ce922c9ed3293c1ce8a2e9e3703b407485829d9b039416e41c59da60714814497d873a0e6c5c04963873a38823ecd2a10cf1040608087d881b7036c8e2495595020e74544493f834a4802370c0cd08da1b82408c6ad070a203e2ce802c90130dfc385441386ee10bc20947f78baa23da034c0e707fa01a23f8c1f721311f760ba90488f4b175c114472981fa1ce220dc6350b3e106c313472585aa18f416e417982f24a440b3472381d2078c0f582d505ba1c3e29c8ea88e1b092c13e47038d561be60fc829b0449085e0f88217041a1c8c39446f180de01b4057801707ad1b9e35785890db74b1c35e46538b8e258a105c6f90e4a082a23ac63f20a111c626b84e8889f1ea42b9444583e24a121fcc52302cd0efe2299162861f139c35642db8f5e15ca0fac26f03ea1be4392923c83eb09bc04341c980ee07d436d41978cce17aa08ed2290ced0326137808a814b200436140898f4a1c3a004c6e70d85001e02b80530d561412000c0070a7e489400080090a6214dc29c83e1003e003c1d9801b021a0c3417f808900aa014426a84eb0f12200c825894f112e0e5c7608fc5045a3e9a044c95512ca233449f84d7208a0e5c37384e88013000436383e1001202ec05484c925fa203c22084530a7611342168491000e14fc912805300a2029408e8137061a0c2404480c909e23a3c1f28f4c8193255c4298965120e218c0dc85728113015c02a805300a2011c7628f4f1f8e3e2478d90231ed2065c067847101e60222004c001000e14fc02b8009014a) (ReplayFast.packedGroup 6 0x5849e5908d20464fa43fd8783241213ac6b68d8709a61274a188972a8d318fc87e85ba869344241a4533189ae4cc42dd5411817e13221a4c3491db605f451753a3869e51a41934e0189aa502a619c3c1205128be31c93a30bf6504245ec64728490d261a488bd186642341a7814f064e1fc49ee8257005607ec0ba837305b202bc3678671266a1ab49ea853f09f2134c2f385f11c0228bc2874e01988a38047278bad1ba2512e24d944a986722f46198feea833496c64648bd869222f4a06c34f064e4f7412b81fb24c700249c148bd869222f42889263181e30c424e92451675498e19b8d77289a2dea45ec349117a30cca30849d24c6301c9228b32a4c70cdca268b74a48b0aec8374c33a8a60d22517d2630f3522f6a2e88bd145e30ca45ec349081e506408389d52802042c45e940d18221aec09b81bf248a310435684df062210a49e581751f155066a0c8337020e2842a2dc8d70f36505aa0cc3490d76042ca008137066e247ca068785277a4fc435684fb26e91e1609b831086930d243c2908d069e0c2c0a783271cde394470a941904761e743e8885f20ad1e161a48eb528921e147f7cc45066e362a75acc59066e367a3c2d3fd0f0a30ac19b8d708f0b103ca2d82d70f0a302459a82bb2882131c60d849b1fdd1e16207945b05ae50e419b878507c2126c2638fee8f0b51046b043498692042ca008785020e42341a7830b064e382c4b68e5d0fe21274a068eb502ea0dcc14c82d904ae02bc01586cf0ce217c499a86ad27aa13e42f35469a7ba095a75aca3f176a131c03694711bb11e161a48785140f313c19b8d948f0b51840838785140e0cdc4e54785a8ba12743c28c0728d22cca3c2c10728ba127416b810b28be0cdca208b75098e01b43c28d5e86930d2475a834f06162f3c7408c6b1c460ad424e86cf266a191c29f867b28ef510c2b64eb59d6a31aca3ac3371b613ad608581070a223ad424e947398620cdc6bb4eb59d6a274c19b8a0e9d6b0b5c75a8c0f167651a60df82bb0ae61eb43d986e50eba4f8633d886706d13ad619b8b7b056a51045bd84c700da359c3c2c05d1d69144663483371b5d0d2608594010f0a0d24083908d069e053c193823b0fe20c2ca3485111462253c65b84d7281a51cc9f086ad0d9e4cd4152848d09f219c42f885e6a7c337fc9f085410f2151ce5188b9d098e01b46e1849f28e301747654511a11a053c207849d27f21442a34ce25081e51a49689416a8d3217c30a546781d607ac05f84cc8f0b51a43c2946728d7041c4eb5467820e271ca11944113891e16a34878528ce0cdc0838a12a8cf4ff4a2082d7020e131ca3383371405519ea119467056e2802a34c78502165004a34946b182630d445f81bf093a50342b987a928df1e0c9c1546ba8d60cdc5bf546b8216500415a833705ae35ec491840f093a503481d8d890d5a137c2148ff0a8d3042c9fe946928d62cbca119441165951aea2082d7026e131c036946b182a300c02e849f05763ad2a35d42328ce0aec600546985ae4ff40859441026e131c036946928d651b619b8b70a8d7508c19b8b6ea8d30ad4a3383371ab6017424f8eb4a8cf103c24e8fee8f0b041c3c28c6d066e36ca3c2c7851866508ca208c228f0b1e14a20c5fd0d8928be19b8d788f0b483ca2087851446508c51754419716508c5cd4785821601b418384d728ce1e1432386cd0d9e14fc1ac8229288214342078dc1196a01741098eaca8831e643d483370ada51046bc47858b1e1e143e78611066e103c6bc47858f0a49f2a33ce1f284637b2a32c8d70fc619daa31d2290cf94e0e9c186aca8c330a419b8d6ea8bf0adc15a8b74a8bb313419b8d92a8b7367419b8c56a2cf459c2865459890a109aa2bc2b50cf1515626986aca8a7135c928545189be1ab2a27c47b084d513624e944b856a41baa24cd9b066e3152a23cd7d066e30da861c3970932430c23854458f361e1423854438f5e1fa2a20c49d093235a2930c53f24c150fe26d8541213950f629f9386a8770e4c23853578c924d5aa09c3ad0b710c1e1ab93bd27924dd436783072142504a3efc7c10fbd50e615b82b516ed50de2428424a7470cb419482a3274550d61cb9092a86708ec30954318a7e15b2a17c5912851432631c90c8a85b198c25786928e7b178c39dc2a90445049e09393bc8dbb07cc36e873b0e7950ae2c885b8a8530f4c2f15427a50e143a9bdc63926f5509629f86cca847135c1cb8499081e13a421bc4370ef61e1aa10c6b30d81507e29f92c28d831b04238541d872e11c21a4d3cb02b205741a4541b89ae143aa0cce15280e39448278e6ea82f135c82753a3a746095c906c01500560eca1a4d20d0fe24ef495c91c5069250542b184fb054a503c338541586ae4dd436786632142159ca09c4fb0d595046a0485b6a81f1644356540d8b2e16549fa51b78ab646daa05c00909d150262cb93baa80f135c72848278002209aa02d0311f2215ac81953d5804e139c9ea5403803a07f412680c2a80301f401193baa7ff0d3c99a86cf091a4f342b353fd884e1f4e24287d2a7f7163c32486128a2315b43d38510a7f314fc99a53f780fa01fc19553f5805a4fce0ae93baa7e34f2c0ae93cb277a056409753ef815e159a9f6c56b1fe94fae2cb81fca7d31af49f3c6b30d6232229f2c1eb03094f8e06080af05b1)) (q (ReplayFast.packedGroup 6 0xac269949f02f60edc963d2c709221172a4bcda51ad2508c6c9547d980e3004605942389ae4eb290fc4a72192417c31d8271065251e49dd832d020a00ac3f8924903f61ce43628605243e1b2c921c7f70a05487e36690b989f217aa45ac4a7236e1b14864853b02c251ec82f863b04e242e419493bb065a1814015823b0fe249240fd931309a6191c365852b0816488c30a44a7916a432482f863b060e041ca4594012172487c0ae8159025a0b5c25386c50bee0f3ca4986710d9e1b3429f83c326aa030c921809107f605d407744a7a932053c31d86c50bee523c253912b0726508ca3e948ca84736146c88541292d487ea1190b9820e432482f863b0a760c1c0b091b728f60ca49dd832d067e0d6c00e9249243e134c0488185035e13ac3c5875d0e2e42e419b836916760aec63450b99b0a324485c8a0ea953163c35b8649294f084c2e554a181825282a52c6cf29471234368524382b201f429d935524862512a50c3590ace1b42a47c5671dd151ee2af84150a554f163db92bca7834f1427a5243812211721e7c563079e140a45ad48b2802041c864830704e2490c0a7816102ba0564096947b2782523c45a912b2933527c3669491890a159a45ac8b526a9523e1c9948f09aa13a43c0879722365022a47cd81066e30ea895d12b0d9a159c2449490a783053c3629409116a4d54a49948f07260fcc281853f2781524e84587270ac6140a45ac911066e22d2a47c53b2256117436680910a7e158c1e180c2a8f70c1c9218159020e0574096816129165004864905f0c76523ca4986cd2932527ca50947b225552869aa88ad92160cdc456549f890e4e142155355894e4d52a4cc6470b16053ca4b854129325274205912b0726135c9d8549da3ba526e9688610a933129c25b80c311520cdc483512b8a761174048949100ae44aaa4bc4d7122e143aa4ac02b09cd524e864905f0c76041ca00948b248605840ac830702ba04b4a478567094e1224242949128f70e4ca3d54918a7611748a78400a91f1b142fb948f0d8a14ec29f856307861c9c0618091096e11741c983f30a02134c9d85243a9165004864905f0c7614ec19493bb065a0d6c00e924928465244269853b0a7e157c28f80c3012212dc0c2845d035e0e4c92184e8a9231b3429590d90015508e9dd832d2492134c19490c9224a00ac00e835b2916500482f863b28f21b142fb9423291f1b3428183cf0ce1508e29d853f0ac6030ca1180910726061427481af24871e0c921548b86b21b3c1528326a88b0ca4a3c93bb065a0d6c00e802b27620e4ca1180af094e0f3c8af8400a84714ec215921f012212dc22e50c9861643229e0d4452835432686481072782508c138940902c24eec196895d249214fc26984eb0f061ea42b6856f29160cdc0df89cea91735cc24c8d62a847508c9e08271020e43249d283b1291652340b0832d0fe24b047d38fc51d8208b419b8b3aa91b0cdc625548ba74a359c5078d7716f6126402e90fb28c31db41f75423a7824324a309422a9030cdc60c5461a8e651840b093bb065a492426993ad2901508e864942328e70e74a3d542384e20ec45b88d5b180608141cd8fa6a78309c48649423020e4f0462e83371b454f06a3993a5291643ec19b87111676274c9e08c20a9172dec6079487840a517aa42c0e300dd42d608b8c3a8f63103c1ce8471216a1e1c0a787d10f620cb2a11d0c904e2521ca4294231ac6522619b8c1ca90f135c9d693e9290552166b983371859520e6ad9481866e3052864c27121624322a3fc5410add1e4626d8790a8fb11c43c083370f2e446c61f547b89da1e1c3dd92bca8f34eec196802728d11e462a08791223551c68d483dea8d300ac2739248a1931914364817d2191517e1ce8471268216b2a04cc47066e36329f4c39d27614f5615a928584263ef2864c6450d9214d4083816f211a4eec196924904761fc4269818103061b142fb93fd21924a142889473093a4b1e27587870f061b943d48677117a15b2942c2d7250a385c27587870f061f443d486130c8e1b3429f856f258e06fc19b89c6a58f35e43248d74a50b103c7e48ff11f5a3c747c58367207d4326a2e9461093a13ac3c387830dca1ea433e857328be0d9c603509d872643227d7c397202a40442188f16945f00ac9ea4349835e15ba138d10906920584846827128920d240b0940906520cb4083908d12ba1ab426986cb0a6a408c9e58a2f224a09c4188853f241e36266c48f4389d61e043c68337139a2f7c84e8c389b130b5c6ce8c09191a28246bf8d992872045c3248f4292bb14d4295895d258e4a1405f93e484e30d240b09409020e442451782710a6a1ab436484d31f5e13ac29f8783066e1ea42b6856f037e271c24e89d484e344241a48161020e14d49e5908d204609c44e18bd5180a1ae408b84d524121b243c08faf0f1a14fc27a4271869214d40b09023211a4f2c8848a2f06524494083810b27d2502413886ad0d92134c27587870f021b943c68faf0a7e36245088c93213a361a6c4d08d145e36243624faf8a6a05847ef852a9b1317f42638d89093e12746ad4d898cfa09b47d742718a6a0584811908d279632546bd8a131b66362424e81171e663d5413891f11dd54fa61a48161020e4fa41b186bb27960c42a18c6b117b54fa61a48161281251a451788630a6a) (q (ReplayFast.packedGroup 6 0x747ef90a328f6030a4aed2d1209d217e08393f0901f1ab43dfc59b101d1e1635984a68e6f14fc36944a78b164e72138c53f08161432126c4df242d0256126940d049a025425382710e6e4f2c0b09453188d1cde5f090450ff61e0c39b927d188d1cde8db92091875129e1268095094d13ee9048e38894f0cdc13884a727960584a298d8c894f323c35984a7222a3632253d1b726323602126c09504e2129c126908d029e058472b927d0f021e5c9fc941a849b09c42538c61066e369a04acfef012a1cdc3df93350ac642340ac807d069e1b3c8db827127460c9ca4f93d9003a093427d8d7f277a05f40bd81750d920dcc32291370f0a117462a8bb919a60e4c10286b324651efe39b80951fde46dc3df8c55188a135c4ae8bdf06ae4f2c9e4814f0476217a4aec737012a1efc7f791b724b631123dfc7371fde02543df833712b935be23390f492bb0c9c11d8329029e46dc6cd8d8b09ae217ea2e88ae8f7f0d5c19b91b72832362a3c2c34f0d9e42340ac93350ac635fc32391b7094e09c49d18327293e4f640fd824d04761fc427c867126c2179c0bd83930c164d5422e47379fde46dc04a84a71cde3944a2484a71d69025604a8fee8d834d04238443b8cbe4b0c34a91750d2502568db84a704e2500404a908d069e4cd40a781590d9e0c9c29f856327464f6415290a10fe20074a0184d309f235fc0eb867106e6179c8c691370c161004928839309d24ec43c08e5b024f1e5ca0d4095812a129c21d91b728a6301c6c48127277a272c08781bf0a231b0c4018715027910ee19b8095094e1444360832902b20c9c8db8737087636bca0a93bc8e6f1b04193823b236e514c6c991730d9e35bc323839d26c11b0619b9453236e364442f82628a230d5c6c440a58f76029221dcd911b5e32448b986b31aee0e74360426b9916364c35991730d7a35bc9cf87fa812b46dc253826b06520c9c0a7809518d6313c2c5851118da45cc367843b1869144611d814f189e135c635945d0fc21b3c635858b189e08ec0a78647293e52749b08677081e0e4c2488c350a7605ec22e443b8c8e25721d5c7b1186909ae253809528d6129c1ab8784841f158c3664095894e51d419b91b71b2a09ac13184d7275a35ac49193072802191c3248dad07a62dfc10282b524ca1ed43df87b70f2e1cdc3f082330cfa083c248849d0bd635ec355859d0b3614ec288802d029e02541d591db23b909ae2c58d951b6645cc6bd840f073a10ec30b826704d5098e13187e10f6e1f34932826718bd4d869b08c5ea8c308149e0d3c10d8551763cc87cd0a1e4a4c62f5449a11a0d3c99a814f0d9e0c9c29f864727b208ec2698c5f25a2143aa22d3d90d9d3fbe7f7908d02ba05841a7832728d24e8aa04c4c30d314ffe3318566a783415493252a98d624c62883c78d0ff140e626b86b918ad3fbe08393f1094e0c426c4c1070621315e08b8c569aff199485393d10185315e9e0850e98571efc39b9038916b441c3da44a78616129c13888b518a20cdc6cb48b5861622d4253944892bb103ca4e48b592ba22d418584a7185509ae13592a892bb129c45a895d0a7645ec083830b060e3fbca4593071b12135c6bf8c0918ae4eb460d86c5288a17dc16b8b3502b208a462982bb025a192410983cf0ce23f023ecc2bb0fb249926bfc4a7116a14ec8bd810706163fbc6bf83371b3a2ddca1c92230c8e1b3429f820509ae2ddc93287b50f7e1e5c39b850f0472053c02e94451ac14fce433867892bb22d49ff895ca60f009c9f952c78f32143a923c6d1225752942b3495d916a129c4ae8c2ba25631143d88c2aa2570cdc6c587b11ae1257625388b512ba0564a50810729324b1c19b8c4509ae491c62284d7116244aa963cd8b09ae491c6c584d7121e44ae89583932761491e9d8839b18360cdc6b0512b80fa4d54895495da8f222d60b088b5061625727a1c2bb1e7d25760b084a7020e0ca49dd802706021ce46bf895d1b13323419b8bde9aff282419b89cc92bb058428884d3065a129c6c4895d0a7e3d0c6b88d7f073a432608b91309b13058428884d30a6a0cb49dd81fb00561fc4253947b22f6432436693130a7e3622864c1610c8e43223b8c7710f79488e10292652542098a8edc40b08b9444e2c487ec84db0aec33c42638b1619e4131826d260e317a864c32d0a2208ec269922318bf162c30948b589ba144692393ba894f0c2c08388b523b6129c864905f0c7609c4889945d0a22135c90f93ad18bd487e19b8c2298bf0cdc62f5113a192417c31d82d723b6129c138833722262cdc60e89cf00ba0aec0df8eb7290a3df2889c4a72192417c31d8271060e487c8ed82d70d8a1814a45815d02b204b403e83372226127c95894ab0f520c9c2b692c72849444e29d948109ae30845eb89c5165a06fc15d8f3f27623df408b839302ee07ac0758c17292611724b4c49f12d11fa6109911285b71fa40df82daa3b7129c13890c920be18ec8ed8a0f1b4636bc5bd8d6707364ac402e849f28c1476e25382712192417c31d948b060e487c0ae8159025a053c03e949728fa1b1430294ab064e4b1c366853f23b6127c2b687a90f324ac4a0d9408a3b7357c6b18b6f2836162c10291db0f354b1e29d86cb293e17542e7866d0a061ab427384d3003e0e140618091258d52aea45853b064a095c92486cf002a) (ReplayFast.packedGroup 6 0x53eea7d94ff86163242a7ec339154953ee2ab88df11b60ce455288b929f30cc4a458c7ea9ef03ac2be54f583c253b28fac66323e915de2bb86d129de53ce29c8aa529e30ce464854ef83b62a941a7833518fd53b61aa8353018553ae1a986cf053e443aa74c1e106e5539e2a78580a9cb120436654e3837215baa70c28305020b1c12e403f807e01b2a6fc629274b41642f5407d80fa01ec9d2412182423b4aa6ec1291e8d536e2de85b70b2a0ecaa6cc47b0991535e2cb85b6a7cb165c9f254d5805a057419454d3842635d2a68cfb51da608b47e954cf85020a0c164825ca993061408294c8a99b152c90154cb8cae18a2a64c07d005952de03e807f06594f9631c94b6a6b34d6412a4fd78c7216ec0228fd6a74b029c05893e4870302041c04fa59f4a3f9c1378f129faf18e49d293809e0f3c1c7eb8f0d04d23e82783d4c904c209bc78354c99dfa09947ce54c7814e02cc16a415f82be4fd2a62c29904b1530e26e86aca97f0304a5f54c185320952a08c0ab282106860d0812ea7db4fb47be50f3817a43caa5fc0af05a952f60d080fd025952ee0d1816c9d733b4475c8fd08f6338c43d88e46a9733f24764822f1fe10e061c0802ca64b0e049928422a96f00540159380a96b0b3c14154b3859e09f41b994b185460972a57c38d084552b624c8397087952ae1538224a94312241ec48f7a34a23dc34c54998a6a13940af9497286e14b2a4bc535281a14a4212815f20fd524e0ad8528a91b18e412d94810e05521607f86aca6d70b849b554818c5a197412a547d8b6e16542cb9479820a00b2882c043220951d605f83d89f771374a064f3788fe1322763cfbb09e23cda748ce9109e23b1aa35c00110f551a6154822484830a5c120545d837e12642b948c581322312a24c045234d511e09585049a471354691544581f61ab2a0cc0af017e07aaa0ac53b23751f9e76987e71e41503629a8526a80745cc364853508454ef624c93bca803023c0c253f99172030c04792d4a7eb139429453f1853e0b729dec39720294e961c085baa2ef0d2c8bb53a3801e007c0288057077210029b0c97325324d462718424a637003c00f805100ae0ee420253078a02465427e52e1880e4dbc87b52d19922283c08b8d84a58b000445250bb8476102c30b4fb799d2391c08b8a588d0315f434086cc9f5b3e747d6860f1f6d36462be85850aae22e262ac37f07b512c625884c5128922fe2c58610915b0d3c193485f897e101a3d8c40f1bfd09ae0ed8539258a1b22131c4d709aa38ba0bbc17704d6098a230c4d5173d09ae04a88e903b614e40ac834f064e0dcc165868f04ae484400e90ba84c731540bb80950a721b243229307012a23a486488be82ef098c0bb8c5510be45cc1358461291a0cdc61888ad17c911868b9846109ae1ec419b925917b111868b9833718522f741ce846084d745cc42f8c5504d636446bb8c91115b0e74a10426ba2e6217c62a826b0f62300c8b9885f0f62321c35984a716e109ae339826a88c31acc9d9426382ee3154131846110be0cdc625925b17c91186131885f1b22496c648426390be500404a826308c22f7426b93ad21ae2f5c35888ad17b5118635990d72766135c26a839b288e22b460c426390be02541318337012a118488a8d9284c7098c32390e5066e35f49f390d69afb135c26a8d7ca5970e4c373485f812a0d5c8cb885e940f0e7450352c5869e0dcc34186cea42f154c96151fb83aa49520ecc55303b2465a8eec54f12e5476e324931aa1930d3c8cb48ad8a72154c0ac88ad25953fbe33f90e482ef3fbc0bb508f83b614e42c25039a11e3e9a7f7c0950d43154c8cb937503b314e4970857f03b21a8271cc5390d91362e3e185c898af43ac905415986b605641944a078736370a45dc39d1b1519961ac83078cca1b3a0bbc095280214e40bb830703b642341a7837302b20c9c14c8257003a1b243228683214e0eae2ab86d2860f05dc503830711760eac63548bb940e05dc1839475140e05dc18387b1066e35ea183c0950a721b2432290b1060e3154a3c8159029e500471c84d71fde22ec5f28c3f020e260435c89d30a7e315a7f7c4d70f624eb460a4e399c72135c04a85390d92191485893a509d20cdc3c38b7b0f763d2a71cc4d7012a14e4364864521621ec419b93ad1ab5281e0bb8c55140e315471c8c4b186e30a475ac4d527d138e662a8fef18aa51e40ac80950a721b2432294011302155c36292c522c60d6445c85849b170e6c6db49818a7247ec36648ad86b20c9c15286d282ef22b462a8095260e50040bb88bf9d6a42320bbc09518aa4c1ca0094791b1626040bb8923066e22fa0bbc09528024c1c62a94791b1651141ac885f02161ab40ac814f22e635fc8ed93f502ea041c95d853f0aae4d440bb9039072638e45f48c432192275a81ccceb14b640e472451db870a0e3c0bb4e398d5a167419b8db11fbe36b24c0c6ad012a38e400e801f00a2015c2d1898121430004452833711f926062598980915b315404a9307280251e44568eb59b160d3ca2248ad98aa22b475a4fef866e242a7efc64904c53ad662a94791c730564a008095291635fc29c81750b09362e0ac84e7003e0e141c6948b02ef14e46bf845d02ee024495d8557018535fe25d84a90185315604a94010a7205842a7832927764e5c94c86c906b2))))) (q (q (q (ReplayFast.packedGroup 6 0xabc15e86b30d7a1fe43a487fb0f6e48cc2d38201040e08ac352858d02260bc221cd2650cce25d2136c1c904da17c49b4426da5ba07260e48979000224b4136944112dd09b64b881c912f2011c05d80b90602234435b92ed078614fc368833f0ce2191c05485890b961f0c3e487b70dd249ac17688b105c223ac18582dd0e1907264bb8971008e191c35786bd10021b940e4826d121d072602389710d5e1af440087c70c8e1fec17e92ed0b961fe43a488d10d4a0bb417886a30f320724184882e83930cfc468811712ae1b4429f855b12ce143c0a78329062e23aa023d10711be011c4b886af0d7a1fe43a491c511a24bb442882ed05c2472447540f58c6e10e2023c977000224b402a80570bd217c44b788df1026014402385eb238a161c2cc88d10d9e25d4359833f069e1af435f93b311d64c7c3fd88010ff2081c17086e50e920bb43f6925d06da0dac1158211045a4a3c1bc80f51d3241bc33c81c90316035c8c548df80aa015c87c934512de17a44bb8001125a17dc4bc8ce711be2342883c979284a0f0a87cc977121e25c405480b905ba0aec02a8fbd0576015c7f685c71ff9339e4bb890f057602a405c82dd0b4a1aec02a82e519ce25d487c92ed0c063efa87cc05700aa16642f54ce78d66243c000892d248a124402b8051276630ce1c9840091bf237c97291c5130723ac198890e91bf191c46ec8d905fa243a46cc6c3057648aa0f6c4270c764e6c0f6480b8bc251a23ffc537261d1f5e31894ca8f270264a0a477b8a6e4a52065c53328f5032606580c888c718d4231476f8a6253320afc53502bd194e32094d683eb031c0fa41138096044a091c0750245117e0d390f888bb117c363845c8b83171c3ff865284330fa401980608007017c0018218888b0b3416380c287db14c4a73432b808a42440864115822a0cac2c285830a6214e429f855319922a9466084db09d61e043cb850f029e054463f908d29e104561f68c9129f2045208ec9830d99045608a8cb311b6237c6bf855907da324408e86d087db441c08a8cb30966328c1f68cc1097612a409b88df11b653b436786d10ab2030c3378ce107ba2d4c03783c100ba3b121f6c115196614dc1959254822b1244883813711be53ec08a91970aa64394155879319460fb46738671088a33a436285d50a0613f42708738888b439432386770fc21f8c3c187fd0d7a1a7c40543ed91be53ec08a90e5232e236c26294ed0fae47d208ec35b2a0d0456a7d8cc1022a12fc65183ed0d0a197c67083dd186504562e08ce70922191c08a876f19d21114670811d21a5111633788d8822b3304a7d842d0922441c09b84cb015a02ac06280ed01c2039c3388133220e339c3238ca321a233a42df842d11ba1dec368854f1992109c36285d70bde336c5a9839900ba42dca5c8eb71d5a0fbc08a840d088a1db43db85aca1a319dc914904a8ef70cac65186cb0afe1b1c29c941d154a1e1c1cb877b087a02141418be491b353ec46f88db098241342ac86d129da1f5e1ad950719211e4e26084bf232e154ca85476f897e53ec86c85c10ce253e4a7f43ed8b824394660832b0fae33a435883ed0ab215fc298911519910fb6651832b220e53ec8728cc10fae33a43588491026e04cc46c86d30e9e14fc2a78ce107ba33241e084db1f123d3c27981390f261dbc1f648d9898a53ec19588df11b653b4648950920951f5e366857522c61b122e0d4fb0b821b3c366855921a2441c09b90e50d9a156409994fb085a0cac46c87d6a1a3237c46d84c1209a53b4a7c8c9091b316fc6608ca309960f741e080e71f123b1409c8f4e8faf1b34883813721ca1564099842d29f6153c2138cc911be236c36791751982237446c8ce121b2328c2658b53018a039c02e90b71daa3adc7648115051a103438287598eb219522e0cce721ca3304a7d842d0922441c46e88d919d21ac435e87fb10021fe43cc86e50f1a19dc33e828d0d9e1b3429f854f0ab2332426d84f309ea143c286846f06f604542e086550fae1d643b38705079203141f084ca8b831e3427988df11b643442e08ca30eaa413418c835918fd441e96394fb13ca441c1868ce8a22f19bc3675107a58e445c648950529de14fc8cb8cc10a9e332426d910719ce1ac42488b530576518ea3186bca20f465c66084bf0e9e328c67090d1220e434aa77d11719220caca775505a22e3244195950529df53bc2bf550b8556453433883d30a05541688b8c912a0a237c46d855901860d64a8355098ff61e0ca0e95090afd5076298941d1991542646f88db0ab247943329507866231faa82c9e5258e13146738491061a33a49228b52aa0708ec13d5501a3861b4aa7dc55729c953de961865f0e9e17b48ba8694a9e710ec3a754ef8a7253f2963c32b0b0a279418494f2876701141d94949885e3e322bbc19d055615f407590fe86570cac9638aa486570cac36886cd055615dc46f88db129222e2963c32b0da2067436682ab258e15dc46f88db29de27940ee8949018553be0b7813729ee078a963c32b29de1b42195d4fb19d2154c660854f1992136c2ab853f11be236c9638c912a021fec19c8799066e2a945f288b90a1e0cc40a78c7f06b2090c1955501a0963302963d4fb19d2154c660854f1992136c2ab85590a7e237c46d81e103b6030c552948b209631fc3fd8151258d) (ReplayFast.packedGroup 6 0x29147fb89cd0cbe145c52085f50bc60f4c51986b1094e26caa78c5171482197c7fb89cd008e20c4a7985f51366518452294370816259c10292c30a7e53c44f081a10d6617ac35e86bf20fa1fec351855b0f32143451d54f18e9e259c1519437008e20c4a7985f51fee197c961835729be09544bb907c9fef4b0c28b8a411062011c31e94f30be617d45248ff7144e53c47578707148953c602388310c7a53cc2fa851714823fdc2f9874f258606ac32f85130d2e3cdc07094f1148a259c12589f5296a0cc450454b58c7a52d2a78ca2714921c1e50d83990e0d3fde02388310c7a53cc2f9874f258606ac32f8ff70a261a5c25e80c329da0d741884ff78c7a197c961847f090a47a44628a090672266228bcff70a2e18fc7e14ff78a2e512c4e68ff729df0cdc5044ff78a2e512c4e68ff71492011c41894cd148e53bc2c882fd13c2411440086e50cf2191c2f286cf03420dac1a789711fb227d411e8a449fef51045138047106253345238a1b093653bc7fb906f14913fdea778a27008e20c4a668a471436126c26385171fee0c2ca2582d6a9df011c41894cd148e145c4d982b5139a512e3208fc2a66319042db4517808e20c4a668a470b2217c42f78a1b13662924a2586c30ff620043c187990dca503c2699331144e1b2424d86770c8e1b3429f851714761434205840f239e2912a73c49b0cf94cc63648533266228eaa25ca1b0c8218fc4e6944b144d533632f85ed0c7253dc349530f8cce1b327cdc5650da13abe2468485239d3a9e33385e48e871374a5743eb87d6255c23846138426184a143c2871d5e3a9a143c287045e08b47d142879f3608c47df420981a20a1c0f9803104c208c4160874304111d1e3a38231261d532e36691750d9d528e298853902cd10ce2198269186122d626b858b073a169c20788b4a46348c495f50ada1261354856528389b64a0a3ebc5990fad51ee31f85bca7eb03e49fa54378cae473aa12c4190721001623b8004a83b528c33842a5854a0972136c6b7042609b2a0ac47d07b94b5ea7686d0a52f4b5c2be420b806a09bc10580c890134a5c06147478062202238fc22f1e71071e0e3871f0e8d250e4a18ea4a7af3cfc09c8eb682af03cc0ab539da49209529b4c1a3064a05a2030c18b0272018298fd24921354c3e37982c0a5db1aec3054f279d2604e479348098462017a1f8c0ed09950f261f8880886f70dec23783c8a58f1acc3588c98a54b02ac05f84caa52b11ec9eb512fa25e0c9a947c1a502c906a60d48132940b28c44cecdff022e32da150c6371c7107de586899d037e2b2a0d0c1f70542088a07ec0fd0341038e07181ea8907120c1c383de932f28140df81b9132d281650281b7158948ce15c85ba88f311e4236856c92e318cc4b8522b8096013417844138cee104c45f51078c7a09f236fc2f1220e012c36f45298a62153c2945229828a486607b8130a3930aa4114518b834e04ca296c10300590e3e35585290a5a0e3ca1b510785da0bc40ca811ea1f31c5c3c54fcb8d9a156c7ddc48508453e3e24d83990cee4a842d34f038b3217923a0c4e10a0111ae2f0840481b3036423587408eff1f443bf4eaba65e1842673c55b1f75094612882430129260e0cc816492f318ec32182d692ef13e4924470180921c020fcc1f9044d21c603f807b04f621c21e3c46f06f60f1a4bac25904aa07ec31349718b2618a24b7c6590d29259e32c862892af1e0c3b6494382723cca496c0d100c5243e0f581bf11d7015c0298f2b09e23e2246fc59901e9237679f84f11fd9234609c8f8e8b8311dc0f885c091630004494488b8c46109242bc1512235214605d80b90c6e18f4338482f9d52025238ec8e1093a232a309c2e105d9070e26a84f280c3033c0e1871d00c116363f6874b05e110e61c9849108010d0602b805309ba156c28241c9a432018a023c88b008e07244bc8001216224b20e4c34125ca07244c143418392243c35d858c84db0b841a082ec8393011c13686130d0a191c21c82cf0c7a07244b88001125a17ec4b785890d5e02dc054865912ea204c3e185cb25da0d44972830327460dcc98f92a503c9204e3e6877f9026317a309c439008e000449691e9096a0004496804704da17ec4b7894303924ddc4b84439839225c4000892d008e09b42fd896f0b121abc9ce88b084db07244b886af11e607244b880470f9a10e43bf863d059e09b4323865912ea163c3098813847609f23bfc439008e1edc000892d039225c405d80a900ae0154028801f001e22c4935896f0c724c244a1809f05fa4bb4781808510ae1b2429a896708463f2c20789750ecf196438144398d76243c21c858d86220ce4083885688734b9419888ea84db18f416786948393011c000892d022717d497740478392011c3628978808f10e44688001125a07244bb826d12de011c323805700a21acc35e88010dca19e433b82bb0922243c2018309072620bc9198113094910e64bb80470c8e0c0446e897883930724023864712ee000449685f712f210e446e88d0887325dc0e48001125a17dc4bc826d12de011c32386b30d7a1fec40087b70dca19e415d890f061220bc0898439094b0ab41158eaa822725dc02386470d661af440086e50cee19e415e87fb0f9a00040e485bf102611a4089837507921d9c3bf8667094a25d421788be8227)) (q (ReplayFast.packedGroup 6 0x15ac7ea4ed79d3a15ac76b52dfa5be3f3aaabc6590d9d555632b88de8cbb18f4167869a8cb7197432d54138b2217c4a0955538b32005c00a85eb044606840609098a88f0f4c96d41dd83ba160a787c33906622aca784c565288d3bfe6368c59093a30d2132c2651e1e3bfc1308f08a9230694a485551834a05b2a9cd52f07d23b12919c5990b2618028c9c1bf0add44ce0769070a117192433b4fd98c8216ea459c4d511653e8e31b824b0c593e7e20e9192918b190c46242b981be01ec343829f225a0ae41aa82dc91c7142c899426584ca3f641348fa284cb09bc1328f9e8f4b1174321908b0a66119215cc29b01be015403d82b90f4a175c34390ed230a09e4a9c92b9017e1584a0e83050c5a180c4719232aa9f550497c554d815a088aaa5c51b02cd5526265954320e94fc60d08280a1db1a1c9f8421b843600c4876515788d20f8c8ab55478b2616eaaa2c5d523361fdc3388601071618cc2dd553386fe54caaa1c4cb0a6e133aaa0c637050543fe07690feaa7f177c356553d8bba1ab2a9dc3f50e1554e614f91f501860b7424692b8925b08bc49650ff853e43fa8b7c3e322dd1c06924825c8c47166431185e481a7034c380529589160f7a8a0d1a907b111ce00b93ce848311cc12050eda1da018a21fc19d0e4501be1fe806e86cb10fc94a41c7a2820d940c681c6aa6f17c4a9ac6411e3d54ce1f987f6a55b18ec9565531818647d48d0847f0d2d54bea978ec107ce4052a97c3e307ca3b2aa95d0d3272a54aaa96c2311f6954ae2c485cc9dc754ac13482611dc554ae76e82651e61524e29a94929017122c40585e100560f7a4b1c9631ce954a62ab91a09e07195c7815527a2fe06843eb5525865a068c19341cf839e160aa91c1cf0afd548607084531e6d547ea90951e922f135c48b850caa4354840df81b714c554865bb81b514d9547e4d989a903722632a8ec0e700dd546e19c83311559546619b833914fd545e072806e91470cc494488a29d1318e42c8865f1d12178aa4dc53903aa3c129c4c49d0ae545e603d807f22f12496835869a8033006403d802500420044011810d0a6a532247dd4b711f60cc4492529b881e526c2864eb18c764e22744c0b5004a197c8728693097e0f5a743c46f25353a167438eb11d0a09847444eb184ca09a47504e9f816602c442183609d0f3a1c74f826f1d6153e62cc94f8aa2b0ee4201551389ba14ba49ac63f126916d631f85b4a51f00a427191d5251e149a2a6c273053a0cb40d180c282c7058c123832682c700b40b18328882b10542a68526a2d701fc040916aaa23092c386950f8502542606f809caa0b156c36654ef873a4af288ec0630fb744743ed54a7881622fa10dc1f1045a086a3e4c2eb0dd21f229ecc3170a1d4d8e0528a429f2b076c2bf4763a1d6169a3b0c7630ec110c606683c708623e5251dc563234128ce070869a944f130c34d4a0983ba16124ccc5e50bd60f4c30548d98c6e166431448318d6e529a3e5d1c922fe1a523afd1b927b11c1e33386288a2f023c14142198356159a052c517148208643338a450b16191c0528707148e26cc3e5830b14120aec33c87e10f6e169c19c839d1332417c51342198d9e53bc366853f0a2e29043e5821914121b2419889f511be291419c899920be14d4a828a2684330c2c052c0a513c21c1c5238517148226cc3e585bf14920c44359904504321b243fd8801139a1d7c36786cd069e14fc4fa83351332417c29a8a27147622d4a848a450816473a3afc6e50e0e291c3e585171482191c3338679148a08e6156877e84330ad41029045094e1fec3db8218814b0c0452480a5255228ca119c783241102964d98707148e0bf450483011492029432388d8814b029428b8a41136608cc17e8a09040a27343e58239148a4af495f839d1436289c1e9875f09ba156c29990230daa1ca4282475f8e0e029428b8a410f9626cc1198205139a0bf45048239148a4afc50d83d3257a0e7451383931062011c375859b0b3a1d7ca6e802c8ebf0104085828105060a6412e932d05ba0d5c194936308b91bae2f5846d85ea1b3a11cc5990c52092c19889f4814b0c040528a488467145c52089b306020bf45248a0927821c1c52382bb0a2e29042df80a5043316b42d4869d0d7a200439a86e5047208cc33c867d01a6086414b846d0dd61d7c32a550d8a5e46f4282550ba88a00b2a84c79909ae14328fcd1d5127e149a3e5c7cb0c6a190c4e691f913ea025419d8998a3f31f2c321833313991f2e38385170f9647e2a83c5d50d991f2e3e590d914911f2e28b8a41144e0e743e58a330d6253ee87d88f28f9753ec3e58a4529ff166435647cba9f6145c5208a27073a1b1c95e87b50f96541c366824d29fd541e29f855b2a0b22d451d54ff8c1a289c28b8a410c8e19b445f8425081e28ec2ad8526a70f162c20792bd116a1ed429f87cb270d47e65208a27073a291c50d84c7076247e2a7dc4d30a2e2904513839d29f64ec452254fb8cce18dc36794ef939a53bc19989f4a9df0d3ca7754f98cce178aa7bc60b202d53c602080a28e0f145c5208831008e1c1ca7894f30c760e7451354f18e0e145c52085f50736286a383c7070b32291428b8a41257a1eec40090b30d8629227fbc2a705ea1cfa383c70721662922383c517148253c431d8631144e291438394f10c62) (q (ReplayFast.packedGroup 6 0x1214a5748e39fda3fa47fc8ff11fea3d8421788e29cef39dc71d8e5525063862885c40f2751035e568833519fd033606680d71df5402615d82b714b9245e2078916a00f0dd423b4f13a8a24ca23b2d003200e3c4c3b2900888ef013c23b910aa95752aca3486ce87f300a41fc4f518d5a3cee27284e300593b9e2eb86ce9dcb3b9479d8ee7086a3d42af0c07700f23f8294bd32d01821dca8e8c53109ba152c94b84fea1c3163c324929a8aef1b442bb857ea09346742004fa388ae474228ecfa3049618dc77b95250d92147482486ac9d9f04e48704ebb9d7619d4767516f8c6e168412486289117121c4454765a2de1d948d848ab80f609ec455523d80fe48f2870c0d100920a3423b90e0818f031c00255df815602fc26755dd885e1842aedc6af276556f6ade9076aa17014401e950aabb3137427f4eed810a3bb23b9c0ed099d0f1e40a8773078d575e32085fb0b7a194c95155d5873a1df493d495d89b605444ae55d39d5e159aae8c5892569573e2a786d0ab9b09240fe55cba1ce0ea4304510186fe0bcc1ec46d9893a19f2064c0c922021b62ae4c5f50875571e29f909cab8b051427f541b8cce473a3d3d41b0f4e538a9d0c5f11f85002600493a0ab87163c41855c18aa61b4492a819d2ad956fe112924b053609eaaded4a11e8d4a5e2bf814703364a5aaddc057080e23f20c9c19303223d1294bd29703c615fa037c0e700dd54ae357952aab730b7413d55b3a15205929b2c4dd0ab6408c8de84fe948f1b440d1956c948b4d946cd8b0f036a29124d0ca47142206e44d052f39ce24bcc592556f932a2b040df8ad8aad71964a8242f38ac60bca84cc667213141662cc9058a9e74644ad9528f81ee55aa744c5ed1d11106620c928ea333067c8cc53dd804e4f720bbc5a502ed10ee21d874e902b11bc40a54cf898207728b7c46922dd52ce32190c0a93318e4ab74f038be63c0a20ac5310829228e19988a29d4f16647535107859e441a4b3c63112cd431631d90c4a5b314dc96c4f7582fe3dd20bac17529e550de3189436a90318f4a5954038c6252029c0c63d299d4a7e94f94028e5318e49c0445f8e52117a9eec01329311a06363868088774bbc21d42b386a64f72120c477056501360268240a72f15849cb54918a465242aa5c5370b0940fe7568ea51d1640fc75b5539834a03e40be954aaa5f54bca9c900cab531624ad45365a6ca06dc0df8acca6cb4d9450754fb873a53ea84ec86321a91d469dc87a90f561edc3fe8751256940d626986ab213a13a21b3c36726391dc63b89034ab6f1e1c32386e51fa956d62c4934191664d0493d482f8a6a20baad9d06101294ade2ad90230da21ca495b4511822e1442ad8c1171ea956be35b8612944f0b4c51355ad867e184a513c6390bf6289aad5c55f234156a6acc9092a237446c0b9947eab4f08cc3fd515d881245742034f2f9e5e47a2ad2c21f03f9568e17090beab4303dc097559f872613b27cac5391f2956762c48830ab371abc86b5599a682169aa9cd5392049565e2a786ccaa434a5c265857c8a5b042429654938ac21b328fcc0c30abe463a2aec55d2925416633391cf0c5e18dc82c4f2fa0d21b24a9082829dc716642ce825c88c710748fc84e5021a011402084629dc33cbc7718ee0ab2b03a40f555938a0203dc98355918426045c178524384a607f27a1c5f9114d1f7618087dc914f18e42db47dd8d8a1f745eb830d2582271459685f3183e084c4538c172452045c7998e8f1e7208c48bf8f3e914f1f742fc8c1d0be6307c5eb8b2d04260c344538015005655f41db8f432b0208a47fbc2a70d9d3d0e8b98c15073a3f12453c7dd0be60c3445388a5044e3d0c082810b005a4d4c8d493069e871f745eb8b2d0be6307c109830d138a0c2c6008a7f036a3ddc7a181e68fbb564cac883010fb93d0e8cb86c5224a439490d855309be490a3eecc231e862cb409b92c106c60b5c15d833117da3adc7d0822d1f7a0684193832d224a3fdc9eb84dd0fba3df27a1c30b2b2604dc6008c1718460c045eb9219022e2cb416b8f42ab270c344e25591861630024aec40f12ba1842ac7c58924f556363239504aa8f18ccaa3558b85c21fb24bfc55b09ba25faac4c7e30f7220c2ac3d0a706e545a68a49168ab0b04e47455583a9da3e6c8fa55818bae4722abbc557155719b43664a7d875251ea53dcaab14fa0cc453d4aab866e0ccc5554f4986760cd45ff4f3b9dca3d224bec97d2aee2e52797c0831dc63cbc1378f3a9d4700bc01a80371d4555fe8d483d6aafb0054013810caaf70a9c8be5391815a4e42abcc0270056483449a83b6aaef25f41cb8b84aaeb042c08287beaae701148b640a181ba0282232c4650a6610ac22e55718cb24712ab7c5fb0b6d55b68ac86d0aad748a40a291251f3604b2ab4c3f522c9559e14a822d01a5559602081849d0f01e47435563815a0d82ab0c23d27f54d4e07d9352aabf11f4281555d8f423f62aadc0f902cd4dfe020937ea9e703e40cc81669eeb03747b7c04101393db68d483da851f18d41474e99883a462274bc5f329e53a5674a8e971d3208b47ba4e97846208ac74b4e959ede3a541178f6ca55b18f4956555983561d3aa51c7a10b714b7e31b824b05013f5624e86769f73528c3644fb18c76414276bced71ee63ee42b58fb09daf4b7c76b822d1ef2) (ReplayFast.packedGroup 6 0x209c1a1809d21624c043e481e9104e06ec364906906cb14dc9d14345a44a14fc1e1906920a64e8a1a1c1e906224b944118331000d06ee00381e9104e510418892e50662208a04ec1bb000e000404e888f03d20d0c18892e510a50d0e2fb887a8377170c04e81e90002015c02a805300a2206c2f486470d7e4b742f38f4703760d0c2038827127224a449b892f0d6248d47ac8fd31da6499c08b80d104350d0e0dd805700a6015440d85c30bce3d1c2c386ab0d7e4b742f4864700020144248834306ca0d14237892912be2564202867707264f143f0446f892243421a2c1e9000202dc054801f001e007449c8961130e0d1482588eb0ff607ac0f187cd0966525c308894b081e25aa1b2c34320650d160d781e9000e20e40df81b5008e481443443438922015c02a881b0bd21b2c40d85c30376224c02b805300aa179c7a382fb2be217a432394648377015c0298055103602742f38f470d7e4b7436285e903d2000400380a900a224f441d881712ca1014203836510c220f48cc86cb235a0bec47281171e663d147a98f4f1e5607c41a2834308de06ec3fa483d8d8a07a441d80b70152014c0288f57107a3b440f588d090c31b140f4883b000e02dc054883d121e011a41ec6c500a2015c000893d080e12cc98d481b813a223a2e1c09d03d20004003805700a2170c97786c5126620d44c2840710be124402381bf2639170e44785f528d5027643a8861112e51ac0f48007016e02a440d88fd10de027483081e3107a1dec0da83c30a7e48944758886813b51ac4418907111a17fc2df801f003a027444885a30d5a134c9f4409d817202a416e800f0c6e170c04e82828b8702ec05482a10b85241e430800110ea21ec2fe889690eb2184362889690c321d498086af000e224c35e87fb0f9a23f4430886f0c8209f411d93fb11221c34429486190c2223247ec337000d21d635788f310c200043c1959f10f6015c02884050bf6223242fc05700a2217a430d0d310061ebc43088752596015c028946b1126100424884bf008e4bdc2b9487583d2206a430c00110f6434c3fd87b70b12169c1c986730b4a1aec2df805700a2180c202485b80aa0144118822b1d5921563018286909b1abc42a41e985fe07a4083884d25f92156324926690a70cc443a45c3899a4e8a227c0990c860a0a21cc6411c710b9e29a8ea883d3041c47e805700a6014422786b303d2213442985030a7e0d042a98855008e508421c909483d3113c47e90450ff6135442d86b303d24c04003805700aa014c7f68fbd1e7e0ba417384f11fce1fb47fc83390b0e170c36585eb10c1216e0f48007109a20f415d8868889f07a447e844f061a216c05c80a900aa225c16e928490b7262c00382bb112d113e227830d1309113e22785f710da213619c8006889f015c0288407080a12441c9844f09664b7498d444f808e13b418687831eca113a0f4c30d109a241c47e81e9109a015c02890450ff61e0c48585f5128e12d442d490b80ae0144acf840490b710041c9890a909b07a4003805700a20ce4426830d261212d4436885b18661b9a0f4c8fd000e0ce408981e910c1241e089898483d30c3435b842d00ae01540288903097e011c0f48907080a0e4c4858f65112e24461098f769217495c2764907897e07a4023805500a217ec34889071d2a225ca7d888c920f001c0dc8f6529f6216a481c05700a2101c2fd93a291fb041c00383391081231e431856e91431e1c2c4926c90f30d0449546dba412221a003c8fd000e247c36d90b112451b6e47e8007123e044c48a887921a61fec3db86db0bf6244493588a10f06015c028939f120612d4a5984012876242a36dc8fd000e247c08989150db6011c86988030f5e1fec3c1805700a60144add840509220e4c3738911212640d42b689070a7e13fa36dc8fd000e247c089891500a212fcadd85fb12221624afb89230d5e015c20083930db5001e00388788f9301540288eb8800f1f240038923120e1ac435e87fb0f0657fa003c7c91246001c47e805700a20d0448592250aa6011c36187fb10061e0c3d78471087215b23e4c00707861f2448388258aa648923e4c8fd21b2245402a805306020c3446390dd1049001e47e8007124621e43e4944112211f2648c89150b1214fc0038923244a241c36686470da20cfc180830d118e209408b883104261f2248cc8fd000e436449140078a7e57ec48a86bf1232145400346bf80ae0154252c599032d001eafd891511fa001c2f8891110f214fc2c595fd00aa014c02886b10d7e499c118822b094a13c47464007abf6245429f805700aa014c02885e925b6179c32389110b0e001c48386b11d221afc933823110f157ee45e95faabff482448355fda44a241aafdc53f00ae23f40298503120e1abc35e88010dca1fec3c180510cee12442008393212557e61188eacabef23f425f80510bfe56eaa00c1d7280157d60b08ef6abe73cec129832cabe31ac435988ccabdf0ccc19a8a9094ff0ccc19a8a7eabdb2f4c19d8a92abd752a43ef8678abbb1924aee8676abd3440428055e786be3e6aac1d58329da1b3aaf2d2bd23e747cc45f554faa9e09eaaf1cced22af0cd456043e3a03640a41f190309deb0ce453d48e391c63cfa3b0c33b18010e8621a803707c60dd48ab8761074101e603980791de94ea6356851f8a3e)))) (q (q (ReplayFast.packedGroup 6 0x3c000871f11921acc82287fb0f06006c023801f25fa14e4364801d0c6e190c3208937124e4ecc497401fa41249f4494892b236614c419d86c9003e229200dc01b001e000438f88c9208a200c3d780010a2a24a4912853f0ade06bc35f401d8002003c38f88c90d66015c02a92c5003a24e482282b51002499c3e3864700a218cc49b94a9268a24ca028c0b901520b64007805500a2182c143401d800218e4318892f0f0a24da00dd2a9001e22c400d800f000e000400e90450ff61e0c000927d10f1007618188c88037209c007c01b2552003a00dc00f09de1c7c1a2801b06ca011c05d80b700a620ec4728117003a25b42b39280803b20ec29a8342801f003c4b2801d10da07a419a88f8803b003c4b2834112da135c1b280470e3e239400d86c70a76253c00e87870f021e0c37287970e921ea404e8113130a1c7435b853f08051c76003850d0ada103c4c495570cb20dac9884403800e4cd436895ad11f102764a780470fea262a00ec00f12ca0d0493e896c801f1c7c1a2801b06ca011c02b805300a2003c415882106821acc41690450ff61e0c2388393003a14ec4148817073a20e441990350bf61414201853f0922425200ec81903d2206a007c7d90036003c29d8365008e1c7c40f88cf10c61c7429f81810d8e001c05c805500a2007499a86d106d6060c1418e951132095404e471d8ada1c7408986a511a9207e0c086be902f200c3d788010dca1fd691388bd1fa91f6638f834500360d9405b80a9068214d446681e50d7d0d1e26a958a83a7045c772401b83a6003e00d800f068a043200fc0bb003e18dc321842483d302dc00d834102ce423400341d38fb20d940238007068e074c0d7837106da07a41a086d112da14fc2b787a907871e0c93e41e99076259438f81e907851f660038347035e0d941b680470da214fc4634347820e1c7c05c80a900ae014400f800f0d920d1c3ec883b0d661af43fd87f5102e0b643478edb0c761a34a8a48178c824184419939f10511fd6359800725d2208c199881f0c82418441994fb10511f6638f83470d7f1fd440b434791ca0d1c95488cc868f0d04a2988ce84230b84108834705d90d961b284bf0d7e14dc48146bf86ca12fc7d88edb27450d9600382fd06ca239435f88410fb2234c00381db104a14e4364863720c2232c7ca88db0a7e153c45a88ce904b23844698007017202a402a805300a20b6444c82b5040a3a547988ea1061204e441047d98a72238405c80a9001e007436486410c7e18cc16c8899013e236c12b82b5109a23542f882648d7f1c7c1b2816f000e02e4054833511864cd48e0908c8d4b1abc88a4365800e0c241b2883d104a20e441d882b208a1acc3fd88010ff21b943a488490a9e20b426d86a50c8e1afc41a86cf000e0cfc1a787d88d7f001c02b80550bd61b3c2c3834f2b16208a352d0450ff21d2440087c70ff61e64359882510561a9435f88372506499c41482b50a6e41d440f46a585ca02dc02a801b106a448ca548831106e1a942c482ed10660cfc31986c91f7214e41948f5d10320544411484990721b3432380070da20db49a48582907b001c29f8f95068a2064368834f10370cd441147d98c26208a1b2c51506ca001c09b80a900ae01443fa881703b615e4833840708020e4c2d9882512ca256482290550fb1205e02a805300a23a549eb885b12851fd6003805300a20dc41b591ad12b63a3c1748ebe8a2b001c02a805300a21fd21b2c0071f2a14541b243c380a601441e18e8e8a2b4894003805500a6014428a87f5822e3a3c4ad8f388a2b25843fa904510021b9424885150ced1fd609b80070036003c908810c8fb34af47a5895f0c6e22a23e4c39b0b12566498a47258b121354937471f85fa001a237c53d0d910d961a2834310750d1618480068687006c0078137021907a608b88e4837714c48ff409d80a6014477081391d09001e04e81e9017202dc02881bb1d4a216c0038eb6837706ec04e81e9017202dc1178345000f40ac00341bb837602740f480b9016e01548d68f990e46216c7de4007800e11bc1a180b926021cb42fd83651e09001e00381bb008e06fc05b81e9015207ac04e80510e3d11be0dd809d03d2000405b80a900a211bc0f592f10e3f3a6c8d685c3845a3dc2237c1e90036003c850846f26021c3c086446f813a07a4028846f214206ec0008007016e02a475b82bb12721c3c0f18849036a3a6a237c345013a015442d822f1f310f0e02a80530e3e3cfa1a2c09d00aa3e841168fbc8687027405c80a900aa01441a182d5050d0d0e05c81e9068a027405b8723068601540288f731d3a08b47bc4343800e06ec0df8047036a0d0c31e8e3910be4bf21a2c3430c7a06ec04e8001000e01540288345228a1a6c83588f5036a38e44244345837602740f48007016e02a402a8051008e07ac0df88f486870154028809d017202a416e82868377027405c80a900aa01441a28725050e07a400383c3000e02740f48827068617fc41c82bb0bee20d405c80a9068a1c940dd883300aa01444288637106e19243ec8fc1045a3af21a2c1e9000e0d141e1c337103d0d161a181e90376209c0038345105611bc02383c30a821b24416853506722062237c1e9104e06ec1a1834510560274003805700aa014c86c90b108de4c0441c82bb1d8e0c04891446f83d2) (ReplayFast.packedGroup 6 0x20f66888d0509ae20f2420c78516b520f617e925918e120ee0038d0910730ccc19a8c1d20c22b6a414c007103e20a241bc64301320a0211cc6e5047219e240fc37b0c86207a414c0070b8b33b42e28643104b0cdc5f648238f1249f240fc331066a417c56045c599da417ca8d40078b8a0c2c0038d010662356a40dc0012a5247949a54819854625d437d931e800f171400386111032206c414831f0662359a40dcd05063e343240cc6592aae1b340d581e905460c041b04611904a34220f4d18903d2259a2e2c0070b8a36dc68086111ab6206432f92c30666305431e82cf1e5d206640f84d71b76370c6de85890d5e20646df881b0c8e47140aa8c96903f0b8417e8c9690371f143e78c5f047608f48838c149033370c6de86af1b76162426b9571192e562c9c94611866234022e2c0071046206430885c50cbe4b0c3a791c506a620cc40d881f1bb120d607094b4903720e432f91c5063e206a419c6310b3250dc757906d106a108a2e2c6110b8a1844419883710730c7c6f9483789ae4fa49bb8dea906755c41ce84d7106637bc653858905c21adc3b14833aae24ddc3b48ca08c23374c6f484d71066379420786111bc6197c96191c50a7e327c28691e70f35184626b8de90b1e1abc3088647238a1a7464f4611881e4a6c308853f0f9e4ae43e282e1193d20ce32c95711066166496194370e9e3eec8368353106b00ac9d348339bc655c464f86310c0e2e143e5c7cb04263f4a40cc823103220a61988d5e9033208c0038829103220cc961853f066222d46b34833873a0cc46b58d672bb63592190c58b081e135c1ce910b116649bc3c3832126b520b620795e49033001c30e882910320cc4411482b800218c432c8693018e461c36691752aad20a641188258662358a411c0071a12344468284d7073a208c9f48d0c9047341423887891006434c685861d8b3250dc04ec6fb0d59001e04e80071a020cc41858d5a800f001c04e861d10462092413c4d527612096198830b1abd208e411831f000e027430e83310616359a411c007013a1874198830b1ac50276003809d1b6e370c6808dbf1b76135c360c58b0662356c17e8c970d661a76ac588f282ab0b849a3415382a6055487a409d800e027430e869d0d8237641988d5f05fa207e3b48c9a8d83001c04e861d0d3a0cc4360839d270e37cc17e881b99461da635994fa8d83135c9f48d668d3b374c6f283311ac6379c6f482fd193e1acca2d893105fa327c359833515b60ccc60e840f09ae053c18d869d1bb612748b386bd0a7e1fec9ed86cc8d7f191c82b469d800255dc29c86c903b65004ab2927729da0b7c1b9461d9a1a3424682831f89ae4fa204ec09d073a0c7c6ec86e71ba90c7e26b831d27d237aa18ec39d081902766e98de51bd2379c00d8de2800f001c18e809d261e166408086ac863b187435f831d073a0c7c6ea8def0d8249ec34e94fa881b1b043f7431f873a1fbc3dd88010d82434c6ec431d8ed2206c2064007863e1aac18e86fb103e4c3c333941b20b24c3444d80070c6e426c8d4897709124c4a410d26b1829207e04e831c8e3f009ca4a431d863a1876305861c8ca34e7c457461da9f23a9c8369058863b0c7c269831d0943370cacd8dbc863b0c7c30087690d56134c1d886510d8e206c1ce8f670df61c7c3138dd7063a128430e46fba95e147c8c74651863e1da426983b10c020ccc40f86c90c6e1bec60f839d0ca23d9a40fc3311ac620666b593771ac91da640c8d08863f53fc04e94ff063e1afe6db8dc30d4a36f218fc31f0c020ec440f839d1ece17143b484d7073a1afa40fcd091037378c6f38de9066a2b6c29c8ddb102e434a3b4cdf526ee37b238fc5c5073a3d9c26b86bf9032054435f865115ba14e42638ddd093a405a328c5890fde19443da46bf873a1afc1988d648d7f1fbc19887bb1ad62004869465186320c5c3aa90050d5e1adc1a88ca6863f0c7c3e986510845195630594f88b8b37649bb8dd4881b49c437d431f8d7e226c04e831e86f70ccc1988c00863f1afc938871f24e2226c1d887690c021bec30684d7073a3f7430e8f672026103440c831f06424014365862f2042161c2cf82930ec6528480785c50caa0dea40ccd1126ee342a3ecc5530aee439230dc61b0d911c7e680833318291afe35f871e8ed334141998c188e3f1b2430d86ce8cab1da432a431d9a1e37d46f6831d0d5e1c762c487628df7342436dc33318391afe15186c90c6e4e7230ed01f2026142c7b345c184262e2228ac533083a3e7c9b4852a869314c41a4443f8c1216da201ca071bd10dd694c92e70c3a4a421b7c6ad06cb00048a443498002153c77885772b2d0d16271888b2b2d0d0e2ad95d88683137490d43038cce237a11fc66b0d9d07a62cf8fba8227499c35e82ad10060dcc3d78348818f18c44b7401d8a62007205dc635218102e6a218fd4816f091c29d8099016e0e0c1c691ba816f000407d802c815300049488973048e3cea04ec6050d89021e17a81a0806b00d413481f3010e1bec11f405786de10fa02ac001021651e2029c0e926090146a42812e800f166431b93a50c5d0006003830b0001011e2c791da803f0a5c063400f86ea1702000c001112e1c7c43990450ff61e0c36d8001001e225a00ec54f0afd006e20791ea801f0d0438f887324b62222000c00f26be)) (q (ReplayFast.packedGroup 6 0x13ac0a787810f2e1e3428784f5022e2862294c001000e52dc29448619b6a373418f8dc4906b326464b8eb502291b6e71c8539066e30743218883060237240838a1d193e1b6c38ac53f21551b6e00089310a5314e42bb86cc81531b6c2948d61106a2b040548c8505fe182c0f38a01036e3e42054c529106a2b0436d8d6b01521acc35e87fb10061e0c38a87af10c2435c26984d71abe218e2ad95c490c3358450081b7027a49f486a810f1abe14fcaec4529906a195436d8835067214a454b82ff0c16079cab78f908a5320d419c8529208a1fec3c188610a6649f456b4861906a207c294c835111214a443046db8db614dc41a881e8db702a4003855326ea14a46b18d6b1ab61da46424529906a1b6c20e86510a5120d641a853b0a72218a41ac835000e53cc41a886381520ec4263887510c6001c8db865128a636da07ac36501e921d66f48de71ac6376c43a8dba906b001c44384a11069221e0548883a1ca154c8d584812a4120d600080a90aa643944988576815302a436d92a910691846a3f92fb0f5502a6054853b0a72220a054c887103e02a4443887b111221843088828911310746b148878152220ca798006910721e443d92a90ca236d243dc4c70762218a43ccdc9255237a243ac49d248a2e121a2c1bf271102a61a280a9103f41d43b0d5190ec22b02054c3450152207c41acd5d10530ce456a481f8c221b6e6b5865586722b8a308c6b129f617166ad852986722b4a1a2c0a9000e12841a244c980023642250d075232205da1a2c0070942153c0b091dd25320d1419644a1815212846e28d5d1b6a0c7c6e686c90c6e0cdc60b44a18002135400380a9296e1b240ac85290c8a1284abb948b1172030c0478185029e5484275853f0f021e5c2878dd90ca236da250c4d50762180426484a08a5318dc29495772afe1952294c3b10c02520c264c39d203502a66f48d631b9202a420ec33915b502a60548dbb20ea5222054c0070d62135449886c911ae1e6c3e78337183a042c31b8de5083a374c2a780a8883b4a0c827853f029e0cb4366823b0d7d0dee9b884250a0a00a4096400786f60c2c00341138a9e14a49a8852a800f001c2e2882502250b9e000863b0cb2461c74c881f05ce524c1228513217a47e2173c63b0cb2107474c89750546555a089c5c5000e0dec17384c9022613742ad86d125860d54ad986110a5d044e26482e706f6044c414833515c62b4c56a8adf05fa135445986b10b162a5c3c082e10ea91326173837b0b8a044c0039187103e1b6c53f865923d220d42644869a0fa17aa36dc001230e153c298913f10d21314a7642e78b8a001c43982e719ce18469b8902685cf001c2e2837b10e6044c17386110666309460a8c21182e0bf41ce858b09aa1ac45eb82e124dd0b9e17386da90e714d48ff437b82260dec1989156903f000406080af017e47e21bdc61106f6044a308c00705ce17162e2830b0c22207c089486f8b121ad462b42f785ee462a308c611061617120b4c1690a551846089861110a30cc46b44849800202fc9528e408c23184408980071092153c428486d9ab622cc6ae48518662356c42f8d609093184408980070d9a191c1a4833106f60cd46ad8d6115820e7429a86c90c6e359c2c585a725423f52360c39d09aa4ec46b345c582261b042e288509083162cac545c58d821714089800710da2104439853f0ab60ccc43782fd258e0cd419986bd0ff6200c87d87af072615b42489097296621246108c170b160d1a439d2b9066621cc35994b317ad21ce19983350d7a1fec3e685332966212405d8c210b16562c26984d50a4e305c20595050c8e22fa437d4b3183521b600080070d8214cc2a78ef110824b6443484a925ad21a62a7857c9083001c08986c129660dea360c3b11082131c36088639b8637d42018de1093a53da360c8630b8a044c0038333066a194460a8ad305fa14d43648c970c6e1acc6df86bd0d821fec26a87cd1b6a54146738647294d218e2e28113066221866ad86511ad521061a4800690734af46f945c5822620e42e24817800255dc96b45c582260cc46b18dbb1bd2379c17e8c9f0d6617146ed88170d79171608983311ac6001c2a78113066a3e5456d411382260c2c68488410226001c43085c51a012186676939f0f860d246838b5b10c621841808c7090c74e7c3d4853f0ab6538c6818aad09aa14d49f491ff1a19218636692c30c8e5674685484182260c2c420485f873a216e87d88538f521f843fa48418b8a343c6848007076234041a484c71a0e12741ce90148227001c0898853104b18ec86041139a2234240038d0f104a214c4208c7106a24ae48e2853f0a9e156c3238d071a061ac40894841a96602ec5f688411a192096676800710a652cc41248539a1234443288d008f4f15043d3483d8002239c167863b0cb21a5c25e84ab29da555a414c33515b51c1e12e82a505461b3a138c59929bd05ce31a8706800f001c1858828824f150493e90cf0f0205cc09340079052001c41e827110a30ccc19a8c2520c22b8a41dc557242109c60038829107620f4199833504e21a7660c906115ad09c600382fd09ae0cd4199827110921acc428869d18412146359833520c22b7c34ec58b0d3921265eb9061152d09c626b83350c6a417c54b86b30d7a1fec3cc958b0b122b74a0d8271261d) (q (ReplayFast.packedGroup 6 0x5dc1ba8087083a2e146e480070f5a199408384a1143a04cc64f81172166378c11490da80030004af94907800248f2481c0011ea123f60008f3a8aef00042bb48f980023c4a47ac0012bad14b6000852c91d700048b448e78002528a472c0012ab92386000957891bf00049a948db800239023dfc0010f7d235e000957491ab000474b480f8002203a469c0012b0d196e000865a91a30004ac148cf800243fa466c0012a611536000854c82c700040b147a180021e82465c00126512326000912e918f000496b48c38002533245dc001299520260008808888b000422248b9800253b245ac00129e922c600091f4915f0004a6a48a9800251f21c0c0010701229600094c8913300048bb489780022602449c0011afd224600093f8911f00049aa488d800224d2408c0011021222e00092a29113000495948878002443243cc001128921d600092388a270004289486d80024762414c0011171208600091d68e4700048f246db800244d2350c00122751a0600091368cab000485340c38002030a294c001209900b6000802c89a30004823437586ea001c0bb94f30caa021c0bb8375000e0ce431d86c90a6653cca298ad686eb05dc1ba8087000e13443b08001296e199451d863d1d5214f42ad84dd2a0a4b0c36886ad06b6251472285130a5e0c9413f860714651346003808706ea46dc29484d10806376423883370f0e30943dd86a089a314a41ba84d1066e194460a44d180021342294d48900020dd4268c007010e28eca5b866502b2030c31e85130a2d131632c824b23120cb4a4886cc86eb021c1ba863b20be20a41ba80870c76417c954865486eb21e40bb83b1010e001c1ba8107067214a4571437586ea079c2628dc7132e36d41ce8f84898b13149548dc2898b079c1ce8f85067255ba1bac15909420dd46e78a171b8e36d464c81bf073a1acc37384d1283e372a250c35726ea4bd49ff86ce86eb056409984a11b8636e450a8c9725f606fc08b87ab28fe15bc7a68f2b117614fca0c837526c112861ce88b31e9a1e243c1833710061ea4250853f209637848c98a2489434b0c80c84f1201a0f74a0a907d2832405494c9011247637442078c1b0b5a377a0bbc087000e1b6c00084a1000e021c0bb87232a521994a5b87ad1f62030c262855321ca485c9ba8f1b0d024744323865910da2e046de8c971b7e162441887c30f6e204c410486d8f66207e6ea831f1bd51ece2c495d4898b20a40009529296e19943d680c3098a55fc3d98fb10672207a41cc2131f8920ce3e18830903f2b4cada8adc8f67197c2f9937306024e623adc7cd0f851c8e33285390d8a458ca5b84c882ef021c00381770db7358c7d888ff1ab60e7436d8a0103ba357443695a90f0235943cb865f25861d3c33295970a7e0d5c6af92831066359a36dcd5b073a13b43c387bb0db6357490b87ef1ac91b6ead48d6525861d3c29f8357215632120eec00103b91a8641c85ad8cb2092c0f486cc8a530ce456a8ad30d6253ea28ec357232d05de04380071f6212840bb84a1010e001c3b083391d522b8c5698531073a2b5c373847115ba1e1caaa87bb257a2b7a0bbc5390e1e47fc0bb44a1894210720eec553232e43941ad91f5098a0772258c0011476154c8cb866506b612c40ee89448943021c29c8ea9291102a63d79388810f001c05480871ac635a42508d610a3a0c3456087611402217c6ad81b70c8652cc5b78d5f24fa1e1c3c587830f761b9438b87a921aa14fc36686470cf208e40a08d6704620c0c9058d648a3b021c2508d691ac6001c6b094f310be356a250c0871ac623fc00384a10a3a30042d6839d1ab614dc82885c50c6a35746b392090f0e1eec29492648b5b16b43c387bb1e962dba28ec51d20a6356a28ecd63073a16b43c387bb0a3a4af46b345ada41213a46ae84d723a2357a250c0071ac614e435084a11aba356c26a839d11664fa43c38d670f760a842d68c010a5308145b740878a521b6c054830d067214a404387232ade1d8412f94b314ca1d6c34e47238e4614a404380a90762131c18683390f651f6615d86d88f67079cab78ad315b20e7424e8f828f5b0d6c9e686d08e4714a420e46db86722b82043c529010e14dc40f45c580021f62043c5290b8a14a43b08529083a0ce405480070db6474456b8087063e2b7a36dc39d15aa135484993e90f0e2b7c3dd851d8a3a161c93d4529800e14a4a7986db0e46487c0008dc11276042c04e8df1063e375c0b08535071e0cb41238f508e4702a4003852929e61b6c1d8948b020e05643d680950e4646dc043c59f0d8a181498786670b323eec36786ad0c5e13e404385ea8b3f167ca2847ad82b2041ca4594f3013a1c8c8db87ad1b7228545c08db7037e1d6e15d84d7108a1d6c3f093f306d11eb642f8ddf063e3742391c30102661eb46dc8db5192e28545c08117037e0aec79f87231e551eb61ce885f1e9a371c50d81171939027608594b70c6e092c77b95f502ba0d9404e862c8db7001ca798de71bb636ec24e8107143a06fc9c487ad0f661b943ae8b8505764f82294c0a90602001c0ac8107066e14e436d84a107621a840998529106b305460b8bd7138a0e7408b8f4c8a53001c35085390db61284150883500020a840038159020e522ca5b853909421a84294853f0a9e155c43088b90186135435c808f030a) (ReplayFast.packedGroup 6 0x55b256ccad906620cdc5fe4ad998220ccc67e4ad78c7e430256acbe7066632022f4c33b06722caa1e4c693079217a2569c33506662972560c331066e2fda558c54f2b2e14c447e91df0a4d2ab68f8927695574a548ce86cc8b6b0e9c2da4a97850209f406f8f6e94ff19a4211429ba4960a6a49bc3572792492c49b4a7ba88a0432521c26309d528ce2ab8176943b198c3494a0985ea07f2154c8470d9e0aa417d430786ba0c1a503c5530b01265e2ad91be93172f3459e49898c820a0a14dc225053609f24c3c0ad018213322a8c5510b012616603833b158d25de4bb92e09303122c9704977a52a1a4a4bac12905f507de0fb81b50372290a3f8c5952b7912ae25e84ab01850cbe9e487f1065d25ce85294448c9f0d7c327496f866e0ce4544496d8ac21b424b5cc0b066633da4b3cc0d066633e24b2ca7b1dea0cd419d8bea92c3482471b455d839614d40ad92aa835b13742ae412b825606b24afc6310cae1a4a4adc3391561256625784c30185253e00a80412701252e19b8bf489cb138c2728425130614aa4a4c017246d251e0e280068aeb1b1c2ba86928bbf1aac2ef8504928b1b1c34a493d88fa55fa176c52905da030a425c0f902d50cbe1ab937505f6156407e812f065e009c7774835909614a441a49398a7204642bf85590a5124de4998328926b4f2c1ab893381fa0bea498c35725e924be47e880e9257137c407492981f20432493ced329a254b488c8ffa924706dc9c4491f873a4eca07ac10b1dee057407a44b98972552a48cd20309ba243a48ac4210c4d243ea5e84fe921706842f2486990d2473a47fc541215d206632c86311032555a468cc2b24d507a632c95570d9a06ac1b082a303d121ee16990bc90cf08f498b4861891255fa425c5592a45212696195592ba5206640c81e88f2305443c846138b121adc3094847a83a1b3a309c61310ce20c241aca09018520bea8d95e28dab199c36a419b833604ca0f1c0af017e078a2b1c5630185207e09c8f7d04623dc23c7c4f1078d1d863b081391d823b2c2178ec88ec33e144a48f8a8d833d547a6842f1ea50d461a88e9f11711a862ac83aa8d3b52ec0b6864f8ab21b422e0c563155516b667386192a0915dea5d8f9b02d9145e8f894bb030913ce449811889934f5c7be44c586ba445a250d05b21c61b5220ed475228d0eae33886d484d7037c16e4199816202f405f81a3033a212446d845524ed05de2bb86cc810f02fc3384007810e0c2c00340618ab205dca7488b0800f001c0438061075609ac1a7874f115a0ca41848607094202f49e68199227e1e7c20e44a1869e0ca445693f709420b4c32a88b12ab6157c36944a186e6031c0f280eb015a197420ed57d04ad0eae0038087075601820bbc2d302ed0eae1ba826b069e0ca4aad81d10ab20dcc2c186890da509ae1a7826b03820b3caab809485c728ec46841c1869e4fdc1b993d1039622c436741778caa22c41d54061810e0c2403040e5869e44ac99a406180c207040038087069e4fdca7980e5266a1b3c7cd85630ab6522c061834f06524cec0b391b90ebe421c01380290d5a47dc2ed85a281cb001c043834f05fa22b419494bd0c1606847ac900b1fa60ba465392a9193101860308309010d01860308007010e0d3c0bb93351f36156c1a7955b06510186043830903820ec40038087069e21ec0bb93350d9e3e6c8db853f05c605bc0038087069e0d8c17e88ad0652241ca5e860b03ae4f44072901b1eb23e44769839f00c10b8e6f38ddb1b76374c24e84d722ce425420786af1bca4c346f14177838221ec0bb8007010e0d3c17e88ad065203f430581a1201619447ac82e31fa505de0038087069e0bf419480fd02ed0bb60f085848383001c043834f05fa0c244568329297a0704176853720a241d431a87f10c163f4c8058f5905d22a5c19d8bd686eb153c99a42ed810e001c864834f05fa0c2419494bd02ee22b41d8860b0342406c7e9900b1eb20e74171c2e9192d07060ed85391f2a4ba42c282990d4105de6e48c9f143a045c3058f58823314e4264409d8942030a043c09d05c6021c003917b0a66357c0bb8d6316de046456087ad0cca358447f8761024e357451d81c101850b8e003808702ee02746b18b6f02321d8404e8d5b000e021c0bb8d6316de04642e08d5d098a1b0208cd4f305c6046497342e39ab60e746af831f08e2359c3c385ad0f763d2c60041198c6220ba04ec007010e19940bb94b70f5a0274a7981191476030c3b081c18c7652dc289811b81260a0a08cc177010e0dd4003809d29e61d8400394f322f614cc3d69247067e0d5c20e94b70c76235412f84c50672212c4238ad915aa299456e869d152e2b7c26a85890d6e084c2a093b1108a0e541cf874b0f1e1ea43e182eb05da13cca3f85cb0236046417183c50382193c87a409d82ee021c003809d0a2e1d842e0ca3b0f5a52dc31e8ea90a2614f42ad84dd2a0a1b443568e452a260c9413e4517947652dc8db8517012a19642cf86cd03d2094c02a45178f5a52dc33280c30c7a12862898516813b05dc1ba8087000e242c04e87610672131456a8ad31d6a2b7a04ec3b1000e1eb408384a10266027419b8834813b199485982290f5a041c099863d013a4b9c43084d5121e17045c08a1521ba36f22e0c39d27d2207c2e08fc4921f325c9f48ca29217)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a745f646dd9c8a116c36e8ea11afa37463598dbb8d7a1fec3c18339066e48245414db7a412256a6bec6b3158b1af456287fa8dbb116c36e8bfd1b7625ba5fec0951bd62ff236ec6b31d421b743f3cdb719ed1b7675086dd0fcd34066808c1f1ac91f9e35986bd0ff61e0c64b46dd9c8a0424a5b8ea104be1acc22d813727660e4c19c8103029a48c400387e70dba35f26c0c53d1d5135f635e87fb0f061aec30187bf27051f9e3f3937f08111b7631e94b71da2572436e802b048e0f7c14080af1edd1b76a5b91a900590a4e8f788bf23c20a4c36e4d6da9f6345a25cc2331a2507560ea84b89abb02b47774c1f893a0d9e1b3946288b73a8435986bd0ff61e0c60f86b30d7a1fec22d8e45158b1e0c4c9c109020613b41c988e488b71acc22d86bd0ff61edcad38d5d257e360222dc45b1d421acc72286bd10021f1c6b68ef51b0e2b143208b732742264a6b6c6b30d7a1fec3c18909183f48245624909a512307a22dcea10d66391422d86bd0ff6200477a89091b02361c5628d6d0c8608e40848649020621146e887bf28a9116e7508e450d661af43fd87b71dea36045628d6d257a18f425a8393108a35f40a6845a9deb1acc98c445b8a66102422d84010bea120a772c2132a553b4631e8401080a3af6348937f05053ae61238eaf865a5494aad4c198c7e3c7ca3d4c09983230226b6d39f1ad93a860838e449d0b17ec53e482d873a20b26c1c5c5296e57024c9d4a91b05176e4c983391d0914162ed85049d3b06d45674e99822e2cc274bc2b11881301615a8c0480a7113c02988368ca717c43294e91867229ba746d4fb13593a26140935d05053a1ea7d8b5c9d0b0cdc4c74e458d760c42720ca6306762caa71bc331066e2ca2714c2e12b2137c619889a69bdf14c47544deb8d6653ec6774de9a9f62dc26f3d27d17b936d66da8b1692e725cc0864de59a9253ec68e4de389ae562a677c331066e2fba601cc03066633ba6add4fb2462356a6efc40b132d377629c85c49bb7171405a897a9bb319247ea45638aca158a6ebd2890c8222a26eac6391db6042c29d94da8f27162c9d983930f25374e9148f589153042c45443c7878e17226e8c7fb0466360a6e6c4d5268d372e19c833115252c4619c833714f128a65148df9287e380a567cacf037e2c4255dcabb26ce4c0c6cb4cbf9de232fa2a8c5310aa11fc62c887f090f718ec43d40f5a96e03d21a8c34f06a122ae03f88aa91c3440462a488d804623822dac5b5111937262f8944687070e0c83d4dc79d12230a20cc5330831371607591989b8300a49ee45b58b2a16d203cc07500f1232644c88c89b7f00c4ab341c9809207220fac02f03e9118e2998462809f013c743448b89165512678d3b72a6d153603d854c91c30054470421b845a086a564c6372a211d1e0688746800b0a5c00248e5a51223920b1d3f702c5011e35a80468f2720dc85d879295772b244cd81bf16152a36546833b06662aea546cbfb066a2a324add00112b633c25eac337066227024c8cdbf06720cc44c8499393260cec4e14a95952a0cec5ea4ac5980a0cec5624c6f98de0cd454a4dbf93260cd44f54cf1a00233c26ded20915f933ee6de8c0f066633ea6dec33706622fea6ddcac31b764f9ca7d4dbb8b4a0cdc19c8a8312aa209a561cdb915860cec6014db9866e0ce45404acd9b72303c19d8acc9b730cdc19c8a8c9b6f53ec557caaf19de0cd45614aaf86720cc45574db5a9f62bba6c8cd7906722bc2487c53309ba156c4879022838f400c7f481c71f0935fe80a8fe90cea40726b5c385077301141dc4d659b4a0ce458c4d61a4a61374407487986b60d6443c4d5f911650aa688cb4106662c9a569cad314c20cec5944d0983b614e407c818499fb135c9374c97992e0ce46844a8995122adc19d8bf695130ccc19a8a8899ef33f455b833919ed273e4e7833313ed343626a958b0ff5342e04a8ad89a1348246c04d05a4fa38a25fec09512d52a3e5fe8abd06662a3a5fec33506762ff2681cd7306722baa680cb0b0672365a67ec331066a2b22676c59b079a0e8c27194248abb02ac2ae473ba88e1ceca174cc383aa14e492a4cbf8a9e55dc366866f11b50e26015838909a1328e014842499431acc5a44c9f8aa6465c1b68582993b46e43564c85895a32144bd4c9baa020dca64cc4ad098222e440b8559222e14a264bd20915f125ee8cb897b21c9321626083d3232e154c872914d0a051cf635886b31985194e1e986530b221cf4a234c71834e1b4262bc5650d9930ce35986af19b130ae0468282984b101c20483cd0771307e08188f48d0702ac1aa81cb255a06941b986830da5259e4b3833706622fe2560c6550d3125ae560896a835b06b42ad956c98370d6c7cd40618d9601825c2c6af17092b7e4b78adf15912a2e60d8a8b066a2fe260dc33b06662ae22f4c5e914c60cdc52e4c0d981a2a2c19b8aca981b0ce419d8c0c98330ccc67a4c179a32349c9418d3282bf06b426e815f2785304601484df260d301e46f9592980306ac0d3850297d72fac19b833117a52fae637833317a9049609291388aa307442a84bd786a625641b58698869b02f412b834d064d2f361e88566824b0494407486785c2219a5c2c6b10d6632fa570d44b000d1d7e1a7908d266a1d7c3674adf8676302a56ec10b234d056e34e815b0a9e) (ReplayFast.packedGroup 6 0xd9e36187fb0f060d9c0928e451d42264c25846539b9631ba1b3cea1024a0d9a258cb1115290d9e1b3833908b72a643288aa086cf321c3288c8e862702545f5429398f6194463941d5986230fca1a8c20824b07540928ea1159907563598e45158a075213fc07b24d1075613f812503aa3a847228339162e29cc08486b30d7a1fe43a487fb0f061edc87d839f072a219435981371b7a49f490484eb160e1a8c35384d90a6616a410086df0206084c6b08b1c84ff39140928da30d6604245bd86bd0ff61fe43db87830e9243ec1cf83951236247409b920909d6134c35186a709b216a410086df0206084c4078da883ab391435986bd0ff61e0c4c981d5024a3a8435986bd0ff60ce413f428d828a0d0a13fcaef273e2c5a0eac1d50d662b1472242398c7a57220c7c49d1faa4e24913867d08f20a340c7871a83ab04946bb86b329f6368a092c6b30626049425886bd10021b9411c829304fe14dc0ea833906ce40f424891aa83ab0c4c25881d5024a0a4c13f8537067221ac2e24367907e171213fc293024a09fc11c81d509621acc3ea833920122134a318337181a2a1c94e849f2a310a4e7228313024a14ec8fd812504fe08e40ea84b1012a342c35986bd10021f1c19883370dba38dc1b394a9093e2fb44b3427f896208e40ea8e4506260a4c13f896485273914189812509621acc11c845b0a761af43fd87cd0f6e0cc419b896b113a4ecc9328845073e0e5426b84d917e6377c149445b8a7647ec04a42398d661af43fd87831c8a264c0928643062607542588ea10ca61acc35e880106720cc467b904308b648c411c8649000e4c8c55c46539d420c4c0ea84b11c8a09fe0848339296e1acc35e87fb028a053408187830d7649f442284d3101e13fc30181f90ab6534453541d584fe194c7228d7d03a909fe722812503aa18ec359879283ab12c409283131c8a09fc0ea86538e7625920eac1d512de1acc19c93b324620e4c0a683372a32297425a8401077a0f4c7728c0c83ab075404a427f84fe049425890612966116e35991151e1d09fe7228313024a0424a5b863b14763aa460d865322da144c1d184572b92116c13f47938d7a1fec3c18dd089633a84722831309621acc86b84d309ae218c4c2473ba2e60492258ce451afa391418981250962041c35986bd21ae20043e384d309ae1e4c39d853326c91e4ea5b81090d5a040c0a29077101e156c6c78d9329522dd2258ce450626049408384b08e772b1c19a8cf289631acc35e87fb296612c44274653a96628ec60d86650e4e030c255809308b912c6a5986bd0ff60f0c2c587cd158e243419a8cf31476306c33284b083bb1af40ee87fa896318ec28988cd09561a5c0498647286609fa0eec7cd0f25051e2f8873a824b39141898125028e330c3598ac3123e358c56f4147862639140928c970962041c0ee86b30d7a0cc440086e50d760ce44658909028e244c55e44b18d66325c35e87fb10020c4c09281dd0fce1b943db90e50c8e12c4a778d911b061b1c11c44b19aca19e415d8e9083bb0c4c72281dd0249051e9448653028d07762a984b10162073c25f81dc8963154c258956c83bb54a490b91970aa607748ac91411801244e94486410212536c0818eb911be203c3044909a1ca154c32386790cee0ab424889891eea160a0a3c553190a25ec2c18147079d232e3b791b30a964dc47798502909f0f0c6c647e79c8a0c4c66181248dbb3024198894a88b7091c2d188ca824b1acc36e90450ff6049422d87831c8a0ce419b8db912ca2a1c60f87d529f62b7c31c8dd08ed31e84356445b824a1b7404a8bfd208a1fec3c186b306620cdc6778bf524fa307c5f98ad90a6a3b6a092c6dd208a1fec3c187790d66391475081250662190419c876908b63744557445b8c82307c22d8dd120851da66e88ab488b74f9448489130c823742092cea106261b7482287f90e921fec3598e450672042422d812529f6340222dc6b30fce52dc27781371a06213c53393b3246a0804422839f072a134c35384d90dbe040c109880f15d9049635987e7067241143fd878308b604946c0445b8672116a092c4dd021252dc3b48a6f024a411440087c712b62c5222dd4fb08b62b6a6dbcc1f1a791b7672286dd192e3a846b1c6b312ca1af4a5b87fb0f06042408184eb0f4251526adc7a128a1325e7228d7d0db9244e9c0882f010652b204ed17901391b7618986b31c8a1af43fd88010f061f1c36e8d7302120f0c6c6891308b6358a489cb79122613744ad81251b41256e2c7958d10611b7635986bd0ff21d243fd87cd09de04dc9d9923523de00e46f481450402356ca7d8395108a134c35384d92272534c36f445b872e13b2189c3131d4236ea189c3131d42391435986bd0ff619043c192091ba2256a189c31320a63a84359845b0d7a1fec3c18339192e08cca7d8ae48627391422d86dd1d420c4c6db8dba9ba352dc084810309da1e8499c4dbb8d6636ec22d4db78d661af43fd87831b6e2bde9448109020623941d3802d29663ae2189cdd106261acc35e87fb0466256a189ced106261acc35e87f90e921fec3c1920909da13ac93e86a706f213649158c970726190c12f86b30d7a1fec3e69235073e0ce41498aff15ee2bd420583670a66437a768c6b30d7a1fec19c87831d5214cc119927d15e937ae2c8890297db)) (q (ReplayFast.packedGroup 6 0x4840034abd9db6255c835844d28212ae69e7821d06fe4eda54ad2c729f529ce0038a3f876254ba120c05d29723adc7598ed504823b124d1c68b12ad262ea97800692af41ac881491fa0ce1b4a162c453282101361b5874e805f19cc34291630e160b14148802f1d363adc7478eb31daa3b240c5804c8e57265419d89c4883f107c2974721819e001a220c44129b11bf637e8eac80bf11341d84033967e4aa4598402fa3960a2402f802f00651bf67e283e91f991bce0d18fb8892b458c162c44126f10a463958eac841b3ab47e383e71f99017e068822f058a1bcc02f407780ee075618492c080ef01dc1b1830905fa55f40ea8ed30dbe249c4dc8b53174e374c09c851083ab01dc184830b06c61b7c10686c30ff61e0c30586090b2206346de8c1906760752106c30b0c1618242c88fd903e70c240c6c04514f504ee1b186de80ef0c249608076819f406c769812107d25054818407782760c244ab8ed306c6268c2d2957d147e0bf47da80cf12b601dc12d8fe504123fec1b891191f2253444d581391ba5033ea2586411f0247b448f40779da63ed401882fd00920d8c4ad825b1fca01dc10481f31ff60dac1b8911920163e44a68818d0522033c106898b0e4241bc24a86fc948b0dfc0e24a3f8612268cabe895705fa16f4a158641044e47b4a688ad2934704ec1848957000e43f4769901b02420fa48188993a82a1c2c2cd801714f526161f4870b206125be99a908d0c8254e4364495ba7760114494495782764bb435d8609129716449314921a8de1fea48fd4e10086115c8d34745866a0cec4e0472b9f8a0f947e341e5815a02f40f246ef83423f4a160d4b71205000e068828905821d14377872b000524761eb952e92371754a974913a35241fcabf4911a3e64992307ceb31daa183c76443dd87ba54ba019c0331e2d243617e88cda96e210a44ecbab07822f2a3eac0ed235d074e4de8bab16ae074c5ce43eb9d763b620e8d57f091215f209dc30902760c2c1f58dcf144a48243c5871705fa2e340e88ca7022e04fcabe8f33045a08c479c91191e7d0746099918b035202f405580bf03a20dcc2c1954905b11c6e08b8baa8de338f45288437822e337a1f5c7d502760c2c17e83eb0b7e55dc1a492190de2227423a84371ba6243408b871a913b22744668f588de3182c2d28475084e10dc48686f10e372eac38d8dfe8de3045c378490d96ae1c6c65b46f19ea61f0485b8921007e1bc40378eeb1e9a3d3c1d08f548f832e742078bb4886f28e45188a3f09360e5ca1a840f086d0fae304890d2afa11d4113834907d63f4c6e987c1198a390c1098baa8f83045c3e043eb9472295c5188a3f0782126c1cb83ea921b182444e8dd3119b23343518e3c919b135408b93ad19bd227651c93af14a11f561858a5b1c9248243c5871705fa33ac5e8811700ba04fa3e0d2090f0e1f1c0238cb116a21c6e02e871a8efb1f043c046a387361df495f413b85fa0c2c09d85739b9e2b8c6f08a25194e06dc9c6920882770c2c44e82fd119a04ec1b982ad0d460c2c17e857314922ef4443920900ba1e2c38b813e8ae7127c94387d482770bf4185889d035e1a8c2b98a49177a221c904805d21f204ea2b9c49f219a15ca466c89d05ee0d3c46686a3947238d458086a3175523364668b1313462aa453b849f022e3d5485b806f1ba523364668a49177a221c96090b6919b23343518909866a2db2466c33513fd22765e88df51ce2296c5928e4900ba06dc9c79208833f067c36848879492045c66b486b96360cd46a647d5a8ee19f220cc48907ae10642b346df8dbe1eac3ea486587a6140c280853f09a6432c86a47ab86160bf43d5928f16460cd46ab9335211a47b48dc913890c703ac266484f879e22d23d5c3090616296472382fd19d22c8c855853f0f5520fe14f8670903f0cfc93f88308fcf294c67081171c7d1f5636f83090dbe0c2c52c8b231be62f3c02e87d525823b4a3eacbcf1be62964740860b00ba1c6c711863f0d464144737471b89361c6a3d5d335066a355a3c9d085266d1cee539833516d11a8e24f81b70d451b7e36f8db08e2756247ea46df861a1cec0f38a451b36283c36f8daf060255f46488b7b0f2635dc24e93891f1a1eac4c38713265a050440f813c8f271e4c6d185fd14f91e4e7b88b7b040a3e4460785f70c860a6c4888da88e771b7c86c8da90e7635dca2087b31b451cee36f8301192243646d48daf123a1ffc29b877b2722078c443907516f608a49ea8c0e8dbf0c345078d671b5e1b7c6bb849b16f6017438dc39707de255c27646df8dbe14dc48e85c5141e359c5bd805d1b0a48243c58717027e0c0496846df9ace36bc6cd849f16f60c346cd8a45141e1a8e2b987ab0e264efa1e3d1eb2bba19241e3442f99ce47f481344258c9e14c4217854f2b2e05a42438425022600a40b2442f86ae573a1b3c44f106e0a643804313873a35c20eec42f086a3c72092c12503ba324475094fc835b46dc0d641dd83ba1a8c18983668d47049475086a325520ce454d46a3a7ce4c6464443138a6e360a0eec1251c8a0d9c0ee8313020e2bdc32941dd86ce049472283130d861fec0ee81070d460ce442284d7051a2a72351c84509ae05141a18c8a83bb1b0c3fd81dd0d460ce4353c23315351a8e1198c8883bb4944ad3869f03ba32f2189c3130961) (q (ReplayFast.packedGroup 6 0x23a47ca908f05fa11fc0d484550976182c0c28ed31f22069416582f7225a5342307c60f078a0704aef8699005e041c82f84550c1e14ec83a82fd000e04cc090847d0ee60bda34cc02f03821a647ca908f08fe132c30580ed1da6406c7fd952d12f91a660e084c7078a183e0e0860a8ae737d46e1849d1bc1070618581c11db6183c8bd83b08383183c01786c70a6a14ec90683b10ae60b3c883932503820acc3b3825c8ae700bc307853b07623754017860f05fa23342b986988de71a1c36746998d8e14d429d920d0762230c34c85b1044e4c9434b81c10ae2500ca46829103063c1a34cc5b1044e4414342869120c607042b88627291a3c1c148460f8de6183c76d82fd0d92001c090863b127a406c4be86fd0d320daca68874f22fd1bf640594d08de7183c339836306163b6c36491630d1a19fc31d86c1800e54bc30385bf0bb215c437e897d1f4e3b0480e8fe919c60a5c06890888c1f00bc30786618a761b1c9f285bb121a19762ca80548c1f1974363890d0c1d19761858607121a00bc0838535020a235c32e80072a5e46a4187465d830652d40c086070a7214ec29a86c70d0a1a441b98849012a513c00390e31e0e0b142b885d90461196e02681e50445183e21d87208bdb195c48587d68b8f2a3491a8a8882eb0dcc0ba8328869b4eec1a6955a8ad726f438d8b5688e71d84360444d889a5604367444d83fa241c2f542f79e423fec7da8ed31eb209bca9682f68883406c09089851da510ce45c8c9a84633c1c1188ec11d66183c7648e8b08663a92118d1cb00ba08c47d689d287932d1c08b8b8e878b085c00343bb8c0e1c821bfc1a12b0225c210bd01b1da60fa481841c59eee3ce47e38fc91fa23d742b584f10a16389a0d8c5c71da9066e7968f3504d23b7a017c1d5005d017e81b8e25277a39c2017c02f033606c4063819b061206c4486957d005e439c17e863105a644641b5805f0d26257c10e865b038a061c76989271f6a40a48188fd320162e0c43e8b87078a36fa02fc05f000d06c6017819b042e0dfc18581b0842f066c0178659061200bc0cd957d06fe0dcc18591ff0c621a5c10b9161296a0d3c84d437f861200bc0cd957d061647fc167868706d6085ca6083292a7244fa0d8c65923fe18c434b80eb20d606c422087030c0d0a2e3a78606842f1f5c4b88606836318c432b943708821a5a0cdc36305fa0c24abe830b03623b4c4938fb500620dfc7c8836d06e2402c7fd828b04123f940d08fd3042e0ba40cd8f58842f085c5a28b5716920e6c70043a1873626d21bfc309061606c4769957d05fa249c165d2191eb204e44d792a9137906c6184830b005e182c91980a1831a551a04dcec11d963b141d08e8a80ef41f42ea8702808718a4315808106c900be18492c101360c2401780770596010c31c83bb157a16f2021c02f00ee0c2417e957d01420b2c14381b1000e01dc02183b10c764baa021c02f0612010a17bcb271d322692165c37101350286113921d0e9d026e184802f2afa0bf403b804d013605e49dd82cb014203e41b98287021a0c940208f07058a2cb20bcc65d296a4584754409b80ee0bf4184957d009a00bca4080a129a2026c0bc81b18d3618ec1d8897d203505e61848077005e55f4a4080a102f20ec40d8917a82f30c2403b802f2afa52040508043000d026e017830900ee0b4c04d40a186120bf403b863926f616f44538edb18aa16541d99229089a07143958f911da604e47ac409b800e534402f81c501360ec41bf8c550c764f3c1e4409b838a41f480d897d0c76117434984730135017e347805f0087264c090402f861255f40bc802f00864eec397817504ae0dd40f24043805e05e4184957d05fa01dc12d830b06e20bdc2b8804326f60a443f28f068087001c1628f0701ba028404d8fb1077e005c021908512390bde11382230bb217b405e81e5000e268c7d88a3e805f05e4184957d00ee00bc97482cb85960dac12b8326809b446490e8372805f00bc18481792afa0bf403b825b009a18e49bd82270cc20dcc34b82f715721bcc2b88b4516b626ac5c48b83165a08f408b8f3c8ae3255c2b88ea5045e3e824abcfbd2bf23e62379c4952a5d198603b85738d0e0dac36744958b620632148c5731676163c59c404d805e0c2c03b8607000e01341b98291076218ec364869708ae19840778350852301dca97957f09124682026c30b0c0e013403b4241808a25241db402f80ee1a441b9834f04820bf4184957d00ee1a441b9921d05ee0c2c8b186850d1612440bc825b036216ec0178595092a45847838b2d18421c2430741b1889a0caa017d37b282a458c34886850d160bf41b185bb0522161c2ca849522c23c1c01781b10ae72cfc5988b29164e2e141a5cd0d0d7900be348802f137e084c4d2424185fa0c24abe80770d220dcc90e82f70616458c345890d02f20d8c30385bf12ae256c9dd834d0696264c4a4916101f20c9437984ab1e0e09042b98c15152a30724abc30913260c2c17e800702f20c24abe825b0c0e16fc03b869106e6487417b916306c625248b08241008a0eda120c6911e0e1254342802f05220b140d8c05d1d2a09040d8903e858b2cdc3518b3a82f30c24abe8077220e18f4a5a8ac701ba0db475482c523d20a9419480f902f10b164ab906b05892b1e03b83092afa52041a7879e958b) (ReplayFast.packedGroup 6 0x704082810b11ce1e8447295470b7618243638179101e24ac26980d9211e002488781db020a0704085830b0c12358486480a281b303640e5836d03ae448411887f70d9d08c6304844d0a05036604a84c70c120d8c1b990e3224a07f42ec952f0e56132497f86fd24a215ca066c6611db5000e1d880028147041408585168007000c051830b0c1619cc001860706c6262c2ea86c080070704004890d1bba0024486830b05fa070400193d106e6459479b933d0a06448401380130092001c30381208007131ca08836d019a000c06c916501c252d40e080090612243417e8363020a451c118809519ce15dc8d49277087623da118c10b020a47fc475817d03420b2a06ccac500070db406684c70616458c30386850d1603642ec956901c20c2c184941105fa0d8c8a3800281b3131ca1b800906120d8c8b08283012a438c00382f7046225f2066c4c700120c2417e81c108f6033406c838707b24dc43eb86250bd903660e082fd061200242638ac5019b11ec3a191630a6a108c8368029260d002618482fd0382033419580090c7e0362004c0090612090224cc90d0915002619580cd28f60022240c4552305002606683c500120334562847d06d60704240868f232e1dca165d4d10595120623e800901da24340e082e32a850cae2408309065503662db8fc301b1120606681c105fa0c2424085b928560362245c2d305c512061d880cd078a0334004836b038203b4562919722c910765758aef15022bcc3c28a9885171ab42e89306819b1074004836b121a0c2418581c12afa0334379828a82d71f045e740cd883a0c240e0830b121a0024195954705fa0dc4abe804d06d612043048f1f19e216440bc83a70d8e1f549ef9445008213742c2832702d600d4367829f230a122c055952f228e1cac1d78ad2806b3a4c75f8ecb1d163acc7528e9b019a05c401a4481a6f61a3406c85ba883b00241b5830b0c0e1d3c30543afa5fe08b481743a7a102564a1d0c7390a050d36872848112f50d062cc8048832b26d474689bc82f316440244175898e028e1d883c480934c9c495802c801300240248475001207040bc81c10092028c1848373224a1fc419585b881470c2400481c105fa0124051830b0c12164419585bb0d8e220a051d37b0c72036419585ba8093002418580a30c16012482990510ea60c2417e81c12afa06541b681430fca0d341a08174869b001c12d8265124e0b120cac5370c160d8c1b9804d0afe161489282870aaa152c22a955b059505e61b6919680930c2c051860b00120c2417e81c12afa0ec402481e10286001c10b90732abe132a024c3b10c160d8c1b9804d224a0122051c0091f62028c184957d00120bf40e0836302f206541b989250c62232c1a6825b124e0ec44be8ec31f523fac1048fdc85ef3b047f48fa704123f6a0cac0a307620c24abe82fd06c60db4892921d00930a1c4be8048814707041858607242e0022024c60f0b66010412f80a280132434184830b03820124004957d032a0a2e60c83a7075e00b407b87f1264d065631f8309121a0bf40e0937b01b216ec1d383af005a138407b95e881b31aac2ca87f1083a564a004c30904820c2418580d900121e4c30583c480130bf406c8143061207941b6830b2afa196c2b88049121a070431d90c102ea001c14581790d361f9412a86db1e0e13fc59b8b3f09a6002206cc30b06120bf4abe865b0ae20dcc89280d90c16001c80d8f911da63d6409c83a081b30dcc892830b06120bf4abe865b0ae2012448681c106c618ec36480d9128a1a6c15591610956068c16540d98c76181c00380d912361a5a06cc4bd05c501ce0398499093e2e6a039cbbb09362e4a024c2f7061242144068f7505fa050c0f2836d06160d8cabe832b0cb615c402489892a8e095c7838b35165e4ef459640498ae225f47608f17207240548018f4d1fd23f140248073052a065417480d9168a2d1c5a68b570ea22d3a17bc373224a0c2417e81c106c655f4195865b0ae20bdc02080a304be16cc4be87f11fb116ce7a68ec11f8a3fa42d98f8485ef0c242b8832b224a07041b182f70c1e25f43f885b88c1f3d347608fc51fd23e1481c85b39f4e0a2409c874685ef0c2c1848571065655f4892890d03820d8c00187f12a8e16ec7ec8639098e23e4356801709ba10a41a6909b1e0e2cbc7d78b2c800715c4303897d0b7e3d347608fc51fd23e1481c813900050b2e7698f591f223c847b5813921e107060e0802f020e4b020ccc1ab03310706185802f020e183c0e0888d05fa16cc4938ed324520b2c7c8837102fe113c17b45b3805e2b7430741c1805e070430591090b651bf676582091fc51a6677595851df516ce01781c10c16183c2d986c90a6a4244304890d02160e0c408460f805e183c34c890d0cbb16e42cbc5970cb91a66017810705fa00bc30791090c1e070430485910d321c8437e8f81005e423c0e0872b24521cbc6e78ca70ae656c2397d2c712421af237ec1c10df91cae50a8a23144a286c4d5944d13891c8630781c10c1216440178699211e54bc2ec80770dfa3e0404a810502161c6eabf8913018209640fe46fd8d8e3c7a34cc60f005e070434c81db0a723e5423f84751f021f5426580e11a1206141a492e90d391a6601781c1098e14ec8a5860f805e070408386990a7641d482f860f03b6)))) (q (q (ReplayFast.packedGroup 6 0x15440f0836d11621b4a0b2c8b10caa2512065c54f06461864350864502ca032c96c88c68c33272c30c9596939714c42a7816906aa1b424dfca3114b626f452b89e9149226ae324858f0e25172e5c286bd0ff620043c187c7151e2a2c5468ad30c92163c2e58213109a0ad49048bda934707941b947919cde1e4452c4993960653ec573498b82a23ca2272c4e514a11a8605e80bf06aa1a824c2cb850d7a1fec3c18a43170a1af440086e50f8e1fec3c18a8d15a62a2ca5486491bce19e415a8ad28b8f171c06647919aae391c6748b230f22396a2e3cb850b8d021e8c581a9010d02e605c938892332fd419a8a86920f0e7470a4505a1ca154c282476f8a6a24620d1d1970ede068c87748d98cce236498786cf048a241a4add57712b5260e35c897b89aa162c93743218d720c824afc6370b324c3c9d4941a92b7153c2988a470225255e66e8a4f022e38ea4a3c24b1d5d221e4438e3487570ca4aad80bf279a0eaa466cc6d070e3a0411e8f3c90232524abe881081af233406b492b861e16ea42bcb211c86396442b8e6a8257030c2b1835f025511ee0f193911dd1100e23d8402911b196444695568f93354c6978d212b6a3532300ce43116638820a4c00708f605220b8c39d1c4905263008f190f923d9c0b88f870292033a2e4c5c91cf10e461c8802c80bf0ec400384c700bd1f265908b010f922c6a021c04314fe18b2493c3cf247e10220afd37102bd13fe6a98d210f66353222fc6ab21ca465c2a9862108be13fa492c39d0b121adc1708cfc8b57138485444e593d227fc17084e48a4f16ac91685891cf913964f48a3114ae28e435b81bb8b12135493c4133837600742a7853103c6139408985271946260a043c1330da602f40434437886e38f248ac64912b91d7648a875c9243469c472491b9d5218f40c18282922b0cc46a987b31a41244e94487a092170ce459087b315e5241e2ac83608e57465439548f7a0b6438c36748eb9cca39bca0393e891cf0d8442344218842369a466c33906622afa465cc3518ce1ecc630480589ae196a11fc255213608fa0d2d4bb02da0694369475d9b4e36b43d98d7a8e571ce43684369805a237c07b84fe83ef20143ae87fb0f061cac0fb836891933bdc0bd92de914f2b2402092de802f18dc240862d0c52005c53f48998d9e22368be86cc861f0e14187487d80820432424c6bd0ff61e0c3db9235241638fc4598e1c90773fbc71c4819880a2b12408c5a326550e4647e8390901b010c03f8365122a00b228cc5190d991f569048d048f833eec36647939de22ac23b9c5890b951bf637e8d4a8ed3573c327854f2b2e14c41ae91df02d11c7626b839d0e391d9e333930f0ec355ec367475190ae32f23a3d4fb1a291d0e2ad834318e255b2397c65910321b32395d27d1b1d1c862c484928e0325ac328848a8dfb53ec68f46f38cce1664872932a8d8349f44e5469ba16a2f82249c4d7092510861988d4c876f0edc2108c128d333abc0fd8693a7761a4caad40059d363df47c98f771f123e1474183e5000910861db84208d2702f412b95248cc333e419a8aca8cb70e749a1927a8c3f36c41988d568c3742ac697460fa3fa456c3134341868233da1c3c38714b516a66d88339164509be34c92ff04de1322018cea31dfa00c474543e99f0a3e341f48e9a80bf017c23d90148aab16a42aa421d843a505434945ed898216122bfd2bd0fde294a06cc0d90afd17266a6823d18c1152e2a58d208b73282c50187b3141916ce055816c8b530ccc19b8cfe8b2b284c19889fe8ae70ca4193817d0c3515565ff83311825152e1988d7a8a2f16242e492070b5114066d983311ab112f6083807c89330a040c186c8891733bc601442186722a420e7d3cd039d0e4621083908903543c13e447b872e0e6c70d444d9a9a10c61998c60883f2b7c3288ac2876f0cec19b8ad0870f33ac08b8e4886831944557432b917214a441d42f78abe107a165d47108010a2e5c28216841f19a410742318ab6541447e95130c3e1ab210bc6bd0ff61edc544920b151508266a4833318b900de01b843083eb49f472a41d79c4a39ec3d98e7e83ab2c9419a8d588007075400141cb84f60a0c31b8700838346a4280419998c61ecc618417594be0cd45a04101a2e20d02066d5ef1e922afa051c4c712fa01cc80a4009898e251a001c009121a0704001853b22f6028c8289053019a4f8c0ed853b0b0a15fc07684810aaa152c4648d090201033600180090a7645ec0519051121a07048878199019904060b69276819b076c29d85850afe115425d84a90a96342493b889902d9028e00180092212000c004853b22f60c2c30580a320c2001c9f18773042e042c52283b6814755cc1858003001214ec8bd860b05fa0d8c7fd860b1da605bc7da8209000e3f9410b8121034211f47e984cf03ea024479040038382243400480a3019a0704185890d0012000c051848b02ea1f54847810082f30414085876882eb54d46eb410183820bf41858309121a002400183710146122c082810b11ca239c3d095470c123c7c04a94c5051605e436382df03fa06142ec94bd0202140a051c0090006028c1b885390b0a15fc076868f01b311fc26540a380060c2c0e084990c1605d2001c0a30006002448681c1019b42440858d5b0765028e0048003019a2434184830b05fa) (ReplayFast.packedGroup 6 0xeb64f28cc9154a0eb4660479f8b16204c4194795866a1e52308c63d000647a455e84c3123e1e7a1d6c1b70c2107ce01a83ad230e1964aab8abd03e6035a173cbcb175606ec5ce41f3875a07ccaab82e70f8a2a544b08a80957b11240014ab98ca22d1a4b0c33f170a258435e87fb066a291a558d4fb0d7a2e3c5cb87fb09aa444a4b0c8e3208a1fec3fc87830e9256bc4b04a95875a07cc1738a95170a12e635e94fb09721fea54ac7c514b74aa469347c58cb2164c7eb8702875b296c3e2803503e60eb4a598a91950e0cd45808b212b6a2bca392ce7f1c9205c43924a87866a2c6a52dc03503e61f141d694b30f911f1601a81f3075a1f1452d94b315032e1453fc95511fd296e3e28b85006a07cc31b8323075a52cc529c6bd10061ebc3fc874910021b943fd8335148e294c58c4a47a73e2b945238aec94a70b849158aeb14de2c2c42e8b150f2a09b409b818e948f16241a347c5806a07cc1d68b850d7a1feca5992a91a4e4e7c689446f93ee4e7c4f744478c8e45bc1138fd2875b18dc944859309fe551c8738609075a1204124890283e700d40f9844708de291c3cdc86b149e4eac1b88335161229dc5898b0116422aa42a0858905c2562c3e2874b0f364f64ad74a4f957e34ec69781271a89291e01a81f3088e11bc52386b58fce2e1435e87fb066a1ad42c4883d2b1629269548a9a907b135c26a8af48d6b4aa457d446f8c6e13fc237444783e600d431b8ea90cb214f441e882b088e181c25a86b4888f1c0c2239546948f2e14512c6bd0ff61e0c4c7c4eb09ae348a3a3d3191a4d13feae59546802f4a242c9954721ce005c30482491116040c18841f38ea607cc3a3898f061213fc4d187638ec6273667287b3196d1d8e170837127561d8c7058e211e2249f23b1c2e1073a1d8c2c489c7866a2c824d1c371178a39d471e8cdf14a2084c1709209086e1e043a482f0931f035c3a3c1f30ea62e143a387e7121a2556a7d83351531248e5d495b517912436170833529f61af43fd899315da135c88948ff866a2a82471c33514dd1f9e5c286bd0ff61e0c3ea4795962a2be4ac8899a8e8f2e1439b8b850ea61d1c5c291148e6f4454699470998f653ec63946b58d2e0b2444641f38b26551c0f986b48d83222c30446b58622040c0a58a248bdb0cd455445c98f2a50fa2e3cc790b030cd454f456b93e6345455989231a7114465b1833514d912be19c8ab48907555c32c844986a60d544ac91e8888734cc693943f13ed0dc61b88cc50d6a33921b8c6b70d72390a0e2c4490906110c1ff419b986a2fa46338c4318d60e7435b897a83332fa463386b70bd9044e93e8bae81972ef45e58b5716da2eac53b8bcf176a163c26a88fe80d318cc113837f29ad00d608980cb12ca243400183090aa2268c01a882500d20664a788309245255f412d81c506e2066c61a8c431d6a31aa0cdc20503363e7411e84ae8337354c64189ff033634ba257cb231c8e33a452c8e23010a045c76e43719cea38f466f8a510b92084c08b8f34838b15ac5e78b9d177a2cfc5b68a77137a3b84042823d036e0dc477c419992ca00d4412890d000601a49148b850d7a1fec3db8ad3151207140cc92bd12aa0cd4a7d8bee851706bc1b687370add07764e68c5318722f7c7148bf480d318c432c858112920ee403484af09860f7c45c915f06e61a44202403592ca000c91480350c7612d403480cd170a1af43fd87f90f6e1e0c3c68ad3151207146f386c1131e144488a8c36838b08149358f3324ca1f9a034c6590d2e0dacaab403592ca1544001853d0e5e1b24066803515a600f44c5868d0ae100d65c28ad329e2212c914898b0b8e1af43fd8a89040a01a41b8836b231a1a44a6286870da600d429f94590e120ebc14581dd138d01a62b8904100d243dc1fb83fb00ce02bc213856711c608ac0e28fcc931f24643a281b7150a29e4a1f8a828e8b1d144c749a38196044c4b283090aa2180c569898b9fa63ed4a68822b231a3fea2a8d17f04520a9c4d141e586e2079411482868373399458d81b91b4d032e0898965121a000c18480cb1f62154439788108a4f08144c58526948b53ec614428b8f6e1e6414592bd0fde318a145cc5d185a311c9418c3a8197044c4b28309121a032c1458753102117b65f48c6717fe562c3e194a88b9708cc5d4428b8226259448680cb1096180c184922929e20a2c2e584e511964eac27587870f7617b47a5898ba4d6258a065c54f0a624fd4065428b82260a2c36187fb0f062b4c5448205241225b693e8c368bdb2c6c72b8d4d086e262a2e5c56b173a2cfc7768a7682cb41042f690f68227044c4b2890d00060c242e586391db6289c74285fb285a14f445c896d02c9172e05085cb019923364668d58930b2fa46338c59135630d2389c6490e2525de15a86490cf21f843f187cd0f725584a548c828a57513468e419b822e084c0cd411388ea25940018309129202840898639144e12fc2fd897682271a849008113130a0332089c54f0a62044c29584872b2d02862c980a0947f08a48e48ff6947304941db4a25803a164c187954694372e745e58bc52b6a2eaa509cbb729f62e4a484c90914ed27a65ae8b6516ce56d45af49cb967e25161998b6c91630ad4933461995e62c6c5918eb5160116061b8836d03ca1a5c36d86d28aa3153c29884bf0b02)) (q (ReplayFast.packedGroup 6 0x25543588a9a8e771acc35e8db510821fea35ad0530b7b4aa43288d12891b123419a8aeb16062a8458b8af91336103c170811724ba0c5c792448d98f64db492c440b8be2512a1f6d05312bd0d2e46c8124851f02a419a8b0b15d62a8457c899b093a1acc1708117212a498492e40a99a7a31ec55b8d1913ee41140db80a9100505a601a89650006210c0b492c30e9e197c2fa81ab17ad05a6066896506120fb4147803512ca210c2de86b515a62a34246835515122a3c32886230a6605a4366853f08160d2c253832317a5102e35987850e8a435c48c84d5213a2a0a0b4c6470d96488c0b4840b117e1f3c3fe904528621af2246ca8d0da2445c367848d0ac2191c36187fb10021f343728a89151e194487d88bf0cf219dc311839308160ab4248845d10da0dca35ac0030b22504c1e689028d4f1ac465043ed806a25944218003193207842de80cc83c3153c1f681e1102d16f62de828f15122b4c54686a70d621acc63a833515351a9e35e84a70ff61e0c119896c8c47107419d833517dd18061198afe8b7b00d44b280030b22504c1848a7a879b0c24abe428f92ca000c01a85990cce4c3c36781ab06a601340f98567051e0c241e693a911350f36abe8254849f25c438185f10342188a0f9c6670b3207ca026c6670d9e4c3c2cc8843000655dc45a854f049e00ac1e6804d0bd513ee2fa937c849f166484c823f049e4e7401384e680ef01dc305434b8d6232ec4ef909d15350c8e19a833314f107ce1e8848520b217aa065cb6314c242744d34035806a07cc48f884306463aa431e82cf0b7a1844323830906961ad406584fb1346180441287910efe20cc3c3873a8c030dc43008cc519d23ad465b460185c21a9c3bf879f0f0e1802353ce471cfa135435340cb86e22f140658b5716da52cc17082e68d6b0d2c1b881f3006a247c1918ea90b7a210c16786110612191c31e90531bde4eac1d684fb13461ad43bf858b0f0e1d5c170873ba412331235ac1151cfa0b84353c2130b12474a27dc8131a990eb65ce8bb5178a20b45e7434b923e210c01a83231d520b3c30883090c8e16f431e81f3170a1ad41a586a70d7a1fec400879909f6209439d83ad0efe331c667875115410eb61d68cd28e772e1435e88010f8e1fec3c187c90fce56749048e3e89f72e1435e880109f61c943bf88fe8e4b336c3288cb289f72e1417086bd10021fe43a484fb0efe1e5227dcb850d7a20043e387fb0f061df427d46a7970a210c75482cf0c22191c2de863d0d4e209451246a78d4e0a4a308c3090c210d2e35a81f3170a00d448f83231d5216f4167863d00060d2c3b187250f36209425a846123d2191c39d82e102e91e6e5c288e315720b84558472596ca2d8c5af8a610ca2049c5ae882516c10d2e5c28bc116d22f1c5d38b530b120d2a2dec2cf0c7a000c51385fb13123e8c2de46b583e62e1401a8323123e0b3c31e88430006414c6f78309228a18442fd86470d6a1c943cd86bd0ff620043c187c98efe1f523cdcb85022a1af43fd88010f061f1c3ea877dab3a53ec70e4725970a1c9423087630e760b845a38a5f169225745a547638b16163c5df473b8eaa1d5c3c0877f02251c965e08b99178e56d45d346b5970a14c4353811518ea31ec75a8c728d4f1af440087c71bca1dfcae18d468a632d945b4947316b90c8e01a86a70646291c2988a910c8643043cd45318f9252cc52743238d4e0dc40f9873b123e00d482986a1061204ec35a832313461d8c2a7853102d2102c4e682e10e4a1d6c7218963104d1d6e953875b29510c8e35a864106464eac1b889c70b1e0bc442b8cc485e30b84109858f23a6562c324874b070e0bc235acd53190634bc6ac94a90efa4822353c03503e6247c39d890d109a2e1435a86bd066a1a9c3fd46b583e61cec4868a47006a247c4268b8514a6190c86086b4948f1cec48f81f3006a190418485512afa53848a78571058f0b1c4f2c36b108d21365c2884d148e2794534ca950525291e4268b8515022796a598a24909b2e1432083090d7a1544abe87fb29c21e0c8a789e50ae248241568d29109a34b2486c03503e61cec5349053170a2af45628a7f0d7a1fec40087f90f8e1d24486854f103e0cd45238b14903f163c40f95ae921b1af43fd8783121a1f52562cb85066a36d255ec03503e61cec5c2864106462af456286bd0ff61e0c904927d19712b1635e87fb10021e0c3e3920924fa38aca548e2e958741149ca94a8957b2e1435e87fb0f0649f49048e2c94d3414c5c28a6915022a5498c8c74952b1af43fd88010f8e2a546a3939f1a352a562c794a91a3e57546a54a819a9234746a795b51a5529a65c28641064628924f2d2091a551cee48481f3006a2e1439d86bd0ff6200c3cc87af14d2190c86089e516c62d7c530911b16c129a65c286bd10021b944d58b850d7a1fec4f2c783066a482453449ab96d62d8c5b48b671bb22d7239dc175006a247c82981f30e761a845c289ab13d2238c2c5890d0a9e14c40b4840b13ca57545cb49e582aa13548f58ba893571cec3208323144a11840aa833514e1118626b846092c334bc6ab8d4d1d6a348248fc1f3122b049406b4857955233ac65b8915199920ce40987910f3e1dfc3ce88569027354c641879f1aad1c4e6a98d571a8a356469085890e251f1673c8e7b1cca39d466f89ab1c35) (q (ReplayFast.packedGroup 6 0x8c493e8a9c84631acc17082310d861fe43a487fb0f06022493e8b04846329bc538872114d5068e36181a30ff60f0c55941a383461b0c3fd88010f061f1c118927d18ed08c63c186b3042e49f44f98d311a6a42742c488bd1061085e88a8b60834730cc39b4035802a004c56b83cd006a1c1c0d18a8f058e450a0eac53f103d068e1b181a30dbe07544e386490b1e083e19a8b0914ee2aa40ebc4d705c21adc10991d283ab354c5b68c831a7652a41e187c28347068c0ea86c30ff60cd43c181d724fa2c145618a9c83af49f453541d58d861fec19a878324fa2c1a0d1c0a928a62d8469a8ac318ed02a669b86a51a9d00d600a800300260ea4aa34013802a000c017801301524c8c0ea8015005e02a401a800300260f4c013830903461704608842303c2075c3d541e18b32199c82c899883af0cd458483211635068e55f8d451a4235344ff81b7273e1ea49c440a9802a00d418480a900d60cd45788651163102a601780150026000c1e981a303ae02a42ad938a83af55f426841a3805e004c05484dd24e65412054c02f002a004c01a80a9051e1acc35e87fb066a1e0c93e89928153000c1e98027052602a482288030f5e068a0d3c6d1267a140c1aa93270259068e35990d71ada135c2b540278aa6050c8da8502802700d401381d7002a00bc4218143006a180c1848551004e24240d18013138e17b417086b7066a2c2458d871d15e5068e6a98c83157e35146908d4d13fe084c0db849d0e263f3c7bc820f10c5009e0178035004e069c36187f90e9201ac0d1855b0da20cfc16495af03c1068e01a802f002a210c0a1802700d60c2436187f90e92069c2a8884b0592180c19a8089163d01ae68f86511a95009e017801510860c2403580138ab6047c3688355068646f40968027002608c20baca6f0ca2299a035c015005e00d43018843028614f4364884b0aa201ac10b863705560a4c0ba81a285571acc82287fb0ff21edc3a482ab066a02246da8aed29de2c52155ca691bc9085e0c38a890d66411410b87fb040a1e0c93e8a4480d7210c0358143800643948cb855305560d5429485830286213a164c335154d078619a8b1e834f2dac19a8a7483470cd45514175a33e05d42c08335153a2a940a38a9882eb31fc63b8c7918e6051e324840f093a3aaa044c2132b5e0c5c7af406b82ea212c359851100d60cd45388a6f14d6299c2c49045093a42547b587fb0a12562a035ca6116ba032c4d3853f036e1b3432380b8806b0054001802f006a0f340a3806b023e14f47c080890199063e5e58b5716da2f3c5da816b167e1adc2c784d710cd022600a802f00060f340a3803500d6047c29e8f81151e00bc00a803500d6047c29e80891f022a2c5468ac3030f0c8caf6416998fe31e46398dd918f9047e26e855b2a0a1b44155867105e6121ca864089805e005401a853d1f022b4a035c6330b261b24a61853c806b465c74f8017a32e0d5487282ab000614a464f401581ae005c01781250b32199c3b385eb133237244b88703011200d408f82a306c202ac16e816904aa0054035857082d33f642258988823f166436a84f90d5902261ea86671f95005e06b9043024a259401a8089002e13fc3018653024a41143308801042633dc3e384472b39005e0448125002e047a044c125005e02244bf8f0f24b6194a00bc965005e1d0c00b4089806a022432982bb0d66518c19c8aaf0662127455a408992ca049431b802f09de15a487291970aa6068c829866b22b2212c00b80ab030e069c30182dd04fa002c01a8089023f1984557937719ed022615d8f411ffe3d8c7f9831101e6142c09b85490112047a01ac03516b20cd4531403586620ce4530402f806a05a401792c30e9e197c0d5808d06c2210c308408d8c7a0b2403bc2a304f900be0b48035005e01dc06b800307a2102ca598961066a186203bc077005e05a401a93ab149e0cd406b8b011552000c04682e10d72102c591886b0b161fac3c484ea82774eac72d93e91c15023631b866728364c3c367848506aa159a03bc169006a414c1f680771de2153c4ad8817000613040f04077805e4eac01a816920a60fb403b80d70276063c19a808d16120c8618f8af2831f34849f48d4c82a32f3c5ab8bab176a0c845ce408d806a212c0b483ed2aee414c2138077005e33dc73c8b1b1cae386c1848151081e486452884371e4901dea25864108163e04678920d0e0e0a04240808d1f4500be01a8169005e01dca59818f0e7a1af43fd8601066a1bf20c7c03502d200bc246807729660d2c0c78293051f0cd422d418f824a0d8c35986bd031e12e419a873b0ca21354572418f90061ebc40086e5051e04dc28c83351616217442c818f15d514663fd87832412349a246c03502d201dc1e8c6370cce506c28c86c880ef00d40b4802f069601dc09283d1061212342e386b1066a2922358cc7718ea049c549448d8d661af43fd87f90f061e344c7833505c220f43aa858b161e267c57e943f160d0f461e88ccf198e2a840938cbc87a31acc3a3833525522be203bc34b02d200d42cc86370cce18a40d088690bd60f4436682190d9d00bea25840b005e0494333807706fe4d121a5c169006a0d2c001848d1de232640f0448d806a05a41a5830902d2414c01a83ed2aee109c425834b0006102c90c9053091a1ad419a883d0e76) (ReplayFast.packedGroup 6 0x5440d4800311d237745c285391c72076c0ef949b097e1a0c8ff92110aae234c19f86bd0ff61fe43db87830e920aac93e82b3022a331ca778caa85670b84ad782ef147a045c71542aba4fa2ec45c894ef175d077e009810102a223a46ee86c30ff61e0c52141ab9786248c5cd41a9800623a46ee8b850a7206a425f91ff2422379435e853f0ff61edc3cc81ab182e4a3404441ab96ca2d7418f8b608353352c6968d1f2b6a35420a8c101002623a471c81db000619cc0a886370d424b540478279221e0d4c1954151803619cc3018101002623a46ee8b851c7205440d4833317c253ec5ec41a9970a41143fd8333035230bc6168c290b12378a0d4d0450ff61e0c32887d4834b2cdca7d8b2e82a323a46ee8b850e1223a46ee89e9208a1fec3c1815117ee2fbc4598bf082a323a46ee8b850a72076c15a88b128c6191c248921103be06a42ab855902a2453ca7582290186037c7df8f411efe0fac109813913f105460ed8d09034a49da00dc94b0035032e36694290d9e178c0d58bcc802f1ab400b944509cd006e08080030026210c065801b0c821b24082814791ea060c24c89890566279200dc0cb02a2004c0808843003607a40a382ab06663192155c33315aa31a49b58c4c828f210c0f4801b028e35420f4c0030c7217ec45441478d5e355468f8d390b1e103c26b86bd0ff61e643e6943d0a19006e00d8155028e0ccc5f1925b1891051e19981e917be2f945ec814717b907a68228ac3030f1fec1e18c4a82ab07a41998b2716664dac59d401b82aa0aac00d8ac3030e0ad45fd401b98ee31cc00d8c7e830f1abc5619463222235020aacb6916ce2d745b18b61028f163c0a340cb82a2004c0808843000601a413181550196061c1998be724b631320c3c18701960ccc15e8bd924b630a215ec3330c1a0b1c03888b717c6312462986b3208a1274a31909510020abc15e85450a861b9438287591fa90b1e16386a517b90b1e82287fb10021fe440187830dca1d243d795af067e49f46228fd52526489a065c187000605540658d51055734fc147cbf9289a346a065c00302aa032c3528d3881970a3c26b80ca851f434c3fd878309d20e4caa342638b26000c08295472b9a222a0c3c18703d2061c19986a51665061e5b386a516c105562fd882a82a3004c0808843002e041c71c8633170a18e43208151030e0554118826306662f8a131c6c30ff61fe43cc874905c20ccc4e88c2f189230f485f8317282d08c61998c6282ab055408a823117b232d432488b08463163c1188be7199608f42079332846347ac199840f17b905561188ac304c60552118d0450ff60ccc3c19209187d061e42180171c7218cc320863902a2061c68d8c731a3a2b0c68f41879086005c71c86330c8218e40a88b85030e4c6469441879c7218e43198187022a31dc00d8c80830f38e431986390d7a1fec0c38ac3041f4aa469641878f0649f469b415182a2061c0f4c3331671061e688846105c20ccc9a38b3a82a32da45b38b5d16d6006c5b0411b9a4234ec6a6831f1aad043e5a08b650d663a1a080cd89002503361988db71a31032e5f98d15289a34c2054cb6d02a22f12017d3850c4d004e01780a906121d0c48a8013111a555c08d82a30fad02a6009802f147602a426e855b249a55ac96186d10196000c171882506aa289cad9837b2a25032e0178743015300bc0098a3b01524b0c32f8565021e032c00182e30caa17d4a0440cb805e004c05492c30aca1d3c1b082a30fae2452054c1e9108607a40018013005e0b8c51382d3098608c409e80cb242a21ec32380a9019a271c5438589041d03365ff8d5316da320c6a681012b3902a605480cd15120ccc0c38a8d150a1acc17081e4819b0cd4054cad301521b0c40087c7019a518419d8ab6819b2f4c5fc959d17ed032e00981e9005e050c29e8ea9019a004c0f4802f05c60b4c00184c30462289c0a1853d1d52032c0ba841d0ca22a22065c01303d200bc17182d30006130c1188143144e154451d84270a7a3aa419a80cb05261acc2988a8929f6188a118c631249d07a608d8914827b55f4383411b802618c444695570cb207a414e82a312e2031c34b84b50c0d043e4218310819734846a98b6d190634ec6ab8d4d01962ffa080d20724d5032e2078213040a3e5a01ac4830e5d00569248706802700541848013004f0044010810c802700bc00a8003006a0f4c00981a30b82009c0d385650ac6046c0664027805e0054001803507a6004c0d185c1004e069c2b285630236061a013c02705c21acc0178015000600d41e98013121e068c94e85c1034e04042b2856302360ccc19a8a89151a07945424027805e0054001803507a6009c009890f019627fc55f8d451a7606dc93e878b0e2e04f40878864819700bc00a8003006a0f4c0138013121e068c94e85c1034e14fc2b285630196040408d8231030d04061e986670c6a09c4aa9916f020108c6118811b8c86111408d4231951a1acc04484a71511068e1a99116811344545f94035802a0c240178013006a25fc08f4035806a180c01780151086050c2a8884b034602220f2c58b092502260f289c7150e162419a8b0914ee2aa426b86b72b161d2c04441e59aa62db46418abf1a8a27fc10981b71ef241040f241a3805e00544218143109600d4301855103460cd436187fb0f06))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0c30941158666046a065c00d00c2004c08080171086000c0f481150b221ab426980cb1dfe30d462c8c4f18d6103c8b3903b0a7e310c0aac3d3034d032e00981011086000c006801700c207a408a85f10b22032ca4f88f702aa3a047128d591cba08f42078fe082ab0404001800d002e004c421806103d204542c885f10196191c4a282b5066634846a2849d0cf651bc3f04115831e02a60548c6d130a31aa054c333011335646a989771aad0186397800d002e01846368c3518b2313c1e1885280c30ccc0068017139635646908d451a762ffc15a849d0cfa0f0c3f0404d820a04c200bc00d0202000c0098e3911d2377400b86410c6e02a402681a32aee326444885592421013608080131c7218dc387864103b6180c35081a8802f04040098003001a006c29f8017196e3334026891719d101360068be9199a004c5ab8e390c66521c66f401780260404001801b0ab2155c29f800d11d2377471c853903b602240aa82e1002e3b6c469863100c2195408a833f09f6066c1b885270f6a1ef43a4878924fa0aca00bc013001a040400188e91bba006c29f8155011238e40268645030e16442f886ad0712005a0c3c2e127560dc40c381df03e6163cac591a30f86103ca548e2483e7390c8558a5683bf29648558e46830f0dc472c82f11cb50136009800d0202000c4748ddd003614fc0aa82e1011238e4319804d022a13940c382052156310a0c3d3ab030e517c8558dfe830f38c44378e5882ab186c4ff411594a242ac71e4089937a42ac5d5401b91d2076c9088c99098212fc256843306a2443c369866b05b10036009801b0a76447c8308115001a344436187fb0f6e1e0c04483331bcd02265e9928d18fd003608a81010026006c29d911f221245cc830884302aa068c0ef8089030e162c17086b30d864f043fd88010ff2081410382010f6e1f34ac586e50e924af48f784d306f248ac26b873f189a08cc26c800d186d061e35986bd0666061a044c1df0d6607cca30808883e7445469b41df8d66085c17081df0b160ccc2498b3283bf0ccc59d4155822a004c00d91730a76447c830815503be1acc36187fb10021fe43db87c70e92184c118858b251a1e8cac541df82aa1acc0ef41e5958635020efc6c301121fec10287b72782482c6a7415582aa2dac5b38b291fbe2da208ac01300364424830811518f60ccc5f041158026006c88490610d6604541999115188d045636187fb0f060aaa035cc5b0666351a01ad2d31041006e08080030026045401a81070036210c32f85f511ae032a00dc115003600d403581e103be079439286c30ff61edc95e839d078632aa0f2c01b006a01ac0f086b30d7a1fe43a488010dca1fec3e68101022a004c0ef81a30ca243ec1cf839503ca07cc170922b04324f048f790d70402134c26b84d90e7e38244a0800d801a1ddc209864711ae266210cc651222a381a0f9d1151a29079688a8b9083bf1b0c40088030dca1ebc15e86b303be079488a8e0283cb1b0c40086e510061ebc3fd878305dd0786080800307a617040f08c110845077e69e8e4b1c1a1af419984d70ff631443cc87cd12be3984a0b840f0636143445e861480d70454080801b006a1b0c3fd806b03be19441198ca883bf1acc32892a9222a37da0d5c651172501ae00181130d86200c3d787f90f1a200437287fb0f320af40d5806b03be0cfc92f89570fea28a20efc6d10d9e14fc32392a91cee3f546fc41138cce4c3c36781f3043101ae35980a51c6634f472586bd022e136c3fc925f0f1a0cfc94384f4806b006c08080030026210c035811303be28ec1718035015a02ac0f282930e4a0b4ca3082c9062f19445ec42d39866331c66c8caf0d7a135c3fd93470f320c64a0b41e580260404035884303be0b8c16993d1067e02b40018035015628ec00d81130d661af43fd87b7062e0c8435986bd0ff21d2417095af0ca238140f28e1c8643379494682c901110c5e35986bd0ff21d243fd8783055656bc93e8e52855749f4699427985c209e2089c01b02a21acc08782e10202000c421806b006a0aac08942c98c7a0272089cbaf17821d8c249406b8202045400d801302de077c089806b0d86200440186e50f5e0af416486510d5e32c2164c6c30ff61e0ca7d927d19550af666e8ccf0fea32ba035c3090d6613bc35e87fb10021fe440187b70f061f1c37287490f5e0af4035861329f649f470242c7a9f6383a035c00307c20d8c03582c70fea346c109926b2b3a1fbc1ca952b067a11e43b542c78d6635b215ec8030f5e200437287fb0f060d8c15e82c705920bbe3fa81f4859349f470142c78ff21d243fd87991c96397c26b95af067e0c5ca1342bd80d627dc6a38d1911de23c469e944d1faa4e2437184790c9a06f40d986fe8227043c0a882e10d66044c155d4fb172e1c845c841138d7a1fec3c1811283bf004c083801b022a2e1435e87fb0f06077c3ea82ab29f64aa465442ab970a1af43fd87830faa0b84a7d92a91bf61c846fb42799c66397cac88a4083bf2e1435e87f90f1a0a4c2de81ab888634f20a8cab9169d045600d81010006004c71c88e91bba04540d18c992aee48442ac8891009a191432f85f51581045600981011c7223a46ee81db0036054408a83090e1e18dc30186a1035606a696a8279229e0a1c88783530451045600981010036) (ReplayFast.packedGroup 6 0xdb4a024089802e01c400680131de2022465f895b1932000a044c00d1de2153c00b807100260c4400181db24221304256843280e3004c006804d8c6e4b9a01ac013001a14d47c08017801a004c00b80350ab64c3c0304035802e00340098035009a0c4429a80030d92210c2ae81a30c8a256432f85f52b562b02026c0350026003429a801723fe16643339597009a0c4436680710a7e17ac1de81150862022465b8cd710be33aa044c08901960ccc42f8c34819739240b886b9215902264438e35120e44c2026c00d002e199cacb8013006a166429a91ff0e021b3429f804d00e217ac1de808906660c5c5f040898d661af440087f910061b943c687af0666070c6208c270fea30e2038c6670d9a068c82c851f0e7d0136026807105261acc25c404d96ca19445ae40358026003429a804d002e3b6c01a808906920c4447b88cd000616442f880cb1eb23f944438fb7047a4e0c61a878310a5032e4ff8c8317fe34bc08b8f3d04ce3cca044c017002616447508003108617c435684d30cba01ae1c9940a806b18cc333941b049e41f413840178026003401a806b0112005c030896109ca032c65b8cdf19d23ad466240cb86e20b840658e7d1cea258c4bd8e4281970b841b882130196163c08083330335040671e843709aa1632065ce231cf206ec72340a99cca39bc71a8907104d005e03580350026003400b8873022a0ccc465408980d600d4009800d16ae2db45e58bc505c21adc044806105cd022601a806b0026003429a86c90b5a286a035c0350622004c00685350d92210c00b81e90c6602a44e54069937e296201ac3110026003429a86c90aba005c03480cb10e63704030812d006a04045c286bd10061ebc3fc87490ff61edc044806b10920814087872529de2f62087c113067e0c540878f591fca0ba4377410f8cfe1a340874113ab5e2744ad18c3c821f0a2c1b9406b970a082403583330b1e30ec1a38be082032e1435e87fb0f6e379452d928d257a0e745f74035806a043a065c0690622004c00685350d92005c30186450b5a01347ac8b85019604040898603170a1af43fd80cb10061ebc3fc874910021f1c3db80890666051c373811b073a2f620a3cb8529f630ba08dd59d042656bc3238fd3067e0a2c8bf83728227273c199869a81132e140ee808924d60b1a080c6bd0ff60a4c2378071022e53ec68940cb970a043c19981a4811309e466740719a96346469e944d17ed01a600983111086005c00685350d9218cc03081e900060f84034808900e22b5419982e118ca31a46e68c4080e301a45c286bd10061ebc3fc878d0e92200437287fb0666032c080807117c637645ec407186662e14561821100e227446178c3d1faa489c9c4811709aa13dc2a381bd2b160df423b4101970a2f944e982311c5230fa065cb8503b902265c286bd10021b9410781690112032c561828e819714ac5fd408983ca34fa034cb850d7a2004372803513550186673855b02bd00d61998290802f0d24006c013020e003408080030026005c29d910920c2447c4218061006a032c9d5844d00d202242c5833317d2316462789d718860b840d440cb834617040658563118d032e84f81050aed01a65b68d3b17fe355c94688230f7900d60d181db003655dc2ac803480c30034009801720c214ec88f91732212018403480890b16032c0898c6d1cba33ac73f81a72519044e2c58333189e135c0cc40cb967e2f447ef8bca81130ccc635406996da02245ff4061978a39d46308e7912ee39ea00bc101000601840658017108608e200bc0130202005c030800d00d2044c065811b028e063c4a941478226068c0018147031e32dc4a689511c16389470a8e1b1c4628c417084d70b164ec41cf8395035237fc42287a90fc205540a986470d9a1b3c29f856306d61434047818682a7162c4888eab293a19e4100849709460abc0a9415587a6068c2df825f07c210440aa86cd0d9e14fc2b1836b0ada15bc062808f0366075432590070cea1b8478541d58cf20abc8e68f2282ab068c3238679055a055436593d10ac506a635c85c8831f063c0d4831f11d64e7c4298e80835306a472e418f9cca395c73c8e7b093a135c207885322ce1e643e6853f282e0c6c35f86cc830f162c3ce87d12a06185a0a3cb9d176a2f1418f8bce8197004c080800d002e018403481130006210c065811b028e18f4167818f1c4232dc70d81871c45063e0c784d703aa0e749d884e9114239f20eaccdf1cea39e417086b70b1e103c3f691a30e961f0c0ea41878f3e191c22486ce828f032c08d81471c4232dc7058e251c46385c32481d6828f1f1408d818f073a0c7c737885b1d01044e00186411f024a24082840b028d01a603080170202000c0098069030e044c30e81e0830f004c080806100d2005c00680031086120c065811503be388465b8e0b1c36162417086b709ae1aa43f686e9030d077e080800d002e004c03080690006210c24180cb03be07cc1ce840d1cd64e7c4298e7e83e7180c7328cdf1cea39ec109849d1fa640c44c3822883bf397472b81a990be394208acd591a42351442f8d4c81972d5c5b68b9d176a2f144928bca80d3000c944840b00d2098a030c00d00c2032c08a8c35189e31ac18f8c60822b032c030800d0229069e35b82e109ae43aa0c7ce57199a39649cf874b030f)) (q (ReplayFast.packedGroup 6 0x36c11480c681b752dc3df880f1ad60b04123832d03fa46e4366958108d502a600694b706220424081802b00e2058c271880f064e06840178069024a02140a6939701b63aa405486630a2615c206dc125010a0684063c603131502ee16b885481530ca428d86d280e328e4034c02b001a01a405d88a680d300ac05d83b7005e107a032c659018e1a5c4ac8606805f00340159397296e0c440a6810302121e840178af70c82229c4729331090204940d082471bd600b41c0888b18aa040404285710a261a1c348855f091d00be1888109020600ac0178edb0c7214cc9f28a390cb22032017c00d296e0c4408481030f4228e4873954706fe490c01786c08057362401540618b32199c75390810bd500be2c986330cce093c434402b801a52dc0178eaf00563ec431d806100d2090c03292c30cbe1eb4ae495730956159c34b848504e61172032c00d005e00ac0308eaf00ca049404280691d720684a5b8311029a040c084802d0ae209cc03884b507461e9420040718c0e5342034c02f001a00ac7578a3900cb0034a5b865904a6106c296831080c300bc006806115ee0c42030ca39005600bc32c859308364caa015c065001a01a40158eb9005e190c8288303024a3abc12181a1047652dc188814b029a040c08487bf005a1ab418791a9071217ac30586470cda100424884b70e5a21e4194814f00c216a474a81b925e64cbc62f402b805601a6032800d005e01c432190511d5e092c092860303420c440a694d100d1019606d80a900c9036e006802f0c7e52dc1888103021216d43d08089a6161822042ca7706722dfa034ca77176a2eac0938bbc80c32dfc53b8bb517561e9c5de402f801a52dc01780691d5e090c0308ea90e9e4b0c3d680850a790186006802f00d20c0c09280a91d7235ac7578243034252dc188814b029a040c084802d0f7e46a42f385eb0c16191c3368401075a12449bf872d05063a5436388350b520224979858b0276018475540a98c821644a22892a8113369c19c8b1a80c30184207808880d300bc015c00d1d5e0684a5b8311020604243df86ad20f600ac8d481970d25019600685910d5a0e0c51795470d2500be00694b7062200bc0848eaf02063ae40d0824b005a04940328ea90c7a14f40348d6b021e181c003821d0806403c44e80a901b6404c9cd8a1d03d9043e7578243097e073caad8329010a533c2c180c320820f2c20040858c7a1b2c40d40698c7a040c084891312550196188802f001a3abc12581251d720424a5b8103005a090c0d081010c06021403480db00ca242c3e240658c063abca5b83ab06b60c946b581490a520ffc20483cb00ca030a06dc0db2a120a1a080c64111ca244c1d2843e81531ec41e08e5927a639f2044c33915e502165e783ad17a219245e5402f862200340388eaf29e20684017853d0d923b6c8ff8693024a00ac0a5814d08520ee4042857121e652fc347868d0ace0f7c1f18ed722ba3782043d3e91af500be188800d00e200bc349802b27ca052c0a683b9010e181c00383db0241021e25f90490b05021659f8a77173a05ac5e28085073a3c52017c00d1d5e0c44084810300e252dc318865904a60d94017802c80e3003418883b71d5e0684084810305ae52dc0928253005a01c4a5b810302120d940a682870c06182431983a50b7501c67208b8511e61e0c19b9209166101a60928dad1b6636c464a875b00c335ec6d8840f1b29005e19495390da1004e10989e0801b004c083800d0026005c2ad876e802f004c0838017001a52cc009800d00d20c44421800300c2005c47b8ced07c2068c21688d700aa1ab40fe80710cda56042f08089118e021c292909e81131584290909f0185021e90c85071eb240a4816878f206501c636686cf0abe148484f835080d3005c00694b30026041c009800d002e45cc188800315ae180c29a86c9038a004c00b9173001a0c4456b860300c2021c7ac810b108610b4283816f205a01a42af88f71fca51c481488150eea1c6403886ab11fa14840fe8f6b04520a9c0c9815680e33ed48ea81f902f6262c7908269052101a6421940d0d5623f425086cd239207f2030c0170176003200bc013020e005a01ac66b0cd2030a00bc00d0026005c03880610226210c08080890026003429a801700e2370409880351d5202a40348f59070e2814429939f0de101a60448013001a14d400b80711b82044c01a8101015201a40878ea912c2045409885cf2b02046c9c18783140a214c1c3411596ae2e745e28bab179e0b841ce89828203044c421801700e20224009800d0a6a3704089803500d204c4754810f0c8e1b0c3fd88010dca051c7ac811502021cf409641018c8e000c33c8677055a040424881a1101609ec8a78406822b1a9c2e58195022a19da0a3c7830b9e4e0a096c95729f608cc6fe411b9e723ccc116822b1d1e463479f4115822a12741e4411583562eda089c01700e200d409280cb8c3e1084a39854a80d30224009800d002e01c46e08131006a14d475486030622210c7ac810f0196286c03480a9070e1f1442f899c821f14d436686cf0ac2157c1a984451172023ca0085210395032e6e081311eb2000c29a8ea92392032c0808ffb059a20fc8e1898082033f4c1158fb4819747247e98647170a1af440086e50ff605442e582e90cee284c80584910d96) (q (ReplayFast.packedGroup 6 0x3c2408685cf119e4dba081c01907a626640c6866f265a100207ed14304f635ac7b780e1080103de3559139224a1b3a06bc1e72582182c7c894d12a3d015e17e81452afa465c262813d224a141446f8041050209ec3638057265a281a050d0b90d59025e2cc866713310216783887080cb01ec096405f8056050c098402b805655f4a55402b803200ac51d800d060e579c02f957d04ba04c431e82810296018603d8512800b547c002405f801a0bf400c802b14760c1caf391870c62030c050806505a22592004d2c1001100ae098805f2afa01844b980410056190c744402b801a017c0308973007a55f44a482fd026200640158069130e02a412e814a80c355f402f8131001a0bf40a280190c82047c42580610112035c0428281012e024c3d08129028d035eabe89890296025ca5889750f410186320957d00c22a5c042d4b105323bba030d57d1312052c7b794b11ab9017e00682fd026205140508085003218dc006864f21ca154c22f803514f63c6c6154051a29e01bc22e402b8aa60d3408a4019801a0064a5b893712920d5c9e580fd05f6087c9e482210056095c0a180f9005a011401e874f020201449a791b90d5a54fc2e9840480a3175c2354019801a017c183957d00320894019c2f50e9d0066abe800d00be0c1c028801925861d3c32f937b024a1664771893f06be00cc754938100c2453c04991611f463ac400384192a5d00ce006812525860bf418380d7014e02bc06388250b324dec4a483b9071e1b1cae4843b25820394348803281af0b548af8032803301444a4800d05fa017c18381310c7a0064a5980f71022461caab865910560cfc1af86cd0c0e2564032919d055a4634200839301ae33dc36186e703ed03de098805f00a200640068ea92afa0bf474280a125823db49c0809322c23e8ca97882e803318f4754800d05fa079c183853d2b560064030955701420d7c289806480c318f409e894f090101464a4805f2a523ec4030937b077203dc31e805f12920034a94864f00c24dec7d883b901ee1b1c17e813320f61ab41838ee30cbe4b0c028810309f61a2c96080e481ef197c96186c920d215d434b85f5231a0392030c00d05fa017c3278fb1026654a418380611022461c31880650e5e0b44061406180be003417e8fb10266252483d86ad0b2605244b2405f8212003417e811b00c2088407b92f90262190c02f40f792921664231932a80c3046c00682fd021255f4030813b0262190c8a18281012e024c08682dd01ee043a030c94908c641ec03041138b32044c356411b801a0bf408481310236050e3208591031a16ea08dc34101ad0426abe800d05fa046c08486430536414404284ff011204ec355914302860a0407b8093028f0bec1ae82dc810b079c301898b01090426abe94ab001a0bf416b811b2afa25240a3825b029a00cc084914f007a4b0453e863f075243dc03780af08c905363b490510c7e20420a3c11b001a0bf4abe894908c608fc83d86ad0b26042208dd57d0262046c11295bf015a3dba08dc00d02620bf4abe89490236052409d814b231a02a40a380698772180c2048068829709f413d8641008225ca09dd4b104ba04ec17d4149aafa10943838811028f190454b411b801a0bf44a48637028e55041408299231a4cb416e80af28e2028408d41479292453c9bf8f6f008202bc53d94710b26046e1dc86030812046a0a2c07f00f6029c05995b88287190c8a182810df2037c16e80bd06ba4b3209dc0bd2b4104d68a7918d04f501c603891548263003417e8964825b09941438870824f008c01285a28043008401284e6811318fc04485b6824b197c96185e50bd617d4430411b8c0e001c08d951d019d046e1d8860707c6001a08ac47b0b05044e987851f1135043e1ae82fa8067079c2b8951f00663dc47bd82611ef9042630182d702073ed47f28ffb1fa6098411580328203001c305844081cb247400340db80da0eea063c0ab27dd02a64c3932c80e343dc05780e700e10216a8f8f9080e351c41ff4051a98e40ac3408584809f080c0ff804e8057166464e86d48037193c0bb805125c500360158107001a00ac00d88ad1b11006e038802b001a52dc00d810b048e237c02a91a9020a4c1a038c02b00360034a5b831102860d3c04a85730d9d00ae00d800d0056156c99a828d062100ae0068eaf0056006c00694b7048e01c4084852d11be05140e04071801a0214188402b803600ac146800d1d5e00ac1848a390056006c00694b704a6167c29640698c12001c09091a5078900ae006875f0621006e006802b115a0d3c034815925ea006c0728e3904ea443a00dc00d005601a41a792f502b20394006802b00d20d3c0ac88ad000652dc29c801b221e155c14c82ec80d3003401580690ebe52cc0424069801a00ac45680690486423409a81a106120d3ca5b8085272e24a4020803d008a25bc99a855f0a4611141b985710db6074c1ba86c30ff61e0c2b886a702ea065499a95c700e1021684687ad2ab501c69048ba080d300343af802a805f26ec24e89ac80573624038802b296600ba02fd1430502024c16e402f815200341888103021201c40159397296e00bc31e8481048e0c9401688fd05ee144c141937f0d2e1b2c9c2852e805f00340548359005e01a4092802b0622052c00e8085020604240a6807100be) (ReplayFast.packedGroup 6 0x159c4a790f7016a122423f82391186001c8d3952e8043013400d80150012041c0358011004a029c05a928900420ee487b84cd0d5a040461285d1080101c6047934c80d7003417e804d003600540048107020a042c46b880f061e1c7c27388e523521bac336866f0cce0a9409a88190c16100439684cd01c209ea034c0090a6a00540858d60809b010c00d800d0012041c17e807d0d8e004400a804d00cb503c2c885bb24823f0a026c7010aa9010e004801511ae036a00dc015001a00240838539098a006c1ab93cb12624f2428e93750d9e24cc0a7823b0a7e191c333953d0bba0cbc26990531f02498c9c187870f021f443cb80bb0a1e317c72d401b8012006c38780152aee0034262864f05fa05141a48890803700340048e39002a006c021863511ee0bf44bc91732aee13143278539020a042c034869d009a428c8cb915f01860bd4032860b096646aa034cef10f7e025a026c00d0012193c0828e39002a006c021863511ee0bf44bc9577098a1a74851915f018601ec01086ad009a099446092a9115501362e9805e80870bf4abb8e390a72042c6b580430c8a1d3c961865f242e0bd4092859d11ae166c03d80a7298e22948af84fb0af20392021c4c50b32199c02b86ad21ca565c38f82548037002471c8633001a190447b80150b225114a0795a5003617c46af942b1de20e0c8cb82f51b91006e004800d1c72190400a859108ea042ca22940f1b8e55dc262853911060d2434e802110522ab408c4015801a0024083801527964f2449b817d0a3a006c04a8ea9001a002400a93c9020e24dc28e801b04a20d5c423401ba96e094c2cf8054802b0024006801b00860134183891b22f23aa431e849905a214d40be81810e0e005438f8a3b02550136021801b001a0bf4004804d0a6a01a4029844f06ce20dc04c8299030a4cb429288c480d30214004804d0a6a01ac30180430036003417e8d6b00e20e3c0bd8089231a02a440c91a900d1022613d81fb0e0d01c635694c309c601c2042c349009b01ac021801b0012003417e8085009a161c04480fd0d861fec40087830f8e1b9490484ed09d649f434f80d729f607d40668d8c81af1f347018e091c0a381c95883c68113002400682fd0036010c0a28105020e14e43278ddb025e0aa41ae8a3311210216227883705320b74996933f1189013600682fd00d6498c07e40438036002408581050c6e010c8b991790cb24b9c1b286270d5a0e343e040438012006c0268009001a0414085801b05fa05141b2806b0c0618dc042859f11f2092441b804280d7006c004800d0216041417e81071bae244c47292890c820e1471c802d01ae022407b806b0a02165430f93830f0e1e0c37287a901f235ec6cf8dd91b5903e61988d45068a3482035c0090036042c082891311ca1ab4269806a81ef57348b782490cd20a0415c827c81af45cc394401b801a0bf42aa800d003600248b982fd0e02035c006801b11ee00248b983070216041417e810727ca089407b87a1014e531c87b805e81ef18e4a4c94490b75006e06b80f70012003417e801b01b6161c07c855481fb1d7421040f98d861fec40087c70dca1f343c187b70dba342c67d896712d6482493e93570b4e1abc1e340f7801a0bf400d80d70012042c082810701b61e8447d807d0a76342c451848b0dba227ca26887681b7003417e92630aa9035e00480d722e647fc29a872e80e30024083810b00e2036a06bc00d05fa0b5c004810b020e035c30180a1001a0bf42aa8009020a042c1b2926281af003417e85550b26498a050c0b101410216004810702160414356830f09ce036c8d4840507fe039c8af401b8012003408582fd020e14e43278085003647fc06b8ef1298e049c05086ad1076008206bc009001a006c183864f112e1c8c08c40bb9c7a395c73c92831c35006e042800d0c9e002471c85390216041417e810705ae180c050801b11ee376c322812f05520d7417a88930176153c3c988db20f2105205dc0091c72021400681070216193c17e82d70c06028400d8645020a14e46ed812f05520d7444982f511ee05b485190f7018602ec2ab86cd2576527c0bf845d04ca0e4c59c8b3f0dce2cda050c07f014e02cc05a92c921ee019200dc5391c72042c0828365012e171400d4097ab2e573c481905d1411006e082810702160d943568539223e1c7c11f86fb0c5e51a400d4085801238e429c86390c66376c00680091c7218cc47b82fd0c720b5c327810b020a041c09782a906ba0bd49f58793010a029c01090f70d5a16bc0324085801a002417e817909a61554acd89668013003417f800880c30484342952e80bf01ec2b8808480af16640b98112806701fc032402b96de006619b8b2c8013002400693cb003203e4019802b05f21eb40b394c30ab6177a015c009001a4f2c00c8357005500ce9e493cb06ae492c015c2fb2676156c9ba4009801a00ac02b80330262003400c802b00ae017c17c82f5232e018409a809700820114aa782810c861b3c2eb85e1124e002204bca7b0bba1b3a030c00d05ea087c110930d04b9017e2c8818d2856175c23640578056006400681312afa015caf383071476485c961865f1d52156c050853d0b323b8c8a180612701015e006813105fa55f402f802b0032051404b805701ae0f4c383813501fa040c35594dd01ee)))) (q (q (ReplayFast.packedGroup 6 0x42cc08581052582000c0388571014614ec830905f29e6447c03e88d70e3654bc2f5845520b6023e783806880e355cc08292c1000638e429c808f00e212a425d845520c2030c0678879064d033e0ad9277039a3714ab640c38a72447c03f88f702ee4f34a4584f280e34b04ab98539011e24f471c8569216605bc0019577094a44f42658645018a01c412f8079242615c44be81c6811f0744a9740798a7209ec0bf808f01b100ae0118003062200142f7957321664b0416b809d20c255fc07c83f12a5d008e960800500060c4401580230166088c053807f21660b7402f403196f22dc45bd831f16e900ae00183110d8a000c18880050bde42cc96092292afa2524ab9802b0062079c07c80cf0e160334a8f92970ae2068490e83268063000c1888005245200ac2f79573129255f496080f90692522c3d6957720f61bccaad842b0446030c1eb80e524e6038407580ed097601e42b88031019a25f47a68ec1201a3fa480e818b1d9d03e60018311000a03de2f78006805717bcab989492afa42cc96080030056079c00380cf0e16577c066951f2ada44cc838954d0ae1033e0f3952f07d217641eb951f0ae202760609128805717bcab9894921664b040018007013a14dc88f90750d920b5c015845501ae0d2483d86ad0ba603f42b8826f058900aea97802b20fa117204ed57312924b0400183492aee41ec0729273254a027426540058006001407b80cf004103de05980a7298e45e416e40cf800a000c05894b701660d8407b80050006033c05880b3002201b40118227016a01fc16494c700bd03de302916b108d033e0138004819b3e147c483e51d3501a659583311651005634488ba800b03dc0668015000a45cc96083b1019e01a4a0a80610242458c29a86cd018e3cda067c015019a00148b983b1258203dc71c80690d16033a04ed5630d9d001607b80cd002a000c9608241129255f41ed822701f2040c0f3812100d2018404e916322c215c40024103819a03dc00a824112920f6c960812100d2018434590690d9903e64a483db258218f4090806902060efc07c41038c7a048475e806881f31a4414140bbab2a02f405d40f7802a001a074cb4d022e2e82066c0150c0a000c3628310817703a416e40afa8324cda04dc0452212469a049c0ad230101a67b6952e80571f94aa594f0802b000c1888f6d147e1b142fc80f72582551c00a9109020a042c2cb88e50b761ab416b86c70056025426380ba8057134c00182d702164b041a481770e3e14fc2ab802b23e2132c05682570ae23c1c5978b3d00d22cea015c00305ae4b047b681192a5e1614a4587dd1eea005e47b8f06802b03dcaa3800306221b142fc9219002e005426395df0c7e16ec36484530a66491c8e382830d3203e200ad54725821b142fc8a3f1eda000ca97957d0056190404980152916026c02095090205026ea97800303ce551c2d2898905ba02bc41f809b132a0ce4500409392924b0436280cd0126040c16e90ed053a1b3a081d52f0ae20406532833916dd033622e87d308c900ae0f382d7005615c4a8f402b85ae00aa00bc0f72a8e000c18886c50bf20d2400b894920f61ab42d79069019903f62b880de80d32ccc8708b3880573a54015401780060c4451f8f6d258203dca9784752a8e0d249fe86c50bf248644a4957d20f61ab42d786c9002e0b5c34988f729e23c1c3ee4017aafa11d41a495470006005400b8069100e078c43a898880d34b04a9795470b4a000c2c1853f0d9601a404d80412a1215c42398b80813754bc04d83af14ca007c0da8b6e81373ab476281b1013502ee2b8952f017501a65108a1f142e28645118069142903e6ab680c720e103de00183110d8a16c40229449288a442408640df934a0cdc4d440db85763a5a06bcdc50af605da066d4e50131032e5a1811716e502ee5b7833116b5027e29c82a1223e027a05bca6f066a2d92050c0a10562431a050cb37056e2f0a04ed4bf0d220f7204cd1e30d99025e4318400811b0e744d64089898e4052043c3990ee25742023d3570fbe011a00fce9b1f263ddc77d801f1f11021631a824b25be024c03d83272a4a21e401a84170c5501ae32c955718ae02341b04015802a3a22034c4db21c101962d0924280a70c04004404d861a0022024c30b0011010e06f854c80430044050400182160584000836e802b010400a401b88e234c200ac4811ede02b412e400d8d7600260068009020e005400d8021296e0d5c9e593c902ba010c0858247115e1efc4078049016e46a41c2893500ca0134498915f018e4dd2026c3571dce2062021c357261a0252010c01b001a002408380210a76010c17e807c80870024010853b22e6005400682fd00860264082810b101e014c2278837009a061414c82dd1ac216ca026c0990a76014c2278837030a0a64996922f118a14941c14021803600340048107009a008429a8ea900d60084004810500d2003400a8009009a0084082810b125e087c032880f11ae573426982fd24c62584198861f010e369a032c40b12410086026800d001200840328307147618f4af3809c80cb013400d800d0012041c032806b85fa01fc03e86c704fd019601080150012235c006804d00ca093402a821f2b9a0bf493180ca80cb042c32080648043013400d8015001a002408380210e9e4b0c30e835f018e) (q (ReplayFast.packedGroup 6 0x350c15d8c7906c634fc0418d07288234f41ce80d90c8e19246a086cf113218dc05180768107345c6a18d3f18f2084c1f083970936539c26387e10fc61edc3bc87330f72574421e8237295234f404180591a8219049f895470b26183c10640df9a7a341c69f87b707361fba06dcc791a7e036c3db932081b7084c39887fb046a434c02e8d45061a27d2042c9c30e1a021415686d914050366ace92070fdd00a606c873901fe00a43fb84fc81b3140c2ea90e881af49d400440d1a34a41941c585ba811f0fe404740cf8a6e1712018c0310d99032e3628008818f42c400140c38c920aecaf540c1810a232445340bf91aa28fa05ec47d07ea1fca055c00d137902862cb8f42813f0ad410288d0806f00dc4d040978b060c0402686c5000a025c27e850309c2448200fc009003e1b1204ecfcd1fea08bc7654097a3521fda047c5231f7501f67c48e9b07ce3e32038c0091276001c03e85ef0b220c040389451264e16d41d9942a80fb37b45c58301061a01c46528a3f042601f436886cd000e1b1404791510fe2140ca998fd8811f000c6b48b8b18460b5c1588fbc80fb000c6b4807d1a1e001c49d921f0d8a0c04038830d29163e0404791512a721fc419694511fb2091c02a8494811f47dc423407d8006214203dc30100e30c340024069814236945bc82b518150106020800880af2de40df8bb680830c040208137229e46348af80e70d8a013c1fb800109de3e943b2404f87f600fa020c137258100de56781b71d3a367201ac09504b100c627c87f2805702b4055836080471fc49e3401f8bf2001a00ec0710062270a009c19d033d003e05e807c800300142ff85fd0bee0c2c1f09229002e52dc00f8059231a457c8a783fd07ee0fec820803d015a0314114800f02de041408c807b29e60254000836f018e1bec00980df00ae013c0a0813f01d206fc0654013803a008c2dc802b00624fb4763801326c500c615d82b113a9008e4ef8a37146a1fa44e4401d803a00ac46e92090f161c5c09f84f11f8e08ac7d5401d80463fa47f88ff51e1a00dc7f6400f807a410402c89492afa24a453d810d065a161c2d180f10c421c343128051006a0074018951f1f0a3ddc7c48f71001e3e4a018c0310bb500d62ed8031006a0104027c2330e2101060a0813f0196045c0da8a5e806b2e3c5d184610cb500c601892090f161c5c09f8117096100c60118f6100823df47fe8ff11f423ef47f68189052e013a015cfb31ff208ac7e8401f802e52dc91480050bfe17f42fb830b147e522c3d680bf013e025c00f810b29e635ac0348401005647c407e857100ae09bc59c8b372b6a2cba015d48b00f605ec0c1808f0659007e00f8571131a0ce44d4401f817e027c0f3957d12920f842b8951f0062223c200818d0056115c2d180ef006a007a04bc0bf0f5a522c16b809d012e0214a59948e813f14a408c84011ad614dc015408f84ee1b22018c57100ae4bfc2648e9b1e563ddc068811704362d3c3d98b46805755f44a48d6b031a447c2d14017800a17fc2fb830b005604140858a3f017e005c8c6915f229e019c1fd904101ae029c056807b2ada0d8447380c70d9e0d941c892e720ba07f200bc02b245200141858031002e023c6f889a8811f17f42fb85ff018201e651f857080e30ad41588a1080d3506403840178bee17f42ff80c1017e28fc2b8801700f214ec830905f223e01a447b8f0708aa11642004079818202fc0858d6b00f210040478183013e1b2205fd1a91555027e8f880e10c6e133405f88e6811f09bc034807b8506550413d92772426211a02bcb8f174a1ecc5d14017818206040bf941928e201c4830911f002e01a2018c0050bee00ac29c80570692042c2fe830b01b2023c03d817f12721dec056809f0062030c904878706621eec5b28b5d29de2da2061cb8f17462e9c18f8b9e811f38e408280cf080235ac83080c312f2023a06cc0050bee00ac29c8057020a0c2c0ad8e39147e042c2fe80d90ef649dc16f857081b338e451f810502fe033c2008d6b12f215c206bc53902c9030616b809d20c251c404bcd6b0152100202bc3f3235254ec02b40798182261c16540719ad6025a02bc4010afa1224a38402b86162524abe8027005646348af914f2a1602b43558070808330ecaea8c26805700142fb8949155648a42ff85fd06160f8401580570802036c8e3899103ce2524555957d044e15c4a8f80d70b461c1c53d804104f601e206bc57101ae036400f40dbaafa089ca5286cf01b6039441f88470e0e261c8a180fc81cb19ac39680d92a8203f206dc1e72afa089c4a480d70b4620fc423870714f615c44c38041228601e206bc66b0e5a15c406b80d9a6fe458488f40d7aa8201e6137806880af079c4a4957d044e35ac0c685a308c6447c22b807900ae028e910829d00fb02ac16e40798d56491c36780bd015643b4038c1cb12c900ae00285f712922aac013957d044e48a42fe830b069241ec35685a30ea635ac20084c101ae4dfc01591c700af550407e857104de297419a8b2880571b4436785590069008e06d8c051b0d001600183110d8a000c18880052166008c96085ef2ae600ac07b80712b021764a978057098e577ca7987612ad9015e96095732a5e068408280031c72015c22a84a90976033c43c86ce80af42cc03c80570c8901c607b85ef2ae6) (ReplayFast.packedGroup 6 0x4600a917300120c0418680c700a600d40088025014e02c405980b5296e531c87b8809113200cc34285ff0fee29ca029c00900a61b12030c1ad0aed014e8b98009061a17fc34592c100a500d600480350d8901460288b92806b45cc0048d6b02160c0494780bf1c72005418685ff0002011c036800718223d1c51d806114e6015494f8627012600d40fe4015a2e6002431e928b0142246c00a918d019617fc029c04714e501465d68bb7063e2ee2023c00906020c340028a3b235242cc1ec401f893e4ac49574003808e007c00d834913e6135c00189eb13222f541509053087227ec4f793e913ed011e00f801b001242c486c89fd13f200bc180830b13b227ac4c880c317aa0a844fd401f803e00241858990803f011c4fd91910012011c4fd80530cb21b3429f86c50bf227dc858801f00a227e44f7808713e255ac86189f280a700240388bd500a501c64fe805113f2011c4fd80090c6e418497389ef13e6135c038801f288227dc2c4865a80e3135c86183970a7e13a4adb86cc80a3011c4fd8009241e4c3c4fb853f216627f44b48088808f011c03889f8808f0024023920f13ed011e004804713fa01ec4f79061138201443db87e100fe022686c801e80ff127c33e82b5005d01ee02389fd0b16002486c801f1f1e4ad432387bd0d9a1ebc29f93b880e301c44f9800900f601fc93a89fc80ff002403889f300f6510400f858f093e1924755840f221227ba03dc9f700f60c7c4f740718b7e1834004853500e227c44cb855b0fa6026485892b680e3163c03889f7268227bc03dd06113823f7c8b989fc80e314d47c089c100120cdc029c30b13d50146946802e803f000c03f89c5003e288402880c113d901461988a00803f02244ed807b005e007c0388053138a0024a2b87e30f7252a4028800680f701ec003408980a62714004830500ff0cdc50040538006014a03dc01f00e20024324805080a7001c03d801f00e200bc50082bb001217bc029407b803e01c40178a01057600245708053943e192433c87e30f7252a418089da80a3483c50f4049876a0222023d0b3001100be004802f134a0cdc024402f80a626340288047136a01ec4d99061135a023418589a90662269c87d87e121624364006802f136e3f54845864701ea26e2024c049135101ee02389b520a60d244d689b106160c7c4d489b906720a844c64051808e26d440e8019000626a419c8337066226344d289a7073643ec3d487ad291641844d6805113660a846ee89b9275e26ba028d3b910be14fc00691a10591011e0288047000626a419c8337131a10e44d24051801217f418589a906720cdc4c68dd71349011e055804724ea0032023c0472212014405540478156011c028d20f0ce626cc0178051135e02ac4db94411eda006426383c12049011e02889af015601ec4db804728820062023c9b3008e26e42c9807e80f74a7403d407f893e4b3c29f85410da214544d84051815601fc028898c80ff02ac36285ef1366510400c8673085e26c488489ad098e430c9de853f11c242441d086d080a702ac028c339061626a2014c4c71f1900360298b7d01be003408389ba801b003403880291776014c5be805106622daca798b9b28ba0e5c3d48783212611c45d481ad17650036014805316fa01445aa800d17a201fc06d80e729e6418471b40e780a6037c5be407f805200345e8805300fe2df45dd89bb037e01445aa92191752045c1988b6b0f5a510479586c503ce50640f580e30bee53cca3880eb1ad6100203fc00d061a2f42029c00d06162f42028c00d06022f42014c00900a201340298b55112a00a4002889500a62d5402689bb00522ea438a87fe80a30d245d98b9b00a24364a208bc9063a2f0a028c04d00a62d5444a80050053465c87286c5019e154c06d8029012d013e027805080b301641d7405f80fe017a072c4df0381036e85882e501b62ecca208bc321b22f242c488051735037e19c8a7481b7156c94795d881b32cdcac78b2e8033001c0018b6f0032027c43f859720c22b747ec409f80060402041c643089e21f4141406ba4fa2cca00dc00900360c2c67a401b86c6014c0358d3d001a35145b180772162006a035c01b001a51046a2401b813e01ac68388ed000600342cb8b6319ea35147a183011a8631e404182bb1a7e084c06c85bb25ce0e4c00d87870e6a08dc02e810713e9036603586410db9027e55a8003067233d2035c04d1a0e34f45b1800313ea0174004830118f20e6c03b806b1a2e4e7c07387310eda35041f780e50c62124469f821301b24ed411b4077810601da035c06b1a0e18ec47695c918f22d8c0068d4500d6341c31d85ff0f9634fa035cb63001a35140358bf5040a42cc06d406b96c601ac6a094b3284634c2035cc79001a351404f8d3f0d6e084c2c480df0f8617343b98647218a341c00183c11a4a036c102806b17e9037e0068d45013e169485880de81cf1f0c3a58c7901ce34fc35b82130ee6191c63c8d3f042600346a286cf063e0cfc698830d05d654144fa81171a49039e00690b31a89020e9078d3d01ca350467a8d430dba0aec19c8ab520c2345ca7787b70fc2539c04140e58cce1b7431b85990c52091444c409f8be618c432b8f032a4e1a52041d0d91a0d01de6a18cf518f234fc04f8bf500ee4184257407780ee00346a240779a2e))) (q (ReplayFast.packedGroup 6 0x1c2fb83010006005c01281bf003d009600b82bb0006002c00483010d8a001c2fb8a3f061600440118025066200a463940258022002418583010d8a001c2fb8a3f002e0aec005800300460cc40128d1b0053522c00e8f7d1d9a170c74d401d8f5a002418086c5000e17dc51f830b00220072012c2130041007e51589dd01860cc400f8a2c80473ddc05d8fbc802f000c005800906021b1400385f7061635d46438213002e008600483010d8a001c2fb8a3f061600447bb8013003b02ec0718570802f002436280070bee0c2c001800b1aea0c046438213120a280c48094411ae6006451f8011035e06f40d98fc5073e0e540108fcd092e4a3c02c8f991e723ab41008111231a43d41578fbc8007002c00483010d8a001c2fb8a3f28820c2c008849d0006005c00e885f191e084c7e68021815201bc2b8401d80121b1400385f728820c2c42f8da0802f127416d87d88007003c00486c5000e17dca20830b002e292c50687d906621f8400187b701820e742bf401780120c2c18080170fc61d3400e89e31416030c1368a4d003f0304001401d80120c0418580170fc21edcac74017893a097c3ec86d91faa422c1568647141e454c36786cd010a09148be40158ae217a2007c017001e0024185801105ae002c00c83010d8a001c2fb8a3f288215c47f48015176e0e745c9401580120c0436280070bee28fc007830b00220b5c2b8800d0016510400e946d00120c2c00883010d8a001c2fb8a3f001e0b5c2b8800d005e005c0059441093a3fd4a3383f5130e005200ecb3710be2cba00bc00f00120c2c00882d700160c0436280070bee28fca2080690ae2003400f885f165e0adc5b84015892200241858011060228fc16b857100be1b1494780010a0614fc2b1856d01c21ea413787b701b22ce2007c00b0012001ca20801106021b142fb8a3f06160fdc8af8067014e02b40078001003a304402a8065002a01a4008848b15b2217c36e401580120c2c8af80ad0602019c36280070bee029c1fb800f003a28fc0008c1100aa0194813800b288200ac9478f4703fa4d640f780c507fa004416b80191f4200542458ad90dba217c4e7401580823cfc7de8fe91fea3fb47b0829505d200e4234812280170024180928f0012002c3628301002a001c1fb804f0102003e01e957d180e0002005c009061600540f3800f2a3e006436280070bee5104180802700020f3c00580171ef9007ea1c8b34801725e4005401780120c2c362830100020ab42f48083228651142d5824b048a188444c400f80120c2c00a801906021b1400385f7147e005c0138001079e15c4005c6c90a66004416b800f003e251c05186cf053e233c135845d00160a0200fc01105ae20fc39386cf1176117402180a2802f0024185897906021b1400385f700f10056004906106164644a7988f70a7612f4008905f12f2006418086c5000e17dc51f944107c20414085801701ca01841a183cf005a1c9c04c81ef03fa41e402785650b0e3d1c05e801508ba0a140bf801f004215c401740218ae2250c9eb8f2700ae035401085a70f7a1e247ed826100d5008601c818900ea00847aa8e8f1ea6119c0694021831201d4025813901e63b2c76483771add007e74a802f1f0a4bfc7c68f2b1d363e2caf08f5b0072119c0c880d28033002418086c5000e17dc51f830b07e64a3c02280190002564c3a08f47021a418429d94f3232212f447b81fd11bd00660048007288235aa00ad06123220072003c01900121b142f78007060200142e0830b002a06b49608011251e0414ab9801f2a5e140c26380af099e417ca7980912aa249da00fc24d0b82175401840198012005436280110c0a44242638018803b0024185830100220254473401980120c0400280110d8a181451f92c10136007c010952f0031005600483010d8a004400a801d147e181400f801100121b143028009092a1b12010c2f32281007e0048301000a0c2c008928f258215c43f88fd905ad007600a80090616079c18080050d8a00442f785c1000e008405292c12ae60e9c12680fb2afa008c01b8abb093e007c1cd8049055a020c00e402387d24a5c267954d1d29008600486c50bde001c00a805d0bde0c2c0f392c12ae63a6c760839b15750056004830b03ce0c0400286c52a3e027c00a85ef258255cc1d380cd09f2541a00ac0090616079c008800d2a3e027c00a86c50c0a16941808a3f0042131c94b806f0c7e03447b88f771efa03340f8820b08a23bea010c0090616079c008951f013e1b143028301000a00849478495004500860398f8c802b0044216849b005100460048673018e0c34180801101ae032c2ff85f3000a001c51f8a3b004a079c010951f002a00cc7c68f711efa3ddc1448035007600fc77d8f85086a032201ac07d23360fa2019c009061a031c00880cb060217fc002802503ce0084a8f8015005e035c003867300de1a14367803311320a8c74d8f711efa02dc7bd805b0d460b0a019c00906020c3406585ff000a1a1462b95050d1600940088665296e1b24255853c804b17fc2a990e50d0a025a010c0d70012032c2ff80070042009434880472ae654ba012c0090602032c2f98a3f0ae20086004830d019617fc960401581ae002406585ff000e0c343489517008e01f2008c009061a031c00a8011014217e49bd94c70041) (q (ReplayFast.packedGroup 5 0x6418086c50bee28fc185800f1b2e2ddc6cc83131071003e001800f0662006a007c0030012001ca20800f00260ce4585401380121b1400385f70006003c00983391619004e00486c5000e17dc00c800b0006004c0068301147e084c7e2839d06722ba2009c33914d9003e001800f001600240039441003e004c06080508027007c001800d0012001c0058011001e1b142fb8017003a1f0c00982bb1c2639a4727959d063e191c07a8e6c803b004487d839d1c26383c06180c11c21005e0068003001e002436280070bee51040088e631cbe030c0608e6080270034004800728820044001800f0d8a17dc3f080131cc6397c33c80c30c8e03d47304013801a000c005801900120c0436280070bee28fc00880131c26005c73440138fc2003400480070016000c007801906021b142fb8a3f0cf2191c07a80131c1e030c7084013873a3f141098e4d063e399a006c009000e510400580110006003c36285f706160c045a68cd119aa333c6468cad0576563c19887b700ee1f8419c8679153e191c32480f519a5000e0088003001a002c00c800906021b1400385f7147e510418580131b4a324c6bc8dab002f0e7441c40138006002c008800d0032002418086c5000e17dc51f9441002606fc7b48a551072279a009c0030016004400680190012001ca2083010026337465a839d1f0a00741988c808027004c001800b0022003400c80090d8a001c2fb80210426387c1ce83311f0a00746a840138022000c006800b0032002418086c5000e17dc51f94410616386473982131eee3f1400980bb01c607aca33809d01ba10d47804003801e002c00486c5000e17dca20830b000600bc00b885f177e2de402b80b90662191c3248b650d9a2f0431b824b1dee03d4047862a803f002418583010d8a06b40004017800600bc005800906162dc40df800728822e5436285f7172e0c045a3888511020064007825f07c2005c10a801f1f0a0e7c1ca8023057e00940e486d71d361bd48a7808b1df5009607881110e563caa011c00906162dc400883311efa2d74054948b1f1a3b3413584a31d36447477d401f80120c040058b470d8a001c2fb8b970d6e51045ca88850032003c008825f07c20c2c00980bb01c607aca3380c501ba10041de8023073e007c75b911d1e19007e1cf82150d6e00bc0048301003e3b2c74586750116420c28b40238b1235fc87d86471b15007e1cf8395125a072437680f102221bdc3958f5523623baa00bc00b00120c2c5b8800728822e54007825f00320c0436285f7147e0f840088f7700463f1400980e303d60afc1cf8ead01ba018c3ed8f008007003c00580090d8a) (ReplayFast.packedGroup 2 0x486c500120c2c1808003009a0d240088005000207642a9919721ca0474947957d1292009c83b85032a160da42e280cf0baa0bcc3fb906d0d8e19c41fa862d0b0622248938c2b002900060048301009a0002002c0090602000c0268a3f2b024364872800480070024186800d0012001ca20800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36839 : (runProg 6 (evenMask 217) (s36839,get4 s36839 0) p36839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h42 h44 h46 h52 h54 h64 h74 h84 h90 h92 h94 h106 h108 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u92 (R u90 (R u74 Z1317 74) 90) 92)
  have u82 := (R u92 (R u90 (R u74 Z1328 74) 90) 92)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36839 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,Z7769,(R u1 Z5 1)⟩,⟨Z868,Z4826,Z868,Z868⟩,⟨(R Z1866 u108 108),Z5235,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2713,Z5725,Z2713,Z2713⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4145 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1127 u82 82) u94 94),Z4926,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u71 Z2013 71),Z5428,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2907,Z5869,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z431 65),Z4425,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5027,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R (R Z2239 u108 108) u123 123),Z5521,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3385,(R (R Z6967 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u74 Z691 74),Z4698,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R u65 Z1692 65),(R Z5127 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2504 u128 128),Z5619,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3707,(R (R Z7457 u44 44) u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3990,(R Z7817 u52 52),(R u65 Z28 65)⟩,⟨Z961,Z4845,Z961,Z961⟩,⟨Z1914,Z5254,Z1914,Z1914⟩,⟨Z2758,Z5745,Z2758,Z2758⟩⟩,⟨⟨Z297,Z4202,Z297,Z297⟩,⟨(R u71 Z1167 71),Z4960,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2048,Z5449,Z2048,Z2048⟩,⟨(R u57 Z2941 57),(R Z6795 u82 82),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z518,Z4460,Z518,Z518⟩,⟨Z1464,Z5049,Z1464,Z1464⟩,⟨Z2334,Z5540,Z2334,Z2334⟩,⟨Z3488,(R (R (R Z7032 u44 44) u52 52) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z742 71),Z4748,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1735,(R Z5158 u84 84),Z1735,Z1735⟩,⟨(R u121 Z2551 121),Z5638,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3741,(R (R (R Z7518 u44 44) u82 82) u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4062,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1046,Z4883,Z1046,Z1046⟩,⟨Z1952,Z5282,Z1952,Z1952⟩,⟨(R u126 Z2816 126),Z5808,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4248,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1203,Z4979,Z1203,Z1203⟩,⟨Z2074,Z5477,Z2074,Z2074⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z6859 u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4524,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨Z1554,(R Z5088 u84 84),Z1554,Z1554⟩,⟨Z2402,Z5568,Z2402,Z2402⟩,⟨Z3545,(R Z7246 u52 52),Z3545,Z3545⟩⟩,⟨⟨Z778,Z4770,Z778,Z778⟩,⟨Z1773,(R Z5179 u84 84),Z1773,Z1773⟩,⟨Z2625,Z5660,Z2625,Z2625⟩,⟨Z3784,Z7587,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z163,Z4102,Z163,Z163⟩,⟨Z1077,(R Z4907 u84 84),Z1077,Z1077⟩,⟨Z1974,Z5301,Z1974,Z1974⟩,⟨Z2857,Z5839,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z364 71),Z4358,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),Z4999,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),Z5499,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3326,Z6905,Z3326,Z3326⟩⟩,⟨⟨Z635,Z4610,Z635,Z635⟩,⟨Z1600,(R Z5107 u84 84),Z1600,Z1600⟩,⟨(R u127 Z2443 127),Z5591,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3632,(R (R Z7349 u44 44) u108 108),Z3632,Z3632⟩⟩,⟨⟨Z804,Z4806,Z804,Z804⟩,⟨Z1818,Z5216,Z1818,Z1818⟩,⟨Z2658,Z5691,Z2658,Z2658⟩,⟨Z3827,(R (R Z7674 u44 44) u108 108),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R (R Z7787 u44 44) u108 108),(R u1 Z15 1)⟩,⟨(R Z885 u26 26),Z4831,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1870 u108 108),Z5240,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2717 u84 84),Z5729,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨Z269,(R Z4158 u84 84),Z269,Z269⟩,⟨(R u7 Z1135 7),Z4931,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),Z5434,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2914,Z6720,Z2914,Z2914⟩⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4436,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z5034,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨Z2308,Z5526,Z2308,Z2308⟩,⟨Z3425,(R Z6980 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z707 7),Z4714,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R Z5134 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z5623,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3713,(R (R Z7470 u44 44) u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4006,(R (R (R Z7828 u44 44) u52 52) u108 108),(R u65 Z32 65)⟩,⟨(R Z968 u84 84),Z4853,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1922,Z5260,Z1922,Z1922⟩,⟨(R Z2767 u125 125),Z5790,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4218,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z4964,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,Z5455,Z2058,Z2058⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6806,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z535,Z4478,Z535,Z535⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z5059 u84 84),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R Z2344 u125 125),Z5554,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3500,(R Z7186 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z749 71),(R Z4755 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1750,(R Z5162 u84 84),Z1750,Z1750⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5643,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3759,(R (R Z7544 u52 52) u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4074,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1056,Z4887,Z1056,Z1056⟩,⟨Z1956,Z5287,Z1956,Z1956⟩,⟨Z2826,Z5814,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z336 7),Z4322,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1212,Z4985,Z1212,Z1212⟩,⟨Z2078,Z5484,Z2078,Z2078⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z6870 u44 44) u108 108),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u74 Z583 74),Z4535,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1580,(R Z5093 u84 84),Z1580,Z1580⟩,⟨(R Z2424 u63 63),Z5573,(R Z2424 u63 63),(R Z2424 u63 63)⟩,⟨Z3572,Z7266,Z3572,Z3572⟩⟩,⟨⟨Z783,Z4775,Z783,Z783⟩,⟨Z1788,(R Z5184 u84 84),Z1788,Z1788⟩,⟨(R Z2634 u52 52),Z5674,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3792,(R (R Z7619 u44 44) u108 108),Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z189,Z4110,Z189,Z189⟩,⟨Z1082,(R Z4912 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z5307,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2865 127),Z5844,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4392,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,Z5005,Z1358,Z1358⟩,⟨(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58),Z5504,(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58),(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58)⟩,⟨Z3339,Z6912,Z3339,Z3339⟩⟩,⟨⟨Z649,Z4631,Z649,Z649⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5111 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2454,Z5595,Z2454,Z2454⟩,⟨Z3649,(R (R Z7379 u44 44) u108 108),Z3649,Z3649⟩⟩,⟨⟨Z808,Z4811,Z808,Z808⟩,⟨Z1831,Z5220,Z1831,Z1831⟩,⟨(R Z2664 u123 123),Z5696,(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3831,(R (R Z7708 u44 44) u108 108),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3939,(R (R Z7804 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z922,Z4835,Z922,Z922⟩,⟨Z1885,Z5244,Z1885,Z1885⟩,⟨(R (R Z2740 u54 54) u61 61),Z5734,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z288,(R Z4174 u84 84),Z288,Z288⟩,⟨(R u7 Z1143 7),Z4935,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,Z5439,Z2030,Z2030⟩,⟨Z2923,(R Z6762 u52 52),Z2923,Z2923⟩⟩,⟨⟨Z496,Z4446,Z496,Z496⟩,⟨(R u92 (R Z1445 u84 84) 92),Z5039,(R u92 (R Z1445 u84 84) 92),(R u92 (R Z1445 u84 84) 92)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5530,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3433,Z7003,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z716 7),Z4737,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,(R Z5140 u84 84),Z1706,Z1706⟩,⟨(R u121 Z2535 121),Z5628,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3719,(R (R (R Z7484 u44 44) u52 52) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4024,(R (R (R Z7844 u44 44) u52 52) u108 108),(R u1 Z38 1)⟩,⟨Z982,Z4857,Z982,Z982⟩,⟨Z1928,Z5264,Z1928,Z1928⟩,⟨(R u126 Z2800 126),Z5794,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4226,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1193,Z4970,Z1193,Z1193⟩,⟨Z2064,Z5459,Z2064,Z2064⟩,⟨(R u57 Z3021 57),Z6818,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z543,Z4492,Z543,Z543⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5064 u84 84),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2377 126),Z5559,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3509,(R Z7204 u82 82),Z3509,Z3509⟩⟩,⟨⟨Z759,(R Z4760 u84 84),Z759,Z759⟩,⟨(R Z1759 u106 106),(R Z5168 u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2589,Z5648,Z2589,Z2589⟩,⟨Z3763,(R (R Z7559 u52 52) u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4080,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1064,Z4892,Z1064,Z1064⟩,⟨Z1963,Z5292,Z1963,Z1963⟩,⟨Z2848,Z5821,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z340 7),Z4342,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,Z4989,Z1224,Z1224⟩,⟨Z2082,Z5489,Z2082,Z2082⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R Z6878 u44 44) u108 108),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z609,Z4547,Z609,Z609⟩,⟨(R u127 Z1586 127),(R Z5097 u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2431,Z5578,Z2431,Z2431⟩,⟨Z3595,Z7278,Z3595,Z3595⟩⟩,⟨⟨Z794,Z4779,Z794,Z794⟩,⟨Z1797,(R Z5190 u84 84),Z1797,Z1797⟩,⟨Z2642,Z5680,Z2642,Z2642⟩,⟨Z3806,(R (R Z7627 u44 44) u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z194,(R Z4124 u84 84),Z194,Z194⟩,⟨(R u30 Z1093 30),(R Z4916 u84 84),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u7 Z1992 7),Z5419,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2874,Z5850,Z2874,Z2874⟩⟩,⟨⟨Z387,Z4399,Z387,Z387⟩,⟨(R Z1365 u28 28),Z5009,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2207,Z5512,Z2207,Z2207⟩,⟨Z3355,Z6923,Z3355,Z3355⟩⟩,⟨⟨Z654,Z4654,Z654,Z654⟩,⟨(R u92 Z1649 92),(R Z5116 u84 84),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5601,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3658,(R (R (R Z7407 u44 44) u82 82) u108 108),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z814 1),Z4817,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1845,Z5226,Z1845,Z1845⟩,⟨Z2695,Z5702,Z2695,Z2695⟩,⟨Z3839,(R (R Z7719 u44 44) u108 108),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3974,(R (R Z7812 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z940,Z4841,Z940,Z940⟩,⟨Z1902,Z5250,Z1902,Z1902⟩,⟨Z2748,Z5740,Z2748,Z2748⟩⟩,⟨⟨Z293,Z4194,Z293,Z293⟩,⟨(R u71 Z1158 71),Z4955,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,Z5445,Z2041,Z2041⟩,⟨(R Z2929 u128 128),Z6782,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z509,Z4454,Z509,Z509⟩,⟨(R u30 Z1453 30),Z5044,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2323,Z5536,Z2323,Z2323⟩,⟨Z3446,(R Z7014 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z733 71),Z4744,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1724,(R Z5144 u84 84),Z1724,Z1724⟩,⟨(R u121 Z2544 121),Z5633,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3735,(R (R (R Z7497 u44 44) u82 82) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4038,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z4874,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5278,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2809 126),Z5803,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4235,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1198,Z4974,Z1198,Z1198⟩,⟨Z2070,Z5473,Z2070,Z2070⟩,⟨(R u57 Z3034 57),Z6836,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z551,Z4502,Z551,Z551⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5068 u84 84),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2390 126),Z5563,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3519,(R (R Z7223 u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z774,(R Z4764 u84 84),Z774,Z774⟩,⟨(R Z1763 u106 106),(R Z5174 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2610 u82 82) u122 122),Z5656,(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3778,(R (R Z7564 u52 52) u82 82),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z141,Z4097,Z141,Z141⟩,⟨Z1073,Z4899,Z1073,Z1073⟩,⟨Z1969,Z5296,Z1969,Z1969⟩,⟨(R u127 Z2853 127),Z5830,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4353,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1231 u84 84),Z4995,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5494,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z3318,(R Z6883 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z628,Z4598,Z628,Z628⟩,⟨(R u127 Z1594 127),(R Z5102 u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2437 127),Z5584,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3613,(R (R (R Z7288 u44 44) u52 52) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z799,Z4799,Z799,Z799⟩,⟨Z1814,Z5211,Z1814,Z1814⟩,⟨Z2649,Z5685,Z2649,Z2649⟩,⟨Z3823,(R Z7641 u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4138 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,Z4922,Z1118,Z1118⟩,⟨(R u7 Z1997 7),Z5424,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z5858,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4414,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u92 Z1375 92),Z5023,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2226,Z5516,Z2226,Z2226⟩,⟨Z3375,Z6934,Z3375,Z3375⟩⟩,⟨⟨Z682,Z4666,Z682,Z682⟩,⟨(R u1 Z1668 1),(R Z5121 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2489,Z5605,Z2489,Z2489⟩,⟨Z3672,(R Z7421 u52 52),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z853 65),Z4821,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1856,Z5230,Z1856,Z1856⟩,⟨Z2703,Z5719,Z2703,Z2703⟩,⟨Z3858,(R (R Z7727 u44 44) u108 108),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R (R Z7772 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z876,Z4827,Z876,Z876⟩,⟨Z1867,Z5236,Z1867,Z1867⟩,⟨(R Z2714 u84 84),Z5726,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z247,(R Z4146 u84 84),Z247,Z247⟩,⟨(R (R Z1128 u82 82) u94 94),Z4928,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u71 Z2016 71),Z5429,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2908,Z6716,Z2908,Z2908⟩⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4426,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,⟨(R u92 Z1426 92),Z5030,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R (R Z2240 u108 108) u123 123),Z5523,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3388,(R Z6969 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u74 Z696 74),Z4699,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u65 Z1694 65),(R Z5129 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2505 u108 108) u128 128),Z5620,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3708,Z7463,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3994,(R (R Z7819 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),Z4846,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1919,Z5255,Z1919,Z1919⟩,⟨Z2761,Z5748,Z2761,Z2761⟩⟩,⟨⟨Z298,Z4204,Z298,Z298⟩,⟨(R u71 Z1169 71),Z4961,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2050,Z5450,Z2050,Z2050⟩,⟨(R u57 Z2945 57),(R Z6798 u82 82),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z519,Z4462,Z519,Z519⟩,⟨(R Z1473 u61 61),Z5052,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2336,Z5551,Z2336,Z2336⟩,⟨Z3489,(R (R Z7033 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z745 71),Z4749,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1739,(R Z5159 u84 84),Z1739,Z1739⟩,⟨Z2556,Z5639,Z2556,Z2556⟩,⟨Z3756,(R (R Z7520 u52 52) u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1051,Z4884,Z1051,Z1051⟩,⟨Z1953,Z5283,Z1953,Z1953⟩,⟨(R u126 Z2818 126),Z5809,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4314,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1205,Z4980,Z1205,Z1205⟩,⟨Z2075,Z5478,Z2075,Z2075⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6861 u52 52),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u74 Z573 74),Z4526,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1558,(R Z5089 u84 84),Z1558,Z1558⟩,⟨Z2403,Z5569,Z2403,Z2403⟩,⟨Z3546,Z7247,Z3546,Z3546⟩⟩,⟨⟨Z779,Z4771,Z779,Z779⟩,⟨Z1779,(R Z5180 u84 84),Z1779,Z1779⟩,⟨Z2629,Z5661,Z2629,Z2629⟩,⟨Z3786,Z7605,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z164,Z4103,Z164,Z164⟩,⟨(R u30 Z1078 30),(R Z4908 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1975,Z5303,Z1975,Z1975⟩,⟨(R u127 Z2859 127),Z5840,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4360,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1250 57),Z5000,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2126 121),Z5500,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3327,Z6906,Z3327,Z3327⟩⟩,⟨⟨Z644,Z4612,Z644,Z644⟩,⟨Z1606,(R Z5108 u84 84),Z1606,Z1606⟩,⟨(R u127 Z2444 127),Z5592,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3642,(R Z7351 u52 52),Z3642,Z3642⟩⟩,⟨⟨Z805,Z4807,Z805,Z805⟩,⟨Z1819,Z5217,Z1819,Z1819⟩,⟨(R Z2660 u123 123),Z5693,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3828,(R (R Z7678 u44 44) u108 108),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R (R (R Z7792 u44 44) u52 52) u108 108),(R u1 Z17 1)⟩,⟨Z887,Z4832,Z887,Z887⟩,⟨Z1871,Z5241,Z1871,Z1871⟩,⟨(R Z2718 u84 84),Z5730,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨Z270,(R Z4162 u84 84),Z270,Z270⟩,⟨(R u7 Z1137 7),Z4932,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),Z5435,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2916,(R (R Z6727 u44 44) u108 108),Z2916,Z2916⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4438,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5036,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2310,Z5527,Z2310,Z2310⟩,⟨Z3427,Z6985,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z710 7),Z4722,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R Z5135 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),Z5625,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3715,(R (R Z7475 u44 44) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4014,(R (R Z7829 u44 44) u108 108),(R u65 Z33 65)⟩,⟨Z971,Z4854,Z971,Z971⟩,⟨Z1923,Z5261,Z1923,Z1923⟩,⟨(R Z2769 u125 125),Z5791,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4220,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z4966,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2059,Z5456,Z2059,Z2059⟩,⟨(R u121 Z2961 121),Z6811,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z538,Z4482,Z538,Z538⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5060 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2345 u125 125),Z5555,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3501,(R (R Z7198 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z751 71),(R Z4756 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1751,(R Z5163 u84 84),Z1751,Z1751⟩,⟨(R (R Z2585 u54 54) u58 58),Z5644,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3760,(R (R (R Z7548 u44 44) u82 82) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4075,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1058,Z4889,Z1058,Z1058⟩,⟨Z1957,Z5288,Z1957,Z1957⟩,⟨Z2829,Z5817,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z337 7),Z4326,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1217,Z4986,Z1217,Z1217⟩,⟨Z2079,Z5485,Z2079,Z2079⟩,⟨(R u127 Z3257 127),(R (R Z6874 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u92 (R u74 Z584 74) 92),Z4542,(R u92 (R u74 Z584 74) 92),(R u92 (R u74 Z584 74) 92)⟩,⟨Z1581,(R Z5094 u84 84),Z1581,Z1581⟩,⟨Z2428,Z5574,Z2428,Z2428⟩,⟨Z3574,Z7267,Z3574,Z3574⟩⟩,⟨⟨Z787,Z4776,Z787,Z787⟩,⟨Z1792,(R Z5185 u84 84),Z1792,Z1792⟩,⟨(R Z2635 u52 52),Z5675,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3801,(R Z7621 u52 52),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4112,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u30 Z1084 30),(R Z4913 u84 84),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u7 Z1986 7),Z5308,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2866 127),Z5845,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4394,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1362 u28 28),Z5006,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R (R u42 (R Z2159 u10 10) 42) u44 44) u46 46) u58 58),Z5506,(R (R (R (R u42 (R Z2159 u10 10) 42) u44 44) u46 46) u58 58),(R (R (R (R u42 (R Z2159 u10 10) 42) u44 44) u46 46) u58 58)⟩,⟨Z3351,(R (R Z6913 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z650,Z4638,Z650,Z650⟩,⟨(R u92 Z1637 92),(R Z5112 u84 84),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2463,Z5596,Z2463,Z2463⟩,⟨Z3651,(R (R (R Z7393 u44 44) u52 52) u108 108),Z3651,Z3651⟩⟩,⟨⟨Z809,Z4813,Z809,Z809⟩,⟨(R (R Z1839 u44 44) u52 52),Z5222,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2665 u123 123),Z5698,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3833,(R Z7710 u52 52),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3947,(R Z7806 u52 52),(R u65 Z21 65)⟩,⟨Z926,Z4836,Z926,Z926⟩,⟨Z1893,Z5245,Z1893,Z1893⟩,⟨(R (R Z2741 u54 54) u61 61),Z5735,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z289,(R Z4178 u84 84),Z289,Z289⟩,⟨(R u7 Z1145 7),Z4952,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2035,Z5440,Z2035,Z2035⟩,⟨(R Z2925 u128 128),(R (R Z6775 u44 44) u108 108),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z499,Z4448,Z499,Z499⟩,⟨Z1447,Z5040,Z1447,Z1447⟩,⟨(R (R Z2320 u46 46) u61 61),Z5533,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3434,(R (R Z7005 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z719 7),Z4738,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R Z5141 u84 84),Z1712,Z1712⟩,⟨(R u121 Z2538 121),Z5629,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3721,(R (R Z7485 u44 44) u108 108),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4026,(R (R (R Z7849 u44 44) u52 52) u108 108),(R u1 Z39 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z4869,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1931,Z5265,Z1931,Z1931⟩,⟨(R u126 Z2803 126),Z5796,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4228,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1194,Z4971,Z1194,Z1194⟩,⟨Z2067,Z5460,Z2067,Z2067⟩,⟨(R u57 Z3022 57),(R (R Z6825 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z544,Z4494,Z544,Z544⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5065 u84 84),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2382 126),Z5560,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3510,(R (R (R Z7211 u44 44) u82 82) u108 108),Z3510,Z3510⟩⟩,⟨⟨Z765,(R Z4761 u84 84),Z765,Z765⟩,⟨(R Z1760 u106 106),(R Z5169 u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2598,Z5650,Z2598,Z2598⟩,⟨Z3764,(R (R (R Z7561 u44 44) u82 82) u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4086,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1067,Z4894,Z1067,Z1067⟩,⟨Z1965,Z5293,Z1965,Z1965⟩,⟨(R Z2850 u63 63),Z5823,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z341 7),Z4346,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1228,Z4991,Z1228,Z1228⟩,⟨Z2083,Z5490,Z2083,Z2083⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R (R Z6879 u44 44) u52 52) u108 108),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z615,Z4548,Z615,Z615⟩,⟨(R u127 Z1588 127),(R Z5098 u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2433 127),Z5579,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3596,(R (R Z7279 u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z796,Z4780,Z796,Z796⟩,⟨Z1799,Z5208,Z1799,Z1799⟩,⟨Z2643,Z5681,Z2643,Z2643⟩,⟨Z3808,(R (R (R Z7628 u44 44) u52 52) u108 108),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4130 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z4917 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z5420,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2878,Z5854,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z398 1),Z4403,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1366 u28 28),Z5010,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2210 u44 44),Z5513,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3357,Z6925,Z3357,Z3357⟩⟩,⟨⟨(R u30 Z655 30),Z4655,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5118 u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5602,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3663,(R (R Z7409 u52 52) u82 82),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z817 1),Z4818,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1847,Z5227,Z1847,Z1847⟩,⟨Z2697,Z5703,Z2697,Z2697⟩,⟨Z3840,(R Z7721 u52 52),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3978 u84 84),(R (R (R Z7813 u44 44) u52 52) u108 108),(R u65 Z25 65)⟩,⟨Z941,Z4842,Z941,Z941⟩,⟨Z1903,Z5251,Z1903,Z1903⟩,⟨Z2749,Z5741,Z2749,Z2749⟩⟩,⟨⟨Z294,Z4196,Z294,Z294⟩,⟨(R u71 Z1161 71),Z4957,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2042,Z5446,Z2042,Z2042⟩,⟨(R Z2930 u128 128),(R (R Z6789 u44 44) u108 108),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z512,Z4455,Z512,Z512⟩,⟨(R u30 Z1455 30),Z5045,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2325,Z5537,Z2325,Z2325⟩,⟨Z3469,(R (R Z7018 u44 44) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z736 71),Z4745,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u42 Z1726 42),(R Z5145 u84 84),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u121 Z2547 121),Z5634,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3737,(R (R Z7499 u52 52) u82 82),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4042,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z4876,Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),Z5279,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2812 126),Z5804,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4238,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1200,Z4975,Z1200,Z1200⟩,⟨Z2071,Z5474,Z2071,Z2071⟩,⟨Z3071,(R Z6837 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R (R Z568 u10 10) u44 44),Z4504,(R (R Z568 u10 10) u44 44),(R (R Z568 u10 10) u44 44)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5069 u84 84),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u126 Z2394 126),Z5564,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3521,Z7227,Z3521,Z3521⟩⟩,⟨⟨Z775,(R Z4765 u84 84),Z775,Z775⟩,⟨(R Z1764 u106 106),(R Z5175 u84 84),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2611 u82 82) u122 122),Z5657,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3780,Z7581,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z159,Z4098,Z159,Z159⟩,⟨Z1074,Z4901,Z1074,Z1074⟩,⟨Z1971,Z5298,Z1971,Z1971⟩,⟨Z2854,Z5833,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z361 71),Z4354,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1232,Z4996,Z1232,Z1232⟩,⟨(R u57 Z2095 57),Z5495,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,Z6901,Z3319,Z3319⟩⟩,⟨⟨Z629,Z4602,Z629,Z629⟩,⟨(R u127 Z1595 127),(R Z5103 u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2439 127),Z5587,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3615,(R (R Z7303 u44 44) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z800,Z4801,Z800,Z800⟩,⟨Z1815,Z5213,Z1815,Z1815⟩,⟨Z2651,Z5687,Z2651,Z2651⟩,⟨Z3824,(R (R Z7663 u44 44) u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4142 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1123 u82 82) u94 94),Z4923,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u71 Z2007 71),Z5425,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z5860,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4416,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R Z1393 u89 89) u123 123),Z5024,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z2228,Z5517,Z2228,Z2228⟩,⟨Z3378,(R (R Z6942 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u74 Z683 74),Z4675,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u1 Z1672 1),(R Z5123 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2495,Z5606,Z2495,Z2495⟩,⟨Z3675,(R (R Z7430 u44 44) u108 108),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z856 65),Z4822,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1860,Z5231,Z1860,Z1860⟩,⟨Z2704,Z5720,Z2704,Z2704⟩,⟨Z3859,(R (R (R Z7728 u44 44) u52 52) u108 108),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R Z7774 u52 52),(R u1 Z7 1)⟩,⟨Z877,Z4829,Z877,Z877⟩,⟨(R Z1868 u108 108),Z5238,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2715 u84 84),Z5727,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨Z267,(R Z4147 u84 84),Z267,Z267⟩,⟨Z1129,Z4929,Z1129,Z1129⟩,⟨(R u71 Z2018 71),Z5431,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2910,(R Z6717 u82 82),Z2910,Z2910⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4427,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u92 Z1427 92),Z5031,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2241 u123 123),Z5524,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3390,Z6976,Z3390,Z3390⟩⟩,⟨⟨(R Z702 u94 94),Z4702,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1695 65),(R Z5132 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2506 u108 108) u128 128),Z5621,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3710,(R (R Z7464 u44 44) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3998,(R (R Z7823 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),Z4847,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1920,Z5256,Z1920,Z1920⟩,⟨Z2764,Z5750,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z317 7),Z4206,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),Z4962,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2052,Z5451,Z2052,Z2052⟩,⟨(R u57 Z2946 57),(R (R (R Z6802 u44 44) u82 82) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z523,Z4464,Z523,Z523⟩,⟨Z1487,Z5054,Z1487,Z1487⟩,⟨Z2339,Z5552,Z2339,Z2339⟩,⟨Z3491,Z7182,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z746 71),(R Z4751 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,(R Z5160 u84 84),Z1741,Z1741⟩,⟨Z2560,Z5640,Z2560,Z2560⟩,⟨Z3757,(R (R (R Z7535 u44 44) u82 82) u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4068,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1053,Z4885,Z1053,Z1053⟩,⟨Z1954,Z5285,Z1954,Z1954⟩,⟨Z2821,Z5811,Z2821,Z2821⟩⟩,⟨⟨Z334,Z4316,Z334,Z334⟩,⟨Z1207,Z4982,Z1207,Z1207⟩,⟨Z2076,Z5479,Z2076,Z2076⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R Z6865 u44 44) u108 108),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u92 (R u74 Z575 74) 92),Z4530,(R u92 (R u74 Z575 74) 92),(R u92 (R u74 Z575 74) 92)⟩,⟨Z1559,(R Z5090 u84 84),Z1559,Z1559⟩,⟨Z2405,Z5570,Z2405,Z2405⟩,⟨Z3547,(R (R Z7261 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨Z780,Z4772,Z780,Z780⟩,⟨Z1782,(R Z5181 u84 84),Z1782,Z1782⟩,⟨Z2630,Z5672,Z2630,Z2630⟩,⟨Z3787,(R (R Z7608 u44 44) u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z185,Z4107,Z185,Z185⟩,⟨Z1079,(R Z4909 u84 84),Z1079,Z1079⟩,⟨Z1976,Z5304,Z1976,Z1976⟩,⟨(R u127 Z2860 127),Z5841,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4362,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,Z5003,Z1341,Z1341⟩,⟨(R u121 Z2128 121),Z5501,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3335,Z6909,Z3335,Z3335⟩⟩,⟨⟨Z646,Z4614,Z646,Z646⟩,⟨Z1614,(R Z5109 u84 84),Z1614,Z1614⟩,⟨(R u127 Z2446 127),Z5593,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3644,Z7370,Z3644,Z3644⟩⟩,⟨⟨Z806,Z4809,Z806,Z806⟩,⟨Z1822,Z5218,Z1822,Z1822⟩,⟨(R Z2661 u123 123),Z5694,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3829,(R (R (R Z7683 u44 44) u52 52) u108 108),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R (R Z7799 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R Z888 u26 26),Z4833,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1873,Z5242,Z1873,Z1873⟩,⟨Z2719,Z5732,Z2719,Z2719⟩⟩,⟨⟨Z285,(R Z4166 u84 84),Z285,Z285⟩,⟨(R u7 Z1139 7),Z4933,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z5436,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2917,Z6751,Z2917,Z2917⟩⟩,⟨⟨(R (R u74 Z488 74) u106 106),Z4440,(R (R u74 Z488 74) u106 106),(R (R u74 Z488 74) u106 106)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z5037,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5528,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3428,(R (R Z6988 u44 44) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z713 7),(R Z4733 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),(R Z5136 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2515 57),Z5626,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3716,(R (R Z7479 u44 44) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4018,(R (R (R Z7838 u44 44) u52 52) u108 108),(R u65 Z34 65)⟩,⟨Z973,Z4855,Z973,Z973⟩,⟨Z1924,Z5262,Z1924,Z1924⟩,⟨(R Z2770 u125 125),Z5792,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4222,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z4967,Z1182,Z1182⟩,⟨Z2061,Z5457,Z2061,Z2061⟩,⟨(R (R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123) u125 125),(R (R Z6814 u44 44) u108 108),(R (R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123) u125 125),(R (R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z540,Z4486,Z540,Z540⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z5061 u84 84),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R Z2346 u125 125),Z5556,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3505,(R Z7202 u82 82),Z3505,Z3505⟩⟩,⟨⟨Z754,(R Z4757 u84 84),Z754,Z754⟩,⟨Z1754,(R Z5165 u84 84),Z1754,Z1754⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5645,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3761,(R (R (R Z7553 u44 44) u82 82) u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4078,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1060,Z4890,Z1060,Z1060⟩,⟨Z1961,Z5289,Z1961,Z1961⟩,⟨Z2832,Z5818,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z338 7),Z4334,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,Z4987,Z1222,Z1222⟩,⟨Z2080,Z5486,Z2080,Z2080⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z6875,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u92 (R u74 Z586 74) 92),Z4545,(R u92 (R u74 Z586 74) 92),(R u92 (R u74 Z586 74) 92)⟩,⟨Z1582,(R Z5095 u84 84),Z1582,Z1582⟩,⟨Z2429,Z5575,Z2429,Z2429⟩,⟨Z3575,(R (R Z7268 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z788,Z4777,Z788,Z788⟩,⟨Z1794,(R Z5187 u84 84),Z1794,Z1794⟩,⟨(R Z2637 u52 52),Z5676,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3803,(R (R Z7623 u44 44) u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4114,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u30 Z1087 30),(R Z4914 u84 84),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1987 7),Z5310,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2868 127),Z5847,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4396,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1363 u28 28),Z5007,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R (R u42 (R Z2162 u10 10) 42) u44 44) u46 46) u58 58),Z5509,(R (R (R (R u42 (R Z2162 u10 10) 42) u44 44) u46 46) u58 58),(R (R (R (R u42 (R Z2162 u10 10) 42) u44 44) u46 46) u58 58)⟩,⟨Z3352,(R Z6915 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z651,Z4642,Z651,Z651⟩,⟨(R u92 Z1638 92),(R Z5113 u84 84),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5599,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3653,(R Z7398 u82 82),Z3653,Z3653⟩⟩,⟨⟨Z810,Z4814,Z810,Z810⟩,⟨(R (R Z1843 u44 44) u52 52),Z5223,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2693,Z5699,Z2693,Z2693⟩,⟨Z3835,(R (R Z7714 u44 44) u108 108),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3955,(R (R Z7808 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z932,Z4838,Z932,Z932⟩,⟨Z1899,Z5247,Z1899,Z1899⟩,⟨(R (R Z2743 u54 54) u61 61),Z5736,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z291,(R Z4180 u84 84),Z291,Z291⟩,⟨(R u7 Z1146 7),Z4953,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2036,Z5441,Z2036,Z2036⟩,⟨(R Z2926 u128 128),(R Z6779 u82 82),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z500,Z4450,Z500,Z500⟩,⟨(R u30 Z1449 30),Z5042,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R Z2321 u61 61),Z5534,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3437,Z7010,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z722 7),Z4739,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u42 Z1720 42),(R Z5142 u84 84),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u121 Z2541 121),Z5630,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3722,(R Z7494 u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4030,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z4870,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1937,Z5266,Z1937,Z1937⟩,⟨(R u126 Z2806 126),Z5800,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4230,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1195,Z4972,Z1195,Z1195⟩,⟨Z2068,Z5461,Z2068,Z2068⟩,⟨(R u57 Z3032 57),Z6834,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z545,Z4495,Z545,Z545⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5066 u84 84),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2384 126),Z5561,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3512,Z7215,Z3512,Z3512⟩⟩,⟨⟨Z770,(R Z4762 u84 84),Z770,Z770⟩,⟨Z1761,(R Z5170 u84 84),Z1761,Z1761⟩,⟨(R Z2607 u122 122),Z5654,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3775,(R (R (R (R Z7562 u44 44) u52 52) u82 82) u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4090,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,Z4895,Z1070,Z1070⟩,⟨Z1966,Z5294,Z1966,Z1966⟩,⟨(R Z2851 u63 63),Z5825,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z342 7),Z4350,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),Z4993,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5491,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R Z6880 u44 44) u108 108),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z618,Z4590,Z618,Z618⟩,⟨(R u127 Z1589 127),(R Z5099 u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2434,Z5581,Z2434,Z2434⟩,⟨Z3599,(R (R Z7283 u44 44) u108 108),Z3599,Z3599⟩⟩,⟨⟨Z797,Z4781,Z797,Z797⟩,⟨Z1805,Z5209,Z1805,Z1805⟩,⟨Z2645,Z5682,Z2645,Z2645⟩,⟨Z3818,(R Z7630 u52 52),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4134 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1106,(R Z4918 u84 84),Z1106,Z1106⟩,⟨(R u7 Z1995 7),Z5422,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2888,Z5855,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z402 1),Z4410,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u92 Z1372 92),Z5021,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R Z2212 u44 44),Z5514,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3372,Z6926,Z3372,Z3372⟩⟩,⟨⟨(R u74 Z679 74),Z4658,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u1 Z1663 1),(R Z5119 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,Z5603,Z2482,Z2482⟩,⟨Z3666,Z7412,Z3666,Z3666⟩⟩,⟨⟨(R u1 Z823 1),Z4819,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1850,Z5228,Z1850,Z1850⟩,⟨Z2698,Z5705,Z2698,Z2698⟩,⟨Z3841,(R (R Z7723 u44 44) u108 108),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3980 u84 84),(R (R Z7814 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z943,Z4843,Z943,Z943⟩,⟨Z1905,Z5252,Z1905,Z1905⟩,⟨Z2755,Z5743,Z2755,Z2755⟩⟩,⟨⟨Z295,Z4197,Z295,Z295⟩,⟨(R u71 Z1163 71),Z4958,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2044,Z5447,Z2044,Z2044⟩,⟨(R u57 Z2939 57),(R Z6791 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z514,Z4456,Z514,Z514⟩,⟨Z1459,Z5047,Z1459,Z1459⟩,⟨Z2330,Z5538,Z2330,Z2330⟩,⟨Z3471,(R (R Z7023 u44 44) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z739 71),Z4746,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u42 Z1729 42),(R Z5146 u84 84),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u121 Z2548 121),Z5635,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3738,(R (R (R Z7508 u44 44) u82 82) u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4050 u84 84),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1032,Z4878,Z1032,Z1032⟩,⟨(R (R Z1950 u46 46) u54 54),Z5280,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2813 126),Z5805,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4242,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1201,Z4976,Z1201,Z1201⟩,⟨Z2072,Z5475,Z2072,Z2072⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6838,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4506,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R u30 (R Z1521 u26 26) 30),(R Z5070 u84 84),(R u30 (R Z1521 u26 26) 30),(R u30 (R Z1521 u26 26) 30)⟩,⟨(R Z2396 u106 106),Z5566,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3524,(R (R Z7234 u44 44) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z776,(R Z4766 u84 84),Z776,Z776⟩,⟨Z1765,(R Z5176 u84 84),Z1765,Z1765⟩,⟨(R (R Z2612 u82 82) u122 122),Z5658,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3782,(R (R Z7584 u44 44) u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z161,Z4099,Z161,Z161⟩,⟨Z1075,(R Z4904 u84 84),Z1075,Z1075⟩,⟨Z1972,Z5299,Z1972,Z1972⟩,⟨Z2855,Z5835,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z362 71),Z4355,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1233 u84 84),Z4997,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2121 121),Z5496,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3321,(R Z6903 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z631,Z4603,Z631,Z631⟩,⟨(R u127 Z1597 127),(R Z5104 u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2440,Z5589,Z2440,Z2440⟩,⟨Z3619,(R (R Z7328 u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z802,Z4802,Z802,Z802⟩,⟨Z1816,Z5214,Z1816,Z1816⟩,⟨Z2652,Z5688,Z2652,Z2652⟩,⟨Z3825,(R Z7665 u52 52),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4143 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1124 u82 82) u94 94),Z4924,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u71 Z2010 71),Z5426,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z5864,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4422,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5025,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R (R Z2236 u108 108) u123 123),Z5518,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3382,(R (R (R Z6955 u44 44) u82 82) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u74 Z685 74),Z4682,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u1 Z1675 1),(R Z5124 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2501 u108 108) u128 128),Z5617,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3677,(R (R Z7440 u44 44) u108 108),Z3677,Z3677⟩⟩,⟨⟨(R (R Z859 u82 82) u89 89),Z4823,(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨Z1863,Z5232,Z1863,Z1863⟩,⟨Z2706,Z5722,Z2706,Z2706⟩,⟨Z3860,(R (R Z7729 u44 44) u108 108),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R (R Z7778 u44 44) u108 108),(R u1 Z12 1)⟩,⟨Z880,Z4830,Z880,Z880⟩,⟨(R Z1869 u108 108),Z5239,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2716 u84 84),Z5728,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z268,(R Z4154 u84 84),Z268,Z268⟩,⟨(R u7 Z1132 7),Z4930,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z5432,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2911,Z6719,Z2911,Z2911⟩⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4434,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,⟨(R u92 Z1430 92),Z5032,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2295,Z5525,Z2295,Z2295⟩,⟨Z3422,(R (R Z6978 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z705,Z4710,Z705,Z705⟩,⟨(R u65 Z1698 65),(R Z5133 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z5622,Z2507,Z2507⟩,⟨Z3712,(R Z7466 u52 52),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4002,(R (R Z7827 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),Z4852,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1921,Z5259,Z1921,Z1921⟩,⟨(R Z2766 u125 125),Z5789,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4208,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),Z4963,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2057,Z5452,Z2057,Z2057⟩,⟨(R u57 Z2947 57),(R (R Z6804 u52 52) u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z529,Z4470,Z529,Z529⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z5058 u84 84),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R Z2342 u125 125),Z5553,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3498,(R (R Z7184 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z748 71),(R Z4754 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1744,(R Z5161 u84 84),Z1744,Z1744⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5641,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3758,(R (R (R Z7542 u44 44) u82 82) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z88,Z4073,Z88,Z88⟩,⟨Z1054,Z4886,Z1054,Z1054⟩,⟨Z1955,Z5286,Z1955,Z1955⟩,⟨Z2825,Z5812,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),Z4318,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1210,Z4983,Z1210,Z1210⟩,⟨Z2077,Z5482,Z2077,Z2077⟩,⟨(R u126 Z3207 126),(R Z6867 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u92 Z578 92),Z4534,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1564,(R Z5091 u84 84),Z1564,Z1564⟩,⟨Z2408,Z5572,Z2408,Z2408⟩,⟨Z3548,Z7265,Z3548,Z3548⟩⟩,⟨⟨Z782,Z4773,Z782,Z782⟩,⟨Z1787,(R Z5183 u84 84),Z1787,Z1787⟩,⟨Z2632,Z5673,Z2632,Z2632⟩,⟨Z3789,(R (R Z7614 u44 44) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4108,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u30 Z1081 30),(R Z4910 u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1981 7),Z5305,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2862 127),Z5843,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4388,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1355,Z5004,Z1355,Z1355⟩,⟨(R Z2131 u106 106),Z5503,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3337,Z6911,Z3337,Z3337⟩⟩,⟨⟨Z647,Z4622,Z647,Z647⟩,⟨(R u30 Z1620 30),(R Z5110 u84 84),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2449,Z5594,Z2449,Z2449⟩,⟨Z3645,(R Z7375 u52 52),Z3645,Z3645⟩⟩,⟨⟨Z807,Z4810,Z807,Z807⟩,⟨Z1825,Z5219,Z1825,Z1825⟩,⟨(R Z2663 u123 123),Z5695,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3830,(R (R Z7701 u44 44) u108 108),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3903 u84 84),(R Z7801 u52 52),(R u65 Z19 65)⟩,⟨Z917,Z4834,Z917,Z917⟩,⟨Z1879,Z5243,Z1879,Z1879⟩,⟨Z2735,Z5733,Z2735,Z2735⟩⟩,⟨⟨Z287,(R Z4170 u84 84),Z287,Z287⟩,⟨(R u7 Z1141 7),Z4934,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2024,Z5437,Z2024,Z2024⟩,⟨Z2920,(R (R Z6760 u44 44) u108 108),Z2920,Z2920⟩⟩,⟨⟨Z493,Z4442,Z493,Z493⟩,⟨(R u92 Z1439 92),Z5038,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5529,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3430,(R Z6990 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z714 7),Z4734,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R Z5139 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),Z5627,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3718,(R (R Z7483 u44 44) u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4022,(R (R Z7843 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z976,Z4856,Z976,Z976⟩,⟨Z1925,Z5263,Z1925,Z1925⟩,⟨(R Z2771 u125 125),Z5793,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4224,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1189,Z4968,Z1189,Z1189⟩,⟨Z2062,Z5458,Z2062,Z2062⟩,⟨(R u57 Z3020 57),(R Z6816 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z541,Z4490,Z541,Z541⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z5062 u84 84),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R Z2347 u125 125),Z5557,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3506,(R Z7203 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z758,(R Z4759 u84 84),Z758,Z758⟩,⟨Z1757,(R Z5166 u84 84),Z1757,Z1757⟩,⟨Z2587,Z5647,Z2587,Z2587⟩,⟨Z3762,(R (R (R Z7557 u44 44) u82 82) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4079,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1062,Z4891,Z1062,Z1062⟩,⟨Z1962,Z5290,Z1962,Z1962⟩,⟨Z2838,Z5820,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z339 7),Z4338,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1223,Z4988,Z1223,Z1223⟩,⟨Z2081,Z5488,Z2081,Z2081⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z6876 u52 52),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z599,Z4546,Z599,Z599⟩,⟨(R u127 Z1583 127),(R Z5096 u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2430 127),Z5577,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3579,(R (R Z7274 u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨Z791,Z4778,Z791,Z791⟩,⟨Z1796,(R Z5188 u84 84),Z1796,Z1796⟩,⟨Z2640,Z5678,Z2640,Z2640⟩,⟨Z3805,(R Z7625 u52 52),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4122 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1088,(R Z4915 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z5418,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2869 127),Z5848,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z386,Z4397,Z386,Z386⟩,⟨(R Z1364 u28 28),Z5008,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2189,Z5510,Z2189,Z2189⟩,⟨Z3353,Z6919,Z3353,Z3353⟩⟩,⟨⟨Z652,Z4650,Z652,Z652⟩,⟨Z1640,(R Z5115 u84 84),Z1640,Z1640⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5600,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3656,(R Z7400 u82 82),Z3656,Z3656⟩⟩,⟨⟨Z811,Z4815,Z811,Z811⟩,⟨(R (R Z1844 u44 44) u52 52),Z5224,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2694,Z5700,Z2694,Z2694⟩,⟨Z3837,Z7718,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3967,(R Z7810 u52 52),(R u65 Z23 65)⟩,⟨Z938,Z4840,Z938,Z938⟩,⟨Z1900,Z5249,Z1900,Z1900⟩,⟨(R (R Z2744 u54 54) u61 61),Z5738,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z292,(R Z4182 u84 84),Z292,Z292⟩,⟨(R u7 Z1148 7),Z4954,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2038,Z5443,Z2038,Z2038⟩,⟨(R Z2928 u128 128),Z6780,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z503,Z4451,Z503,Z503⟩,⟨(R u30 Z1450 30),Z5043,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2322,Z5535,Z2322,Z2322⟩,⟨Z3439,(R (R Z7012 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z723 7),Z4742,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u42 Z1723 42),(R Z5143 u84 84),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u121 Z2542 121),Z5632,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3733,(R Z7495 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4034,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z995 u28 28) u52 52),Z4871,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5277,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),Z5802,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4233,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1197,Z4973,Z1197,Z1197⟩,⟨Z2069,Z5462,Z2069,Z2069⟩,⟨(R u57 Z3033 57),(R (R Z6835 u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z546,Z4498,Z546,Z546⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5067 u84 84),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2388 126),Z5562,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3515,Z7216,Z3515,Z3515⟩⟩,⟨⟨Z771,(R Z4763 u84 84),Z771,Z771⟩,⟨(R Z1762 u106 106),(R Z5172 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2608 u82 82) u122 122),Z5655,(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3776,(R (R (R Z7563 u44 44) u82 82) u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4094,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1072,Z4896,Z1072,Z1072⟩,⟨Z1968,Z5295,Z1968,Z1968⟩,⟨Z2852,Z5826,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z343 7),Z4351,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1230 u84 84),Z4994,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5492,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z3317,(R Z6881 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z621,Z4594,Z621,Z621⟩,⟨(R u127 Z1592 127),(R Z5100 u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2435 127),Z5582,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3604,(R (R Z7287 u44 44) u108 108),Z3604,Z3604⟩⟩,⟨⟨Z798,Z4782,Z798,Z798⟩,⟨Z1813,Z5210,Z1813,Z1813⟩,⟨Z2646,Z5684,Z2646,Z2646⟩,⟨Z3821,(R (R Z7639 u44 44) u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4136 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,(R Z4919 u84 84),Z1112,Z1112⟩,⟨(R u7 Z1996 7),Z5423,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z5857,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4412,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u92 Z1373 92),Z5022,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R Z2213 u44 44),Z5515,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3373,Z6929,Z3373,Z3373⟩⟩,⟨⟨Z680,Z4662,Z680,Z680⟩,⟨(R u1 Z1666 1),(R Z5120 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2484,Z5604,Z2484,Z2484⟩,⟨Z3670,(R (R Z7419 u44 44) u108 108),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z849 65),Z4820,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1854,Z5229,Z1854,Z1854⟩,⟨Z2700,Z5717,Z2700,Z2700⟩,⟨Z3854,(R Z7725 u52 52),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3982,(R Z7815 u52 52),(R u65 Z27 65)⟩,⟨Z958,Z4844,Z958,Z958⟩,⟨Z1908,Z5253,Z1908,Z1908⟩,⟨Z2757,Z5744,Z2757,Z2757⟩⟩,⟨⟨Z296,Z4200,Z296,Z296⟩,⟨(R u71 Z1165 71),Z4959,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2047,Z5448,Z2047,Z2047⟩,⟨(R u57 Z2940 57),(R Z6794 u82 82),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z515,Z4458,Z515,Z515⟩,⟨Z1461,Z5048,Z1461,Z1461⟩,⟨Z2332,Z5539,Z2332,Z2332⟩,⟨Z3472,(R (R Z7027 u44 44) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z740 71),Z4747,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u42 Z1732 42),(R Z5157 u84 84),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u121 Z2550 121),Z5636,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3739,(R (R Z7510 u52 52) u82 82),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4056,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,Z4881,Z1044,Z1044⟩,⟨Z1951,Z5281,Z1951,Z1951⟩,⟨(R u126 Z2815 126),Z5807,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4246,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1202,Z4977,Z1202,Z1202⟩,⟨Z2073,Z5476,Z2073,Z2073⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6852 u44 44) u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4518,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨Z1553,(R Z5071 u84 84),Z1553,Z1553⟩,⟨Z2401,Z5567,Z2401,Z2401⟩,⟨Z3525,(R (R Z7244 u44 44) u108 108),Z3525,Z3525⟩⟩,⟨⟨Z777,Z4769,Z777,Z777⟩,⟨Z1771,(R Z5178 u84 84),Z1771,Z1771⟩,⟨Z2613,Z5659,Z2613,Z2613⟩,⟨Z3783,(R Z7586 u52 52),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z162,Z4100,Z162,Z162⟩,⟨Z1076,(R Z4906 u84 84),Z1076,Z1076⟩,⟨Z1973,Z5300,Z1973,Z1973⟩,⟨(R u127 Z2856 127),Z5838,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4356,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1234 u84 84),Z4998,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2123 121),Z5497,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3323,Z6904,Z3323,Z3323⟩⟩,⟨⟨Z632,Z4606,Z632,Z632⟩,⟨(R u127 Z1598 127),(R Z5106 u84 84),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2441 127),Z5590,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3620,(R Z7330 u52 52),Z3620,Z3620⟩⟩,⟨⟨Z803,Z4804,Z803,Z803⟩,⟨Z1817,Z5215,Z1817,Z1817⟩,⟨Z2655,Z5689,Z2655,Z2655⟩,⟨Z3826,(R (R Z7669 u44 44) u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4144 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u94 94),Z4925,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2012 71),Z5427,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2905,Z5866,Z2905,Z2905⟩⟩,⟨⟨(R u65 Z428 65),Z4424,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z5026,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R (R Z2238 u108 108) u123 123),Z5519,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z3384,(R (R Z6957 u52 52) u82 82),Z3384,Z3384⟩⟩,⟨⟨(R u74 Z689 74),Z4695,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u65 Z1689 65),(R Z5125 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2503 u108 108) u128 128),Z5618,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3691,(R Z7442 u52 52),Z3691,Z3691⟩⟩,⟨⟨Z865,Z4824,Z865,Z865⟩,⟨(R Z1865 u108 108),Z5233,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2709,Z5723,Z2709,Z2709⟩,⟨Z3861,(R Z7730 u52 52),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36839 ok36839)
