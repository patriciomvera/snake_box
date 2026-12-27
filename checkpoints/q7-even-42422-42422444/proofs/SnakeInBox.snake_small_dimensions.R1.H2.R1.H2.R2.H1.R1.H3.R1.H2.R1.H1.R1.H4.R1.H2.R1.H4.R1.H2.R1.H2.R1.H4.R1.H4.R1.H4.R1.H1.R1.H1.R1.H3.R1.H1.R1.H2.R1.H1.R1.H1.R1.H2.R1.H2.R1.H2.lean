import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s26493 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864774697110732824) (lf 57349) (lf 57349)) (node (lf 1302559) (lf 1103496268921569316) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 999907975236206624) (lf 35738356162593) (lf 35738356162593)) (lf 16040706222)) (node (node (lf 1188963496839159814) (lf 864790090273521716) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 10847144912193109417990) (lf 6493920521460625080328) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1613961) (lf 3260681)) (node (node (lf 3288604689) (lf 112158239932492) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 6051207673089068548108) (lf 7449468971) (lf 7449468971)) (lf 15101206735) (lf 3195211)) (node (node (lf 84023517438318590189256710) (lf 134702523580428) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091751) (lf 891795194289324054) (lf 105015777091751) (lf 105015777091751)) (lf 1826911) (lf 100064618659894))) (node (node (node (lf 1335429) (lf 83570937610264) (lf 1335429) (lf 1335429)) (node (lf 14966841503) (lf 1103486373719425066) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 909828290939273254) (lf 13356277955) (lf 13356277955)) (lf 2007251)) (node (node (lf 80999653353768227677749252) (lf 8264979114614571089974) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450149) (lf 6125012661583527231496) (lf 1450149) (lf 1450149)) (lf 44535388921869) (lf 3195157)) (node (node (lf 3422740499) (lf 116555749572692) (lf 3422740499) (lf 3422740499)) (node (lf 62126769446959) (lf 909804095509102604) (lf 62126769446959) (lf 62126769446959)) (lf 48384216547396) (lf 3342687)) (node (node (lf 48929945346057) (lf 1103492969312894996) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526455) (lf 855785094336987158) (lf 12953526455) (lf 12953526455)) (lf 53332622835744) (lf 1008922874092453972))) (node (node (node (lf 2483101701) (lf 864776898415689756) (lf 2483101701) (lf 2483101701)) (node (lf 1335331) (lf 134703329247300) (lf 1335331) (lf 1335331)) (node (lf 13758931139) (lf 891817192172601406) (lf 13758931139) (lf 13758931139)) (lf 974951)) (node (node (lf 385041) (lf 100063612059702) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 8781415865796572561416) (lf 102816082649251) (lf 102816082649251)) (lf 1062962225558880396) (lf 3277089)) (node (node (lf 46732801155093) (lf 123153356210272) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959857203) (lf 6051225691885624573972) (lf 3959857203) (lf 3959857203)) (lf 52232641470487) (lf 83572212662296)) (node (node (lf 972861642219094152) (lf 1103512760656707606) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911211163) (lf 747682203089240090) (lf 105015911211163) (lf 105015911211163)) (lf 55531981545509) (lf 8053899275))) (node (node (node (lf 13221798021) (lf 819749698234925100) (lf 13221798021) (lf 13221798021)) (node (lf 10773348927599370608674) (lf 1103500669115629636) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 113263053914246) (lf 1071978769453793374) (lf 113263053914246) (lf 113263053914246)) (lf 7919747166)) (node (node (lf 1695883) (lf 954868679890862144) (lf 1695883) (lf 1695883)) (node (lf 95119232770189) (lf 666609712812425228) (lf 95119232770189) (lf 95119232770189)) (lf 16040730831) (lf 3211569)) (node (node (lf 99516339626117) (lf 1103478674856214536) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557179428) (lf 855785094202769428) (lf 3557179428) (lf 3557179428)) (lf 66526963769369) (lf 954857688331354156)) (node (node (lf 6862900449933387776138) (lf 16443179040) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228341815) (lf 1071947978161569824) (lf 4228341815) (lf 4228341815)) (lf 15906480301) (lf 774702706307989528)))) (node (node (node (node (lf 548869) (lf 918817894920978456) (lf 548869) (lf 548869)) (node (lf 6375612447) (lf 1103475378334548006) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389105) (lf 999917870841004064) (lf 106115691389105) (lf 106115691389105)) (lf 7584202800)) (node (node (lf 1187977) (lf 8265096207105371308084) (lf 1187977) (lf 1187977)) (node (lf 819750800901554310) (lf 8191020976244990836744) (lf 819750800901554310) (lf 819750800901554310)) (lf 1777801) (lf 3195149)) (node (node (lf 11879456909) (lf 116554944135252) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 828744804203675660) (lf 11879702699) (lf 11879702699)) (lf 15101206673) (lf 3211601)) (node (node (lf 100615985504407) (lf 1103492968776024076) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642841239) (lf 999881586956828694) (lf 105015642841239) (lf 105015642841239)) (lf 6376054815) (lf 1008908580172857402))) (node (node (node (lf 1335431) (lf 774704904660156444) (lf 1335431) (lf 1335431)) (node (lf 35736342732825) (lf 1103503965905731626) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624729795) (lf 1071957877524906022) (lf 13624729795) (lf 13624729795)) (lf 2023603)) (node (node (lf 95117487743109) (lf 864791190724673590) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416589961) (lf 747672307484590088) (lf 12416589961) (lf 12416589961)) (lf 43985633050636) (lf 3227927)) (node (node (lf 14161191059) (lf 116556286525524) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 882806691430170636) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 119311307530389) (lf 3219847)) (node (node (lf 48930482233353) (lf 1103512760522489876) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115288703129) (lf 936849887629803542) (lf 106115288703129) (lf 106115288703129)) (lf 141302345441489) (lf 123154362794070))) (node (node (node (lf 4630618117) (lf 954848890426392604) (lf 4630618117) (lf 4630618117)) (node (lf 2886000675) (lf 134704671424600) (lf 2886000675) (lf 2886000675)) (node (lf 13758931077) (lf 909834889216999492) (lf 13758931077) (lf 13758931077)) (lf 7986798647)) (node (node (lf 385031) (lf 864793391090106426) (lf 385031) (lf 385031)) (node (lf 837764100167843978) (lf 936849886690279432) (lf 837764100167843978) (lf 837764100167843978)) (lf 5436465223) (lf 3309861)) (node (node (lf 86321931657363) (lf 8053932132) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691405347) (lf 792714901499150356) (lf 3691405347) (lf 3691405347)) (lf 4353854988144777773078) (lf 83572212826136)) (node (node (lf 1269787) (lf 1103478676064174106) (lf 1269787) (lf 1269787)) (node (lf 104466155389082) (lf 855768595756744730) (lf 104466155389082) (lf 104466155389082)) (lf 6778552356) (lf 8053932043))) (node (node (node (lf 188423) (lf 954857684774584364) (lf 188423) (lf 188423)) (node (lf 12148056227) (lf 1103500669249847366) (lf 12148056227) (lf 12148056227)) (lf 13356277897) (lf 17248821441)) (node (node (lf 1433759) (lf 1008911877701107776) (lf 1433759) (lf 1433759)) (node (lf 792728653582860428) (lf 6493920523659648335884) (lf 792728653582860428) (lf 792728653582860428)) (lf 14966972615) (lf 3350935)) (node (node (lf 6641530511650192507012) (lf 1103490769484300296) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 8191327227616722354196) (lf 99517816152213) (lf 99517816152213)) (lf 12691900407449987481624) (lf 819754097288069172)) (node (node (lf 15944730714125) (lf 134703730999328) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405471) (lf 108863999754272) (lf 106115691405471) (lf 106115691405471)) (lf 7584211051) (lf 810731503327019032)))) (node (node (node (node (lf 548875) (lf 954846691403137048) (lf 548875) (lf 548875)) (node (lf 4228112407) (lf 1103489671985922086) (lf 4228112407) (lf 4228112407)) (node (lf 1153027620231119024) (lf 936849888569327652) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 974931)) (node (node (lf 352267) (lf 1008905279020646452) (lf 352267) (lf 352267)) (node (lf 12416589991) (lf 6493929528659879837704) (lf 12416589991) (lf 12416589991)) (lf 12175202411205714526218) (lf 3326221)) (node (node (lf 14027202705) (lf 116556286312532) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 693631310576697356) (lf 11745452199) (lf 11745452199)) (lf 1745107) (lf 3178841)) (node (node (lf 819742003801809030) (lf 134700106776596) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 9076653869361651925158) (lf 828752501456273430) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123160269275294) (lf 105562176667712))) (node (node (node (lf 1597579) (lf 810733702350274588) (lf 1597579) (lf 1597579)) (node (lf 53330676293657) (lf 1103489672657010736) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235375299) (lf 8191327237512327004198) (lf 15235375299) (lf 15235375299)) (lf 1108019663920054450)) (node (node (lf 112710479093893) (lf 954863184614424630) (lf 112710479093893) (lf 112710479093893)) (node (lf 828759099600830600) (lf 936823494652723208) (lf 828759099600830600) (lf 828759099600830600)) (lf 130305886871693) (lf 3162395)) (node (node (lf 12013756563) (lf 123153356161110) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783085) (lf 1071957875780075532) (lf 106114751783085) (lf 106114751783085)) (lf 1098997070630109332) (lf 774702708119928856)) (node (node (lf 101715094462613) (lf 1103478675795738646) (lf 101715094462613) (lf 101715094462613)) (node (lf 1531963) (lf 7305766419586253045782) (lf 1531963) (lf 1531963)) (lf 140752589668560) (lf 9060679766))) (node (node (node (lf 9463472261) (lf 1008892085149630492) (lf 9463472261) (lf 9463472261)) (node (lf 11476983971) (lf 1103490773108179006) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 972886383511928902) (lf 1630279) (lf 1630279)) (lf 991350)) (node (node (lf 81605370723245044590002182) (lf 102262635151418) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 7674701293364533772296) (lf 26941055131661) (lf 26941055131661)) (lf 6375989323) (lf 3260711)) (node (node (lf 117108525670547) (lf 8053981290) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170899) (lf 972858889278324756) (lf 12148170899) (lf 12148170899)) (lf 66526426882133) (lf 954848891969896476)) (node (node (lf 10404224882845061103626) (lf 1103490770692259866) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356244527) (lf 891813891624452122) (lf 35738356244527) (lf 35738356244527)) (lf 65427854647335) (lf 7822122132363240767512))) (node (node (node (lf 1237127) (lf 94566053756972) (lf 1237127) (lf 1237127)) (node (lf 12148056197) (lf 1103500669518282826) (lf 12148056197) (lf 12148056197)) (lf 1777863) (lf 3195139)) (node (node (lf 1187857) (lf 105561170165824) (lf 1187857) (lf 1187857)) (node (lf 1062946280693858444) (lf 7305577262904345001996) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 62128917192783) (lf 3342661)) (node (node (lf 7822230220957683957892) (lf 1103503963624030216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098977826827436180) (lf 7010456384819777716246) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15101272217) (lf 98965106901044)) (node (node (lf 15944663597068) (lf 134706147213344) (lf 15944663597068) (lf 15944663597068)) (node (lf 105015911309471) (lf 122058139484192) (lf 105015911309471) (lf 105015911309471)) (lf 7449960551) (lf 7822239225953552613400)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83570937479192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819095707) (lf 1103500667102363686) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 828759099599880230) (lf 1597507) (lf 1597507)) (lf 679987)) (node (node (lf 1400971) (lf 98964100382772) (lf 1400971) (lf 1400971)) (node (lf 1515687) (lf 7969669054559328321544) (lf 1515687) (lf 1515687)) (lf 13758980291) (lf 3260687)) (node (node (lf 1812111379) (lf 1008922872817385556) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 765688905285763084) (lf 16040452263) (lf 16040452263)) (lf 1728659) (lf 3162463)) (node (node (lf 13745439023113) (lf 134702523645972) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 6494019608349008805910) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332689952801) (lf 116557292945492))) (node (node (node (lf 7158066364012550996100) (lf 819740902141902876) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 87046201075363972919820312) (lf 1103500667773452336) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 55531042086981) (lf 1071957877793341482) (lf 55531042086981) (lf 55531042086981)) (lf 991351)) (node (node (lf 7527046280383705464964) (lf 1008906380142968886) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884478223274941366282) (lf 828752500516749320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 130305886822541) (lf 3326235)) (node (node (lf 46732801122323) (lf 8053981270) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953460881) (lf 828744804740546580) (lf 12953460881) (lf 12953460881)) (lf 52232775721031) (lf 837753102903230488)) (node (node (lf 119309428007063) (lf 1103492969447112726) (lf 119309428007063) (lf 119309428007063)) (node (lf 34088820293658) (lf 8781532967083465801750) (lf 34088820293658) (lf 34088820293658)) (lf 6778806339) (lf 8053882887))) (node (node (node (lf 11074117765) (lf 85769960865820) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 1103503967247908926) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 972891881070067792) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2105581)) (node (node (lf 1433745) (lf 102262635315258) (lf 1433745) (lf 1433745)) (node (lf 24741830492172) (lf 8781559980984648679432) (lf 24741830492172) (lf 24741830492172)) (lf 7449862223) (lf 3195179)) (node (node (lf 117108525703317) (lf 1103466580228128776) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550824099) (lf 7305649324896429572116) (lf 12550824099) (lf 12550824099)) (lf 66526426882073) (lf 85770967646236)) (node (node (lf 10537361555) (lf 134701180551200) (lf 10537361555) (lf 10537361555)) (node (lf 4362592311) (lf 101166210138144) (lf 4362592311) (lf 4362592311)) (lf 60480320979018) (lf 702645112806801432))) (node (node (node (lf 9739988966106397196292) (lf 94566053920812) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540137507) (lf 5460866824533992112136) (lf 56628540137507) (lf 56628540137507)) (lf 1712325) (lf 3318163)) (node (node (lf 5435957261) (lf 112158239801420) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 8191020978444014092300) (lf 4228259887) (lf 4228259887)) (lf 101553901350691461298487312) (lf 3260743)) (node (node (lf 47832447000599) (lf 134699569905676) (lf 47832447000599) (lf 47832447000599)) (node (lf 65425170161703) (lf 747680004065984534) (lf 65425170161703) (lf 65425170161703)) (lf 14899888330) (lf 954863185621057590)) (node (node (lf 10537353364) (lf 1103486373316771876) (lf 10537353364) (lf 10537353364)) (node (lf 864796144299262110) (lf 936853181466918944) (lf 864796144299262110) (lf 864796144299262110)) (lf 1958094) (lf 7084387477402337886232))))) (node (node (node (node (node (lf 90117) (lf 864774698050256920) (lf 90117) (lf 90117)) (node (lf 2214846491) (lf 1103500666968145956) (lf 2214846491) (lf 2214846491)) (node (lf 4362584112) (lf 936859778536783904) (lf 4362584112) (lf 4362584112)) (lf 16040706222)) (node (node (lf 1122437) (lf 864790092555223092) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 828743704423596040) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1777873) (lf 3293449)) (node (node (lf 5436088337) (lf 112158239965260) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 6124994649384040972300) (lf 4228243495) (lf 4228243495)) (lf 15101206733) (lf 3244363)) (node (node (lf 84023517546408279848181766) (lf 1103486371706159116) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015777091735) (lf 909809593067241494) (lf 105015777091735) (lf 105015777091735)) (lf 6510338135) (lf 100064618807350))) (node (node (node (lf 1597573) (lf 83570937643032) (lf 1597573) (lf 1597573)) (node (lf 35736342749213) (lf 1103490771766001706) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624713411) (lf 936849888703545382) (lf 13624713411) (lf 13624713411)) (lf 2007219)) (node (node (lf 81000833945388945089052676) (lf 837769592960401462) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416491657) (lf 7010456377123196321800) (lf 12416491657) (lf 12416491657)) (lf 42336231399437) (lf 3227925)) (node (node (lf 10134659219) (lf 116556286443604) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 936825693675978764) (lf 62126769446957) (lf 62126769446957)) (lf 48384216547348) (lf 3285391)) (node (node (lf 18143619751945) (lf 1103496267847827476) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288719513) (lf 882806692101259286) (lf 106115288719513) (lf 106115288719513)) (lf 53332220182560) (lf 116557293076564))) (node (node (node (lf 4630585349) (lf 918820093944234012) (lf 4630585349) (lf 4630585349)) (node (lf 2617548835) (lf 134703463465030) (lf 2617548835) (lf 2617548835)) (node (lf 14295802051) (lf 909831590682116158) (lf 14295802051) (lf 14295802051)) (lf 974935)) (node (node (lf 647185) (lf 100063612108854) (lf 647185) (lf 647185)) (node (lf 6862972516324592599178) (lf 855785093397463048) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1062963875027648652) (lf 3326241)) (node (node (lf 46732801187861) (lf 123153356243040) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 6272586620770541846548) (lf 3557187619) (lf 3557187619)) (lf 52232641372183) (lf 83571944325144)) (node (node (lf 7969822186296669536392) (lf 134700509429786) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 102816351084699) (lf 765696601867157530) (lf 102816351084699) (lf 102816351084699)) (lf 6778798148) (lf 9329115238))) (node (node (node (lf 7231862348606289805445) (lf 837764096744439852) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348923200854310916) (lf 1103512763743715396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027382981) (lf 8781587032269226901566) (lf 14027382981) (lf 14027382981)) (lf 7919747134)) (node (node (lf 1302663) (lf 954868682172563520) (lf 1302663) (lf 1302663)) (node (lf 130303739125901) (lf 6051198665889813790732) (lf 130303739125901) (lf 130303739125901)) (lf 13893198023) (lf 3244337)) (node (node (lf 117108525670533) (lf 134702523547656) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557179412) (lf 972878684514615316) (lf 3557179412) (lf 3557179412)) (lf 12691792317210438565912) (lf 94567328956460)) (node (node (lf 1286173) (lf 134702925594656) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 936842186350477344) (lf 4228309023) (lf 4228309023)) (lf 15906472108) (lf 774702706844860440)))) (node (node (node (node (lf 155655) (lf 954846689658306584) (lf 155655) (lf 155655)) (node (lf 2080595991) (lf 1103478676869480486) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744817) (lf 828753601907441700) (lf 141300197744817) (lf 141300197744817)) (lf 62129789599792)) (node (node (lf 1253513) (lf 954862083894837300) (lf 1253513) (lf 1253513)) (node (lf 11879637157) (lf 675614713043927048) (lf 11879637157) (lf 11879637157)) (lf 972891882010476680) (lf 3244301)) (node (node (lf 14026940557) (lf 116555078352980) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 7010438364923710062604) (lf 11879702695) (lf 11879702695)) (lf 1008921229322190992) (lf 3244369)) (node (node (lf 6715326495144419672198) (lf 1103496267310956556) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 1071939182068498454) (lf 105015642742935) (lf 105015642742935)) (lf 12913153249393488019486) (lf 102262634921991))) (node (node (node (lf 1597575) (lf 774704905868115996) (lf 1597575) (lf 1597575)) (node (lf 53328528777241) (lf 1103512761998884906) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161600707) (lf 8191210143922015158310) (lf 14161600707) (lf 14161600707)) (lf 1859795)) (node (node (lf 95118293082253) (lf 864791192066850870) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515697) (lf 792708304429383688) (lf 1515697) (lf 1515697)) (lf 114912724082885) (lf 3277079)) (node (node (lf 10403111059) (lf 123152013983830) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645491191824) (lf 909828289194442764) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 117112149942421) (lf 9060679691)) (node (node (lf 396334361072549908) (lf 134700240994326) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 12416622745) (lf 972878684648833046) (lf 12416622745) (lf 12416622745)) (lf 1153045214564909264) (lf 123154631229526))) (node (node (node (lf 2483200005) (lf 954848890963263516) (lf 2483200005) (lf 2483200005)) (node (lf 11476967587) (lf 134705074077790) (lf 11476967587) (lf 11476967587)) (node (lf 14295801989) (lf 936856486981271620) (lf 14295801989) (lf 14295801989)) (lf 7986667575)) (node (node (lf 385055) (lf 918836586618650682) (lf 385055) (lf 385055)) (node (lf 837765199679471754) (lf 972878683709308936) (lf 837765199679471754) (lf 837765199679471754)) (lf 6376005711) (lf 3162407)) (node (node (lf 99516071190675) (lf 8053981284) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282405043) (lf 101165002129428) (lf 12282405043) (lf 12282405043)) (lf 4353827965996922093590) (lf 810733703893778460)) (node (node (lf 85231410240267290920763402) (lf 134702523695130) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 102816283967642) (lf 936833390257373210) (lf 102816283967642) (lf 102816283967642)) (lf 56631493189671) (lf 9329115242))) (node (node (node (lf 319495) (lf 8265096202707324796972) (lf 319495) (lf 319495)) (node (lf 99517413499043) (lf 1103503967784779846) (lf 99517413499043) (lf 99517413499043)) (lf 14564335815) (lf 17248813248)) (node (node (lf 1695903) (lf 105559962189888) (lf 1695903) (lf 1695903)) (node (lf 1062946280693907620) (lf 828743704692031500) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 16040714439) (lf 3178821)) (node (node (lf 7822122132367603810436) (lf 1103492968507588616) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973625493) (lf 693636808134836246) (lf 101716973625493) (lf 101716973625493)) (lf 15101272277) (lf 819754097556504628)) (node (node (lf 18143888187405) (lf 134704133701664) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691372719) (lf 111063023042592) (lf 106115691372719) (lf 106115691372719)) (lf 62129856929871) (lf 810731503863889944)))) (node (node (node (node (lf 286739) (lf 954846691940007960) (lf 286739) (lf 286739)) (node (lf 6375596055) (lf 1103490771497566246) (lf 6375596055) (lf 6375596055)) (node (lf 140750441922744) (lf 972878685588357156) (lf 140750441922744) (lf 140750441922744)) (lf 974899)) (node (node (lf 614411) (lf 98963160743988) (lf 614411) (lf 614411)) (node (lf 11879637129) (lf 828744803935240200) (lf 11879637129) (lf 11879637129)) (lf 99740291179273090748661770) (lf 3162383)) (node (node (lf 936845489248239752) (lf 1008922871475208276) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12819226795) (lf 6051225687487578062860) (lf 12819226795) (lf 12819226795)) (lf 14295916739) (lf 3227993)) (node (node (lf 819742003734659206) (lf 1103472078591655956) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925142) (lf 8781388851895389683734) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1843297) (lf 1008911876090232843))) (node (node (node (lf 1335443) (lf 810733702887145500) (lf 1335443) (lf 1335443)) (node (lf 53330676293649) (lf 1103490772168654896) (lf 53330676293649) (lf 53330676293649)) (node (lf 8338874188302428700867) (lf 891813892698193962) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2007253)) (node (node (lf 112711552966797) (lf 1008906378532274230) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 972852292208558088) (lf 1400875) (lf 1400875)) (lf 130306155323589) (lf 3195163)) (node (node (lf 1220629) (lf 8053882966) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 675621310113693716) (lf 12953460911) (lf 12953460911)) (lf 9002984002601856041108) (lf 810731504870522904)) (node (node (lf 119307280507029) (lf 134702523662358) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638576050203) (lf 7453340372176197894166) (lf 34638576050203) (lf 34638576050203)) (lf 140752589619408) (lf 9329115222))) (node (node (node (lf 10000343173) (lf 1008892086491807772) (lf 10000343173) (lf 10000343173)) (node (lf 12013887651) (lf 1103492972131467326) (lf 12013887651) (lf 12013887651)) (node (lf 56630687883331) (lf 936859785516154954) (lf 56630687883331) (lf 56630687883331)) (lf 8121139288)) (node (node (lf 1187979) (lf 1008908579166224442) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 8781505937789120135176) (lf 24741897609229) (lf 24741897609229)) (lf 7449731147) (lf 3309863)) (node (node (lf 117110136283283) (lf 1103458883646619656) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550856883) (lf 999880487445200916) (lf 12550856883) (lf 12550856883)) (lf 48934106603545) (lf 85770967367708)) (node (node (lf 102815008792731) (lf 1103492969715548186) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356244511) (lf 909828290133966874) (lf 35738356244511) (lf 35738356244511)) (lf 531485236082262086) (lf 702645111464624152))) (node (node (node (lf 1368199) (lf 1008900882584829996) (lf 1368199) (lf 1368199)) (node (lf 99517413499013) (lf 1103503968992739416) (lf 99517413499013) (lf 99517413499013)) (lf 14564253833) (lf 3227907)) (node (node (lf 1140957193) (lf 105561170198592) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 7453151215494289850380) (lf 1433647) (lf 1433647)) (lf 62128917192781) (lf 3162439)) (node (node (lf 7822230220957885309060) (lf 1103512759717183496) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1098979476296204436) (lf 7453178242589612261398) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 123159866671256) (lf 98965107179572)) (node (node (lf 17594132365324) (lf 1103473179177041956) (lf 17594132365324) (lf 17594132365324)) (node (lf 7084410014100092207262) (lf 130854232637472) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 61030076833839) (lf 819738700836945944)))) (node (node (node (node (lf 1106053) (lf 1008889886126374936) (lf 1106053) (lf 1106053)) (node (lf 14966579355) (lf 1103503965637296166) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 855785095410728998) (lf 4765294659) (lf 4765294659)) (lf 64877763379250)) (node (node (lf 1663115) (lf 98964100399156) (lf 1663115) (lf 1663115)) (node (lf 1368201) (lf 8191029983444245594120) (lf 1368201) (lf 1368201)) (lf 927853687049044106) (lf 3293455)) (node (node (lf 3422724115) (lf 116555749556308) (lf 3422724115) (lf 3422724115)) (node (lf 16040583343) (lf 101164465258508) (lf 16040583343) (lf 16040583343)) (lf 1744981) (lf 3244383)) (node (node (lf 48929945346069) (lf 1103486372243030036) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719541) (lf 8781415873493153955862) (lf 106115288719541) (lf 106115288719541)) (lf 53332287299617) (lf 116557561380948))) (node (node (node (lf 1089541) (lf 837755300651417628) (lf 1089541) (lf 1089541)) (node (lf 87046201075363972919820304) (lf 1103503966308384816) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11953868503918561476612) (lf 972878686393663536) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 8121147495)) (node (node (lf 7527046286980976582794) (lf 100063075139638) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90068884532267570048622602) (lf 7010501413119470108680) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 1062963875027697860) (lf 3178785)) (node (node (lf 29139004497941) (lf 123152819322976) (lf 29139004497941) (lf 29139004497941)) (node (lf 864788446912544912) (lf 7674521155976508391444) (lf 864788446912544912) (lf 864788446912544912)) (lf 52232775720983) (lf 954846692946640920)) (node (node (lf 119307280490633) (lf 1103496267982045206) (lf 119307280490633) (lf 119307280490633)) (node (lf 32438948806682) (lf 8781587010278994346006) (lf 32438948806682) (lf 32438948806682)) (lf 7181492323) (lf 9060679780))) (node (node (node (lf 13221601413) (lf 85769960898588) (lf 13221601413) (lf 13221601413)) (node (lf 55528894275619) (lf 1103512763341062206) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736550504854511622) (lf 1071971072872398928) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 2007277)) (node (node (lf 1695889) (lf 102262635364410) (lf 1695889) (lf 1695889)) (node (lf 26391299260428) (lf 8191327221019652587528) (lf 26391299260428) (lf 26391299260428)) (lf 14027448523) (lf 3244331)) (node (node (lf 99516071190661) (lf 134699301470216) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550824083) (lf 7969732111551181389844) (lf 12550824083) (lf 12550824083)) (lf 66526963769429) (lf 85771236081692)) (node (node (lf 12550643867) (lf 134701314785312) (lf 12550643867) (lf 12550643867)) (node (lf 4362592303) (lf 855775192826560544) (lf 4362592303) (lf 4362592303)) (lf 60480320978986) (lf 7822194189957278826520))) (node (node (node (lf 9739988966106397196292) (lf 94566053969964) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 5534689829625983565832) (lf 56628540203047) (lf 56628540203047)) (lf 14027366537) (lf 3178761)) (node (node (lf 2214731785) (lf 1008918474770874444) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 8781316788803793485836) (lf 7449485359) (lf 7449485359)) (lf 12396716473473078771728) (lf 3293511)) (node (node (lf 47832446984211) (lf 1103472078054785036) (lf 47832446984211) (lf 47832446984211)) (node (lf 531458844581576742) (lf 792716001010778134) (lf 531458844581576742) (lf 531458844581576742)) (lf 14899888282) (lf 954863185889493046)) (node (node (lf 10537353356) (lf 1103489671851704356) (lf 10537353356) (lf 10537353356)) (node (lf 864796144030826654) (lf 1071961172301299744) (lf 864796144030826654) (lf 864796144030826654)) (lf 1958062) (lf 837753099346460696))))) (node (node (node (node (node (lf 155653) (lf 864774698855563288) (lf 155653) (lf 155653)) (node (lf 2214846487) (lf 1103503965503078436) (lf 2214846487) (lf 2214846487)) (node (lf 4362584096) (lf 1071967769371164704) (lf 4362584096) (lf 4362584096)) (lf 62129856716849)) (node (node (lf 10268844169) (lf 918833288083767348) (lf 10268844169) (lf 10268844169)) (node (lf 12282290339) (lf 7674512142180183867400) (lf 12282290339) (lf 12282290339)) (lf 14564335753) (lf 3326217)) (node (node (lf 5436219409) (lf 112158240014412) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 6272568601973985820684) (lf 7449468967) (lf 7449468967)) (lf 14027432081) (lf 3342667)) (node (node (lf 84023517546408279781031942) (lf 1103489670241091596) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 936831191234117654) (lf 101717107859607) (lf 101717107859607)) (lf 53332690001951) (lf 100064887242806))) (node (node (node (lf 1138823) (lf 83570937692184) (lf 1138823) (lf 1138823)) (node (lf 35736342749209) (lf 1103496269324222506) (lf 35736342749209) (lf 35736342749209)) (node (lf 14161584323) (lf 972878685722574886) (lf 14161584323) (lf 14161584323)) (lf 2023651)) (node (node (lf 81000834017446539126980612) (lf 837769594302578742) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515685) (lf 7674539163777948139528) (lf 1515685) (lf 1515685)) (lf 44535388872717) (lf 3162391)) (node (node (lf 10403094675) (lf 116555749605460) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446929) (lf 1071933684510359564) (lf 62126769446929) (lf 62126769446929)) (lf 46734747664404) (lf 3252619)) (node (node (lf 48930482233365) (lf 1103500665894404116) (lf 48930482233365) (lf 48930482233365)) (node (lf 12416639129) (lf 891813891356016662) (lf 12416639129) (lf 12416639129)) (lf 123710025179345) (lf 116557293224020))) (node (node (node (lf 1409392645) (lf 954848889621086236) (lf 1409392645) (lf 1409392645)) (node (lf 2885984291) (lf 134703731900490) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 972881985465417790) (lf 117111747289283) (lf 117111747289283)) (lf 974903)) (node (node (lf 253963) (lf 8265006138411358617658) (lf 253963) (lf 253963)) (node (lf 783720904639398026) (lf 891813890416492552) (lf 783720904639398026) (lf 783720904639398026)) (lf 1695823) (lf 3195173)) (node (node (lf 83417800140907063963435012) (lf 123153356292192) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187603) (lf 6493947549655459119124) (lf 3557187603) (lf 3557187603)) (lf 65426780905495) (lf 83570936971271)) (node (node (lf 972878684850667656) (lf 1103472078994309146) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 104466155454634) (lf 792718200034033690) (lf 104466155454634) (lf 104466155454634)) (lf 6778798116) (lf 8053932039))) (node (node (node (lf 1105927) (lf 864785694508711980) (lf 1105927) (lf 1105927)) (node (lf 10773348927599370608644) (lf 1103492972668338246) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 14564253893) (lf 8781560015069509140550) (lf 14564253893) (lf 14564253893)) (lf 7919616062)) (node (node (lf 1433735) (lf 105561170034752) (lf 1433735) (lf 1433735)) (node (lf 97318390243469) (lf 6124985642184786214924) (lf 97318390243469) (lf 97318390243469)) (lf 14966972619) (lf 3309873)) (node (node (lf 117110136348821) (lf 1103486371437723656) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140413874196) (lf 8191246162823429537812) (lf 29140413874196) (lf 29140413874196)) (lf 12691900403601495457816) (lf 94567060668460)) (node (node (lf 18143888236565) (lf 134703328296992) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405495) (lf 1071950177184858144) (lf 106115691405495) (lf 106115691405495)) (lf 1957999) (lf 810731501582188568)))) (node (node (node (node (lf 155659) (lf 8265096191712208519192) (lf 155659) (lf 155659)) (node (lf 4228112411) (lf 134702523793446) (lf 4228112411) (lf 4228112411)) (node (lf 141300197695665) (lf 828755800930730020) (lf 141300197695665) (lf 141300197695665)) (lf 7583957040)) (node (node (lf 106507) (lf 954862084565925940) (lf 106507) (lf 106507)) (node (lf 12416508069) (lf 6051207670890045292552) (lf 12416508069) (lf 12416508069)) (lf 1663051) (lf 3260685)) (node (node (lf 11879456905) (lf 116555346788436) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 7305586270103599759372) (lf 12819243183) (lf 12819243183)) (lf 1728595) (lf 3260753)) (node (node (lf 711652314142883974) (lf 1103500665357533196) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 135802505322647) (lf 6272631657866327261206) (lf 135802505322647) (lf 135802505322647)) (lf 15101321423) (lf 102263642062906))) (node (node (node (lf 1204363) (lf 7822230220953321111580) (lf 1204363) (lf 1204363)) (node (lf 53330676293661) (lf 134702523875376) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 8781505954281794551846) (lf 15235342531) (lf 15235342531)) (lf 1859763)) (node (node (lf 112710479126669) (lf 954863182332723254) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450121) (lf 101164196823048) (lf 1450121) (lf 1450121)) (lf 114912724082829) (lf 3293463)) (node (node (lf 12013723795) (lf 123152416637014) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333678096) (lf 936849886958714892) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 119311307415701) (lf 702645113813434392)) (node (node (lf 396334361072549896) (lf 1103472078725873686) (lf 396334361072549896) (lf 396334361072549896)) (node (lf 12953526425) (lf 999900282413105174) (lf 12953526425) (lf 12953526425)) (lf 123709958062288) (lf 9060532310))) (node (node (node (lf 4630683653) (lf 1008892084881113116) (lf 4630683653) (lf 4630683653)) (node (lf 12013838499) (lf 134706147819630) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 972885284000301124) (lf 117111747289221) (lf 117111747289221)) (lf 2023606)) (node (node (lf 647199) (lf 954865383637680186) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 999900281473581064) (lf 1417261) (lf 1417261)) (lf 7449747535) (lf 3211559)) (node (node (lf 117108257235091) (lf 8053932134) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550840499) (lf 855765297221861396) (lf 12550840499) (lf 12550840499)) (lf 1777753) (lf 810733704162213916)) (node (node (lf 10404098780955983101962) (lf 1103486372645683226) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1564735) (lf 999883785980084250) (lf 1564735) (lf 1564735)) (lf 65428391780423) (lf 9060679792))) (node (node (node (lf 581639) (lf 954857687056285740) (lf 581639) (lf 581639)) (node (lf 12148121765) (lf 1103512763877933126) (lf 12148121765) (lf 12148121765)) (lf 1712327) (lf 3162371)) (node (node (lf 1695919) (lf 105561170149440) (lf 1695919) (lf 1695919)) (node (lf 1062946280693907596) (lf 7010429357724455305228) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 16040845519) (lf 3195205)) (node (node (lf 7822230220957885309074) (lf 1103496267042521096) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098979476296319140) (lf 6125012669280108625942) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 123709622493337) (lf 837768496066019380)) (node (node (lf 17594132414484) (lf 134704670638112) (lf 17594132414484) (lf 17594132414484)) (node (lf 106115691372703) (lf 114361557975072) (lf 106115691372703) (lf 106115691372703)) (lf 7584211047) (lf 6863008534118911098904)))) (node (node (node (node (lf 548883) (lf 1008889885857857560) (lf 548883) (lf 548883)) (node (lf 6375858207) (lf 1103492970520854566) (lf 6375858207) (lf 6375858207)) (node (lf 140750441922736) (lf 8781505953182282924068) (lf 140750441922736) (lf 140750441922736)) (lf 811091)) (node (node (lf 1155211) (lf 98964100268084) (lf 1155211) (lf 1155211)) (node (lf 1450151) (lf 7305586267904576503816) (lf 1450151) (lf 1450151)) (lf 12175328513094792527882) (lf 3211535)) (node (node (lf 1204243) (lf 1008922871877861460) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 6272586616372495335436) (lf 16040452267) (lf 16040452267)) (lf 14295916691) (lf 3277145)) (node (node (lf 1253401) (lf 1103473178103300116) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 828753600967917590) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332690018385) (lf 105562176946240))) (node (node (node (lf 1597587) (lf 7084369465202851627036) (lf 1597587) (lf 1597587)) (node (lf 87045020344130017658339344) (lf 1103492971191943216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1613893) (lf 972878685991010346) (lf 1613893) (lf 1613893)) (lf 2007221)) (node (node (lf 6346382602072256233604) (lf 100062672371766) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 58827831877675) (lf 999873890375434248) (lf 58827831877675) (lf 58827831877675)) (lf 114912724033677) (lf 3244315)) (node (node (lf 46730922074131) (lf 8053899350) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953460909) (lf 6051207677487115059220) (lf 12953460909) (lf 12953460909)) (lf 1098995421161226388) (lf 810731505138958360)) (node (node (lf 101715094462601) (lf 1103486372377247766) (lf 101715094462601) (lf 101715094462601)) (node (lf 32439015923739) (lf 7674701301061115166742) (lf 32439015923739) (lf 32439015923739)) (lf 6913040483) (lf 123154362990688))) (node (node (node (lf 11074084997) (lf 85768752889884) (lf 11074084997) (lf 11074084997)) (node (lf 15235113123) (lf 1103496270666399806) (lf 15235113123) (lf 15235113123)) (node (lf 56630687948871) (lf 972888582535184458) (lf 56630687948871) (lf 56630687948871)) (lf 991320)) (node (node (lf 1187975) (lf 102262635266106) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 8781532959386884407304) (lf 26941055082509) (lf 26941055082509)) (lf 6375989319) (lf 3326247)) (node (node (lf 86321931657349) (lf 1103463281693196296) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282388643) (lf 6125057704176870785044) (lf 12282388643) (lf 12282388643)) (lf 66526963769431) (lf 85771235917852)) (node (node (lf 10671595675) (lf 1103496268250480666) (lf 10671595675) (lf 10671595675)) (node (lf 4362592315) (lf 972878684917268506) (lf 4362592315) (lf 4362592315)) (lf 531485236082262054) (lf 702645111598841880))) (node (node (node (lf 1630343) (lf 94566053871660) (lf 1630343) (lf 1630343)) (node (lf 810742502000967812) (lf 1103512765085892696) (lf 810742502000967812) (lf 810742502000967812)) (lf 1630345) (lf 3260675)) (node (node (lf 2214731789) (lf 105561170247744) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 7674512144379207122956) (lf 3288719403) (lf 3288719403)) (lf 12396644407632502292496) (lf 3211591)) (node (node (lf 1237015) (lf 1103463281961631756) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 8781343815899115896854) (lf 1499191) (lf 1499191)) (lf 14967005339) (lf 98965375615028)) (node (node (lf 86322065875085) (lf 1103478676735262756) (lf 86322065875085) (lf 86322065875085)) (node (lf 864796144299327662) (lf 891817184522125344) (lf 864796144299327662) (lf 864796144299327662)) (lf 7449927759) (lf 819738702581776408)))) (node (node (node (node (lf 1138821) (lf 1008889887468552216) (lf 1138821) (lf 1138821)) (node (lf 12819095703) (lf 1103512761730449446) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 882806693175001126) (lf 5033730115) (lf 5033730115)) (lf 2023669)) (node (node (lf 1155085) (lf 98964100431924) (lf 1155085) (lf 1155085)) (node (lf 12416589989) (lf 693629111553441800) (lf 12416589989) (lf 12416589989)) (lf 1679437) (lf 3326223)) (node (node (lf 5570207763) (lf 116556286427220) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959783715651750) (lf 855760899175350284) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 46734814781461) (lf 3277151)) (node (node (lf 18143619768329) (lf 1103489670777962516) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416639157) (lf 7674638250666331865110) (lf 12416639157) (lf 12416639157)) (lf 53332622901328) (lf 1008922873824018516))) (node (node (node (lf 872488965) (lf 864776896133988380) (lf 872488965) (lf 872488965)) (node (lf 87046201075363972919787536) (lf 1103512762401538096) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 11953940561512599404548) (lf 1071957878195994672) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 8121147479)) (node (node (lf 7527046286980775231620) (lf 100063612010550) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 102816082665643) (lf 828753600028393480) (lf 102816082665643) (lf 102816082665643)) (lf 936861435992506508) (lf 3211553)) (node (node (lf 46731190542357) (lf 123153356193888) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 7969669061156398088212) (lf 1466419) (lf 1466419)) (lf 48934106488855) (lf 83571944112152)) (node (node (lf 119309428007061) (lf 1103500666028621846) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015911276715) (lf 8191327228716233981974) (lf 105015911276715) (lf 105015911276715)) (lf 6913024035) (lf 9329115236))) (node (node (node (lf 11074183301) (lf 85769960947740) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 1103490773510832196) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 999917876880851032) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 17181868268)) (node (node (lf 1302667) (lf 918839883945574464) (lf 1302667) (lf 1302667)) (node (lf 97318390292645) (lf 5534689831825006821388) (lf 97318390292645) (lf 97318390292645)) (lf 14027448519) (lf 3309867)) (node (node (lf 117108257235077) (lf 1103472077786349576) (lf 117108257235077) (lf 117108257235077)) (node (lf 6863008549520194945170) (lf 828753600833699860) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 53332287332377) (lf 810742500255236140)) (node (node (lf 12550660251) (lf 134701583253536) (lf 12550660251) (lf 12550660251)) (node (lf 4362592287) (lf 936839987327189024) (lf 4362592287) (lf 4362592287)) (lf 60480320782378) (lf 8264916047727113371672))) (node (node (node (lf 1188959098322862084) (lf 819754096281436212) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10846928735012479320070) (lf 666607513789169672) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1777861) (lf 3211529)) (node (node (lf 3288473609) (lf 112158239916108) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 5682272791614206427148) (lf 3154468903) (lf 3154468903)) (lf 14027448525) (lf 3342663)) (node (node (lf 47832447049751) (lf 1103473177566429196) (lf 47832447049751) (lf 47832447049751)) (node (lf 531458844581576726) (lf 101165136347158) (lf 531458844581576726) (lf 531458844581576726)) (lf 14899822746) (lf 100064618528822)) (node (node (lf 86321998758028) (lf 1103490771363348516) (lf 86321998758028) (lf 86321998758028)) (node (lf 860289795624386718) (lf 1071964470836232224) (lf 860289795624386718) (lf 860289795624386718)) (lf 16040706222) (lf 837753101628162072))))) (node (node (node (node (node (lf 286725) (lf 864774699392434200) (lf 286725) (lf 286725)) (node (lf 4228128799) (lf 1103512761596231716) (lf 4228128799) (lf 4228128799)) (node (lf 4362469408) (lf 1071971067906097184) (lf 4362469408) (lf 4362469408)) (lf 7584202832)) (node (node (lf 10268844169) (lf 954862082821095476) (lf 10268844169) (lf 10268844169)) (node (lf 12282355879) (lf 7969660047360073564168) (lf 12282355879) (lf 12282355879)) (lf 1712265) (lf 3178765)) (node (node (lf 9731940489) (lf 1008922871206690900) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 6493929530858903093260) (lf 7449600047) (lf 7449600047)) (lf 123709085556881) (lf 3178833)) (node (node (lf 100615582834835) (lf 1103490769752735756) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669463) (lf 972859988789952534) (lf 135802102669463) (lf 135802102669463)) (lf 6376054863) (lf 102263641784378))) (node (node (node (lf 1204359) (lf 7822194192156302082076) (lf 1204359) (lf 1204359)) (node (lf 53330676293663) (lf 1103500667370799146) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235326147) (lf 999900283486847014) (lf 15235326147) (lf 15235326147)) (lf 2023635)) (node (node (lf 81000834017453136398098442) (lf 8265006136212335362102) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1351817) (lf 738665108095631368) (lf 1351817) (lf 1351817)) (lf 43985633099844) (lf 3211543)) (node (node (lf 12013707411) (lf 116556286476372) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 828753600296828940) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 48384216432660) (lf 3187075)) (node (node (lf 48929945329673) (lf 1103503964429336596) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526453) (lf 909828289865531414) (lf 12953526453) (lf 12953526453)) (lf 141302345490641) (lf 116557561659476))) (node (node (node (lf 2483134469) (lf 954848889755303964) (lf 2483134469) (lf 2483134469)) (node (lf 3422855203) (lf 134704134553680) (lf 3422855203) (lf 3422855203)) (node (lf 14295867589) (lf 1071961177267748926) (lf 14295867589) (lf 14295867589)) (lf 7986798679)) (node (node (lf 385035) (lf 864793389747929146) (lf 385035) (lf 385035)) (node (lf 837765199746654346) (lf 909828288926007304) (lf 837765199746654346) (lf 837765199746654346)) (lf 5436465227) (lf 3227941)) (node (node (lf 83418980732527781374738436) (lf 8053899364) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959873587) (lf 765693303332274196) (lf 3959873587) (lf 3959873587)) (lf 4353854988144777773126) (lf 83571944390680)) (node (node (lf 972878684850651272) (lf 1103473178505953306) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 104466155454618) (lf 101165404782618) (lf 104466155454618) (lf 104466155454618)) (lf 55531914428452) (lf 9060679786))) (node (node (node (lf 73735) (lf 918828890037256236) (lf 73735) (lf 73735)) (node (lf 11611185315) (lf 1103496271203270726) (lf 11611185315) (lf 11611185315)) (node (lf 1630405) (lf 8191327255104513048646) (lf 1630405) (lf 1630405)) (lf 7382745150)) (node (node (lf 1695879) (lf 1008911876358930496) (lf 1695879) (lf 1695879)) (node (lf 130303739076749) (lf 6272559594774731063308) (lf 130303739076749) (lf 130303739076749)) (lf 16040714443) (lf 3326257)) (node (node (lf 117110136283269) (lf 1103489669972656136) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557064724) (lf 7674755343157132083220) (lf 3557064724) (lf 3557064724)) (lf 12691900407449987498008) (lf 94567329103916)) (node (node (lf 18143888236557) (lf 134703462531104) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691405487) (lf 104465953177632) (lf 106115691405487) (lf 106115691405487)) (lf 62129856929895) (lf 810731502655930392)))) (node (node (node (node (lf 286731) (lf 954846690732048408) (lf 286731) (lf 286731)) (node (lf 6375596059) (lf 1103486373450989606) (lf 6375596059) (lf 6375596059)) (node (lf 106115624272048) (lf 855785095276511268) (lf 106115624272048) (lf 106115624272048)) (lf 974947)) (node (node (lf 221195) (lf 954862085102796852) (lf 221195) (lf 221195)) (node (lf 1368229) (lf 6124994647185017716744) (lf 1368229) (lf 1368229)) (lf 58829174317131) (lf 3293453)) (node (node (lf 14026940553) (lf 116555749441620) (lf 14026940553) (lf 14026940553)) (node (lf 16040468655) (lf 8781325796003048243212) (lf 16040468655) (lf 16040468655)) (lf 5839167571) (lf 3342673)) (node (node (lf 819738705199775878) (lf 1103464382010146836) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 7010591510958326464662) (lf 6493992586751244533782) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101321375) (lf 102263910498362))) (node (node (node (lf 1335435) (lf 810733701679185948) (lf 1335435) (lf 1335435)) (node (lf 35736342700049) (lf 1103486374122078256) (lf 35736342700049) (lf 35736342700049)) (node (lf 14161633475) (lf 8781587019075087368230) (lf 14161633475) (lf 14161633475)) (lf 1728691)) (node (node (lf 95118293049477) (lf 8265096208204882935862) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515657) (lf 855758700152094728) (lf 1515657) (lf 1515657)) (lf 112713566560397) (lf 3326231)) (node (node (lf 14161207443) (lf 123152819290198) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 972878683977744396) (lf 11879702701) (lf 11879702701)) (lf 1098997070630109380) (lf 774702707851493400)) (node (node (lf 84122774184073) (lf 1103473178237517846) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495992472) (lf 1071957876451164182) (lf 864792845495992472) (lf 864792845495992472)) (lf 140752589668568) (lf 8053768199))) (node (node (node (lf 4630814725) (lf 85769960734748) (lf 4630814725) (lf 4630814725)) (node (lf 15235063971) (lf 1103489673596534846) (lf 15235063971) (lf 15235063971)) (node (lf 954875284410613892) (lf 909835988728627270) (lf 954875284410613892) (lf 954875284410613892)) (lf 8121139288)) (node (node (lf 647215) (lf 1008908577555529786) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 1071957875511640072) (lf 26941055131685) (lf 26941055131685)) (lf 5302214727) (lf 3227943)) (node (node (lf 99516339626131) (lf 8053981286) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170915) (lf 936830091722489876) (lf 12148170915) (lf 12148170915)) (lf 53332287348821) (lf 837755301926486044)) (node (node (lf 10404224882845128286218) (lf 1103489671180615706) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 35738356244535) (lf 828753601236353050) (lf 35738356244535) (lf 35738356244535)) (lf 61029808136231) (lf 8053981195))) (node (node (node (lf 1122439) (lf 1008900880974135340) (lf 1122439) (lf 1122439)) (node (lf 11611185285) (lf 1103496271471706186) (lf 11611185285) (lf 11611185285)) (lf 14027382921) (lf 3187075)) (node (node (lf 7600842271574581133446) (lf 105560633294912) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1062944631225090188) (lf 7231790286609372577804) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1712209) (lf 3227973)) (node (node (lf 7822230218758660702340) (lf 1103500665089097736) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098979476296319124) (lf 828747003898052630) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 14564368537) (lf 954862086109429812)) (node (node (lf 17594132414476) (lf 134705073340448) (lf 17594132414476) (lf 17594132414476)) (node (lf 105015911309487) (lf 118759604551712) (lf 105015911309487) (lf 105015911309487)) (lf 7584210991) (lf 7084369463003828371480)))) (node (node (node (node (lf 548899) (lf 83569595301912) (lf 548899) (lf 548899)) (node (lf 10671579287) (lf 1103496269055787046) (lf 10671579287) (lf 10671579287)) (node (lf 140750441873584) (lf 828755801064947750) (lf 140750441873584) (lf 140750441873584)) (lf 811059)) (node (node (lf 1269899) (lf 1008905280631341108) (lf 1269899) (lf 1269899)) (node (lf 12416508041) (lf 7674521149379438624776) (lf 12416508041) (lf 12416508041)) (lf 13893214411) (lf 3244303)) (node (node (lf 1543675923) (lf 1008922872280514644) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 747674506507845644) (lf 12819226791) (lf 12819226791)) (lf 1728707) (lf 3342681)) (node (node (lf 18143619768341) (lf 1103478675661520916) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651826838) (lf 8191102048734865047574) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 53332690018337) (lf 112159246712908))) (node (node (node (lf 1597603) (lf 7822239228152575868956) (lf 1597603) (lf 1597603)) (node (lf 87046200935750735069642768) (lf 1103496269726875696) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55530505150531) (lf 999900283755282474) (lf 55530505150531) (lf 55530505150531)) (lf 2023543)) (node (node (lf 7526974222789667537028) (lf 100063611895862) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90067113590792198824411146) (lf 6125057697579801018376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 130306155323533) (lf 3277083)) (node (node (lf 29139004465171) (lf 8053932118) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751766673) (lf 6493929535256949604372) (lf 106114751766673) (lf 106114751766673)) (lf 1098997070629994644) (lf 819738704125280280)) (node (node (lf 119307280507017) (lf 1103490770423824406) (lf 119307280507017) (lf 119307280507017)) (node (lf 34088820293674) (lf 8781505945485701529622) (lf 34088820293674) (lf 34088820293674)) (lf 7181475939) (lf 123154631426144))) (node (node (node (lf 10000375941) (lf 85769960849436) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 1103500668712976446) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027664488512300269574) (lf 1071967774337515594) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2105589)) (node (node (lf 1302673) (lf 102262635282490) (lf 1302673) (lf 1302673)) (node (lf 26391299309580) (lf 8191246156226359771144) (lf 26391299309580) (lf 26391299309580)) (lf 7449731143) (lf 3162411)) (node (node (lf 99516339658901) (lf 1103464381204840456) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388627) (lf 6493992585651732906004) (lf 12282388627) (lf 12282388627)) (lf 53332287348761) (lf 85769960259591)) (node (node (lf 102814874558611) (lf 1103512760925143066) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356211743) (lf 101166075904032) (lf 35738356211743) (lf 35738356211743)) (lf 61030076604459) (lf 702645112269930520))) (node (node (node (lf 1122313) (lf 94566053888044) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 1103512765488545886) (lf 1368103) (lf 1368103)) (lf 14564335813) (lf 3293443)) (node (node (lf 3288473613) (lf 954875279242330188) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 7969660049559096819724) (lf 3288719399) (lf 3288719399)) (lf 12396716465226540220432) (lf 3227975)) (node (node (lf 47830836387863) (lf 1103466580496564236) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307581975) (lf 738672804677025814) (lf 34638307581975) (lf 34638307581975)) (lf 14966939803) (lf 837769595577647158)) (node (node (lf 86321998758028) (lf 134702523777060) (lf 86321998758028) (lf 86321998758028)) (node (lf 864796144299327646) (lf 909831583300042784) (lf 864796144299327646) (lf 864796144299327646)) (lf 7449927727) (lf 819738703118647320)))) (node (node (node (node (lf 1204357) (lf 83570937593880) (lf 1204357) (lf 1204357)) (node (lf 14966579351) (lf 134702523826218) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 891813892429758502) (lf 5033746499) (lf 5033746499)) (lf 2007267)) (node (node (lf 42334217805837) (lf 98964100481076) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879620745) (lf 6051225685288554807304) (lf 11879620745) (lf 11879620745)) (lf 44535388921925) (lf 3178773)) (node (node (lf 1812127763) (lf 116555346919508) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 891789696731185164) (lf 1450033) (lf 1450033)) (lf 48933972254741) (lf 3318163)) (node (node (lf 48930482233367) (lf 1103490770289606676) (lf 48930482233367) (lf 48930482233367)) (node (lf 101717107974297) (lf 8781442895090918227990) (lf 101717107974297) (lf 101717107974297)) (lf 53332622901280) (lf 1008922871206674443))) (node (node (node (lf 1409359877) (lf 864776897073512476) (lf 1409359877) (lf 1409359877)) (node (lf 87046201075363972785569808) (lf 134702926594110) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 11953940565910645915652) (lf 8781505959779352690736) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8121147447)) (node (node (lf 253969) (lf 100063612026934) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 7674593206973476683784) (lf 102815948431523) (lf 102815948431523)) (lf 1062963875027697804) (lf 3244321)) (node (node (lf 46730922074117) (lf 123152416686176) (lf 46730922074117) (lf 46730922074117)) (node (lf 3691421747) (lf 8191029990041315360788) (lf 3691421747) (lf 3691421747)) (lf 52232641470535) (lf 83571944226840)) (node (node (lf 828746454143238280) (lf 1103503964563554326) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015911276699) (lf 738675003700281370) (lf 105015911276699) (lf 105015911276699)) (lf 15235301538) (lf 9060679782))) (node (node (node (lf 13221666949) (lf 810742498980167724) (lf 13221666949) (lf 13221666949)) (node (lf 10773132750418740527108) (lf 1103492972534120516) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13893165251) (lf 1071975470918910040) (lf 13893165251) (lf 13893165251)) (lf 7449862207)) (node (node (lf 1433739) (lf 918839885153534016) (lf 1433739) (lf 1433739)) (node (lf 97318390292621) (lf 5682263784414951669772) (lf 97318390292621) (lf 97318390292621)) (lf 14966989007) (lf 3178801)) (node (node (lf 117110136316053) (lf 1103473177297993736) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 8191102047635353419796) (lf 1482805) (lf 1482805)) (lf 66526426865689) (lf 819749699509993516)) (node (node (lf 12550627475) (lf 134701985955872) (lf 12550627475) (lf 12550627475)) (node (lf 34638576148527) (lf 999890383049900064) (lf 34638576148527) (lf 34638576148527)) (lf 58830449360938) (lf 774702705905336344))) (node (node (node (lf 1188963496369373188) (lf 837768494790950964) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10847144907794593103878) (lf 6051198663690790535176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14564237449) (lf 3227913)) (node (node (lf 5435957257) (lf 112157300408396) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 675616912067182604) (lf 4228243499) (lf 4228243499)) (lf 123709085573325) (lf 3162443)) (node (node (lf 84022336846697872777953286) (lf 1103478675124649996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957911) (lf 855766396733489174) (lf 101717107957911) (lf 101717107957911)) (lf 14094516378) (lf 100064886964278)) (node (node (lf 10537304204) (lf 1103492970386636836) (lf 10537304204) (lf 10537304204)) (node (lf 1581121) (lf 936857579513495584) (lf 1581121) (lf 1581121)) (lf 16040706222) (lf 7822284261949826400280))))))
set_option maxRecDepth 524288 in
private def p26493 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c763938d568cdb1c9c33646ff8e4e1bfa374c6e90e411c5e37487168e1f1ba438746f18dd21bc2364c71f0d911c56391871c8ddb1c8c38a46c18e461b02338c7290ce11b1639486ec8cef1ca436240198cee006233ac675003119ce33980188ce319c400c466d8cda006203cc0fb00ce01e2665c06b1995338e08f806919c536761018d9c992f026464b4c998132326205ec095017902e604a80b886e318d41b8449b8136126a144c07305110b2e04c82ca8587026416142c581320b12163c099058d0b2604c82c88a6318cc298418b80e2062a0c9c071032502de04a80b6816b025405a40bb812a02ea0c6c071031914de31985368a6718cc299452f8c6614ba29ac6330a690dbe31a836e86e718d41b9436d8c6a0db20f0c09703c134f60d88d3c990f18d46434c6980e631a26d0c31b1a35367e0d482369a7706546cd40799a7601e26cec08f023207940e540818b3602026cdc123031f01c40c7419180e206426ccc5e105d533ce17c810108020c9a36cccf30db134b61068d351a5a08d26cbc5e1097534d6106806b06ee34d2230c07508c1365606d85908e0b1ba438246b18e4e1ac26c9c08d01ee0b5402380a09b23045c0cb817e9b1f00d42274d8d812e086c6c24699806e113a13fc06b04fd034634c80d09b1701ac1bb8ce89b1315c42d94d87822213740774d858222137c0774d83905202926c0c33301dd35fe30284f69afb100411a4d7b8de619ea6bcc6b30de917ee1d283908bf317ec2fc4d778b76176a6bacd2d047935ce20f8d5a99d333a40684ccb85fa332a6b6c6f50e031ca43804cef81320c24077469380ce034434987270cf601f40038ccc8bf703b42fd46f781a233bc0c0469781a21a4c34b87270e4a19ec37b8d6d08ad35c61c583fc9adf01cc18580ee81030204689823c9adb002403e4d6b89da17fa63bc4ed18ed35a61bb86ac9acf0ddc6874d65807a029236dc67f0db533ee263806719f5358e03384589ac30c6c2ff4d5f862a17fa34ec69d01a13576033819d0301356e2eb849498f7166463d4d598cfe1c2a697c19d1a5d355e34980d09aab034434987270cf601f229fc53f0c353336666827e9a93019c6a44d538cfe1b8a6a8ccc50101353e0ce8d4d81f6352e03380809a93010403c4d47833a03ec17b86ac99ef019c6724cdd88020cb2369c59909f5180e07580e90c051ab603386ad0e3e1b4c13e8013000e3372356c0670d061ab467b4ce999d20a026a2c6a90d69337e00c80d119be19c236ec71f0db9350e0918d4180e2087c0c646ef8e4a1bba69fc24b05d934f60918d188dfb1ba437e48299052034234ac69501a131ee06884fb18f61a4a69dcd13046934e603380f3014201ec69bc67f0d1534d608f817e856f0ecc15b4d3381220ada698c3d5080534be03380fb040a08d40bf8d2d8d521afa695c70f0dd21a42694c6dd0e3e1a3a67ec09502120b9467e469b8d360342693c34106c50eee1a083ba9a4b190c691c5830cc9348610c83fc9a3f13842ff46a18d421ca433e4d1d86820ee268dc4e101dd3466038821d0706062a68bc34106c11b5e39386d69a2b09242e782828d9f1c943674d138d7e19fe392867e9a23067411a4d0f80d2034467781849a1b03ac1fe4d0b925e23ca684c92f10f11a263948688998f331c1944cfd80b202d2676c7290db133a667686ce90ab01ac67e48298d261c9c34346cb905220bc12e88548cf3014402981fc8cdf1b2c369866f0cf219ec37d8ce89a0f1a5c0684ce999d201f2682c0d108b21a5c681c7250ded34060388383032133fe369871f0df533f6124827e99f7107c22c4cf9883e150c22e4cf780f200140bf4cf581420c9c3448cf38e521b82678c09b09b603ba675cceb01a11aa639286a899df1aa4676c7250d2d33ae34c8c8902fd1b9633c86e499d3002422c46a58e4e1a92673c069008203ec0ce8ce580f233160688cc50cf51ade39186b699b333643654ce3841605fa670c7270d951ace39486b28de71c9c3794cdf8e521a52368c6bb046d1aae35587230da133760bf807919b71a9466cc7270cf5335e35e8cd58e521a82669c6790da533462db85d8999f040c11a4ccd8da6034433c869a9997092413e4cc9864e331e06886df198b1c9c3494cc38a9a193a660c6410cc532fe31d865087ef18e433143f587ee03a41fa4cbd8c66111c2974cbb8672105a042c085038932e6115859e996f18ec3274cb58c721992658c6351961194e2aa86529967143c2914cb186960dba657c24f007132b63218664995708c42024ca9845a1012653c3ab194532963228664994718cc1a6815f06dd32860bc837c993f0f1c1e483590589327601980350b7d326e05681fa99330c4c1614c9786220b1264ac64507b20dea649c50f0a413246126824b0795323e1e383cb0132092c18982c4991b18d41d3836c99171be4644c7230d55321e1a6836c990b03840738038849f09341278630990713b40774b6596d22cfc29e8b64990300d4212842702e20da431847198e4e1c6263fc12302d531f627a86f318f71c9c3834c79829609ac01c4c77861e18022d3c5a70cb931d6334865c98e7178432e45018a021424077492f8c72194248bc63d0ab2194a487c90f122e1544497490f8aaa156c4874c718c7e194a637c5130a2a00e2636c61306c131ae1a383cf076d31a612883110511) (q (ReplayFast.packedGroup 6 0x345c3b547778eee1db631f86508e830cfc3a04755867e0d8a3a7c3ad074e05a23a6c095012e07f239ac7350e731ddc1d683a70e721db419f8edf0e9e1d0609d83628e6b3b7c1d387350e9a1d5412e8d168e6b00b41d6801d074e05a41668edd012a00bc04b8b15168a2c645a08afd1622065c39a82750e8209745894b45875a0e9c016801d02d22c5406f80dd012a0ecc1fe8b4c96830b4416981eb178a0a745df4b19812a025c56f82d105a62d1414e8b40962b026458a8b1903ce07a45a34b19962a025404c8ae703ca2c62773c13303f93b8e04d8097168532863258ca09dc3143c2a985228eb71e3c770875b0f0a0d1c04d80970afa15fc3d985810a1a14443d38ee30e920ea43ba8ee582860d8a771c64b02f2154c2a44ee18f0a0d1c04a8097074e1dd40fe8edb82660d8a5e1c2591a2d2d0e288857e962b025404c8097162a2f0c0f58b429a6f16dc2e24b4d9db62d340f48b1c8e3f00f403d8d370e3d3b7e04a809703f53b7601680dd03253b6e0f281e715d93b6666d817e9daf016c05c4ed58be23302769c2b5076d3b4612982550c613b3e04882f50d353b3606b850a9adb133c20f845d1ada1252765c06b048619b2764c5cf08b53b1e08f86f69d8b024c268871c9d870c0c10a8d069d83090c12f4ebf84e63af61d4815b06e53aee02b8eb982120b7c05c4eb784320f040f04eb584960b0a759c4a1093e2bba758c3230805386e70d84569d5f2bdc0d08adc9d5b159c38b86849d570b3c6994ea9807a3a9e25080a29d4b01740b741cb8416047c0e54ea39b4a1a2a6e0c04d1b813a8604c831301dd3a7e07e807a9d3b147c2b146a18a3e1a8403d4e9b822e047c56f46a18d42051a74cc6710cf91bde03486f69d2f018401c4e95848a0b4c69945ff81b603642ff46d985ea0c9c36c8d329d270bd412282cf05713a46302832c9d1f085c09581929d1b08641e0831307e53a2e04f84a89d13176c743c3cd05660f12742c10901713a0e1f2835307893a0618683fc9cff105c6f485b29cfb143c2a785229cf716d430d4e798b6a171273bc335082d39d60ab836e9ce709b41b64e7182be0ea41b74173824a07820b6c173003e05b2737c5e90cc51f0649787c09cdb144465e4e6b86260fea734c58d0935399e288852e9ccb042c2854e638b6616bc20b8de90825398608580b89cbf14442984e5d869a0f2a72dc5110a6939661a683709caf02cc0ff4e5583b607f2729c55b0c9d394631c8cc29c9f022c0e3437d867e0f641be4e4d8aa2148a2eec5e90bb9392e0ed857a9c9318e43274e478a4618443274e4582c614d2721c5110af139060ac853083e3050c0f84e3f8aa2193a71ec3ad082d38ee0de81f89c7318f43274e378c66197271ac24b058938ce31b864e9c630cd420845df8b6e177a690c31307823482717c06b0df6340c6698d07001e09fa716c09309a61c72715cc9b01de02540fd4e2980b602da713c6890de9389622c8e239af601f2710c0690a8633e464581849c3f07ac0504e1d8086116470dcd7b00f5386602880b69c2f085c09581e09c2b15c42d64ddd8142377411b4e1382620d340f04e118802081c03c4e0f874a064a706c21106ee05fa705c67b00f9382610e818c9c0f010403e4e0589be1642216c03508c110ae216842b0c6134d61bb8d350d5609f2701c123035e0632563c2ad158d3806206865c9bff090c6a48dfd99b209f26fdc34b06d937e6265871c9bef01c410e80ee9beb00f4252807b1be734dc0514df18e1e13ea6f7c21f031537b6079803d00f50fe61fc83fb06a60f2a6f5c3e901dd37a618682211b09379e1108c829bcb05ac0b9812706d9378e2cd84f49bc3106c22b4ddf8246064a6d0c21d00e236826eec6890d79376e2768d609bb313a42304c838636320a6ebcd4b1ab213d26eac21d1ae5374e2cd8d4b1ba3344c11b4dcf894a028a6e6c59b046d372e0c08c890ce937261a083b69b8f0b9c32e4dc5868e0ee2368c71d0da1370e01982749b83147c0a34d45830235140e64dbf884211826dec3b107e536ee12782749b7301f466c8cca9b6f19fc03e4db58c6a0eba6d9cd17028936c620d84589b5f08746d6c123031536ae1e684049b530ec41ff83f29b4f19fc6a54da58cfe01ea36dc10b096a02e2213c6db00f9109621384250c61368e107871c9b230c6c1fd4d87867e0d826c1c2f719eb03dc02382d519e935ce091818c872f0674671438f871e18a41cb4d65859a127405c4d63850233fe67f84588103019c0404cf5811a33d26aec08d1b0533360358ccc99d301ac6744c8180be3202337c06d0cdd339e1028ce698f3056c63c42b781220ada6adc0ff09e91b4e26586d299bb0be466e4d578126356a6a3c0931ae534560368d1499f3134467c4d39811a34e2394c2051b211c9e03a8d868e4b08146ae4723840a351a390c4c91ac51c7e0468d6480fb019c03e407f80ce01fa03dc06700f5072e04781ca84fb01ac13e40a5811a029215cc0910571073604781cc83a3023c0e8445980da1162050c08d0141124e049849288af01b422b445d80da117222dc06d08b5073e04781ce850701ac141428180d60a020c2c069030906060348180830701a40c1417f80d205fa248c0930921028e04680a2814f023405344958126125215dc091057519ce39286728e271c9438946c78e4a1b1a351c7250d45) (ReplayFast.packedGroup 6 0x24f280bc50f0a4310e429050158b06167a40dc22d0452206a401c803107d3f2e1d68fca9c8b1134722501387420e3a808c2e105be0ac2807c1331a4d403601a802302dd0ede1ea83b6a01715442ad892aa0130cfc1b250078a0a03ba484c555121140162a78932a00719141ec8662a00307240fd45238a9a148a7ffc92f10b53ff649788d8925b154449641f3845a07ca7fcc33d078d24967fc89249ff70fc41c94ff98bda247a7fbc179175d24862f485f112413fa62878fe89feb3e2c0e24ff383b607ea329c63d0ca53cb62f48f2c9fe30f5446a4fef866a0bc27f6c92f124d3fae2f483f68bbb17744a54fe9828639327f3c92f126d112622484c29fcb050c3aa4fe39a4a24ca7f0c1430a453f7e6928936912734944494fdd8c2e0d8a7edc85d028624a27ecc5ed19813f5e49789429fab050c1b34fd387460e3a7e8c55b1c913f3e2ad854f0f613f3668b88d89f970cd420748038456200a7e4c22d03d9094612883110595202e2aa880a9f8f0f5468e4fbf9f7e16542cd89ee9f8b148c7e1c61906c53f062ad854f11293efe4f6859914e53c0607f8f009bbb03d46ee4fbd843e064a6e9c0ff1ba5020607f80809ecb04047b24f4d8c823d32787c0ff1e1d3bfe20e8efe9df7023477d4e91820a3a42761c06b1d85367e07d8d9e9c43084c7104d35860634d27ddc4eb0859320e04a8c829ea7011c7a94f5d80d63d727dcc20f03a13b060208ec09d93135c7644dcf81f2373a70fc0451c3d37d607c8df4856f0bfc15b46d382061b4a66ec10119b9355e2698d569a8f133c6a34d158602345267cc06d19f13dd62638f749eb701147ad4d71843a35c2784c12b1e1136461108d908e5301a43944fb7869a0f127dac1571dd53e9e7d38fb101713ece02c82749f63008401182c501da126a7d7c5cf0cdd3eb60ed857c9f57076c7d4c57b0c5e0f2a7d3c0d901b60b1401b849a9f4b13b418a80ee9f4709747744fa18ad616ca7cfc25d0b893e760ed8f789f37024c04885dc9f330d4c1c84f9782823b827cac6430cc13e4e0ce8f349f23336c03d4f8f834600fc7084f8d869a0f1a7c5c1911bbe071a7c4c10b01753e1e1678cf29c4b139c6af466f9c4a19ba77ac2491de93e1659c8aca9f072ce45498b39033e2ab247fce790b8a16dc47f42dd87960b746474f81924610e44804d39807a34e2641c06f020e320a7bfc59b09f53df6121830304f938660838e189ef7014c09181af02d53de6288857a9eef086c0b94f75883a127c2484c9784a2325a68cc12b1a313a7e01f8e9e9ee7154c2ab855912311e767b9879d0aaa1e627b9c55b0aa21ea27b8c33f0c353c162e78f049ecb07ac7b24f6f840a040437b4ecf9a661b747674f6d86ea3a327b5c3a50f053da61098f678a860602363c2d504860bdc67a8f6507fe1a2c36386cf1d8209f41af8375075d3d9616a80a09ec70a941b84f618646101a7afc2111e69088e11183269b4b369435f4f5b83d63d6a7aec091049219c27adc0f501453d660e087469eaf0ddc3914f559ba201ea7a9c2d501493d461ba8ce89e9f090c13e4f4d8bda174a7a5c5ed1e930f6466045a98b5219727a3c24919993d1612e836690ab0bf442a46e18cee1b827a1c1db1e153d06693878c9e7f24bc3a34f3d8c260d8a79dc6f91a063224683800d03013ce63ac822d0f293cde38086cc9e6b0c0c6b44f33840a2f02798c03d19c93cbe32a87469e5b18e43304f2b8bc202cc2614f0d84863c32794c41f09213b1e1058ec69e4f1d943b9825d0f753c9612e85c89d333a6403d4e25802e001c7124f238d8a19f2790c3cd1a493c7e0378071037d2d2e038806f1695389e71380a28a4f05042934f1d9a9219ec13d871c9c3b106c70e4adb9aa60ca256bc6c508752a6e03a807100de2b6c54d853d15ad30ae1ec8c2a9e3719042f686609e332b2c0cf8a9296972ce45a58a8300e201bc5f8c19715252d2e0388b3900de2ab259ccb4b033a068c59c4b4b969606645be46ab85061aac0c24a85952e065c5424ab5833a2fc2544c07100de2a6c55a819715112cee1ec8ca48ea306740d18b3a8e971d2c3a84f1780ea01c40378ba5158a06745f44f1580e601c41a583949e27191c73d4f11828239f2787c6810df2115c004807a9e1b0bdc666466f8cde09fa785c353078d3c2610b81b703193c1e1218f05860a09fa781c459019e09fa780c4f51b6f36dc3854eff898e127c77ec49108761bbc3814d71862e35c277dc2fb01ee341a77cc4310c613bde06a80d30846017c01c4ef585fa0a0a779c12f03253bc60fa81728edf0e8420947518e5a1cec0a187328e971dbc3a581410ea11dbe09e813b0edd3bbe04f81f29ddb16dc2e14eeb873e32c2774c5c51c7f183c3284d8f83f607e402b80b8978b16d42e14bbf8bce16ec2ec4b4d8bc202cc1764b47803e363a5a2c56d1cbd2d0618f86089633305c61085d718512c563ae809501320cd413682e88eef09b41b9475d8eba1ddc3c7475f827a3b823aec75d0ece1d7c3c287ca962719242dd861a8f0b0d1c3bfc3e11da51dee3248e7a8ed7026c04b857c8ec313cc2ce475f8f0a1d763b68ee30ef61dfc3adc63d1c7d1ce621c85c28e6b022c0e247318eb61cd439c876b0ebe0e9c3ae83ad0e620d1c7718761162305041b1476b866a025404c876b05d12bf62b5852e8ed709641d386510c7e))) (q (q (ReplayFast.packedGroup 6 0x18bc0eb8fd10cd23e9c32e4fd186a60d341ad862f03ae076c725857f0b1e026c84f80e5219242e27d4c1db1c9615fc2c7809b213e03646c74fa783b643142bf4e3b90f6097444f452183ae19a482883cb03f642640108eb91cc2105c71d85b285af0b5c7d38fa9126e143c2904fa983b60f2c1598fa7217a17a480e89049f4f249c0ed83cb056642f42f889229ec7074c84642d792563d8c479908910f2076c1e582b305ae07ea7cfc6430c8a22da7b1c1d703b60f1c1e582b3062624242c790cc995b1c04384492b83b60f1c1f383e91211244e1ec8eb0921342540eb81db20a2326c01480ef092e16347d64521924e148448146118a0636222efd0e70789141e2f390e484ab141c27f80ee83af42142ef81d704aa24f480589128bbf075c12a893d1c7224aa12ad0851ec6075c724900b1211075e30890850bbe075c12a906d1229075e656825503ae177c4878f9f0aa243844374f9f8b6e3e7c4354cad8caa09520ebd08503ad224e0ed83c683af177c656888903ae40c44494cada156075c2ef889321be241c2ac880c912739240ebc5df112e177c12a816506e21ed40eb90951959221e2aa8fc1110d177e84285df1ec6076c1e582b311263924434c5550ab621a2449c25d03b642fc86745df9ec6177c0ed83cb05660f1c1e68cb50b0240644494f63a10a09522efcf6304aa3f442ef4f6382ca3d8a656c27104d223e463784430a6923e613482710071177e12a863903b6323c1b8815721ba193a12ac2550bbe18bc4a48e4b0b0241044a345df84aa24f40ed83c7079a3f8a12ac25510e642c444b825d05b334dc4a1425584aa0b6443c85b703b640a443090cb10e214342c18ff885b3184412a90b103b640a41e383cd0bbe2274460825d05b1177e0ed83cb05660f1c1e688f9219e177c309848d21b523e60ed83c7079a40da12ac2550c2318bc865425583b60f1c1e68fdf03b60f2c1e383cd1f5209547d381f90b0204cc69288f908721994308852484ab42540ed83c707960acc8288255192e0f346478c9b20560fc412b84971f5a160485e85f1195a24d2815d09503b639ac86390790cd640aa858d0b1128a250c43990e18bd24392858d0b1069a43b2858d0e11f6a076c7c683cd1a4a42c46558818a1c30d3484a81db1f1a0f2c73583cd056641e42be848d0bbe438a7d4c86d21c243bc4478ef91162076c81442d983b6191419f82d90cca0acc2c08fa8a1df0d3487090ed83b6323c64650e192324384447886d205e249a870c34d03b63e341e690e0a1d734ac27a505ba0b62272874c6ff0d0d439e15990bca1cb34dc30482cf2179438e4798405046242ac4114ecf85ea3b3a663c1050c0a0bec66350e191c6101411890ab102541d60e49074a1bf157c2a88814a1bb158440550559d621f8a7ccc35320aa3e620ebc03303ad43260ed849921920d627fcc645194a186c1e68ff8a1b73eb42c08664a1b30d6c8284dc380ba370a86bc18d051e0e5286ac55d02823f12869c14106cd43462f490bca19f097416c4f3d9e7a1992866c1db203340642be4fa783b63e9c2be50cb83b6392c2bf908d211d43260aa80b103f9431e0ed90951cd641e42be90c5896207ea861c25d21830d8485fc6170b8942f62db85daa00f13f48034b4383b62d0a85dc5e30cb910ae2158460a17307e485bc1fb216b015c0b750b3a11e15fa858cd2511c93d8e7b1836ea15f04bc0c750ad921e193a855c3ab1ce942a62f490029cd70f2c73583c6a14f179c8375099804200cc84c50a58bda1822851c659082d428683a8362a13f0fec64f509d89ca126a84dc3ad038d42660b781f8a11b037483c4025812e0094846509780de071212bc02904ae0b040775095812e00bc828509389060712848c5bb0bce176a847c4e50b2142361e383c901320d62845c09701320f220ebc1d720a10d661ac835b007142264a8832310f1421e2198038a10b14447718f9d03b615fc27290790b21420e211849a9d1316ec2f88e8919813e562c18f94a10313cc3034edb82b215bc29b46198a1a186476d507f8bce181a83ec3e506a60e647cc83a3031941ee2f68606a0f303a41108c9ea0ef24bc48c504f8566413a76dcedb0a690b5e04e82d69dcf17a42ec860f0cc50b6e19182da85b30d9416c809d1dcd41d609981f8a09b0c8c82650738b061672838c3cd1e15182e191860aa0df0c8c304506d925a1952835c4f30c1941a612e8e789973160c65c506785aa0d9a81dc6410bda40ea832c1c92051418e31e8650a0c3015c05a505f845607b282ec1ed0b36129a82dcef9118141662dd8946a0af015c08480b4a0ab325c1e2505383ea14d2828c3cb078e0c4c162504f879a0f22826c22d080d412e2b78530a0931d5463881330a9a14c2823c51100c2017429a490d8aaa2432822c3d90805410e1fd83c4a08317c481fc6410cc140f61f88ea0a077160c33042db880e0b6c0f58366a07324244894d238c8a0f6469150379a4a225281ac25d1fa940ce7438662a063154444840bd80b202f2817c25d1a6d3be612e8d86885f10bc77c502d839215ea7f9c5bb0be217627d3cfa71fe540ae0ed865d0c4215ea814c35307ca0f1a813c09f05b1409602c80b6a0471d5445c45ab89b616aa810c4db0b61407e21c8fc382863f0a80ec5b70e71406e28c81df0af5406624685de9f873f0c2925005a00a) (ReplayFast.packedGroup 6 0x1ea43c390fd075a1e5459d8f6a8f13143c32185488f0f3c7c3a342338ade1e9209cc92f0f5204e4038806f04661ec42ab8f58846704e407380e30b221ec43d4807500e201bc2c18a9b177a2d940cc8f588273039c07185910f5201cc0388027003604e40b781950466160c54d90f118622ef460480fb040a3cd46924233827204cc11987988a8f01c484b42338f523f3c72387b082731ea407380e30b2204e42a382330ca61dca119ca9b0a2215e4246857b1cce1ea403886530f0e1d641198e41177a1d1c0ce8c088f0f072421a87a90266009c00d81e302d21e1c65e905d0f2d1e1e3d4813318123ce41b18fd3067e1e0a2a3c5110f5204cc3b887b10f0e14443b8857b039204cc013801b03c605a48248fc90f2104e628880e701c616442bd81c90f5204cc09c85830ee21e247e487910a8e0d8a3c4c5110b061e1e69387868a8f1ea42c180e300e6009c19f83410efa41f43c441398f5204e4883813918c2189c3d48b5f0a8e3ce25afc1390f621ea407380e300ea01c487e8591171214f460045478f6208ce2a687a921e2155c72087468273442c32a8bad0c6e04e411985470f4908ce09c8c610caa2eb463380e701c616443ca87a900ea3004118856f0e8d04e66308655175a319c07380e30b221e543d48073220604e42b7874704622f7a09cd10b175a1954630879501ce038c2c8910318561efc22a837500e601c45cb8c670ee61cac3d487a516d2065469283cd07b60f741c781bd17be2d7c119813919d530ae07280e300e61e0c1fd8c2aa2072eb432a910298cf039c071859118cd442e32a87b0975b1954566d0fd0f511e1e3a98e4b0f0d2ad65d68ab51599442626b824319fd31868848e3318c1442663087a9220f155465f87aca0933f4c824877c9fa7038c038806f004e0e8c7e983e503c205640df4fd380e601c47e9504b82b2412a882c56f1cbd151e287854698cf01d40398c6696d31ea487e80e701c616443d890f10f4a009c00d874702de15cc0a08b6898cf30c463391038c6e19842e787bea203160c39e50ff88a6115466f4c6198c20e843264c618f52039c07280e30f9a164487e87bf0c0217b463050fd8b061ec23dac3ad03891ea63da87a8a1f7096473c50f980ea01cc60f8543184d1896316862507291ed63da863d0ca21ed2705c0411d96382a87bc51121eb11f429a50f3a17a096415982eaa1e31e743d2854f0f693d960228f649d230bec7484f0f832e3c3a877c6690b61320e1108c829ea703dc7a94e1f81ea387a363c0f30d8d3c760358f1c99d701a46754e638cd2398a79dc0691e7533fe2e78cff1e093c3e1028b869c37010c03d4725833a3c3c6448725002a001470d405580aa32ba833d067080d0cc619b833101dd43b62b585aea1c70d441b748b59182418c45a42bd857a0f220fbc05b00be07da6c1cc3b18262cbc6c18c24a1bb025404d84c087f3025c04d857e804b025c04c80dd01be0fe401250cf820e02e2548c1a3032e2a42866c6b30cf9410631c90408fdb0f543f64bf183fe07ec0928ea49673017c0b74a8396722ab45f88a82a1970b3c20150c9812e02641e550c782aa018a61acc3518760b445974a9981362a62290c221078d07660ec8520a18b0c2416350bf8b2215f2858c2170319373e0248dce96a30d341b74b3d842e04ac0c543bb856a0eea54cc42300712a1e54c8b51150e067459e4b87822e060254ccab31532068c5c34ab3832e0664559509f86260b2a842d08510bd0ae62eb82b89c130e5470483909ec719946528f62a083190c820437d8c8a0df2763c5431d8d42661ea8404990b14640ec8c85212b42742bf4c858af215ec24d81d919093f8e5d58acb187630943918bee9bd737ac7f1508d91c60f544665089872a04be0978630a10b21fc15a889ca0f3053c01c506d869e0d4401c46db80b61b6a81ec21f038940660d48dd29fc723241f088aa896f23642f888d6896712cc25b4fb798de00e40a885309f3f18bc1c84f638c8222fa5b0cac316c2068c5f34deb87b20f544524c9b83aa15fa495c127025218c2484c6391f3d0d5e1ab83908f131e242c1878690030f547ec47ff815607ea290c5190af513fe1f38dea896f3f8c47144b38ffe15443ff855f10010b0616b854d0582075c33485b3096612dc1a6892a896f076c29081fb0c4612dc32e42c185ae15347b1835303ae076c1608c9b079641441e384ff005240f23ffc8e10ab21ffa160c1db079641447db82c112113f8e4728553100d3d8e4978f631fc64064432887b2152218280ccfe320323be487088c29f6f075c84685ac9ec70b5c2a681d70a060d340eb85ad1ec6076c7354e699c6a3eda16bc1d705ae18cc73486690cba178c0eb856b0967075c31986690cba16cc2598e66a0b73a3c0fc503783b615fa7d4c2d51a7139a67d4835305ae40dc0eb851103b6414401b8e68a06f0b5c7d4835303ae076c7ce83c720a20f2c64d8f630b1a00a47504fa985ae18cc81b905b0bc619747d4906d05ad416e82d906d83b63e747b18e6aa0b718bc65e50418c8224d2734cf9d1cd215fa81bc2d70ad6075a815c87704ba226a80cc89f21c2217a7fcc4bb01713f8e82d88789fbf075c3b7c66907ca1dba290c1db1256148216bc65505ad3e9e47c836c85af0b5c3118fa70bc619747d4c1d70cd20d4c3178fa89fa312dc2d84fa78c46)) (q (ReplayFast.packedGroup 6 0x4cc890884c8237042c236847906f2013408d437992ce27945088a3114ba03ec17b8faf1f1e298c6d08a4e8237147c1bc896913ce28cc4fe8a1300fe03ec17b82431bfe19ec33e86a119c21b1400a811d023609fc3bd843e86f3147c085841b06f21274256843b13161bac03f86f3167e25aa1bcc37900fe256c4af895d12c2090c67f810112e6368427089650a16081c2008593046a158c38b86c286f319ec34086f30dda37842b184c50b26142a12bc08b026615340e381e905560a9414c83a503823b740ca8837108a042c23c825713ce27944ef89db12b6276428f804d01fa0bdc1218cff1bfe01fc4f886811b421bb44f1856506f2194212bc10b03c63b74038861f0c4618840f28987093a13f4256843312b2085c70b812b04ae00e401d898b00fe259c4b5896913122cfc37986ea931719ec33e86f30d8a262452e8b3f14bd262628f8a9b087610745324959939e25644e8804d15363c8c03f49878216196c7c480b7059a0bac01d8e8f139e271c4e28243130e01fc4ac49878cf61a0c37986e5130e2cfc4e98e2519fe275a422c08b026615340e383a503d20aac41b81c1032a18cc2458845043e25dc5a38192930f28cc4e88cf31d1a29424bbc881093a12bc4bb896112da25ac4b4911b0b36132463e8b3e92ef00fc03f867b0de625dc59f8a670b36131c780497794ca29bc2cd84c91e01220602d863313ce256c01f807f0cf61bcc59f912d0d9627a2422c6570b66078c440884d045a3efc4f548378a9a04cc41381c0905b3c8425d48278c423a3c790857e8d9712bc22744a7896a38a20f4c195011604cc2a681c7074a1b2c01f807f0d021bb433e86890cf61bcc25381ff03820a9415588271d1e07a2413c65b05e200fc3198635106e147c2b2882d108a3e8c4134837906e261c0798976930f26144c48467167e261a4bbc0a31b2625da41bc9ff13f62cfc233883692ef28c451a847908ce2cfc2508a668d9704cc0ff865b0c6a256c4a982a5055607ac4ae82f112c21b2c16a8cbf105520de4c389fd1b2628ca253c48d0266022c2a681c7074a07047478195007e01fc33e8cd50d1204cc045854d038e195c0f48977023220dc6e085b309de262c07984a70145262e23c8984906f07a40ca803f00fe19f466a808b026615340e3868912ee04640a2867b0d6207fc41b851f1392270c4c2897908f2080c6e9898a938734e412e82a51385272689188569387276468b8d9c92ef270c4bb82a50556387c4e282d5139120de01f807f0d021bb42a681330c6615943b688369c4f03e459f84a11c4d44b659f84190846115c2648a6ea2570a2415851298c66242e4888cbf1215449e07f8e1a9233214c0a18918a24b212c0a08832a24718cc422855b10a144860fc81c703820e9474748e182822092448c04d153521363198635109a22440a18906910318cc31a88e11102050c41e50898c8a0f843314c01863e30021cac391072a0874844818ca23f15fc7bb8578a23b0afc1e54521843614825c4c20b0406083c5c4511b81fa446a1a1c34306c5446e080810515611b8607e82f5048a010416783270dc2097a88cc5990475445e03380fd05ea034267ac40105f233d284bd0971a9120de3e88837074a393a867c051219d398602c8e608b7317a42ed443785aa005c00486cd0d1219dc7a982630b7210dc2e148559d26179c42a511580ae39826fdc39d1bf53e7e3138f9e9f5f135c7d7511381e601f2888c20702061a72887c315059544361d0840e83d307a44e181eb12ed07a60f481e512f133fe26b841b19fd1dd63de876704ba1dd278ccf19035206745d5510b806605a2883c03d0141440e08f8180a1fb11e42d950f9925605a2879c11f039943c60ca818ca19b3b441614da59b4a08fa858c205033a01e264cced11931425e6a98326a10719a420a4b71840e2dc283ec3030e39417620f84cf08b13bce334856d038e16bc0e085310746087c779504989b6420a548c21b03c12a0610f81908f231e445488a809fa71acc35e46d9848a0b3c36c4d75840a35d40bf4fcf832e2baa7b5cc1f06ee3102378c6f10d2137360818dcc9eb304ac8584f4180a605ba790c4e30852118278fce2f08b239960088017199916ae2c685ab0af139060af837295b703f456d807c8d33018434c82749aff131c27b47dd80c209d2307d06d0072052c1b745c58c9e183c2e247db9afe1f742ad87da9b9321b4439855d0fc535fe2b0855f10d53556637852e997b161c0684c6785663722630c92f10a530c61d1840e87370e6c6584c2b873637ea604c10509963322600c5b721e617125efc4ad1cc92ef61e386230792026432e85e1193d2eb60828d7e8ceb10740278674972f019c6aa4b87807e04640f280fb039a433403d4b69842614ec5c34b6589aa37825afc4c90a7a37825a9c099062203ba59fc4cf083e115a59bc11904060732566c5970412367a350c03f0d412a6e20d8a898a3e10ea3c8c1a3033a2cda3c4cc2506ee31123c3c0fd00f90f463df8e790f7508ce1e88402827304e472887b10f0e08cc07380e30b221ea487e807115121e245a9819d167d1e260cc81a317111e1e013801b046606540b781690266039c07185910ee63e747a042338272039c07185910f5201cc03887470f0e06f456682330f063c841c74233837a15341198d250f120ddc87c47878e8e) (ReplayFast.packedGroup 6 0x2bc466d847514f1336e6b48d7915ca0c0c13d8aed22b6336c8a14d6994ce2bc407591551ad236fc5774d69808635a28aaca6715e20804232879b95de010c5cb80930f353b2603d800908b1299e6bc8ae514ce2b7410e8aed0606451c57a8ae102063b2453c84c90cde173c3018afa9d93451c57a84c914ce2b7410b8adf011e08046bc8ae500d62b84081821d15da0c0c6838d03043e2be407580e909122bdc29c8ec91ecf180457d4a67a28e2bd42648d7915ca08045338af715c2040c7b3854315f2088410d8aed15be3a6c1818377011e33ac0ce848914f1454e1578fce9ecf451c57a8ae10992040c392914e94cf2b8429e914715ea13246bc8ae500d608040818a670d5e1aa437e870f08ae3b2453280111a0e0bdc3044a67833e35e45728a671ece4552791cf2314f1452e1bb8f7ca28f453c8a38aed043a0864110915b15c22b7474d8af901f611e42368aef15e2010c7c88f68a28f1aac8a3915d15ba2b8407d821f15f20804200914b047a165c2418af6a297457456e8ae101f6085c56f808f043e2be46bc8ae5060601ac10086bb0e3a13548a98af0a28f457456e8ae101f6085c56f808f043e2be46bc8ae5060613bc0358201228e452c575847115e2135438e86df05562ba48b1c60719b945768ae9161833a2b828aecd7915ca0ddc1818ae101f63d5c6ff915ca2bf0a84571515d95c60a845744cdb99b6352a8adc21d15c2067456e4d69a29635e4572806b040233940478adf042e08646b451599da20b2a8abcd7915ca080410f822115ba3e4c5764d699ad22bb28aac37715d93e4e7c98ae0a2a713443cd515181fa453a7b3c201043a08641108add1d363d9c57c5143843a0864570914315b90e061c08aeca29f33e453c514d95c22bac0d482af14f1452e57b81a915c1451e8a38ae0a2930a645725147833a2b7410e8aed043e451632f8af8852f067414b8a78a2870e5c56f429185222baa8a0c0ff172d44fe10e8192a27b131c89dc41d09250a5e14b8aea8d572ba4141c2ab15d5003e108806906ee003c6838d0f0d9e004c141400f801a003c3555137a26e08f2097c12d025d336666c807ca27310246c85137832a06740c58adc9b530bd416790971b5234ca824c543209131ee2658c7a851b2bac1468ae285470a8c571513580de04340774385840e0be438e4187830e0e14899c1b915d5061e0db8186a26333641404187a25e061c57a512f899244a62638c7d95e21e6e7908af2870b13144ba81c7070e0dfc0c38af5099210ac5784187830e06241c2810f0f350e160c48071032a0dd463e8a79038e0e145729129225b11b457851298186033c26284cf09ae2bcc57d809b01de0c545738249224709f466c8d4aa2432bac1c28ae49d2f109474b50bf85ee1324036810509da139c57c8af301262b8410485990e3a1c1c26484f509023aca824c19315b93fc6009827c9eff03fc03e4f4795d23c8e1548aea9e030b3c1944edd870a2baa1c0c38115d539760488f469c7f2b9c7468ade9c63374c6bf4e178b9e135c68186cf08b2383e00b8f049ba704146e4c3051f5d36de25590489aff29e4151c2a315d535a656e8eaf1ad135ee5728d7985322baa6b2cae104063a3c56f4d119e0a2bc267cc2af15d531f60da8aea89f30414266860509f235941944b8f85ca1b6a463c36d196201740b548a99fe223b2451c8a311520f8446348a387b20f5445148c597de2ab40d08b7c914f229c1f088c4966706840d381a9166525ee50089fb094a25ea583c0fb1a212c0658082d3059e2c1a580cb0105a22e3a5b3c9610802259258ac8e31082050c44147db8fb6372254dca9b16ce128c57a4a9b894a127c5794a9181fe36dc4eb4a6f9f02251a533c2050a7a060a532c4c91efd297e08b8cea8e3f03cc38f4a5d80ae05c2365c05b0c661b2a51ac49f13ae175c3848701092527fe02f81708d97108c36549d7893e35fa4e9c20b0d6e07324e8c2431a69273e07f84fb1ab201ea450c1dd1f19211e37b8f3b105f005422b47ef879608641e247d58faa211c0a0882e8fdb1fb43f747ab87aa0f6445047a1939203ba0f0c13103c11d360b2874c8f37071c70781c08e631cc42a8855b0f551cc63cd85550f4107b611481ec81bf15ac29840dd81be03741fe87309393038406e809b012e42fa4e2c03d1af6444a4e1c9771629262e5f3819d1741261e35b81d08e631cc44c3498983ce08da4c3c0950132422c3ae83351c62196417647318132025c1d083c90e6125de04c80971cb9256667c8d791f71238601a85170afe2a442bc4345892e16342bc4137868a04dc1b1488189ce3582426c5e92111209e413888e908b18cc31a889f11c224a241bc6230cb6026404a90c905da1d723b4c4e70af11cde31986350ef21cdc0a08768904f10e4442481781fe03f451b477b8c2e0d821bcc6f30e21012e02591290a3e0de40a08819102e38fc2e1461f820a0c9a1bcc635112a18d42af87e484af0ccc20841e989d21642025c04b075a153409981c7075a195c15684168237090c17b827e80971534099808b038e0a9408d803f0096257208dc08b0a9a065409981c1038e0e9476e81e905320a9415582570236209c245863300b625dc227888106f2166c533896d225a15966bd807e86f3022c2a68195026607040e383a51dba07a414c82a50556095c08d86570b66)))) (q (q (ReplayFast.packedGroup 6 0x2b9c1d981b503a10a766bc8ae503222b74105842d15e2031c2e784d7053a0a8c57491511ade0ddc29f8aec85470a742168af11af22b940c88add04160454184830d15ce2bb41d98377092a345214ec42d15e235e457285cf03222b7408a8027005a1a4c688829d01e235a48a88d0101de2bd4574837709be136c5768aeb15f22bcc2048dbd12b10a762168af109ae35e457285cf03222b74105808f00d2031c34d869d19a61bf46b7829d15d20a8c7828a79002e001c22e817919c90a760c88add1af22b94575842d15e2135c10580c7011e01a434d8cd30b9e0a747838ae29adf10b457884d703222b7410580c7011e35e457285cf19d134462168af109ae35e457285cf03222b74105808f018e0dd46748d01885a2bc40c88add022a009c016869301e235a40778af509be136c57c8e2115e514fe186831315d22b9c8a88e5c89bb064456e8027005a1a4c26e442d806a10b423044dd9bd204445768d6f06ee2b92216c19115ba031c08a84c509d2138c26e8af915e62bd410980931ad210b429f86f6885b137457a8d6903222b7403484c509d22be410980c709c62bcc049871d0cf610b40bc853b15ee11942398aef1c3629e2216c19115ba031c08a842d098a13a427184dd15f22bcc57a8213012635a4687853b08e22bda63ed1511a95172e2e5807c8ba31e1c2e5c00704f914fe67c8a7908e23aba275c46d15e90ed656e828d840a2b820dac6b50d9e09241bb827c832306d41468afb061e2ba40958adf06362bb418a8ae7076645441da811515d60abc53c8191032a352c33d86b103a106460da828d15f60c6457284eb062a2b9c66583750d260642275c1b5051a2bec0958adf06362bb418a8ae707660ed408a8495892a1b32146c4eb0d9a06d41468ae906162b941848ae7049234440da80ed085913ae0958adf036a0a34574830d15da0c2457383b3076a045424ac6b303a10a3624a8ae502562b7c0da831715da0c4457383b3051a1004570428da2a21b6414642a3a2a2173c78682a2892b31f48a883b500d604ac56f808f018e341c0da80ed006a118470b8af0876b04ac1c0c38115bd06d601a81b5076a118457843b5892a2bec01680270d2606d407780f11e462b940958adf018e173c26b83b4892b06d430043b587023c7a107c38315d506d67918ae51c1e340457384c5036a2bb4035812b15be023c06383b515e213a427184eb15f22bcc57d820f1c5a175c34e867b0e0a12521dacf2315ca383c6808ae704921314035812b15be023c06381151d362bec27684e715f22bcc10780d11a0e333435b8d030b9617447dc8b3f076a14fa74dc249098a04ac56f80c71e0a173c36a8e5d0dfa083c7648af9083e13945794e0f99f229e407e86aa9a0306d45768d0115d60e0c6b24d01898a3c8c572806b02562b7c04780c701a21a6c68386b719a6340c74d8afb1a02138c57885cf1c1e3b2626284589a0304ac56f808f018e13147918ae500d6034435b8e9b15f6341c681811500662bcc16583b11f722be42748af10b9e107c22c4495898a125420f841d15e22bbc234846514f234046a54e9b822a00cc2768af91d363ee20dac12b15be04b408a8033079a06d47a886b71f2213b457c8fb907663b227c8c60103693d460da812b15be083404780c71e462b940358f3b01a23d1e26286009e77009c016869301e235a407784e115e906d6013802d0d262bec0da80f11ad203bc57a84df22893b2679d8ae6836b2bec8a28c7d006a37645788aeb1e462b942e7806b02562b7c04780c7041a341c33f8d031e8e2a040ca81b51d9229e27a3cf2315ca173c0958adf011e031c1068f5098fb135c2698c7c9e770f1c1654f239dba00cc1444e9b87620b2a1c0c20315c1031e1798033018e0e04144429782fe0a5c5704381818e0a4457482f90701031e1798027005a1a4c572830515f6031c16ec5ff01dd031e57282fd15ce0bcc01982cb060a2bec2738af309d62bc420f84ed15f2009c17e8ae705ee2ba41818aed0192031c08a8035003e00b41d8835907822b7c7dc86b505ba2b8c121867300823c8a680c1950d263abc6808aea9b1708245704c7b841231ea393c4cd09ae134c57a8af115e6026c3934d75899a0c1c6834d1b89ae173c22c4cdb861e346a533c0fb0e2f06a403d43018daa338437e867b08b2002403f42b986020ae2357cf3b08ad1a4e8a38af51ad21a4c2658af90d5e455c53c46af94ce2bc47c88d7915ca451c57a869309962be41108aed043e2b741bb8ae104363a6c6b4859b033e3d1c6ba4693a28e2bd46b48d7915ca080466d8ae10d2629e48a18d8b15da087410c822115ba3a6c57c8599229a455457b853b0dee060418286af0e2e0fdc2b351558d2629e4533847315e145365338af1033e3e426c5d14715ea35a466d869314f2450c5708a6715e235e4572806b04020c0c06886c11b162b7410f8af90b323d1c11e847322993d1e2008f46a29b453457b4d8b9af22b948a38af51ad2450c10083031b15450e8a38af51ad2299c5788d7915ca023c0638adf042e086410d8add15da2be4007853b1f2311cc57b469395c2451c57a8d691af22b94349808f0006003456f821704322b74576819d1f223832349cae1228e2bd46b48cdb1af22b9410091570d262be418182f70b322bb48ad8d4b0d021b04201823c9ad303fc8a74cdb94ce) (q (ReplayFast.packedGroup 6 0xc5416e8afa870333e453c8c7d0d55062e0e8819115e21aac6bc8ae505ee33e453c91510f3607443558d7915ca0bdc67c8a7922a2019c0c58d0703222bc40498af309c636fa0c5ccf914f21aac6bc8ae504922bd433f828d15de0644578846503150a360218f7e83a3074457a8249832244b20e8c191225106162e781848323064457a81d1030b061457d41d199f229e43558d7915ca0bdc8a88fae832311443558d7915ca0bdc67c8a7922a21a4c6e9828d09922bec0c88ae701320c54077807115ba09241c0809303a10e06033871d1a0e2e5c34b867b0d9e001c6a5817904f90926108824915d906466bc8ae519f229e43558dd315f61144146842d15da0c6c0c8824915ba37dc04b83808493084c6ed8af8832335e457282490122132467c8a790d560bdc8a88067001e1a4c38e8d070d2e19ec3678d4b04fa06540bc8190885b35e457282490122132467c8a790d560bdc8a88067001e1a4c216871d1a0e19ec3678d4b04fa06541bb8190885b33e453c86ab1af22b9417b9151001e1a4c1088add085a09f4670867b21e2352a216c21115ba0dd46b243d38122019c02082cf048a01f433d86830dae1b947498d3306160c9c1e985eb0e390c66166832886170bd478042dd89de2a6c548841d1efe179c33d86ff09250b2e12180411efe098c154c6c90d050a8e0208cd8852f0bec6834011899208140cf853d052e00444234297833e0a5a14ecd21081d0a5e102853d0d5d0a462648db0851b2bc4572829115c60a3457d8dd3229d0a4617b806d1ad2131400786931c622bec27384ed15e62be4049841f1b161a6c38e8d0719a619ec681845720920dd42e58d7e851b0bdc2738af309da2be40498d69098a42fc53c80411b162e5a141c29109d22ba4230842115de010c2148af309d235a403e8a910c0a2bec18c828283170bdc8a8800f0d2619fc3678d4b0ba20654757837503150a0e342870f098e36fc7598bad1ecd06460c68adc830b2bac8a4828315d22bac57091510bca13bc349806b05ee0abc1528a7915c6090c2418af7035237fc6a483750cf61a0c36b86e50322458c5768ddb1b522be4573818503a3389457941b59d6e2b7a0c8c5e50636458c5764177840e05da0c2c2091d8905de200823c818f044466d402d95c229e40ce80c3019a033c0168073018e2b945748aeb02ee2bb489c83750d5905de06180cd00e63cd4572402d82ee1a4c016830f1b0905de04d8af3099e44b2063c19d01860334007869300e62b943918f5706ea2bb46a58d910d020ffc36091370b26031a016cae114f22ba40168f46818f13142c8402d86320c6c5728f5715d9003e2168af1036a2b7c00784d5099e0b7457c400f836a2b7c0c88add018e0454013802d0d260a7457c82cb001e05dc57d82a309da03bc0c28af51b1a043c5708ae914f206747b74185801e0a7457c82a305520b2c2168af103222b74063811515c2081439286f722a629e20bbc42d15e205dc57285cf053a2be400782a90596064456e80c7051a0742007c2cb02ee2b9414e8af9036a2b7c0c88add018e04542bb8af3012606140078afb06362bb41088d66801f06140da8adf053a2be42bb8af3059605dc572842d15e2064456e80c70b9e003c6b68aed0bae0c4c573418581da0b2c14e8af903222b7408a80bf1ad2454457a8ae909ba0c3c184818515f62b9c3538701052d0b2e0bb8ae5053a2be42168af1059635a48a882a915ea2ba407684dd061e0c2457d8ae70b9e3bd479b82968597064456e828d092a064456e82cb02f201a40638d070cfe352c8a742cb853a2be4165830b1ad62bea185c17715ca10b457880c70b9e125467442cb853a2be40da8adf08ba05dc572819115ba01a40638d070d9e0b2c57d831519962b9a165c42d15e2031c2e7828082ef0a7457c817706222b9c18c8afb0122031c1858ae922a2064456e8069062e2bb4108869d0e0a0a5e0da8adf085a2bc42bb8d4715e505de14e8af903222b74063811500660aa40bb82a305120dd41468d0e82ef064456e82cb02ee05e414e8af9055201a406381150546034464482968597064456e829d15f20aa406381150066125414682ca892b0a7457c81b515be117604982dd8aee2bca165cceb06ea0a22154c027005a1a4c0788d6901de137c57a429d9af62b8414e8ae9085a2bc41658afb0b9e064456e80c715d60b7407d82a885bb084c2a181d085970a74574830f05460b2c57042a3836a2b7c019809105462b9a165c29d15d20c3c79d819115ba084c2168af10a86031c08a86f7033a3f3c154c2a914f10a768a7915103222b74109842d15e2150c0da8adf018e00cc0e885cf15f60a740488ae7062a0a8e0ef82ca853b064456e80c7042610b45788543022a458437b41d19c5e399422e41b5836a0a7457d8d7915ca064456e820b011e10b457880c7022a009c0168693061e3cec0e880ef226a044453c8ae115ea06742648aeb1d8e33ac57c837506ee44e457641d1853a2bec0c88add0416023c2168af100d2031c26284e709da1a745798af90dfa0a8a0dac29d15f6064456e820b011e10b45788069018e2ba48a881d10d3a1bf40da84e709da2bcc57c82a3883e150c22b41b58d260a7457d81b5005a009c16e41d1836a0a7457d8027005a1a4c26282dc836b0a7457d8d7915ca064456e820b018e045418d831515da) (ReplayFast.packedGroup 6 0x1fc44568559116130f62c6857c9873322c3904c13807e03ec0d1807a8123024417a8d0684bf317c6098c5918a2097c6124c099bc2010c2b24bdf873a32c25d6c5811e35186621a8618973315bc7364a7b833e29ea5c3cb870d7d2e36133826f00712e1e354872096d32da4892813d0276223a5b4c8130fb2050c3f54b1186822c4217fc30305fe305a5b2c1e521312d4e31486230c5e45620aec12d227d05360a6815d00712cde8458c9e8f83080c3e049078c82241a2dfc2030b7d2cc602186c88023040c0084a6582062992470c49911c12c1e1028b06965f024488b4b0581fa352a580c4cd17592b8e0198ae295f715ac7364af9899e3ca257bc49f22792bd633485ae95e713246f041878222061a578c03d22252bbe26d8bde8337066c5b44aed8a722d92575c1e5166d00c60398b52804b00c401244a78216129a02ac06f00a92ba665a8f6295cf13346634ae58ada398a571c01f190902060d480809567066c5594025803a00924c4c05d195d1f0607a89888e43082c88146d589a2127c2cc8f75195a356a27cc5b30cb212ea18cc6a90d9e3fc4706427785a2441a12fc25f04ee2cba12fc2431e0a338433d80471efe2b2c12f82ad187509de1218f050daa1bf42e78291189a1b3c371830504b209dc27c8c55095e2b8c61d82b1020a181418c90ce89f3090c78286d50dfa173c1488c4d00b61f0436786e30e1e0c1426b841f19f61c845658c3b020e041474884f9199a089c5f747c18b9e1f02571c5cf1e0e338433d872100123dfc57147218b9e3c1c36a86fd0e422b8e1568aca95c308647504911860a244256fc3e11a492276497889c95bb19a473f83809537110c2974a9987420e02548ce671b6e390a53cc1791611262e61c8b3105a230f24bac959129e17c44a849598bd217b44a6493193162b0a366cbf3175e06745674437811a019c0798f3084bf090c03582d5008e023436684370d1219dc3388d93026e097a488c4d70b9e358a483c5bb0be217523eac7d516022c120d5c179035523160ed9050911b2f645ca819d1579222e1588317862e0a22424c21907f5211e0bc8ba0906316d439c480b9016156c2a78870901f3d2c430480d886a2f12405c86910d91bc6024843b0de2028a3fcc1630a5a421a392c4c90e491fb610282368fcf06946e045bf83462e1a230c4610b7e327401081688fab02745808b8d05aa2e623cdc021006605aa393c36b1d491c8e3ea8723027a050c3f34723901e04ec445471187520db2382c3a916a11bde2b187110e261bcc35f8457019a030c11b437989aa165c29c845706f2158a36cc10108020ecc36c46c9959a344c53346af834a373466b8dc08d5b046435046ab8606450234ec4d109211a5e0758ecc8d2707ec02b81f883fb017402c81fc8cdf388c59f45eb856a42422e8cd5f1ac20f122e5c057016d06ae09d81aa892b058424a456183120d4c7fd444d889a14d229fc229080913ae1368dfa89bb1784178449584e63962230c035004605a222ec45d027a0504418445d909204ec446442d90f621cc279886688573dcc215855f0ac2241a215cf7312623dcc2ae8910870f0e1c40e88130a9e20621dacf831f090e1e1c390df10190e1e2ad880a870319a4209437f842a302218acf1911890b7608f8d44852f416c0df42839c9640dc290908e84ff08842c8427d84e6059c1b842498cb212ec260810b0169083e26582150e3906d6080829683231fb41ec83e10ff1062e0f58cf4830f0c3c19d4185820637e2062c05b153102ee25680ba805b12bc76b400f9af62bac00782f705562ba2007c00f19f203140c58113005a44b2062c187001e03340c28add031603c406c8cf914f21a4c088872715ea2b8457d84cb018a067457c8ae515d644e479a8aec830f003c1ba818715ca44bc0c28add031633e453c8af502222b843918ae8830f00b457884eb018b00b45788cf914f2132c1418af8805b061456e8cf90992135c26a8af515f600b457c400f9af606440c28add031603c406c8cf914f2003c349824915c6090c16e867b0d021b5c67086c104fa0dd40c3820f15d236a457380c507fe2b841028b0719ce078c04781b4818b33e453c869304922b8c121818b01e203640c882dd0cf6338413e8375030e1b5c1078ae91b522b9c13f818515ba03147468f1d04162b7a16ec24915c633e453c8041030a2b740c580f122c201ea124c2a515d503160c28add031603c467c8a790122023c0628ae715be3db4356420f8322061456e818b01e233e453c8ae1040a1ab457583750812083c048808f1c7d083e0c28add03162b8410280f119f229e40338d5083a319ec6a541919af6061456e8aed0422062c0788cf91f2629e20c3c18515ba33e48b08a78830b003c3498193224207440c88af1031633e40c381850225061e0e88ae905ee33e453c819115e2003c3498193031a061c0c580f10cdd07460078693032607441078aec83a3062c0078693032606340ca837501e233e453c81d115ca0c0c6ff915e83a3003c3498edd032506460078693031a44cc0078693032606340c580db19f225d40e3838706fe10aa0c5c19115e2062c0e884e91b162be20e8c18b076a092457a81d103222bc403a86ab1af22b9417b8cf914f2003c3498193031a0dd40ca83810cf63384665827d05022b9c00380991e4236fc0778af315de))) (q (q (ReplayFast.packedGroup 6 0x3540738335016a01d4038806f0eb61d1c3b287590f621e0c0bc8ba515262c2401e8af1013e19f43cb86c5088e2e8c11cc41b087508be20d9108834308bc0d08e510a8d08be11c87a50f62143c037807101ce0aac0df81330a4608ba11cc2390f1a08ba11cc22f0a9a039c15082ab06e6390409987a519661ec2117c07101ca01bc3da41c387520e02073c2390906039a0d0c3ad01c9039e0e181a10eb6039a0d0c0e5074208ba073c1c3034208e407280e701aa0f441d082a50f9a1efc3c183f31e4e13742858bad15e906860e180e500e201bc013801b03421d643b9827902d21d1c1da83a10e821e0a13cc0e5075a0f420d0c0e500e601bc0d0825905620e843ad41a1838608e4013801b034209e40b484790a6d09e60d0827b04f2151a13dcccd01c906860e1801b004e05c411c84ef01ca01d4039807100de09ec1d682a50e9629fc5ab8b5516b22d6c59a80fd05ee06847d786070e8509ee072822f847e04e20e1c0e5074e08fc07283a704721ea413d8483038608ba13dc23904f61ea403780e5074e13bc03884830f3a16742d18f190f6a44020e0c1c10c9d114e31b8f150c7908e649780e500ea01bc13d877307a20e843c187bb08a63c9c3df85b50a96122c3c687a50e721e5c79582388a971eec40687be88a709ec07283d107421e0c1f9cd870ee50f46039806f056209641e8427b8f761efc07283a700e601bc87d82b084f30394013801b0e9d08fe334841684733f943ac422f80e201bc18a87470ca61cf2112c19d032e255205fc23f017e08e20e0c5590e7a154439d41ad99c219ec3c3413f8992115a072c13f0c02039209fc3f30c96039209ac093011e2dca072c58507e603943c6816521ed03963ca80e50f7e07043a3863b0f4a04fc09a81410ee60e743c1822500e601c43d8817916f203941f987bf03821d1c3d2863b02821dcc1ce87830f6205e428786490a9a152c07283f30f7e07043a387a50c7605043b9839d0f0609e40bc8795027e04d4112872b0a9a01c403284530ce219f40d68f7f0f0e0aac2418b9c844b1cac03a807300e201bc03281a3032e08bc1128a95151e09e413d90ff0f6118ee3d287b103823b843a345858b0a1d640e085850e5a245c3a9458583820fcc2a68f2f0b0a0fcc2a6863b0f4632dc3d2463b87e6153409e863f027a391a2c2c3f30a9a03943c6839d0b0a1e0463887be8b0b0fcc2b587a903821e342a680e500ea01cc038806f073a18ec3c187470e561ec479c817916f22a2c5c0827b08aa0a942418b77170a167c0208585228118ee31d8cc307e5192e2a68cb687e70fcc3df83f30c03418c3d643f3997e1f343dd83f30f8d0fee3008b8a87e701d403785e70c0e13bc406848a879f0f3c8658c6a838303941d2864b07e61dc407283ab00e201bc2b781c102661db41fd47718eda1e9226ec0b309b9192e07283ab07e61dc43be87a90a1e192c3298773067e1efc73d87ba8efb15c40378071038204cc28787551c9a1dca3b8c7b10eb71db41f9c77d20c61e0a0e1c56f02be070a072c0e51e7e0fcc3b88b7d0f521d6c32987988eb701c4037875a8ee30fcc038806f0f4a1d6e2b781c487e70394038806f0eb61d1c423875b07e61dcc072874700e201bc3b88157037d1dc63d487950eb61dc479c84048ee301cc03883cd071e0f643c1475b81ca1dc43ad4b7d8ae2151a3b8c06f00e21dc43d488478ae207123b8c8470ab60fcc66c8e390ee1211e2ad8cc687e703941f9884706be04e2423c133108e15342b88f2e956b082411b484783861d1c3adc75b0e790fce1af851b01ca009c00d83f3108e151c39e816f0aa22d8a423c0e507e601c403781c50e8d0fce2a68e470f621d1c2b88e7d0f510396038806f004e006c0ca83f301ca146c0b78a8287f71d543b940e587e61e54038806f125e1e943c68f1917621e0c3d8879501ca038c1ba83d907f62e823c6c56b02711e263c48baa8ef3120c2d8463f9dc21ec21f9c63f0f622ad431f87a507e604cc770463f956a1de431f878c8ef306541f98133156a1de478a86370f1b193c2acc55f0ab21e623bcc77d0ef2154c65943f381c61e54072807100de0ed45a88cb10a9a0fcc72480710f621e343c183d5108d2ad63ca80e701c601c403783151e2e15ac3d4823116fa336c3d885430b222ad266dc07100de0c542a68cc719b338cc78a453582ca14d4622c62f06dd2ec603880731b560e3a5d0c07117622e8429e8c44976301d403980711ed62ec23cac92f0f29335e31883c321993336657806f1de604e2663c64f0c7b18f431f877c995f15bc65741c380de01c40e14caf82be39c4317853090df0c4c5a9486b81da0ff2434c86910de15444354cad8cae105a64fc4d708b5322e26384a109ea34ac0524c858ad614da63ec43909510e1e215838698cb01b426b8d0498bf18c428cc5190a2e00e25e6cc5f0c0a30ea5c4c175040a2e241098bcc97930ea42074b7f840a37325b8c4c9099a131c6324b6d899a181427d490f921e251449c854f12512dae5b5820304162de25b5cf3316d90836106820b040a08445e4420d96d6080c1068b7e96d72dc45b54c5589ce126a628c0991f4931360478da2877f08641df81e08fe703f403382fb09ae33923f8c0f31f5d1fa643d8fd910ed1f5e22e87d702861fa22a9c7f10aa61fdc2a887f28aa7154c2af88b68fe3) (ReplayFast.packedGroup 6 0xdbc02e8c7e91cf32cc493482d92ea4222408c08b0a06204240dcfc716ca349a408c48b0bc220b22a8c76d0aa112a621a84a88aa3154432a42ef8132025417748039c262b723ebc511212a3de21e7c3cf1cf111763eb845d102108c6118881b1006239a226c62f089901d61a680748e9b1d34572406f8ed601ba571c10516d909de0798276907f040c41f47d382061f4a392c0fb0e4914d63a685348ee73b8c3b947a98cd21ea2437c03515c50ef61de886e82bb0e240ae463d8a5218f2355c0410d5528d62638a348d8f00f436348c78696231a4e9c11f13a50f4e17a83d296af03ec6d2466f808619ba356c1a70d590e160808384830b08240c2485181fa425a41fc4c91bc51f4e10491188ceb024c33a46a1834e1a82118c83f0fa608c44284b5582ae0a5a5a5cd9b21c6063a59ac7ef20851eee3d2849b01d605cc3dd4afd80be113a06fc0df15f92cb631c90ac965309542d844538efa114c1b9444d869e1df422685228ab30c8c69843ab8756148c2ac4515874e18bc28a851300e5037e22584430efa09e406f47538ea6075a457c5e91f290a5e1d682968f5b035c3d645598ab200cc03942e585ca3a12456c18f1b36145429845ab8ad6399c73685110b5626e4221849a91130714594913e80eb0eac03a8b508aab09c475e45518aaa154445745558ab61552443c887165a22222aac55511592cb62ad903096570cd43ac4b29838e048c0e24a9b888e130a0a6c56f0a6215bc54d814c921b31a417548b38ab624322a8c5511165056e139815b1cb12c26805903895cb0e9c29a41df83be4362570c3bf04322b760b9836e8a6b059429a836f1573112c2218522952b05841388269151d05861b6837302c2148a547c0290a460dba424c34d190e29fc4248c8e94ff0d346438e350789057e0af910486e30d3c1b84a798ade399a3c6c5810f1926e63d28e5e936f03a41f48e68925724ac0b5498f81d2009a4c4c3e5081d245e1d088f9866a08fa423c3531d11203620985af072616ca3fcc0d901da142a3f8c3a307da06241c747cd9e4212f23e3cacb16c6068c5f747bf993a24aa3b9c56f1cbe1dcc733454b8886152a3ddcf7909ca1e923d8c46121f11eb60ea8d8e8f5315b42d947a58a22447a3d1c0d71b291e8631985110c611e761f783f101dd1df60b3877c8f37164410d857e8f3302b4077422586a608941e3479782aa06fa3cac02903fd1e362468e428ee314443b84783844203ba3c0c2b70b651df60a980388ee7110c0a647718c66411c6dd439f88a630aa15fc34b1dd60e7c15f836c8ecb04940b5475b979a31623acc3ad047d1d4e1a683a71ce50f461d683d08e9f02cc0fd43e1868e0f84650474b866a420a3a3c5e9025d18fe76f863f15e91d0e76882c8813f027c53c473f82760d9a0d5c22b0aae06aa39ec73d0e7e128424f8b288e7f31242528b2a8e7b2cb462984a318951cee02080788e6f05945ef4733816a12f21b8c79b06e1168e19c85a28037006c628472f8036317a28cc01b0a311cb600d89888e57006c5c6414d80360532325c01b15c118fe00d8adc8c7b006c3fc463b803633c2062c01b0189183e00d8e96818f006c063460180361e822d1c01b1b01161600d8d548663006c19845598036183a27fc01b09fd152e00d8fb68a47006c836425580360952280c01b200d114e00d88f886b3006c1ac4409803633ba1f9c01b1d410f4600d8ae48773006c71543a98036379a1c9c01b1bd10d6e00d8d8c857f006c63c40ef803603ba15bc01b0a0100e600d803884f3006c63742259eb20e4a0e0c34d075639ca0d0d02d077104e683a8d1c825f300430440e7879a0ee2072c50f1e25038e317903681ab0d6c1a6816880eb052c039c01b1f4d01c602180fb1d3101be00d8fab1c960afc28c4065888a14ba015c04705a609140508d29056d00a600d816120f1009e097818c8037038c00d813901ca0684013802902de0e9c038806f038211f418a402981c604e4015801b089e019401480e301ca09e407381ff09723802032c06501c610d407280e7066a06845a583d080cb039407383a7075100a631a80e701ca0cd40d0802908122d2c29187468053035407380e5066a038c13c81ff005a18d421a81a100e601c4037901300ca00a403a822507a31cbc39f8f250e6501d64c889e306ee1cda014c01b0c6a039c0728335005209d413c81e307fe01cc037807481c7039c15580e280eb276c4af89f3008242c2032c07500e601c40378065137226ac4c789b712ae26d404984cf01f600fc0d1820719ca0c0c4d740e381ce038c1e882a100e201bc5c88ab9033a2f5a1e8c1c107a1038e09c83f3034215cc12c83d101ca039c6438c2b01c63a041c043f387a2070403780710629070609c81a10e8e114c0e043d187a215341f9801b034204e4013816f16950fce0d08f2e87a3006c0d08139004e05bc073831f00ea01c4037848b076a13bc3068742827309e409c83f30a6a1e34733413981ce0aac07283d10f1a11e409c85478cd216ca1e8c0e704f205941d4427987e6006c01381a104f205a45a583d1034209e407380e5066a148e39787331f461cfa1f9c2ab01cd0f4600d8027034209e40b480e7055606845a5874684f3039c07283a704f20ea6150837284f303940738279054230aa13dc3050fe109e60d08027003605ac28d80e5074e)) (q (ReplayFast.packedGroup 6 0xdbc153835086df228c6f585c509660f642a9416186da054c5bb802906de0644041862f06e20584401857b0b022ba21b7c02902a62ddc0418373069f0fd46cd834f12610d464988add06d22d82144c22b045223a20b3c8210fee201c7a5882482c303a406b816681bf09e406f415382a60eac1388269054e15ac456831507fa09e4497874882a7054c1d5826902c20a241b7431781d22122144cee30efa110c733416186d23b8c55c853282a70a241b7852d005219ac1d582690c6a054c4bb865d0efa09c413680290c6a120c326842f0bc6212425e80d90169054e144836f02a60eac13680290cd609c4134863502c242ea144c3ab04da00a41a68351031e0da42a68489062e2a0c14443fd9dc6037a1f3c4810a5d0eae1b683ab1dc62ae473343ab86e6366c0148c8707ea24bc6f5848912ea24c45ac4231846224f480a8932874f25042c18934873f0d345a887651cd50d3e4978dea867737ac4ba8c46862f19546f5428b888a2d92144c655104a41544034283925e06443f187fd1da6208a12bc0e901ae0cea0e1cb3d1b5e0f1a0b3c33b2255052e69b8e79129900a61d380290116052c2b881c3047e0714199821d05420ff20a7c9430b0624da0a5c92f02961d4c01481c10aaa0e9c4bb8075190e26dc0a78caf190e09640b342498bd225220b3c97502ae0a2449e908111f9055e4a88d371295053e24c844102ce09241f38256829700a40a78fb509d615546fd8269074e32c40a58161125e32bc12c897502ad058647089c90071055e1458696829f053c19a826d062d053e01489c30aaa0eac045814f02ae2384657816104b224bc3c28975051505860148caf062e0c7c141831f165a3924584886921c20d3c0b04317938600a42aa83ab006e022c1d382b1062e2f221a7c60d0c1216542f6893e8517181c144842d11aa251c2f58948851334dc2e488ff1cf210e448f42838f0a25d430441619e5a3c6c49f855b123d053e014855513860eac01b83a70a9a053c13682c90506238405e8e4905120f345728d6105420582144c029029e09b42a68e490f0a25d45a08bc88507022c5aa414f805215342aa89c3075632bc1d38373191a04cc317862d08e211f4219848d1c9225d40a788e682cb022c444816482cf11042294165869a0f1c74781c481c31cc43d387b70a9e1eca06ec90d056100a61d380290c6a03743bb839b06e60dbc5a889c304e2148c07088e10cd242ea06ec3a7005219a406e841682c30a243f440dd854200a433483a70c6a32346fd8c870c5e18a4316834f01ba037c070892b010605846fd83a70821058601483a7190e37ec06e8669101a0e9c6fd8029190e19a40b08e8104421de20b0c3a7070200a20a7ccd120b21762070cb6d047e0cd43348381047e31d47408219044207ec7e88d8e80530e9c014816104da0e6c5a88b4b01c20f340a785350ae60a9c1da87df125e1fdc3f08822829f0e9c014836f01c20efc5a8839b10d618bc2bd40e1874e0a0c0b0402982c21d3401480e104fe1daa014c161026600a40b3814f02ca15cc1c3874d07da09b41f583cd073e117c497828a88bf1104280872f1e42117c3cc84bc8e9b0e9c141472f854e122a145c69712ea1fa447390e51891059e0b0802902ce0e9c1b48add118e0494094828b08630fb428a428b874e10c40b0416782ce00a41f28161074e0a2c5e641678052054c0b081670c4e0e9c3974167874e059c0b0472f85060fb4570851488630a3c1c742838542103a0b3c369188a0fb486b402982c209b43ae836904e209a421880290a320a0a014c16104da1d7413484310052059c1b48271074e18d428c840f10d6193421785788a2b42cc2bd4431938605841b4826904e218d4218816b0c9a32743974453849214045d684bc8863054c4e1816104d20e9c229851502ce0da432687a1086215e42078581079a2ba234bc9051296253c41889288c7710e4494428992ea262a0b3c2a102c3059c3a683a7070e15cc0b0829b090e11d42fc825e82cf0e9c1b683731856270c0b080830c5e379455c84890a5d05861d3836d18560d3c0b08c01056105861d3836d1856270c317837306660ce419a816702c20a24790846708da117c07787ad097a07d42bf428982ce1d341d3836d1856270c1a78161070e15cc1998289067218b431785f90c7610cc23c825e8c77108c24c862d0c5e122c21986970c751e1643d895111b61e144614167874e0dcc643836d18560a545a58a8f02ce15cc18a83870ae618bc5d08789077e21ac2bd4a8f874e0db461589c306e6379455c8523066a415c5a58c870c5a18bc5478413077e21ac7bc4a8f863e19642fc852f0a9a120c23884c3086612347248975151e33444a5893d20d62f5a547c93711823fdc411427382c209ac1398a8e98933b544a34c4587220a2e145840e98030c5c2074bd79c9223f23efc7df0fc50ff66158c8707f91f863c287fc82af055c84d47df8fbe3fac3f04bcda0520f945d8cf59071d1d764bb875c975b33f420b4b5b8a462d6a299cc450a650aa61548ec0974339243fb441186da0d3c2084b9d98162c9c1698c1691cf239c49b4b8d9112104a5bec035004605aa5bbcde506e5222e01f803d001d1046445841096e7137c2d74b6d8cd232ea5b2c44d00e52d6e3be836e96b31fdc84487fc95cb03b4686486b844221ac13f4add86da) (ReplayFast.packedGroup 6 0x18ac317839484c33d6413083f48323396c2888e4502a200e424c81911c8615fc64d836f1c0a12f2216c58d204230f21fec8971f82223a0c4c189038909ee5578b1d17b62fd413d8bfa87eb144428a42b78b1a0adc877437f86060dfa031c0af04de020c225816300c50fc60198355050a38221f7c54b0b0909e617582510561053613c814c87a70ab4561439d9ab2352a058c0b108910dc63358c72810b22cc04240ad811202b21b7c4b920a50db60818d2c815b02b419c850502250d5e09190b8869f166452341398272349a1a2cd3d1a3207e219dc3810556420a197c5031f4103761d6808b066a037216cc37705b10196289806480e3019c038431982a218f218bc10318f50b9620e8a3485b30c0c18c42b581fa0f4a154cd2103f50a2e05790c6850703e4645427d96e616ca138c35307ca3a0c64b837084d70f9484f426986ae35041c74261843e3de212ac47d21f9092657a848321dd08c62ab8cb8838712f424b80ee80b30164172415f9dc6399c15a8e5e8297401448e40df84fa0db41358b5a810b24b448a4073926e250c2a78926806b24f442b822d11d900a60a581c3073a32c409984eb069a00d4497802921561cdc16083f0805324bc0a581c309d637ec12c839d196204cc1a68029191e072406f8ca700e6057c19d40738296037c65381c31bf609a41ce8cb109d60d3401a8977191e0494039849904e214641248635068a08c41f7879d04aa02140d9838d190213e2042c571010908c60a580df03860e741a68977196213ac6fd8c8f024a01cc138803514fe036414380b5071e06cc1a740df806a052c0e18dfb04d20e7465884eb069a09c44bb8519191e049403984990af209245be828b01be1e8c702873282bf105c0af8fc905b1064628c84990afe15e464d81f51c0a12fa0a5c92f00520cbc12c814b0505057e425884f1cfa214a0abc021016900d61548035069a39cc643815704d2231201ac15f055224bc014803517be37ec099842e82bf055c154853482af0fd40ab815f0552321c1a68e7316a204cc12c892f12ea08c4820903282af24bc154815f190e0fd401a8029069a39cc647827116a21d944bb836f026602f412c89750116055c1e283ef056e38542c6826082af0acc0c88a6f02ae39e418b43f587ea00a40af82a9069a39cc2f1866b1c6d0fd6154815f190e25dc138826901bd09b64058872846306445378e79082d06461fe88fd10ae409c43a415f885a04cc4978029055200d41a5863502be0fd4219415f925e10b40998029065e09640c8832f04b210b4313911f088a108c0118037091a0fe431b892f055200d427581330052057c06f8e670a9a09b422182310cca39e41d34445a23e126c84e80eb02e615ea221c8a908860f5425b8cd0888723cc1ea88d888670cbc217c25903230644141442d855232c401a44179266247473e893c832306441fe44118c7624121fec5c70c2a16d4292892282cb05944a443f58f7610bc3d243f1923a24cc770881e879f1d44542433b91ea23b419d88f08757396c23e8e5e84db219442088df04da3bba1cfc44b1cb50dce3c88b49155606645bd437197620f1a1b7c3f111410d3e28184410f9a1cba197cdfb03850b5e2f6906e85530e740e142898f56229a136c80705122102124c0e9058a1fba0e1c029125e25d40e18deb049233044a74249805224bc01a897503860fd46f585f9049209b460a82cd06be0b5c1558299055e30fc6168ad3064a0104154807c85af00a41af88f311da42f415582af187e1b8456941c3805224bc4ba81c3065e0acc16b8951217a252a16bc02903860cbc159834d125e25d416b834f06de24bc7a590bd11810dbe85e894c869f252485488bc865f09b472c834d00522cd41e580d9065e366417481f50b950b5e49788f31d1223c20e1c92f12ea070c4a788f51e92230a0e1c1c3125e25d449782d7067641bc407433b91e6141c4324249925e092218bc87520de23b2124cdeb04920b5c7ec887b11ea230c1e788da85af23c44a788bf122621da0e1c92f038622f480188ec856b110c3be426591da0c8c43a424990ea092447683d9117909264a58eb111d9070e124894a8383208c2f4882482cf40f47fa416591aa0ad443a40758ed614642bd4035838200d431a816512ee0d346438b51152a39cc326842f084a323c0fa8075006a05945a8834d1ce6321c64781f5005239d40e0892f02ce18d44bb8a950c9a109421781c30bc60a9c18a854d0b520b5c39e88fc84c30adc07782a1022507060b28035069a39cc0eb41a1924224920b2c029125e17e40a9c3f5067503b6130800704c901d628184bc806b06844bb815300ea00d418b819301da321c15381c481db03b42b8815281db05940d0897702a601d40e08029062e145c2bc859101da212218bc1a102a60704014831682cb05940d0897702a6126403a416582a606841a7857102c90d3e014815303420704335863521750a0e46a894b11da20044a341a1805224bc4ba8deb198224bc4ba88f1200622fa0c8ce791f0105863b382b50f1d054e014815302c20d346438271073e1484643827116a2406c0b5416180520584739862f067a0a0c0c8892f0ffa1fdc32286650b020682141c15302c209b43bb8b77010600a41a741618052058449787fd0fee0d1c1414351904a3f64410416182a600a41fa816104b2))))) (q (q (q (ReplayFast.packedGroup 6 0xb45f58195075a04d416c8d4b0cfa1a240f181491d5206440df84ed0b46025458d41bf875a2fca0c8c1e3032a0eb409a82d91a9619f434481491d5206445f48b1b09d202542d14191875a372414a8bd882ab377c14b4149875a2fb2061c13500ee00b41d681e3066a0ce40df81550292030c07d80f301fe10c46018b23012a07d405c85a31796127427484ed17fe301c20f81910dea1acc38081cb09260ec42eb90c517c5064668d829517b905261d68077037e04d4016819503c60ce46a5867d0d1205240c8820d012e07d42d183a9060613a45f582111d522fb2108cb1f1b920a5458b420d83f606440a481951a961a1438783ad00ee07142a681bf02aa04d40168581066a0ce404a80b90b460ea424e84c509d20834601859f09e9083619a83ad00ee06fc0aa83390172102c0ca8d4b0d0a1c3c33d86ff0de60ccc5f48bf3093a107c82e84930bce175c27b8be30c220e3a0c8c1951a961a0436083ad03c60ffc11a8b0704062dbc0ca8d4b0d021b040f183ff160e052433e8689075a01dc0df8135005a0ce404b81f50b460ea42748ba703222c3c5868dc9052a2c0a0c8c03d014612845d44149832a352c34086c10cfa1a241d68077037e04d401681e306720ccc1ff83810c0213a42768149041a07d40c88b07040e2c2c5d98ea9176906460c8821117062e147548afe832301dc14a827a82930eb4199813506720e0430084ed09d213140ca8d4b0d021b0433e86890cf61bfc3798077037e019c01681e307fe08d40a481f5060606445fb8bf517f22c74716841f20ba12842f9849286073014592803d1d4e301a0c8c067060e10dc7168b20829306540f183ff075a0ccc09a83390702180427684e9005a052414a8190826b01dc01683ad032a078c19a833907fe03ac10082210436087c20981c50f2e19640fd80b90976119416c8d4b0d021b0411a8be707fe352c34086c1046a19fc0338333060604d45c28d7507f50c0e1ff8d4b0d021b0411a867b0d621a9433f8be917d62f1c1d58ce307be072a0a4c14905b303ec07f8bec8293352c340867f0d8208d45f383031ebe2e0c1d58b80805b0eb40ca81e3066a0ce41ff809b09ca168c10082210436087c1c081fb03f21a4c05c802d15de052416c8077038a0a8414a847118ee126401c8241085e06441da8f5f181e1cec5f343b581f60ed407f8d35179506460c880fb01fe2f720c8c0671a961a0433f86c1046a2f6c5ee8bc103222f82217c4311a961a04360842f046a2de2218c0fb01fe2e12217cbaf17222e941178ba285b30ab416c436d925e230a16cc3ff03c60eb404d84e50b460804110821b043e0e040fd8aef052a06541b6842f152610c454e8aa31542333c16c86be88630fdc6678aaf13a22aa2217cabf15a22a5c4e88aa486db0eb404d84e50b46087c1ff822104360e040fd8aef052a065456481e305422aec55b8a8d153e0db455343f78d7a1acc879426b84d6217a1f8c3a113110fb611083f287d731b432843e7911601ea1dac0ff01f62fe21d5c06d0126133c683439f85ee3d3a1c7c1d7058d0e1e125802904e90d5e12e802910f90b9e73082e70b4d0d46263849f1ab50c6635286f30a8613544178f68862b010c03d912701f62f72153ca8716660a9c55981a515150a9e5998a7b14f90a6e5a78ab103322e1212fc123062906460478d7482e702b41d08190815b0e84056831902e63d040948123024a0a6c218838e82e702b415683a1063215cc1c38b63149202b40b9836f081e0e1c1d0857307da02241f580ef06a2078c1ff82a7090e11d46c1825f19061da21a8c3cd16d2110c1fb4319874202b4319817306de098624483e682e70a6c056c3a107fe0dd41a880ad070e15cc565817302da078c13083ed1ae62fbc2178baa84c305b41c78f5906ad05ce1c3857315960ffc5b1803f17de1f1c225807903c619545b440ad86320d441d0863306de2f34259826108160cd41f681731c6e35cc05685e284c30e84130838e86a30a5418cc3a106ea44341f683ab06320e1c2b983511ae63f8a1a8c3a1159630ec1f283eb07fe0ed45b1838d007e0fc43c38d5308910c661d083ab221a0f941f6863306de12cc6b9862502e60fd405681c91de224bc15883cd06a20c5423e84710906117418c873d04ce0e7a22ec88112ea1b321b7c62706dd0eae88683e507420ffc1ba8d7107560e1c2b98acb17560ed40b681e3085e2fba1dacacb187603f45d584b7076a032c1098d4b18ba1a0c13f84df09da1b943ad832c875744341f28d7107da0f341d090a3075609442fc828f05d60fd4778845d097324bc4ba445d8d9a262c22e417382e60fd225bcbab15960dd41da8b631d3e045c76c44b3a1ea14c222fc92f105511761fb87e2803f00cc00f827488a7307c26a8c26889708141018bab1eb22f52224cc2518760bdc56582b101fa0c9c1668eb51f6630d2222c92f16d1110e22e85ed0e4505860b087ca886724f44a389332076252a217cd2f000a42c21ddc72b05d10e7e44288cb10ce0eec48142ed92ea41043308f95074e053c49c88710bd6234215bc85b0286249a142c92302862162135c86d028620aa115c2ed05e2092c13541c390e61f8c115882a832319a415b40ad888e14440c88285071e0fac1f685010a2a07d405681c2856f08fc1cf8333056e168a1cfc3ed08250e560b1839e86df) (q (ReplayFast.packedGroup 6 0x308c613859917b102266138089183e0a5c5938bd9011a01b40528c23099603c410480a7030a341c383811109ea2af4252822389023072053c223014a308c2658431157a043460c82f905ea306c60b84370e121c0434480a71842107c2508490814f029461180f101b20fec7a98c0b049638d488782cd07820f7c05343fb893a12941fd4437814a308c07884f50942389461044318446029461184cb01e2044438584f5093a12842528c2107f730742118c54822301dc06b8110844730a41fd8c19021a2af45ec806d014a308c06b82230bde1b4c38581118cfe0442111cbd9011a029461180d7030a19ec11143fb811a01b40528c2305f6181418b8bd8876b06547ac42978112307c0368c27014a308c0848c1917b20a5c61080930bfe30a417d8605062d0a5e14b86850e1e0ed214bc297076b0294611810918322b8c19c429797b2041c55e806d014a308c26580f10e0e0ed40848c1901b60bec17a8c29182e0a5c24d80370ba2443a14bc107157a029461184af07f502266138297011110be6e88dec852f0a5c205cf2118410f7e0f38bce852f029461184cb01ae0f7c38587090cfe1c04344840b183204240868b2717b22af42508f5b052e37b2205c0a518460be460d840b164e3dd460e8af108d22af2205c107157a2f645828c13032a22346ea8b5c87f70a3460e43df814a308c07884f5093e0f4e2338c1c811302946118c2701122c9c0838abd07a63c84610846706a230721e9cabd00ce2f640528c23099603c438383b5876a31340ca888d07733d645e743b580ce1c2c383867f030a000c03d43a788ca3092044cbd9011a02946118c2709960e9c0c2806701122af21d3c0a5184603c433d870709ea129460e8465184a11a455e803d0e2d01a60348b9487370e2c610438f979e3c245ca41b7836e2e521c3c387182d0e2e0f3835b8aee2f3a052c0a5067317fc6144303957a2f6406b810e8527065444681a31a862d72052c0a5050b120c6124223957a2f64088cded021f065444681a3052502960888c1905f6043c55e806702162c9c01e808d17b203c4533867b014a309c26c82090e390296088810f02162c9c5ec8abd007a299c33f8067183202945e782031df6135c095c46d183d029633e86890cf6088c60e811118320bec0878abd00ce042c593803d011a2f640788285070a1c7460d8205172a04ac05284a3049d029605280a305a2078c75b8c16850b134c127c5771841088e0888c1905f6043c55e806702162c9c01e808d17b203c45068463183e135c1428c2514ce19ec33e8683070a1c7434486e5183608241018205184e2f3c5ca824f1816364c16a8222849f04ac08780d701a63e2c0ae838d0c1e15d4127428588c6307c26b811118320bec0878abd00ce042c593803d011a2f6407880d7050a3bec33f8cf718260a5e0ca888d052735cc5ae428597b2082461385a50f4508467ed889e81cf039c478894f042222fc1ec86451cde2532108c947129a25d487389750422235c1a98297078909ee8078e568423084407388f107aa04e414240e781ce13bc4a7820d92ea181a073c0e7117e08344ba86450525083610688590052226c07388bf0e8220843d48fe512450836181894f00520ce446b827b0bf20d6c06b80eb03a608344a0874f1202142c279833911ae0c0c0e983c901ce31a41e3862f117e25d46178c6306ee2eec10f8e4a86b70d6c181833911ae224c0ed862f0a290d6e181874b04f50c0e07388bf0c8a0f34181433981ce20b445f430392ea198a176c9750cc10b66199802d165109ee43b80291136039c45f8ef9128d039e073827b11ae0b641768fb51136345c815894681cf09ec46b82d905da3ed444d8341066a428461881c901cd0bb610882ed04f6349c46b4301874239da176c13307361f0c0b942d98052226c13d88d7050b0d0442c8363050a04ec410813322090a5e1e690410cc50a4e1d3866084f70e8413d42819fba176a13dc3e5126a25344a78381115e2502108c0291135083684186690d2607ec084820d11ae1d2c1e480b906122ef2106c89b201e07e20e5c839028622c20dfc0291139064620e84a30d3a43a4051414989be1e0a09ac1bb018714b459c40bf8042442a00bc4d70b9e0c047828017000e159422c402d875a0ce4199802d06b6137c05f83810a16022c1dc821f212502fe76f8392805b00b405f83ad055a2ab2016c0bf075a030c1568ac51dbe00b2061c0c3017e0eb40ca81e307fe31dc0aa905d026a1be437d86c119a60524667820707a505561568acf0b9e0a5455e413584420eb40618c77083e02fc0ca81e307fe417437c86fb0d82334c09a8149199e08141568155152505265648c5b05260a7c6118f07182104d60ca8375026a333c5648c5b05262444611413586ea032c1028281055a2a4c1c58abc805b00b41d68335067213a42d182210436087c20981c50f2e19640fd84651ff1030e05f802d075a2b1a05fc02d075a06540f1833906660ffc03b813501860b646a586810d82052411a8207040602fc5e98c43012e37dc1d484e918ae313c6e481550716308205fc195075a04d416c8d4b0d021b041ff81e3029202fc2c982350406081c33d8ce10de6030c19a8191167e075c32982ec8323164c03b83ad02aa0dd40eb859109d231045e88a4307160e342ba8c99183e332c6194149875a) (ReplayFast.packedGroup 6 0x3c42cc8209004e306c0ae8b9500aa3074034858b0e361ba435486c31e1e08dc5ae888d033e002461240698002309c2a1853b074e307a02ac4a521d6373a013c001184e197c19c4007814a308c0008c270996000c078810702122af460c8bd900ce1664003815d1836103c20082f90fa61aec1078c4d0f262f3c70a8f58800f02946118001184e2f642cc810701e22e5444687ed0d7e19fc0444001800602946118bd900aa000460e8027157a0c0c18a80430cf619f43588689018a2f3c0038dcf00f201a45934007810e2c9c5ec80c5179e07945ae80570006049c0008c1d004e0c0c0da80a5157a0c5433d86ff000e308c0698f75184210a42918a5d14f205a2062c001183a02940138303157a0c5433d86ff184615dc089408780023074052802706062af418a867b0dfe2f64611838b0225009e003800117b2000c06b8107164e009c0f381eb179e2d7409881e11c26014c0b880d50376399a013c001183a02946118107164e001c0018bd900aa373c34386b1004e05741df8b9521e62f3a013c0a51846041c5938001183a373c34686c1021a3064003800317b20154316862901e2035c5068c1b081e1004043883d046a009c1348b9502f220d2003c007018a041c0fd40c5800e2f3c0f18001183a000c5ec8055014a308c55e8303062a010c6fa867b00f22c9c3588069821230642008c1b02ba011e0e6811f1729001e0f18001183a000c5ec80550c5a18a431780a5184603c406c8a0d000e2af41818067062a37d433f8b27021202ac60c8cd70aee305c61084c70121001e0f18001183a000c5ec80550c5a18a40528c2301e2035c506810d020e30645938049094a373c06d868d0d1e1a4436086e50e1e2c046148ddb1836100417c823b046a0cac0ca84f1004e01a46ae4001818a2af4000847f184900060628abd020e2c9c0868c1900062f6402a80a5184603c406b859b008e078c0f3838b179e308406d81e1098e0a0c1d883c30002001c7678c16808f04b40628abd020e2c9c0018bd900aa02946118dcd0d861c3c09a80470842108c60f8c21094220fa09ac0a5184604b45ec800300aa373435e86890b36031455e8107164e043460c80f11bba028c09a84a10846308202ac207040a306c0ae8b94808f041c59380030c5218bc0698a0d008e01146058b5d024e0152096cbd9000618b431480d7141a06540cf8027172903165ec80a5184604b45ca80c5184a09342338c1e849b14f439241118b7e2f3a062cbd9025a2e5410280770606019c00180a5184603c42328c1f099204440848c191a9a19fc0488c1704a60934049808f18422f3c09880c4849b000c03b8bd908ca307c08881091832019c0968b95040a029461184c901e20c0c6a6867f0122305c12683bd1835093603b8bd908ca307c08881091832029461184c90606019c1c2867b011104b603b830300ce2f6400180a5184603c406b815d025a35040c98c1b06aa09345ae81c7007e119403d8c1f0cf613240888109018a306461080930709093600180d7025a064c1a5835506a6057460d8d4117b206cc77b8c25049a078c4dc89fe849b081c0529019184505de5068195004e223209ac00301b2034c16682d505a2302c60b824d00c20d6416140db800618b4314862f01b2283416682d101b5044e7ba8c2081b7335c60b40899a9a2af2008c02902e1002601481270269000e1cd8c1d022630940048abd049e2c9c5ec81a9014a308c2cd81091832019c04480f101ae034c50683d3183e132406d8c2905f618145718011139e1c1c5ca8003007e01041c2871d1f162d746058c1b0406048c1c68bcf084a15d439640db822630940048abd17b206a46a680a51846093c5938113184a002455e8bd90352166c0848c1901e21a0436080db02ee306a06dc0db1ac10f4e1e9839b822630940048abd049e2c9c5ec81a9014a308c2cd8089036a0c54342870f06a230842148dd88527131c610424f97b2002455e803d0226309404480a51846166c53381a90cfa1a0434286890d821c3c3e08bcf052612841274293814a308c07880a309ea131c1cd4009801211d460f423388d2307a004c107164e02345ec810d1832044c6128089014a308c0788009094230842bb8bcf03ce080c1198aeb039a2d7408a811f172a06bc6a04233899201b42cd86b90d6e1ac438780d10d762994190823a8013029461184c917b2041c5938113184a022406b883f0e161c2468187010d123d6c5ae82330012115c29e8e03172908ce0838b2707be2f62089c08908e2307c1498b27022610dc60e80a518461294119443788fe044a119cbd9014a308c26480f10f46164c27a87090d661c0434483df15f23d6c0028c2116ba15dc1c581bb1a862f3c5b581cc822702241498471183e2f64088cb27157a00f405281110226029c34586b50d7e1c0c18f8ded046619ea218c4a107f7093c5e74233811a029461184c900da03c41ef84a1184215dc5e781e7040608d40e782330e390f7e07880a315f20e6a1e0cded0cfa1b1433d86f3007a12945798f5b196608e214bc5930f450a4e0448471020e029c0da847d183906d60848c19020e2af40528c23183e03c406d80d9008601ec342867f0e1e06d430285fd185106d60528c2317b2042460c84c900da03c44eb8c210aee2f3c0478203036a0ce2053cbd905262af2044c089014a))) (q (q (ReplayFast.packedGroup 6 0x2f645988086814b078c0028593000e011e36087ed17b1002620d80490b26001c5af8457167e308c06684d7184230a45ec8ddd059a061c60c82d11c4a305a002c007000a029460e80d3008e078c096849d095a2c9c0248009026337b40798df2825b001406984db0002142a08fc88707f9011e06980050002011c25685ca808f011c08f8abd024f022c013411f814a3074002846d183e2c9c0038ded0cf61bcc2418c2515da309c33e868900ee034c26d80470002047c605850b093a1c7c7a982cd173a30642048257043e00a43da816c823f001400380d309b6011c000805d005205c42858033093a09d4166871e81a7001406982848213048c0148a5c81a7011c069805f157a029460e8c21083a0014003846d183e133c0848b271bda128c33d86ff09210426610800508da307c26780a5183a000402380d300be2af402180670126025408481e303ea2f645e780fb14ce2cc4101867b184e1c7426f821f02270bcc077410980ae011c06981230021034e61080a5183a00145ca848308da121c6128c1f157a14f40218b3f0dfa1a145338bd8814f2af4003807e814b11e4002cc23014a30940538004812312845934005808e2f64002805f02122e52015c6f30d4a115c00a8180800b308c5ec8103000a309c0698c1d000e2af4048810f164e37b406c86850e1e0e2c61084c70055043e08180070002172c086c49d095e30842638dd681232af46118bd9000a309c0f180d901222c9a06cc103000e37b433e86810d121b0475487c107f502460f18abd014a309461181f5179e080c80c4005814a309461180470122078c0028b9500be2af45ec82092031001604881e3184602946128007042614ec06c8abd021a1a940c08bd9000a1b2206cc09103c6308c0698c1d000e11a460f80d917b1043600380ff03a10246052804701221cd4013409181a6307402381230121041e08180070739034e0528c251846011c00380d3184e16542658bd9020e2e5402f8abd224e2cc434281e30e1e035c6ad41078412132c2ca853b0b16040c00387150dd21c3436184f5020e1fb2069cbd9086a029402380d3172a087c02f81e90915017e0918053035e017a069c0d3157a04260458205014a30946118047000e00a40b68f4103c604946e683f7179d034e0ba8c23014a30942cd8103008e001c03b9127038a1a0436087ed03c6009a052c0d30149041e0f180d681a711f406940f1957a001c6d340d381a606cc5ca8bd9184606ec55e87250a86309c26481030a9a001c0008c1d0086449c20d8e1d0cf619f433f86a50d120f0459380f1179e07d42bb90611b2e172a078c7250a8a08140338103011e047c1cb8671069216f42ea8d7506f5036e61c8af281b3040c2cc83190d761fb206bc001093a12942e58b2681a7011c2b940c58b2e3ab45334091805227fa023c047184a024461180d7183a034c60f848b018a030e29e80c3035e2e52069c00708ea2af489386850e1e029c1a8840a818b011c06b8c1d184a0244611851b000e031460f8475157a034c89340c581ae30740238c250122308c28d800715e6031437c40d7808e30940488c230a36001c00084470a5612042338abd183e035459385cb17b2412c2cd80c3102903560038ded0d021a14360870f01aa14e46138bd90b361f04218883e81ab001c6f680d38d02031637680a70ac5030e29c853d184e350c5ca40a78b362f62023c0911846146c2968529183a011c24e80a7000e010c893867d0d8a08e4052c471183d011e2968c1d0122308c28d800708e2307c20d804701862af402180a5224d030e2948260808f14b460e856f0a5200042528b270b962f640f181f5179e011c053c2611579011e1018103000e449c33d86810d621b0411b8599184e350c02340a595ae19f2048c4790906399a043c46f157900262438abc800f2f640038abd00122e540cf806880eb12943784009800e2af40048b5d034a01a62448c248013048c0ca8007157a00a47a08dd5031e3e7c1304007832a01dc0d181a9111a2d746128123014e309c003818d01d636fc7908c1d184211ac36a8c22800f001c03b81a9184a029c0d18b5d111a0654034808700123de4013c02902d90026014821d078e048c0618c1d031e0e4431b90b7179e114c61381fb0a36078c10e8c1b01d2307c10480fb00ce01dc03a80270012106c021821d1836023c10480fb00ce024422c80a50cfa01f2052c24b1816106c60d86c5087e170432f85d481231bd468186c51a0e08e417c849d1d76306203acc1f008603ec03a408780ee043a03ace231bc101a603b83b5111900ae25084f4800f01dc0d48c25014e309c0d18b5d111a048c07d8195141a18a43168007164e00f4034838906a60d541a580c3183a01d460f8453131e0ee4613820901f6079c0e48c1b007a309c033802b010e009e60b82ff004d021e04682c3221e0b3461480a1060e20a203acf59179e079c0c8840a80d301dc0d18b5d1a76223202fc02902dd00ae5e78c1b00d2307402f852d02de0da41a68c0b00562d4c60b40698836271422b400780ee029c0d18b5d111a06540038d9b042e015c1aa8074804f0ecc04781cf0d6e32f2004d0110585001e316862902ed000e03382090996024433f8d4c80030004001862f0af6000c00381e3077e009c60d400797b2001c59380a51846000461384cb0006) (ReplayFast.packedGroup 6 0x1a8c0038df5157a00145ae8045002a309403a8145011a11cc60f408d9b9e1a2c3778d030d0e1294046806d08360a4421e866d0187096c73c4075800a2d7408b8119071d00566e7868b0d4603e428f8dc1002a01d2053cabd1816001c7d48c18812f00145ae81eb0b32025a023c00516ba3c3c35386891eb6128c0234091800a304c5ae4087800a2d740f28119000e30940438dc1008e2af203bc00516ba046410180768113001c187831b1832019460d4087800a16fc5ae40778d6a0732032c1011af900ae2a1802b1eb22e5202ec00101320ea4613800516ba001c2708bd90c9604041048bcf03ca08dc7e98aea805714e42a181b7184900262338008804f00145ae8007043e086c5ca8bd9179e07943f6400988e20022008d1271ab20d42004c00516ba30740268c23184a147c0048b95022e2f642d682050d5e07940088bce801330746118c25000a2d7428f804d0b5a00240fc80118aee3bfc610400997b23074612800516ba147c0048475038d00260028b5d000e3d643e881e5179d0016000800901a600ac60e8027183e00145ca81230022308c06b8e671ef62af40b88089164e132c263809500ae418452e8c27184205ac21482bf02cd0046013812a800b00ac60e8009000a164c0038001002204945e7805d157a010c0328c23014e1a0436085030b962f643e08b2680cb017455e8011004e307c0158c1d011213347dd8c2880bb0044069802b025214bc087405388de307a008c175001200445e7805d157a014c014808b02d101765ec802b183a034c6128009000a164c003800100ee017c0e286810d821f04593809500ae41842e5816b02d2019422680de80230044613821301a6309429d8027183e00ac60e8005000e2f642d6846f157a010c02f80c50cf61a943b68182802305d401580d3001215d47bb852f00ba0714029801080bb05b40b5805d190d017e0218a66804f009c01580d31ccd009e004805f164e009c0848b94804f021c000800900be2c9c83085e1000a034c612802b183a001c29e8503184612ec06d8027179e15dc70a405f810e001402f85031845021e0158c1d0012001c00085cb164e021c61084a301222e547bd8abd1bda19ec37f8af88123021c61084cf0121021e00080090b962c9c22880d3184a00142c98007010e2e5429e809108a62f641ad8b870f81021e0698c250056307400480071ef62af46f6867b0de62bb46138577010d02460698c25005630740028593000e14f46f086f90dda24bc2b3405f81a630940158c1d001200142c984c901ae03e404484f5157a1c2c02f8d0316be2e52024c47b184500ae0158479184500ae2338c1f01a6309400480070002132406a80490e161c1c33f80c3184202445938ded157a017c5ca8bd90a7a08140154091895e172a024c467183e034c61284c9000a164c0038127157a05740488b27184237b434086c10dda24bc2b385390092309a093c46701aa043e0048126812300142c980ff02ba024427a40c381a6309400480050b26001c681867f167e030c55e8ded17b2043c59340d58a36307c2408abd01fe04d40698c2502ba03545934171800e37b4342870f0d021b0407980050b2613d426584c7184e3084024c57700922f3a0aec009094e308c00085cb000a164c07f8054821b001c2348abd01fe043209ac0f10e15034e002856b001215c40134089801200142c9800701ae449c6ac8d5a801300142c9800703c6002459381f517b22f3c1018089183a034c6118103046e1afc33f9127157a01a42a68007011230740698c2300122c9c5ec81f5179e080c002859303c6040c11b86bf0cfe449c55e86bd0d66399c879805f1729034e0448c1d00122c9c5ec81f5179e080c00281e30b26001c2438abd008603ec7aa408980122c9c5ec81f5179e080c0f180050112118c06980d988f62af2069c593000e03ec11b86bf0d8219fc0698d491815034e36d84b5141a2e3c17082e71832305c2298b2e811300245938bd903ea2f3c10181e3000a164c0038c23020608dc35f867f0902022202ac49d095e0a4c27a4009800a078c2c98055157a2f640048c23012f03cc0038ded01b21a0461386c1156900260698bcf17b2015455e8009183a001404b812d88ee309204bc09701e6078c2c98007000237b433e86810d121b0411b8acd040e309c60d84df0c960e4c60b82771831034e04e900080ab0024111404788f63072004c00901ea2f62004c1e3000a164c0048c25008e2e54069848508e6308c60f84c900a9034e0f18593000e2af45ec80d30fd9011e0048c25000a078c2c98007024606cc6a08c27008e2af45ec8209085d034e35f867f1bd9011e2b5805e801310d4506854d00122e540238087157a017c0d788ad06de14ba043cbcf000a164c0038ded0d021b04024c7c117b1011e0048b9503c62f640238c1f083601242518c21010e2af459880a58aee309a043c1af1eb10126024800702621bc455e851b00bd011e5ec80970092078c0028593000e000402380a30d0e1a3437f86c1046e03341048207184e306c27485770c960ea46108b192275011e25284a31846021c6104009801214f460f80050092078c2c98007014a028c023868c814b12942368c22801300142a6863f0092078c00380a50df21a340048dcf0146307c61184a31842021c5e7820b05b9021e0f18577184e)) (q (ReplayFast.packedGroup 6 0x118c60f806d083e319471681550d76019460c407580ce01d2024c00b18360c1c1038023184a00246108093000a2d740248abd00ce00fc07d8075998a299a024c013183a002c60d8307004630942348c1f00da012410380091842024c00380010206166c88886d10e1e01560f180551c51004e0058c1b060e081c0118c2500123084049800516ba147c0068abd002601b460f805b093e01862378c2280b70024610841d000a2d740268efc802700246108093004630940058c1b040e0c1c0068abd002601660808076802700246108093040e0c1c0068abd083a00145ae851f009a001c68386951c5a1a8c3778ced0d7610ec24e84a3164e014470c90cf03c60b340328dc11832004c75c82b9182d003603380fb198a017a005c023184a309c0048c21000a2d7400082210016137c1f98c17001a3074026851f083a016455e805f0cf619f437f86c50876128c59380950752355c6144059890e002a006c00b01b203ec0028b5d007e309c11080010016137c1f98c1700463094533867d0d12003459381eb014209dc5ce82a11831003633e8cd50cf61b5c0028b5d007e088400084df07e6305c0048c21000e025436d84a7075205241c982cd03c630a458c82f318320ae415d8e93002636ca005c023184a309c0048c21000a2d74003800118460054081859b164e02541d48c2900162af401f801114ce273c60e867b0d0a181402d86d70e1e306402a80b91d7201641668c171816091415c400b802a2c9c0118c251846040c6138009184200145ae800d183e120460e849f0016127c448400d800202541d48c290442002461084e901de0fcc1868c1718321814172800c805733741c286de802b00145ae81eb0029008e23e8483183a002461080071846122455e91270cf61bfc7ba400980122c9c5ec800516ba07ac03a80148013008c0048c1e80472f6401184ad184612740028b5d00c230740038087179e023c08c820303ca025c052802b011a026c00082f301de088460d82ff05f2306416f815705890296002808703f1025e264841b00da040c026871d1a0e337c34f86eb1a06051421e80c30521021e2bb802b804612b46118061183a13245ec8103093a00145ae8007184e021c1048599046e13d40f2870b020e2f3c6818abd00562bca046c49700472f640308c1d000e01d461181030046131427184e509ce307c6138087185208242cc823703c6386455e8e1d020e17b43694023804600140468abd1c3215dc0fc408d80ea308c0308c1d00462f640028b5d000e449c33d86b10119008e5ec80751846040c0038001184e08242cc8087046e078c05b8023093500262388008810f001c0308c1d0d7e19fc8938abd0912002203bc2ad183101d6241800880c311f4004400d88d23072004c00516ba00245e7811900c22c9c612800d095a12bc6118c1d00ee2af407f80750d4101de0068061164e12bc60e84ad18461274612800516ba11d460f88910dde1c2c41f8bd880eb07945ec400d800a2d740048bcf00c22c9c0068051157a16fc5ec400d801a30740308b27000202dc0f18bd9000a2d746128009179e04640038dc10d4601da006c00900c22c9c002800103f238a2004c0090149002e377870b107d00260438c2300c22c9c612848d000a2d74003859500122f641048075020608dc35f86bb0d521c4c0cd8b95042e002c60e84af014e126a005c1030b2a001c10482370d7e1c4c35186bb013612340028b5d00021f9c005800d014e044c0c2400980c22c9c2468087184600246128595099600145ae800703c6386424e84af183a147c04b84f50e161c4c4978568812f021c611810317b1002655e80ff0011021e0308b27091a12b42bb8c27010e078c70c8abd001203ec5ec408780c22c9c2bb8c27095a136c6128bd9093601d62cb800516ba001c20c84230852307460f851f0a721bda030cbd900c2309c1ad8bd9000a2d740f5801500ee1a8c0434061891a01840028b5d184a001c07a820903d6165c00a823708f61afc60e8d0315da014a030cabd01e600266128c21013600145ae8abd007e019c003800100c2308c2ca84cb00f619ec34086f30d4a1bb40cd8b95014e025c60e851f15da158c60f8e5f00ea03bc179858900121e7c38e40a78de61654610800709c6139c60f8c290a72327c2e686510acd025e0308abd184a308c0028b5d000e00fc03d867b0e321bcc2ca84cb139e119c60f853908b6162c10a8fd880eb00145ae821702222f62030cc25000a2d7455e803f000e01ec33d86f308f23074576812a802b025c60c80c5157a005403a8061000e34e416682d1070d025e1508075818a01d455e80071a7101d60538abd000a2d7403a8117172a04645e78217184603e4022809d000e00045ce840900f619f43448ea918421394613809717b101d600a800516ba011404e800700ea108c0628abd026237b469c849d0cfa0b3466a8147028a146c1af8699173a3ec422740c58902005203ac075184603e40028b5d008a001c61084a101461a2c3518147002a001c0028b5d008a308c6128c21094204c455e80f901461a4438784c709ea153c713823280eb308c07c800516ba01140038075157a03146108ea31d51031603a8abd184603e4002809d000e0f9c33d86b117b2308c0028b5d012e309c046c57715d62f3a03ac47f002b308c60e8dcf0d16) (ReplayFast.packedGroup 6 0x1d541ec837d16761014822811d0bee17d40cb85410289066e3208e6e811b3d2c04640238682008c76940f781ee0b541934191853229220c7c937056e39f20c6cfe510a5011e45e80471cf1061e45b88711df224ca0c2c8d504ba21fa0c1c02d1c79051e8018b3b09b20f6419f8403080a361c64a81010412051a0c0c92f01cd040e49788e281eb040c0bb40c581ea0312046c0f5011900ae07a802a801b03d4006402781ea009a038c0f500e105de07a86d082eb03d43f9417181ea1aaa0b5c0f5030905a607a820e82cf03d418b415d81ea2e5a0abc0f51c15055607a8ae6828f03d4786414581ea3dba09fc0f51d9504d607a8ec281a303d4068413181ea1a52096c0f50e3904ae07a8d06803303d400c412981ea19ca093c0f519cd049607a8cc882330eb40094117978a179c5df8b130c0e147477f41138cae10546da4111a17205b2087c72706d6370a086c02902e5042648785e7000d015607483e903a601540fc81fb177a3aec1e44107a01e07fa022c85d0bd2216a009c81f01ea20940148013008a1d1407381c11fb216d4320907b0baa3c6c834837f0c1103fe78d80e681f310e43bd85c6810f16e47438e6e808b00a40098825103e01143ec80850fc6208c04385e10e8d0296668878d0cc1021e40f88230b6e070402287d90052004c404901f102620643218086808b207c41280f9014a011441140f98052004c07c881b0fb103e61ea80290272004a07ac92f0f923e6c3e740f1874209c2071c9a3132e18144d440dfa046022206dc84311be08b447d40d98662035206bc3cf0535035669f82f081a700e41ac911c819b266432e40c9925e21c2062c06b20f9030e15482e8818300a404b40bb97722b540ce8bfc817316742a681ff0a6e027425440b78ca640ec07340b585ea091475540a780520eba052c7fd20c61fea050c4031a2e0c7c12c8c6705d502361ec9045080a0c94046409b821602ea04bc92f113d024e2b88810812304ec82f408f808206b41cf408d867e400c59d8d87192a13641048f0c811324bc44b40878cc201862c08060810b097416d407b866a0fc203bc8d320c6233a03ac3d511e901ce43c85e710f501a63f1885f028221b2032c8630faa23443fe817911490186721848d0bb1011e023886080bb39442b7856b103a209440c88af1045016e2b8816680b3072c43e405587d21052029c86307aa2192028c03303bd013674489488093197431183c4808f0d5c45e404583b617a48688cd10566123407183ca804f190c2c1850f0a9e405465990730cc219941038103099a0c1c52f854880470f3454c401b839241c200ac057024a07d40b440138fca418c3f5400b816607ec1d68335053a2d32004c0fd1d2601042134007810a01ca002cb3d150242bc2bd400197b2002c0098c230b32040c0048c2109a200145ae8007004e307c0008c1d009a107424f801109ea2af438584730dde2a246124001804e307c0098015164e002c6118599041200145ae800108ca11a46128abd00360434011402780260054593800b184616640818209001230840038001083e009c60e8045184a14e409f86f91a061b0438580551b99009e0048c21083e002c0098c230b32040c2688007093e004427a8abd0e16009c681813e808b004c00a8b270016308c2cc81030412001c000847f01e21afc3858055046d008e0f18e288027002c1048009184200145ae8007002630740268023008a12142358abd183e03ec03d867f0755011661280091842024c0098c1d001613441048023001a2af40028b5d0a3e1074003846f06f2307a013c00b0a7201a2011c023001611b460f85390509008e0608023157a00145ae8013183a01340048c2100161344003807b0cf61a0437986ed1bc2307c2358c250b2e3a72011c023172a01dc00082f905ea0bec60d8c17185202646d0402381920bcc0048c210026307420e800516ba013400582090126001c08b8f0f1b96008c55e8047164e01140138c18808b090414f8c0b048a305c16f82c4804f002c17c82f505f6306c60b8c2900ba165c2428c24804732243408090802704b40028b5d00160824009859701b2006e01f8a671a26367a009c00516ba078c0f584a7164d002e0048c210016133c2638c1f1846004c2318c1c8027309c01180091842002c2638c2309a630a4612800516ba004c55e803f14ce1a04360867d0d8a19ec36b80cd098a000428f841d08761274251848f164e16fc04a8bcf0436006c07780c7182e022460c81e31d26409460540138012308400584cf183e131c030400b802630a40058c1b040e008c6128c2700123084049800516ba00040248abd007e03ec53380750cfa1a0417c82ff0d121b0460c801b008a009c10d8b270b362f3c16f8c2303ca1ab436d8c1c8093002c60d805900a2012417c807680a3008c6128009184200145ae806d183e01446118469183a147c24f805a80a301b40294049984e004c61484ed0016306c10380091842024c0028b5d00021a5434d871d0d121b9435d8045164e0254028804903c6079405a8bcf059a086c077830f19e63062024c20700123084049871d0d76001c0328076808b081c0028b5d000e07ac00a8e1f00ca08d41668c1907fe061a009c00b1836081c0118c2500123084049800516ba001c2f28307002630740248b27008a03d40f5801500ea)))) (q (q (q (ReplayFast.packedGroup 6 0x3403880110cb613f403680491abe11e4236848300b6005c0078960802f00443198017146228cc51c8a3b147a135c29c842b1811005e07e807d0cf61bcc03c80cb05f2044407e8c97002d044610a84d902b903ee4b3896912ba08bc4af40f7818e01f433d867f0de601e407b8a6b1426136409a40f780ce135c6e4812d042a286a079c011146228cc4fa822f1415031e00880fd01e625fa036c00d002217e403680c706220b24120847908da026c06d80fd146228cc51e8cff1415036e2fc807108f211b4241805b00fa19ec37984b9019729b453a8a6315da29da063c5f909de004418e8287125e08343c2406d89fa0b1c282800d0bf201c402f84ef002203bc100847908da120c02d809b00da12e451e409b8bf212e44b9406d81fa01f433d86f300f201b44fd89fd14062bb45024079949e294452b8aed14b101b607e82f902ba01b451184d5145101b607e807d0d061b9415a86070615017e31083f8801b01c423c805b09de11b4241805f00f20034281800f01fa01f433d867d0d021a0c37f86890d821b94065849d0022195c20a8f53013601b44f38979095a2be44f4409b89be18844c184ad0f3501b60d480fd0c6618d4103840119e6384411e810303c6156c01a802b84ba220a007c0110a061274241846d00e2016c4b3895b12ca25a44ae810116ce0be410380c700da106c4a984ad12d6133c1d5802b0262049468186ef0e02417421e850709250036038805b08da120c02f80790022003c006809b12ce256c4b2896912ba2d9c036841b12c60a644af824301b61b8c36781291efa452c08a837512ae06c46f740db85f233cc07b82cd222a254a04dc46d09de03f403e86830dca026c065c9fd13f227641038cdd035205d4303409b81fa01f433d8ce10022195c20a809b13c6278414c89db011e452c1ba89ab036236d204dc0fd00fa1a0c37286810d8219ec352846d0352026c5278a51083628fc14c8a0f011e0bdc0ab83751b6a06c44da812702f61c8426789cd0aee294a04dc1a901fa18cc17c82070802384411e810301ee078c2c9855b019600d406d85c10e7101e6501896f14ae29a44f680fd05f2081c03e815d0d06135c26786e514ea29c47c38e25144d003e0078a0312de295c4f682f90802062c7c781a310a2026c4c6400f8022195c20a805b0c6601e4007896712b6147c5b3810280f3004432b84150c6627ec4fc89d90a3e1004081400f81fa012c0088657082a01e44f289e70a7a106c4f089ab0532087c00789da80f303f403e86830dca19f434481a70c663d94065851f00f2040c2008a508197293c4c28e1119e6026e0f182cd1f1101e6025853d01fa18cc20d851f020610044da8a3f043e0a64507800f811e055c1ba81150325003602d8993133a267c4cd899112aa269417c8207080206a4006885100f2133c16682d503c6268404d800e80bf004432b8415090611b40388a311466258451c89df145e27d420d80fb00be081c33d86f319c228b414c8a0b04863df48a58f03018a0dd44d884551b6a012c0d8899680b7016c4b3804f12b9031e31980110cb6027416a8f5305e21a2c33f8af112de1f6c1368963074a1542038c2a500e211e4520409585ee44c43c3407192c601c4147800108da004451680fd149a3724521407180220a3c236861d0c4628b44b18001148603f402182f708361e1c241867b0cfa29243798aed1496376c1c88a3f00e2389450f8db91eba0ddc08a8fbd136501c652489630086004451680fd148a133c337815d040214f47c589b280b7010c02089fa8023196c008805b05420bba02dc2ab0022026431190c9012a0074017863504ea287c4c089f702c20b4c65f876280230a5406580710222065432b81710556104c02d80c7171a06cc23e84710906004200bca7714363724535401192c627840008a411486291c00b8a4d1bb6139c5258a450b320042063c11102e20aac15080710fe2031c23e8471032d05c6045811082972c240a540cb866601c6155829500e224bc0d2407185420a54088808b0556065402d80cb08fa11c4241818d032e01c44f0800112c627dc51f8a43148e081c264817080e32784000896313ee29045218a470486106c11784c9181201c452681151b22064c52585431365065e30e86230c420dd42fd89e10002258c4fb8a41148603ec0cb822f05fa293450f8ddb1c4a15e20c6c61d0c4606342fd8195036a087c10d800113ee272c51f89d1136506360458195043a06320dac1b51495032e31081c5018e087c10b857a818f0c7c7fa81bb06ea0f344f0800112c627dc52480fb032e032c1828a4d018e291c0c4c4030101016e32b85710b5e016c0c487808377187431183911fe9067e497801282230aac156892f002606ec4b189e10cae18cc32d8635033e068c10b80cd024604420ddc9e10cae196c4b1819f034635cc06641b782d619ea0dac623036a28fc14481dd078d06d61a789e0831b088410c86330c6a258c4f089b31496272c5238d4d0b3219ec340808920ee1a944e98ce30e42078c7f4818c83670eb432b86210b46104c13f82190af5067e0cf89b2835f195c32d81a3033a03346d689b2835b17e44ba8a4c834b1874311830d06120c3c1c883c51bd625d452d419f92c606744f04197848637f470341458bc202cc24c8441098104f609e8e7c823b19042da8f712006) (ReplayFast.packedGroup 6 0xc9c167803b160e27c44bc89dd1c4a376c4f489ef1d8a264400a8b88807726ac4e0816b1bb626fa00fc0110c6618d450b89eb134628040b68041011e078c1ba80a702260ffc1a290b11375000601d86830dca19ec006800f0096026c01e80110562291c3028a4d00020bdc40b80670c3a188c31a804313c20c9c0b582cd1496007c6ed8a3f07223ef47ab89b280770034007804b013600f400882b10092291c40b86570c66196c31a807d1a960a3401d803f1482033423e825f02dd01260088817032a352c65686830dca09640088817009218d400082f7064e01fc0628cbf110503161f590c311d901fe0738ee911d50126033804386420c8c34186e50cf6291c4f0860502d633cc5268a4b1bb628fa01ec011001a026c40b804b001e18d404b803d0562096400082f7009218d40088cad148e019c17b89e102ce292c04b8043018a100451f8221035e361c3fa40438c6623d4081880511de157c65b403d8c6a025c008800d0136205c025800f007a0bdc02183ff07420cb41b686e30cfe381c03e803f2011010e025800d001e026c01e80431b6a0dd4047807f018e0314065c92f11e9031e15289d8818b0dd404782f700ce059c2008cb50c6a025c422836680ff0a94500404380960034007809b007a0bdc0088817032a0e946a5867b0d061b9419480c5008627ac66e80c7196a01fa063c635012e33842c08e151b0e18d404b863304ba046c48d894b12761924729404380960034007809b007a0bdc0088817032a352c34186e5065a19ec0338043018e05a420240c7874a004440b82f7032a352c34186e506520314008881705ee06546a586830dca2cec196407f8022205c17b81951a961a0c3728329059a18d403f40438022003404d88170096003c01e82f7032a352c34186e500ce059c66e8042818b18d404b88c31f4622ea021c011001a026c40b804b001e00f417b81951a961a0c3728329059a18d465a807e807b004440b8a1713b60314063803f008600f404a8995142225f40ca81bd0d96352c50c8a150d0a166c2638df0818f01f433d86830d0a1a94372870f19ba1b4c5078a1b018e0e946c88a1d05f613345718e91044e0572063c635012e36d41ba8383135e08140ce872902fe04841b140c593b6004432b83ff07420eb420a8837012a01f434186850dca1c3c1968e910da6033c50e8a1b09f60a5c1d440958c6618d401d803f008600f40208995142225f44f9816f02da0054087874f168d01fe4a58e3b0c6a025c4a5807f018a3be404a40c5807e3d1203fce79129501260ca8d4b0d061b9419482cd125e252c02482411df2448a03cc92f125101c64978fda80db237465f88de809700340088a3712c2205c03686810d8201c4025807903c628b40cf8011037a06c451c89b116fe277a03cc04b001a004451b8961001e282c40b80710c6618d40b68011146e205c51681bd036228e44d889df1ebe08140c4404b8022265c0068a3712c2003c505881700e201b434086ed0cf618cc31a807900fe24bc063821100b2012c4258a2d075a2c5406584f119520f5c06240cb802218cc83b85690195012e0068011146e25840078a0b102e01c4025863300fe18d402c8011146e205c03686810d82195c51683ad162a100c7af83d71362101c0dc82370b66050c04440cb8ae228e2025c6350c6600340088a3712c2003c505881700e2012c51c8a2d03720eb44d88b151ebe100a063c92f00fe00340088a3712c2003c505881700e2195c6c48e3d03c601b434086c1018e23a445c840307ae08dc20340c7802228b40f1803f018e26c47af89df080642c2025c54f0095031e00881b91472166c4ef40a38c66154203fc011074a28b203cc19f00e301b433e8689002201c44cb81a313bd01c60ca80110c6618d4806816d03c601c44bf803d1b9e028c518849d15f901c60ca86330c6a004485a812313be06744d8406d802218cc31a828d1462381c578807d1a9627d44bf803f032a265c516810f201a05b40598afc8063003c006801112da285c51b8a01102e0a8c08d400f801a003c14c8a46801f0a641478011001e28b44fb80310bf2293202fc92f035900ae31a802b11d901264a586330cb618d43ee8fb31482130c2084031808218d4302809705f618cc56d878704ba1a144a5891b0e1e18e47298ae2802f281c4fc8ddb1409003624186210062005c00680710092280c23c846d14c2017c0c88a1880bf01040088a390f0e19ec3798a69083619fc07e806705ee023c117813f06ea29d408a8ddb14e6135489f812b1bc205f44de405b925e21ca024c18108da005c0068071002218cc32d863508f2016c6b08049085603840a5811f00fe19ec379892f20d209b417882eb02160c4c0a4810901950126038800d002e11e402d8d6109de1424024822107e6017c0a482f3125e00444ba8a3d140e28ac167907b15b5012632b85ae802f005c310803189b6137c2bc401788da11e4038800d1ac225cc07d800f8532258a006c00d001e195c24185ae801f003400787f91a3e005c4b289710cbe25ca00bc07108f2016c23684830ff2347c00b8aef018e01f433d86f300f2032c18380f702220a6452540178c4215e2007c0710022196c00782f105d6042c25a861d001a17e4038801109fa11b404d801701b603f40798a3c802f00c41288c6905321584112400f8cae)) (q (ReplayFast.packedGroup 6 0x12e02c804903ae012c46a405987fe008a02bc0d50f2901560a2827280930124219405180a2075c46a40518f7a02b445e804b91320d0443a877f1291008e4768023117a2524025894b109a2352025c0290cd201543de804b00a20b643ac4051809200bc02881db03f642e42588b42809701242f1802e80930ffc01188bd1292252c322874b079a39ba011c8ed122e23b40148875113225247ef802311a9011e1ff83cd1152010e1ec8f431179010669388d4807f160c499403d90ae04cc09d8143103e2d1448e403b8052226201cc92f12a1005600a8bf0806324bc472400180023802017c00118e90076000865c802b00046e340099f2a08c402240058002111c72d8e6d0ad601742a680091732001428880290c9a0074017801501663de42bf83f503ae1dc4272827f0962180c3a1865d121200c432780e712ea00ec01c8047081a3fda01dc0e712ea00e4023817917162edc5cd8b7517261b645cf402f80020074004864d1cda01740148909088e15ac2a68b99000a1444771802f03ae1dc43a18031007607ec25e81d5092e168c32780e700ca00e41f080468077120c73640318bf224bc0538152805f000400e8e6d0ad6111c795803106e10076004864d1cda111c5cc803b005e178400e402f8002002432685111732111c72d802908c218c43df80bf06ba00f41e187b101061dc4736856b007617e402e89090a9a001432780e712ea00e4023802f02f22e2c5878b9305a6070a01ec0010052002432684471cb61efc5cc80bf0a221184318835d1cda15ac7bc857f07ea139413f80e9166d00ee00080291cb6015c3d84039830e2252018c0b30bc2111c86e84fd1cb605141ca81fb02a2075406c8038805f2b045f2819d173500262238a79088e002486e810d00022bec004866b0cb900762418a9a801324bc2f08659065e00a40738009003a00bc01e803b03ae00c44a88943209a216a018d0a7006100f601e889d0bd6025a01ec03d20d2252201ec5eb205e252a01dc8d9214e236a017c8ed11e640bc441401d8bc200a41d08b9902e609c40178099003a1dd40b08275181900262f08029088e1d9c004886514f205ca004c5e10cb20cbc4398447001232a44158edb1956004a004c5e101ce01cc43c8875079a00241a985de8013178443c80e710e2191c43a802910be218c1a080088063252c8178096805713640bb401f875a0e0200dc0010cd231ca00bc5e9113900461ea8138801f14fc00d81ec801b04740a340099dda186473d40038eaa04ec009400180be0abc04d8011001a205c00f81951a961a0c3728001075a0e9401e804b001e00240018017007600c430286330c6a00ac19382f705f2265450e8a0f0aa2037c0de8ddb1f7d00ae497802a8063003c000801f074a0eb400680090006005c01d8011007e026c40b81951a961a0c372804b142e00c417b808f064e1924328802a802f0044007803f0006007c006809b102e06546a5867d0cee19ec01e806700960c8c00b8041142e023c3aa8ec08083012c01e800d003e002400083a50136004440b81951a96000c033867b125e0c8431a804101be13c4113812c80830044007803f001a007c025803d0136205c0ca8d4b0cfa19dc00180670cf6005c0208049125e039c4ed8043011d012619180ed04c6091c1b140178642276450084010c0a05ac00b403f854a000201dc6350146220c80488aa80070004152800d003e002404d8011102e06546a5867b0dfe00041d683a5007a012c007803b0146039c00189db13b2023c01f82650087003400f803d0096192400789db05ee181404d8011102e06546a5867b0de6000403385b5178a174c21a845109922bcc245812d037205f44d5403f8c0a27c44ec80110cb60b3417582cb056638942da85db13d22bdc2e14003801218cc2a886330c6a039c0018b151e960162004c6571b11000e30281330022205c0ca8d4b0cf6078c0fc8f8f00063a3450789f914b60bdc7128a53098e049c74789b4800718140048a1d141e28246ed80031435002607386050dae019c17b816b007e002400b403f80862882004c08f007e002416780b505960d1c08b40439456376c514403b8022003c04d8133001a205c00f81951a9619f433b867b19c21ac436b8001075a0e9401e804b142e27ac500892f0076078c0fc8f8f14aa3a3451288550c0d00ee50080110c66196c31a8b15064610041358ec114aa0bac74689d50142367200fc001007a003404d804b001e18cc31a801f007e0a9401d8a1713d628040d1808f00260dd405384450aa20ffc0f1859316ad00ee0088817007e01f433d80670cae18cc31a86050086276c4ec89f105ee023c1ba8113088a0d146ed803b0b6206642a880128087068c0cf401f80020a94000803d0022003404d88170096003c3198635003e276c04a89f3132a01f40b6867b0cfa078c35286891b2625f485a80150246271c4d78397033a1db4009401f803e004440b80670c6618d417b804302da038c4c889931c0e023c33d837502d6044c6ed89a680870bdc00f86050022205c30e86230cae18cc32d86350086276450389930092105408989f90732081c2008123010242d40b78b39016225ec03f8cb711bd01264ec8067068a376c4d68a05036e353a021c1e305ee019c00886351c0e023c363867b0d021a0c1ba86c10dca029c08983ff068a) (ReplayFast.packedGroup 6 0x67c2b680570b022a442d640579fce190c04d8660803710141e68f0b039206040f78bc5094a41ea007c0011a163f9c00782cd00ae3f5c050822d19523e542d0801b080d003e0008d0b1a1200e40078fff004602140df400f9a12000468580390646100c0008d0b07b222d41ea8ffd06a60f3444940079fda02347ff8007016a22d2003c029017234240008fed011a342c7ff889d013e3f0c40d84351ffa001c007819f012601bc80f8022800f3fb4046809f000e3f1205ccfed011a3ffc014889d206a008a046c08d037e000468580379ffa0f5401b408d817222d40008029113a342c046803881730004014889d03c63fb468580571e860f3405c859300723f9c015c643080610143328f970cc604041908209005502e61ba8029113a3fb47eb90d5004e3f9a01ec22d007902d67f281be816324bc48c4023925e008a004c92f001102b64978184808b24bc0224075925e01d2034c92f00d1014e4978052815324bc13540a7925e0842051c92f21090286497814e813f24bc15b409d925e209a04dc92f12b102664978b14812b24bc8464091925e1d5a047c92f0f5d020e4978938810324bc468407f925e225203ec92f119101ee49788f680e724bc442406f925e240a033c92f12090196497885c80c724bc441405f925e21fa02ec92f10f90166497888e80af24bc3e24055925e22c2028c92f10d90136497887a809724bc4a24047925e232a021c92f10c5010649788da807724bc4664033925e1e2a017c92f10750086497885e803f24bc4194013925e213a001c92f109500060df892f005e000401d80030026216c09d87550095000e49780030076216c0118001003e249c01089030066407c44e4033869a1c42010c003000200bc2f0807b01b9007e49789510f960f440214003925e000c01787cb0042007c133814c803f24bc01d885b0052227412c801e804300ec12c81bf125e249c7ea885a800700cc497803b10b600a444e80031286011c0e48091002600843b94033925e00ec014889d0082000e4978001004200ec42d802f00062274019815b124e004c3af8936800724bc01780010076216c001804b80f62302023c1bf125e00ec0178047009602a419b80012052230442d8741002609bc7f783ad2145012e497800120522304017803b10b61f2c27f8f8d113a1d047e58012808f011c334842c808f03ac49789430076216c01789370a2a0fd42868927000e04f47f080131d7e227201dc92f000200bc3e5801503b6250c01d8047092a02bc33c81f7113a395414581630026249c7888936808f24bc017800100de160407f89508077076c3ff81fd192201bc28c903709ca13fc0fd82e107910006497803b000200a4023889c800324bc46c802f0f96012c000802f04f62272025c92f005e254401d80151286249c46c890309e600a444e8107013a31f4011403b925e00bc4a8804b002a250c49b814f000a240c27987610172155c01d404b925e254402186690b5500be4978029113a21e4011825d005e3f32023c2b71a4e2362021c943016e24da017c029125e010c4a1804710b600bc2f18049925e0b040114047925e010c4a1876f11822274001c4b9125e191433183cd0005010e497859300860f9402383a31f32053c31b82ec808f03c4021c92f1182164c0eb885b126e011c01480431139011e4978047124e24dc460859303ae216c43c8049113a328c643800500262d2c05e809f120501264978047124e164c49b88c103ae216c43c833f0356004c011825d06ca04cc02e8e4e808f24bc2c981d70a3600a40c7889c808706ac08c40418082250a00fc73f0025000e00f80028083063c493403f857a03ba01dc159002500de497813911b1005e00b8096806b022c2b8909a806715ac0af402d8b0e03d2000c5e1016601540a2800100ad006e1ee8154802b3b7c334801b066a420c00a90ed0ad6018c110854704fa0fbc28483f3006600dc72f87d703ea0eea00ac92f0cd20c045958029066a00b400a9083018602ac12482211bb623e41a2801b1dbe164c16683ff002621bc2c690b9216a03bc2bb82a706e60bcc2d2911b01ae0c9c12a847116e21b8c37389750cfe1c3c05d828d09ea127c56c402d855e23e2011c433005a00d4011402d90ae00ec01f891d028600b4020403f807600fc42b804310ea10cc01a88ed0f5213bc2b6802d1cce26e421a84ab1d1623f2021c433006a2cac476403f802600b442b813b008100f683381f2805b00a4016803d127a00d44768857113200fc009813b0eaa22f4832905e807f00b442b8899007a00fc48e8143082d00fe2b788991cbe04cc0214035807e00d401ec029113200f4021c363067a0134073403d805a00f201ac3b107fe00b442b87b9127a00d402183dd07b624cc01488990b06190c80a85a10cc215340a584cd080e397c09b8105026603444c38fc8808700b449e8ca910ad00fe46a802d10ae00a440d8898805b24cc01688ed0c8600fc02388d500920f3402140498cca16047d6848d1f560acc2ee8948808f190c01688ed07aa19942c48587005a23b41ea85930c8600a444c81e30f721014201866302020bec0bb81951a3a16040ec802903923de485c403f926600b4476893d008e3492016c029009201640eb81651292014402588bd0746235444c8341127a21d476983cd081e00b4862803f186d))) (q (q (ReplayFast.packedGroup 5 0x1c001881b00b1001e01480250072001c021802100a604e2003c0070072004401f803a8023006c008805e800f017c01c800700e60044023405f800e040c036803f8002407401140258072009401f807d1a2e015612e8022804b00e40128055000e0c8c20183d5012a011c191840307aa0d7c01180ad01f1015601280390ab2017a003c025000e00a4033805500c615640104055800e0d04033802300d6097402a805080d7345c003c02500ce00e40218039000e01f2033c025004606042f68e7904b22d0426e4055804603240728180804b030406580790072010403a806b00ce2c44693819f00aa0092035c041068209ec1db8d172196013202fc02900bd01a656f8026807b435401e80131a46009a02ece7d010100f60a1803c804b01e4041890f202e008a004c00d006a00940258083003a00346928009079a3f2c0cf4025800200341ff82cd004606042dd85e90336241c69b907f0c123d3403582f70c3e041426486e3024a1b3c1f18f7c801b0034011800100ba0d4c01485e90b6e0b341d8801b19a242f41598087078a184c32183cd06c200c404786670806101412284d1064a009202ec001001a17a401185b712123344330848d0b02021c3178578801b000400688470301003601180cb06da003406040578b0215f202ac00f00720104065813303f2072403a8dc506da3f1c7758096809300bc0a1803a807f00a4031403983b600040c085f10c8235dc8278662804b0824767401d83b607ec00e8015004a02bc05580490b1a00e42c7803e8073007400a8025015e01240558038809307642bd851701a500e600e858d07da015200ec1db003a40a44848049079a436c01c8000809300040ed8049078d0076335801d03b6015417181fa80ab00040ed83cb009318bc2bf8039891a3fcc0c04035849200a401a83a10b020cec1e6804900720cea024cca500b9005e00b8660806b00d411f4039879a16040078f3c806b0cd418f8029030200d40119069214a013201ad0a5012d003e014800f007204cc01a8444801f0924007866903063b7c086400f826619a40c181f9033e2cf400a81ff001e433c153854d005200e40348029004601240a0807f013a324a024c0591df20152007c6690306067c0148015007201a40248023001e09740a08d17007500e6099866904aa321201bc01b0042025c00b906e8037025c0118001002e06043208bc50036029404e401b8bc204ba007c0a30002005c6bb8180800f0b5c0c040059a4a0202000c0070002001403740018072008c014889d001e3ffc0008d0b006e001c02b85811f39003e0008d0b000e003445a881b1ffa003c01c801b0452) (ReplayFast.packedGroup 4 0x242a005c00506be01440548e7d01910016008801d0032000c00a8077066a002c0cf83ad081e0f34002400b8046004400e80190076002c02384390006005403b855d0a4d002e008801d003200ec001833509ba096400590d3033d002e19a85e101660eb4005822b081d0066008827b178600440018015003a0cd400c83ad0116428c13c4019801a067c58890770342420403d40118022000c01a803900460974021805100b62c4403480c8801b003401c8065000e012c03c8003010639f43af8133014e1c140cf400d80f20104003804b0052025c58880690105001e01a80038006030400c8007000601c4693800d0081006600180c10046000c003804d00ca40d403c4011a182008a001c001000e000c00c802900c602640088d2700f9004601880110045006600380030036006401480368033000400f85e902860d9c01083d507b600cc7728fc3026e0d0c1408617009e176420e867500321adc36e8e950c2607c47dc86608043198c3098ee4803f0004017804507aa3f1c77386670392123402b401b8006001c00680290036024422f80450026007c01e860b00563e5c3218f6107ba0f6c0168660803700a400680030002008c01b8011010a0322008c50f0b6e190c30d833d010d000e000892100060034081906f00a1000e01d80290206)) (q (ReplayFast.packedGroup 2 0xd4002807f0c8602242c18016800b00140048007001e01dc024805d00750026004800d000e002c02d400d80aa001c0068013002241da009c0051faa004c0038c6121a6361c013400f868200541b180050006003c0584015800a0d7c00a84451a4d00560ca8005068200540348ee5002500560068011816e) (ReplayFast.packedGroup 0 0x4b90002060400285bb00c2000a002c4b9207e0602001c0030052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26493 : (runProg 6 (evenMask 217) (s26493,get4 s26493 0) p26493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h80 h84 h94 h100 h107 h109 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s26493 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4829 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z705,Z6382,Z705,Z705⟩,⟨Z1614,(R Z7471 u80 80),Z1614,Z1614⟩,(R (R (R Z2876 u115 115) u120 120) u127 127)⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R Z5343 u107 107),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z942 u20 20),Z6737,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u116 (R u100 Z1860 100) 116),Z3355⟩,⟨⟨(R u7 Z342 7),(R (R Z5745 u115 115) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),Z6903,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u100 Z2061 100),Z3663⟩,⟨⟨Z515,(R Z6062 u28 28),Z515,Z515⟩,⟨Z1372,(R Z7195 u80 80),Z1372,Z1372⟩,Z2401,(R Z4350 u115 115)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4896 u115 115) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z751 71),Z6458,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R Z7591 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2952 121)⟩,⟨⟨Z268,Z5424,Z268,Z268⟩,⟨(R u116 (R u84 Z1009 84) 116),Z6766,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,Z1928,Z3413⟩,⟨⟨(R u1 Z401 1),(R (R Z5780 u115 115) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1191,(R Z6940 u80 80),Z1191,Z1191⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3757⟩,⟨⟨Z555,Z6146,Z555,Z555⟩,⟨(R u84 Z1425 84),(R Z7248 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z4564⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4989 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,(R Z6538 u28 28),Z811,Z811⟩,⟨(R u100 Z1739 100),(R Z7734 u28 28),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z305 7),(R (R Z5504 u117 117) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1060,Z6828,Z1060,Z1060⟩,(R Z1975 u110 110),Z3472⟩,⟨⟨Z456,(R (R Z5845 u115 115) u124 124),Z456,Z456⟩,⟨(R u57 Z1242 57),Z7054,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2202,(R Z4028 u114 114)⟩,⟨⟨(R Z594 u80 80),Z6230,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1487,(R Z7294 u80 80),Z1487,Z1487⟩,Z2570,(R (R Z4703 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5220 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z886 u20 20),Z6614,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z7767 u28 28),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z326 71),(R Z5608 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1108,(R Z6886 u80 80),Z1108,Z1108⟩,(R u71 Z2013 71),Z3546⟩,⟨⟨Z483,Z5986,Z483,Z483⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z7128 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2261,Z4216⟩,⟨⟨Z646,(R (R Z6310 u28 28) u80 80),Z646,Z646⟩,⟨(R u63 Z1566 63),(R Z7422 u80 80),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u126 Z2818 126),(R Z4781 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4857 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z714 7),Z6402,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1637,(R Z7483 u80 80),Z1637,Z1637⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z5375,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z969 u115 115),Z6745,(R Z969 u115 115),(R Z969 u115 115)⟩,(R u116 (R u100 Z1864 100) 116),Z3373⟩,⟨⟨(R u71 Z363 71),(R (R Z5755 u107 107) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R Z6907 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u100 Z2074 100),Z3690⟩,⟨⟨Z525,Z6078,Z525,Z525⟩,⟨Z1379,(R Z7199 u80 80),Z1379,Z1379⟩,(R u63 Z2420 63),Z4394⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4932 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z770,Z6482,Z770,Z770⟩,⟨(R u65 Z1698 65),(R Z7596 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2957 121)⟩,⟨⟨Z285,(R Z5437 u114 114),Z285,Z285⟩,⟨(R u84 Z1013 84),(R Z6780 u80 80),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3425⟩,⟨⟨(R u65 Z422 65),(R (R Z5786 u120 120) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u20 20),(R Z6993 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2166,Z3868⟩,⟨⟨Z564,Z6166,Z564,Z564⟩,⟨Z1432,(R Z7252 u28 28),Z1432,Z1432⟩,Z2497,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5018 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z823 1),(R Z6554 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1751 100),(R Z7742 u28 28),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z312 7),(R Z5519 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1074 u117 117),(R Z6843 u28 28),(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R u7 Z1984 7),Z3495⟩,⟨⟨Z467,(R (R (R Z5858 u114 114) u117 117) u124 124),Z467,Z467⟩,⟨(R u57 Z1250 57),(R Z7071 u80 80),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R Z2212 u171 171),(R Z4044 u124 124)⟩,⟨⟨Z599,Z6250,Z599,Z599⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7298 u80 80),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z4715 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5268 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z892 84),Z6638,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u100 Z1848 100),(R u126 Z3306 126)⟩,⟨⟨(R u71 Z330 71),(R Z5636 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1123 u94 94),Z6890,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u71 Z2021 71),Z3613⟩,⟨⟨Z487,Z6002,Z487,Z487⟩,⟨Z1322,Z7167,Z1322,Z1322⟩,(R Z2268 u36 36),Z4254⟩,⟨⟨Z657,(R Z6326 u80 80),Z657,Z657⟩,⟨Z1582,(R (R Z7446 u28 28) u80 80),Z1582,Z1582⟩,(R u63 Z2827 63),(R Z4796 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4865 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z722 7),Z6418,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1654 u94 94),(R Z7526 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5383 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1001 84),Z6753,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R Z1893 u45 45),Z3380⟩,⟨⟨(R u71 Z370 71),(R (R Z5759 u107 107) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),(R Z6917 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 (R u109 Z2115 109) 121),Z3725⟩,⟨⟨(R Z544 u107 107),(R Z6110 u80 80),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1389,(R Z7205 u28 28),Z1389,Z1389⟩,(R (R Z2452 u107 107) u127 127),(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4949 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z777,Z6502,Z777,Z777⟩,⟨(R u65 Z1704 65),Z7627,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z291,(R Z5471 u124 124),Z291,Z291⟩,⟨(R u84 Z1017 84),(R Z6788 u80 80),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1960,Z3441⟩,⟨⟨(R u65 Z430 65),(R (R Z5800 u107 107) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1210,(R Z7000 u28 28),Z1210,Z1210⟩,(R Z2185 u110 110),Z3984⟩,⟨⟨Z575,Z6190,Z575,Z575⟩,⟨Z1447,Z7258,Z1447,Z1447⟩,(R (R Z2504 u80 80) u110 110),(R (R Z4614 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5036 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),Z6574,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R Z7750 u28 28),Z1765,Z1765⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z317 7),(R (R Z5557 u107 107) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,Z6851,Z1079,Z1079⟩,(R u7 Z1992 7),Z3503⟩,⟨⟨Z473,(R (R (R Z5869 u117 117) u120 120) u124 124),Z473,Z473⟩,⟨(R u121 Z1271 121),(R Z7078 u80 80),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2245,Z4082⟩,⟨⟨(R Z625 u45 45),Z6266,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1555,(R Z7355 u28 28),Z1555,Z1555⟩,Z2633,Z4741⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5283 u107 107) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z904 84),Z6658,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u116 (R u100 Z1852 100) 116),Z3319⟩,⟨⟨Z334,(R (R Z5645 u115 115) u124 124),Z334,Z334⟩,⟨(R Z1128 u94 94),Z6894,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2038,Z3641⟩,⟨⟨Z491,Z6018,Z491,Z491⟩,⟨(R Z1339 u94 94),Z7179,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u100 Z2286 100),(R Z4278 u107 107)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z6346 u80 80),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1591,(R (R Z7450 u28 28) u80 80),Z1591,Z1591⟩,(R u63 Z2836 63),Z4803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4874 u107 107) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z745 71),Z6434,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,(R Z7578 u28 28),Z1659,Z1659⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5406 u114 114) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z6760,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R u109 Z1902 109),Z3386⟩,⟨⟨(R u1 Z392 1),(R Z5772 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),(R Z6934 u80 80),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 (R u109 Z2128 109) 121),Z3750⟩,⟨⟨Z548,(R Z6130 u28 28),Z548,Z548⟩,⟨Z1393,Z7227,Z1393,Z1393⟩,Z2463,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4964 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z781,Z6518,Z781,Z781⟩,⟨Z1729,(R Z7651 u28 28),Z1729,Z1729⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z296,(R Z5492 u124 124),Z296,Z296⟩,⟨Z1046,(R Z6796 u28 28),Z1046,Z1046⟩,Z1969,Z3449⟩,⟨⟨Z450,(R (R (R Z5814 u107 107) u120 120) u124 124),Z450,Z450⟩,⟨(R u84 Z1225 84),(R Z7043 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2194,Z3996⟩,⟨⟨Z582,Z6210,Z582,Z582⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z7271,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u57 Z2515 57),(R (R Z4685 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5049 u115 115) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,Z6590,Z864,Z864⟩,⟨(R Z1788 u36 36),(R Z7759 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z321 71),(R (R Z5582 u117 117) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6873,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u7 Z1997 7),Z3519⟩,⟨⟨Z479,Z5966,Z479,Z479⟩,⟨(R u121 Z1279 121),Z7088,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2252,(R Z4114 u124 124)⟩,⟨⟨(R u109 Z632 109),(R Z6294 u80 80),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u63 Z1560 63),(R (R Z7413 u28 28) u80 80),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4749 u124 124)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5308 u117 117) u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z932,Z6713,Z932,Z932⟩,(R u116 (R u100 Z1856 100) 116),Z3326⟩,⟨⟨(R u7 Z338 7),(R (R Z5723 u107 107) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),Z6898,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2054,Z3647⟩,⟨⟨Z503,(R Z6042 u80 80),Z503,Z503⟩,⟨Z1359,(R Z7189 u80 80),Z1359,Z1359⟩,(R (R (R u109 Z2342 109) u110 110) u125 125),Z4330⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z6366,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R Z1603 u127 127),(R Z7456 u80 80),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R (R (R (R Z2872 u115 115) u117 117) u120 120) u127 127),Z4813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4832 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z707 7),Z6386,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z7474 u80 80),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2877 u115 115) u117 117) u127 127)⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R Z5350 u124 124),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z943,(R Z6738 u28 28),Z943,Z943⟩,(R u116 (R u100 Z1861 100) 116),Z3357⟩,⟨⟨(R u7 Z343 7),(R (R Z5748 u117 117) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),Z6904,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u100 Z2067 100),Z3665⟩,⟨⟨Z518,Z6066,Z518,Z518⟩,⟨Z1373,(R Z7196 u80 80),Z1373,Z1373⟩,(R u63 Z2407 63),(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4899 u117 117) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z761,Z6466,Z761,Z761⟩,⟨(R u65 Z1692 65),(R Z7592 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2953 121)⟩,⟨⟨Z269,(R Z5425 u114 114),Z269,Z269⟩,⟨(R u84 Z1010 84),Z6770,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z1931,Z3415⟩,⟨⟨(R u65 Z415 65),(R (R Z5781 u115 115) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1197,(R Z6941 u80 80),Z1197,Z1197⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3823⟩,⟨⟨Z557,Z6150,Z557,Z557⟩,⟨Z1426,(R Z7249 u28 28),Z1426,Z1426⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z4570 u115 115)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5010 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z814 1),(R Z6542 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1740 100),(R Z7735 u28 28),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z306 7),(R (R Z5506 u120 120) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1070,(R Z6839 u28 28),Z1070,Z1070⟩,(R Z1976 u110 110),Z3475⟩,⟨⟨Z459,(R (R Z5848 u117 117) u124 124),Z459,Z459⟩,⟨(R u57 Z1244 57),Z7056,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2207,(R Z4038 u120 120)⟩,⟨⟨Z596,(R Z6234 u80 80),Z596,Z596⟩,⟨Z1490,(R Z7295 u80 80),Z1490,Z1490⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z4704 u115 115) u124 124)⟩⟩,⟨⟨⟨Z87,(R Z5233 u124 124),Z87,Z87⟩,⟨(R Z887 u20 20),Z6626,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1845 100),Z7790,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z327 71),(R Z5615 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1112,Z6887,Z1112,Z1112⟩,(R u71 Z2016 71),Z3547⟩,⟨⟨Z484,(R Z5990 u28 28),Z484,Z484⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z7133 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2264 u36 36),(R Z4236 u115 115)⟩,⟨⟨Z652,(R Z6314 u80 80),Z652,Z652⟩,⟨(R u63 Z1572 63),(R Z7429 u80 80),(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R (R (R Z2821 u114 114) u117 117) u120 120),(R Z4782 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4859 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z716 7),Z6406,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1641,(R Z7491 u28 28),Z1641,Z1641⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R Z5377 u115 115),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z997 84),(R Z6749 u80 80),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u100 Z1866 100),Z3375⟩,⟨⟨(R u71 Z364 71),(R (R Z5756 u107 107) u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),Z6908,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2080 u120 120),Z3691⟩,⟨⟨Z540,Z6082,Z540,Z540⟩,⟨Z1384,(R Z7201 u80 80),Z1384,Z1384⟩,(R Z2423 u45 45),(R Z4413 u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4935 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z771,Z6490,Z771,Z771⟩,⟨(R u65 Z1700 65),Z7602,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2961 121)⟩,⟨⟨Z287,(R Z5441 u124 124),Z287,Z287⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z6782 u80 80),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,Z1951,Z3427⟩,⟨⟨(R u65 Z424 65),(R (R Z5796 u107 107) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1206,(R Z6995 u28 28),Z1206,Z1206⟩,Z2171,(R Z3967 u124 124)⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z6174 u80 80),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R u84 Z1434 84),(R Z7253 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R Z2501 u110 110),(R Z4596 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5019 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z843 65),(R Z6558 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1753 100),(R Z7743 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z314 7),(R Z5540 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1075 u117 117),(R Z6844 u28 28),(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R u7 Z1986 7),Z3498⟩,⟨⟨Z469,(R (R (R Z5860 u114 114) u120 120) u124 124),Z469,Z469⟩,⟨(R u121 Z1265 121),(R (R Z7072 u28 28) u80 80),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2213 u171 171),Z4058⟩,⟨⟨Z620,(R Z6254 u28 28),Z620,Z620⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7302 u80 80),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2629,(R (R Z4716 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5270,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,Z6642,Z895,Z895⟩,(R u100 Z1849 100),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R u71 Z331 71),(R (R Z5638 u114 114) u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1124 u94 94),(R Z6891 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u71 Z2022 71),Z3632⟩,⟨⟨Z488,Z6006,Z488,Z488⟩,⟨Z1328,(R Z7173 u80 80),Z1328,Z1328⟩,(R u100 Z2279 100),Z4256⟩,⟨⟨Z663,(R Z6330 u80 80),Z663,Z663⟩,⟨Z1584,(R (R Z7447 u28 28) u80 80),Z1584,Z1584⟩,Z2828,(R Z4797 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4866 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z723 7),Z6422,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z7527 u28 28),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5386 u107 107) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1002 84),(R Z6754 u28 28),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1894,Z3382⟩,⟨⟨(R Z386 u80 80),(R Z5768 u114 114),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u71 Z1169 71),Z6918,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2117 121),Z3727⟩,⟨⟨(R Z545 u107 107),Z6114,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1390,Z7214,Z1390,Z1390⟩,Z2454,Z4443⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4950 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z778,Z6506,Z778,Z778⟩,⟨Z1706,(R Z7645 u28 28),Z1706,Z1706⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z293,(R Z5474 u107 107),Z293,Z293⟩,⟨Z1023,(R Z6789 u80 80),Z1023,Z1023⟩,Z1962,Z3443⟩,⟨⟨Z440,(R (R (R Z5805 u107 107) u114 114) u124 124),Z440,Z440⟩,⟨(R u84 Z1213 84),(R Z7038 u80 80),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2186,Z3986⟩,⟨⟨Z576,(R Z6194 u28 28),Z576,Z576⟩,⟨Z1461,Z7259,Z1461,Z1461⟩,(R (R Z2506 u80 80) u110 110),(R (R Z4616 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5040 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z854 65),Z6578,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1779,(R Z7754 u28 28),Z1779,Z1779⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z318 71),(R Z5570 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,Z6855,Z1082,Z1082⟩,(R u7 Z1993 7),Z3505⟩,⟨⟨Z476,Z5954,Z476,Z476⟩,⟨(R u121 Z1274 121),(R Z7079 u80 80),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2246,(R Z4086 u107 107)⟩,⟨⟨Z628,Z6270,Z628,Z628⟩,⟨Z1556,(R Z7356 u28 28),Z1556,Z1556⟩,(R (R Z2634 u52 52) u179 179),(R Z4745 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5296 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,Z6690,Z907,Z907⟩,(R u100 Z1853 100),Z3321⟩,⟨⟨(R u7 Z335 7),(R (R Z5648 u117 117) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,Z6895,Z1129,Z1129⟩,Z2044,Z3642⟩,⟨⟨Z492,Z6026,Z492,Z492⟩,⟨(R Z1340 u94 94),Z7182,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R (R Z2291 u107 107) u124 124),(R Z4306 u124 124)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z6350,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1600,(R (R Z7452 u28 28) u80 80),Z1600,Z1600⟩,Z2838,(R Z4804 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4883 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z746 71),Z6438,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),(R Z7588 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5410 u115 115) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z6761,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R Z1920 u117 117),Z3388⟩,⟨⟨(R u1 Z395 1),(R (R Z5776 u114 114) u120 120),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1175 71),(R (R Z6936 u28 28) u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2136,Z3753⟩,⟨⟨Z550,Z6134,Z550,Z550⟩,⟨Z1421,Z7237,Z1421,Z1421⟩,Z2472,(R Z4556 u107 107)⟩⟩,⟨⟨⟨Z35,(R Z4977 u124 124),Z35,Z35⟩,⟨Z782,Z6522,Z782,Z782⟩,⟨(R Z1734 u36 36),(R Z7693 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u57 Z3020 57)⟩,⟨⟨Z297,(R (R Z5496 u114 114) u120 120),Z297,Z297⟩,⟨Z1047,Z6797,Z1047,Z1047⟩,(R Z1971 u110 110),Z3469⟩,⟨⟨Z452,(R (R Z5840 u114 114) u120 120),Z452,Z452⟩,⟨(R Z1232 u120 120),Z7048,(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2196,Z4010⟩,⟨⟨Z587,Z6214,Z587,Z587⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7286,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u57 Z2518 57),(R (R Z4686 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5052 u117 117) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z873,Z6598,Z873,Z873⟩,⟨(R Z1790 u36 36),(R Z7762 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z322 71),(R (R Z5584 u120 120) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6878,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u71 Z2007 71),Z3521⟩,⟨⟨Z480,(R Z5970 u80 80),Z480,Z480⟩,⟨(R u121 Z1280 121),Z7091,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2254,(R Z4116 u124 124)⟩,⟨⟨(R u109 Z635 109),(R Z6298 u80 80),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u63 Z1562 63),(R Z7414 u80 80),(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4774⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5310 u120 120) u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z935,Z6731,Z935,Z935⟩,(R u100 Z1857 100),Z3351⟩,⟨⟨(R u7 Z339 7),(R Z5736 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),Z6900,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2055 u36 36),Z3649⟩,⟨⟨Z509,Z6046,Z509,Z509⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z7191 u80 80),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R (R (R u109 Z2344 109) u110 110) u125 125),Z4332⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z6370,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R Z1604 u127 127),(R Z7460 u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R (R (R Z2873 u115 115) u117 117) u120 120) u127 127),(R Z4817 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4835 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z710 7),Z6390,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7478 u80 80),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2888⟩,⟨⟨(R u84 Z184 84),(R Z5371 u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z945 84),Z6743,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u100 Z1862 100),Z3359⟩,⟨⟨(R u7 Z344 7),(R (R Z5750 u120 120) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),Z6905,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u100 Z2069 100),Z3670⟩,⟨⟨Z519,Z6070,Z519,Z519⟩,⟨Z1375,(R Z7197 u80 80),Z1375,Z1375⟩,Z2408,(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4901 u120 120) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z764,Z6474,Z764,Z764⟩,⟨(R u65 Z1694 65),(R Z7593 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2955 121)⟩,⟨⟨Z270,(R Z5429 u124 124),Z270,Z270⟩,⟨(R u116 (R u84 Z1011 84) 116),Z6774,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,Z1937,Z3422⟩,⟨⟨(R u65 Z418 65),(R (R Z5783 u117 117) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1202,(R Z6945 u80 80),Z1202,Z1202⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3854⟩,⟨⟨Z559,Z6154,Z559,Z559⟩,⟨(R u84 Z1428 84),(R Z7250 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2485,(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5015 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z817 1),(R Z6546 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,(R Z7737 u28 28),Z1743,Z1743⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z308 7),Z5514,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1072 u117 117),(R Z6841 u28 28),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z1977,Z3489⟩,⟨⟨Z461,(R (R Z5850 u120 120) u124 124),Z461,Z461⟩,⟨(R u57 Z1245 57),Z7057,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2209,(R Z4041 u124 124)⟩,⟨⟨(R Z597 u80 80),Z6238,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7296 u80 80),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z4713 u117 117) u124 124)⟩⟩,⟨⟨⟨Z88,(R Z5245 u124 124),Z88,Z88⟩,⟨(R Z890 u20 20),Z6630,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u100 Z1846 100),Z7822,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z328 71),(R (R Z5623 u107 107) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1114,Z6888,Z1114,Z1114⟩,(R u71 Z2018 71),Z3550⟩,⟨⟨Z485,Z5994,Z485,Z485⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z7155,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R Z2266 u36 36),(R Z4246 u124 124)⟩,⟨⟨Z653,(R Z6318 u80 80),Z653,Z653⟩,⟨Z1580,(R Z7433 u80 80),Z1580,Z1580⟩,Z2825,(R Z4790 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z719 7),(R Z6410 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1650,(R Z7502 u28 28),Z1650,Z1650⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5379 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),Z6750,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1871,Z3376⟩,⟨⟨(R u71 Z366 71),(R (R Z5757 u107 107) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),Z6910,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2083,Z3692⟩,⟨⟨(R Z541 u107 107),Z6086,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1386,Z7203,Z1386,Z1386⟩,(R u109 Z2429 109),(R Z4414 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4942,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z774,(R Z6494 u28 28),Z774,Z774⟩,⟨(R u65 Z1701 65),Z7604,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2962 121)⟩,⟨⟨Z288,(R Z5464 u107 107),Z288,Z288⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z6783 u28 28) u80 80),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,Z1954,Z3428⟩,⟨⟨(R u65 Z427 65),(R (R Z5798 u107 107) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1207 u20 20),(R Z6996 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2177,Z3974⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z6178,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,⟨(R u84 Z1437 84),(R Z7254 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R (R Z2502 u80 80) u110 110),(R (R Z4602 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5022 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z845 65),(R Z6566 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,(R Z7744 u28 28),Z1756,Z1756⟩,(R (R (R (R Z3069 u107 107) u115 115) u124 124) u127 127)⟩,⟨⟨(R u7 Z315 7),(R Z5549 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,(R Z6845 u28 28),Z1076,Z1076⟩,(R u7 Z1987 7),Z3500⟩,⟨⟨Z470,(R (R (R Z5864 u115 115) u117 117) u124 124),Z470,Z470⟩,⟨(R u121 Z1268 121),(R Z7073 u80 80),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2242,Z4060⟩,⟨⟨(R Z621 u45 45),Z6258,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1553,(R Z7304 u80 80),Z1553,Z1553⟩,Z2630,(R (R Z4722 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5275 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z901 84),Z6650,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u116 (R u100 Z1850 100) 116),Z3317⟩,⟨⟨(R u71 Z332 71),(R (R Z5641 u114 114) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1126 u94 94),Z6892,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u71 Z2023 71),Z3633⟩,⟨⟨Z489,Z6010,Z489,Z489⟩,⟨(R Z1336 u94 94),Z7175,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2281,Z4260⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z6334 u80 80),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1585,(R (R Z7448 u28 28) u80 80),Z1585,Z1585⟩,(R u63 Z2830 63),Z4799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4869 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z725 7),Z6426,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1656 u80 80) u94 94),Z7538,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5388 u107 107) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z6757,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R Z1897 u45 45),Z3384⟩,⟨⟨Z387,(R Z5770 u117 117),Z387,Z387⟩,⟨(R u71 Z1171 71),Z6920,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2119 121),Z3729⟩,⟨⟨Z546,Z6118,Z546,Z546⟩,⟨Z1391,(R Z7217 u28 28),Z1391,Z1391⟩,Z2459,(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4953,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z779,Z6510,Z779,Z779⟩,⟨Z1712,(R Z7648 u28 28),Z1712,Z1712⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z294,(R (R Z5477 u107 107) u117 117),Z294,Z294⟩,⟨Z1032,(R Z6790 u80 80),Z1032,Z1032⟩,Z1963,Z3445⟩,⟨⟨Z444,(R (R (R Z5809 u107 107) u115 115) u124 124),Z444,Z444⟩,⟨(R u84 Z1219 84),Z7039,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R Z2187 u110 110),Z3988⟩,⟨⟨Z580,Z6198,Z580,Z580⟩,⟨Z1464,Z7260,Z1464,Z1464⟩,(R u57 Z2509 57),(R Z4666 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5042 u114 114) u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z856 65),Z6582,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1782,(R Z7755 u28 28),Z1782,Z1782⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z319 71),(R (R Z5575 u114 114) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,Z6862,Z1088,Z1088⟩,(R u7 Z1995 7),Z3506⟩,⟨⟨Z477,Z5958,Z477,Z477⟩,⟨(R u121 Z1276 121),Z7082,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2248,(R Z4100 u114 114)⟩,⟨⟨(R u109 Z629 109),Z6274,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u63 Z1557 63),(R Z7358 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R (R Z2635 u52 52) u179 179),(R Z4746 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5301 u114 114) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z915 u114 114),Z6698,(R Z915 u114 114),(R Z915 u114 114)⟩,(R u116 (R u100 Z1854 100) 116),Z3323⟩,⟨⟨(R u7 Z336 7),(R (R Z5650 u120 120) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),Z6896,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2052 u36 36),Z3644⟩,⟨⟨Z493,Z6030,Z493,Z493⟩,⟨Z1341,Z7187,Z1341,Z1341⟩,(R u109 Z2334 109),(R Z4308 u124 124)⟩,⟨⟨Z683,Z6358,Z683,Z683⟩,⟨(R Z1601 u127 127),(R Z7454 u80 80),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u63 Z2842 63),(R Z4810 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4887 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z748 71),Z6446,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),(R Z7589 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2949 121)⟩,⟨⟨Z247,(R (R Z5413 u117 117) u124 124),Z247,Z247⟩,⟨(R u84 Z1007 84),(R Z6764 u80 80),(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z1924,Z3390⟩,⟨⟨(R u1 Z396 1),(R (R Z5777 u114 114) u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1177,(R Z6937 u80 80),Z1177,Z1177⟩,Z2145,Z3754⟩,⟨⟨Z551,Z6138,Z551,Z551⟩,⟨(R u84 Z1422 84),Z7243,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z4562⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4982 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z783,Z6530,Z783,Z783⟩,⟨(R Z1735 u36 36),(R Z7696 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u57 Z3021 57)⟩,⟨⟨Z298,(R (R Z5497 u114 114) u124 124),Z298,Z298⟩,⟨Z1051,(R Z6808 u28 28),Z1051,Z1051⟩,(R Z1972 u110 110),Z3470⟩,⟨⟨Z453,(R (R Z5841 u114 114) u124 124),Z453,Z453⟩,⟨Z1235,Z7049,Z1235,Z1235⟩,Z2198,(R Z4014 u107 107)⟩,⟨⟨Z588,Z6218,Z588,Z588⟩,⟨Z1484,Z7287,Z1484,Z1484⟩,(R u57 Z2522 57),(R (R Z4688 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5054 u120 120) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z882,Z6602,Z882,Z882⟩,⟨Z1791,(R Z7763 u28 28),Z1791,Z1791⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u71 Z324 71),(R Z5603 u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1103,Z6884,Z1103,Z1103⟩,(R u71 Z2010 71),Z3524⟩,⟨⟨Z481,Z5974,Z481,Z481⟩,⟨Z1282,(R Z7097 u28 28),Z1282,Z1282⟩,Z2255,Z4192⟩,⟨⟨(R u109 Z641 109),(R Z6302 u80 80),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u63 Z1563 63),(R Z7418 u80 80),(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4777⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5325 u124 124),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z938 u20 20),(R Z6733 u80 80),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u116 (R u100 Z1858 100) 116),Z3352⟩,⟨⟨(R u7 Z340 7),(R (R Z5741 u114 114) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z6901,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u100 Z2057 100),Z3651⟩,⟨⟨Z512,Z6050,Z512,Z512⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z7192 u28 28) u80 80),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z4334 u107 107)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6374,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1605 u127 127),(R Z7467 u80 80),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R (R (R Z2874 u115 115) u117 117) u120 120),(R Z4824 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4836 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z713 7),Z6398,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z7482 u80 80),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u100 Z185 100),(R Z5373 u107 107),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z948 84),Z6744,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u116 (R u100 Z1863 100) 116),Z3372⟩,⟨⟨(R u71 Z361 71),(R Z5754 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),Z6906,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2071,Z3689⟩,⟨⟨Z522,Z6074,Z522,Z522⟩,⟨Z1377,(R Z7198 u80 80),Z1377,Z1377⟩,(R u63 Z2418 63),(R Z4386 u107 107)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4927,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z768,Z6478,Z768,Z768⟩,⟨(R u65 Z1695 65),(R Z7594 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2956 121)⟩,⟨⟨Z271,Z5436,Z271,Z271⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z6779 u80 80),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3424⟩,⟨⟨(R u65 Z421 65),(R (R Z5784 u117 117) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u20 20),(R Z6961 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3866⟩,⟨⟨Z561,Z6158,Z561,Z561⟩,⟨(R u84 Z1431 84),(R Z7251 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2488,(R Z4584 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5016 u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z819 1),(R Z6550 u28 28),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 Z1749 100),(R Z7740 u28 28),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z309 7),(R Z5515 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1073 u117 117),(R Z6842 u28 28),(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R u7 Z1981 7),Z3491⟩,⟨⟨Z462,(R (R (R Z5855 u114 114) u115 115) u124 124),Z462,Z462⟩,⟨(R u57 Z1248 57),(R Z7070 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2210 u171 171),(R Z4042 u124 124)⟩,⟨⟨(R Z598 u80 80),Z6242,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z7297 u28 28) u80 80),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4714 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5266 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z891 84),Z6634,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z7827,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z329 71),(R Z5632 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1121,Z6889,Z1121,Z1121⟩,(R u71 Z2019 71),Z3551⟩,⟨⟨Z486,Z5998,Z486,Z486⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z7158,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2267 u36 36),(R Z4248 u124 124)⟩,⟨⟨Z654,(R Z6322 u80 80),Z654,Z654⟩,⟨Z1581,(R (R Z7444 u28 28) u80 80),Z1581,Z1581⟩,Z2826,(R Z4794 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4863 u115 115),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z720 7),Z6414,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z7522 u28 28),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5380 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z6751,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,Z1874,Z3378⟩,⟨⟨(R u71 Z367 71),(R (R Z5758 u107 107) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),Z6916,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u57 Z2086 57),Z3696⟩,⟨⟨(R Z543 u107 107),Z6102,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1388,Z7204,Z1388,Z1388⟩,(R u109 Z2431 109),(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4947 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z775,Z6498,Z775,Z775⟩,⟨(R u65 Z1703 65),Z7626,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2963 121)⟩,⟨⟨Z290,Z5466,Z290,Z290⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z6784 u80 80),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,Z1957,Z3430⟩,⟨⟨(R u65 Z428 65),(R (R Z5799 u107 107) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),(R Z6997 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2183 u110 110),Z3982⟩,⟨⟨Z574,Z6182,Z574,Z574⟩,⟨(R Z1443 u124 124),(R Z7256 u28 28),(R Z1443 u124 124),(R Z1443 u124 124)⟩,(R (R Z2503 u80 80) u110 110),(R (R Z4613 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5027 u107 107) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z847 65),Z6570,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1763 u114 114),(R Z7748 u28 28),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z316 7),(R Z5552 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,(R Z6847 u28 28),Z1077,Z1077⟩,(R u7 Z1990 7),Z3501⟩,⟨⟨Z472,(R (R (R Z5866 u115 115) u120 120) u124 124),Z472,Z472⟩,⟨(R u121 Z1270 121),(R Z7077 u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2243,Z4068⟩,⟨⟨(R Z623 u45 45),Z6262,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1554,(R Z7322 u28 28),Z1554,Z1554⟩,Z2632,(R (R Z4723 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5278 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z902 84),Z6654,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u100 Z1851 100),Z3318⟩,⟨⟨(R u71 Z333 71),(R (R Z5644 u115 115) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1127 u94 94),Z6893,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2030,Z3635⟩,⟨⟨Z490,Z6014,Z490,Z490⟩,⟨(R Z1337 u94 94),(R Z7178 u28 28),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u100 Z2283 100),Z4274⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z6338 u80 80),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1590,(R (R Z7449 u28 28) u80 80),Z1590,Z1590⟩,(R u63 Z2834 63),Z4800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4870 u107 107) u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z742 71),Z6430,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z7568 u28 28),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5401 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1004 84),Z6759,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u109 Z1899 109),Z3385⟩,⟨⟨(R u1 Z389 1),(R Z5771 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R Z6933 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 (R u109 Z2126 109) 121),Z3732⟩,⟨⟨Z547,Z6126,Z547,Z547⟩,⟨Z1392,Z7224,Z1392,Z1392⟩,Z2461,(R Z4546 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4956,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z780,Z6514,Z780,Z780⟩,⟨Z1718,(R Z7649 u28 28),Z1718,Z1718⟩,Z3018⟩,⟨⟨Z295,(R (R Z5479 u107 107) u124 124),Z295,Z295⟩,⟨Z1044,Z6793,Z1044,Z1044⟩,Z1966,Z3446⟩,⟨⟨Z446,(R (R (R Z5812 u107 107) u117 117) u124 124),Z446,Z446⟩,⟨Z1222,Z7042,Z1222,Z1222⟩,(R Z2188 u110 110),Z3990⟩,⟨⟨Z581,Z6206,Z581,Z581⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7264,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u57 Z2512 57),(R Z4668 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5045 u114 114) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,Z6586,Z859,Z859⟩,⟨(R Z1787 u36 36),(R Z7758 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z320 71),(R (R Z5579 u115 115) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6866,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u7 Z1996 7),Z3517⟩,⟨⟨Z478,Z5962,Z478,Z478⟩,⟨(R u121 Z1277 121),Z7084,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2249,(R Z4113 u124 124)⟩,⟨⟨Z631,Z6290,Z631,Z631⟩,⟨Z1559,(R (R Z7401 u28 28) u80 80),Z1559,Z1559⟩,Z2735,(R Z4748 u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5305 u115 115) u124 124),Z141,Z141⟩,⟨Z917,Z6706,Z917,Z917⟩,(R u100 Z1855 100),Z3325⟩,⟨⟨(R u7 Z337 7),(R Z5715 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z6897,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2053 u36 36),Z3645⟩,⟨⟨Z500,Z6038,Z500,Z500⟩,⟨Z1358,(R Z7188 u80 80),Z1358,Z1358⟩,(R u109 Z2336 109),Z4316⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z6362 u28 28),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1602 u127 127),(R Z7455 u80 80),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u63 Z2843 63),(R Z4811 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4892 u114 114) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z749 71),(R Z6454 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R Z7590 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2951 121)⟩,⟨⟨Z267,(R (R Z5415 u120 120) u124 124),Z267,Z267⟩,⟨(R u84 Z1008 84),Z6765,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1925,Z3412⟩,⟨⟨(R u1 Z398 1),(R (R Z5779 u115 115) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R Z6939 u80 80),Z1182,Z1182⟩,Z2151,Z3756⟩,⟨⟨Z553,Z6142,Z553,Z553⟩,⟨Z1423,Z7247,Z1423,Z1423⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4563⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4985 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z784,(R Z6534 u28 28),Z784,Z784⟩,⟨(R Z1736 u36 36),Z7704,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z304 7),(R (R Z5501 u115 115) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1054,Z6813,Z1054,Z1054⟩,(R Z1974 u110 110),Z3471⟩,⟨⟨Z455,(R (R Z5843 u115 115) u117 117),Z455,Z455⟩,⟨(R u57 Z1239 57),Z7050,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2200,(R Z4026 u114 114)⟩,⟨⟨(R Z593 u80 80),Z6222,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1485,(R Z7293 u80 80),Z1485,Z1485⟩,(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R Z4702 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5206 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z885 u20 20),Z6606,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1792 100),(R Z7765 u28 28),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z325 71),(R Z5606 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1105,Z6885,Z1105,Z1105⟩,(R u71 Z2012 71),Z3545⟩,⟨⟨Z482,Z5978,Z482,Z482⟩,⟨Z1288,Z7104,Z1288,Z1288⟩,Z2258,Z4196⟩,⟨⟨(R u109 Z644 109),(R Z6306 u80 80),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1564,(R Z7420 u80 80),Z1564,Z1564⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4780 u117 117)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z5338 u124 124),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z940 u20 20),Z6734,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u100 Z1859 100),Z3353⟩,⟨⟨(R u7 Z341 7),(R (R Z5743 u115 115) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),(R Z6902 u80 80),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2058,Z3661⟩,⟨⟨Z514,Z6058,Z514,Z514⟩,⟨Z1370,(R Z7193 u80 80),Z1370,Z1370⟩,(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z4336 u107 107)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z6378,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1606,(R Z7469 u80 80),Z1606,Z1606⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),Z4828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26493 ok26493)
