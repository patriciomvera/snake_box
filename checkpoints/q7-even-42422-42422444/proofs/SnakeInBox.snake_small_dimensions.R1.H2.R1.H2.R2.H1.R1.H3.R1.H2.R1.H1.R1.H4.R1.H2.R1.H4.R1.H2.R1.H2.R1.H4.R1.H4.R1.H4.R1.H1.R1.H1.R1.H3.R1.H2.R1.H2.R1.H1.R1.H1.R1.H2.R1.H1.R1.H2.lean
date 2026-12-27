import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s14087 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 138000520839180) (lf 548899) (lf 548899)) (lf 16040730831) (lf 3359035) (lf 105564659515436)) (node (node (lf 1315106070263537698) (lf 138000118562858) (lf 1315106070263537698) (lf 1315106070263537698)) (lf 69825364451407) (lf 3441023) (lf 9371927873127721943092)) (node (node (lf 3557187603) (lf 101166210138132) (lf 3557187603) (lf 3557187603)) (lf 974931) (lf 15301640203) (lf 139646433034298)) (node (lf 1144019871287656622) (lf 69826438225983) (lf 15033171992) (lf 17046683720))) (node (node (node (lf 3288473613) (lf 138004279394324) (lf 3288473613) (lf 3288473613)) (lf 14698586323) (lf 3162439) (lf 963864885371519020)) (node (node (lf 1400875) (lf 16845832262) (lf 1400875) (lf 1400875)) (lf 57731139018789) (lf 864776894657298443) (lf 1035927976698921014)) (node (node (lf 11437512780695877238806) (lf 12348588068) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 2056371) (lf 94562832187416) (lf 15301640250)) (node (lf 46734143692867) (lf 3219847) (lf 98966515908636) (lf 9371972926716181774420))) (node (node (node (lf 14362787991) (lf 1130534358689366042) (lf 14362787991) (lf 14362787991)) (lf 16711950551) (lf 3490135) (lf 819754092120686644)) (node (node (lf 103365905588394) (lf 138004682096710) (lf 103365905588394) (lf 103365905588394)) (lf 1908841) (lf 981883680853491723) (lf 1144014369366540342)) (node (node (lf 16711622837) (lf 104465953226814) (lf 16711622837) (lf 16711622837)) (lf 7986798647) (lf 981884780365135896) (lf 9150539929242110165056)) (node (lf 58829979623499) (lf 3227927) (lf 954848890023739420) (lf 125358956118106))) (node (node (node (lf 12684861595) (lf 1130500274633703462) (lf 12684861595) (lf 12684861595)) (lf 14832853205) (lf 3359091) (lf 105565196386356)) (node (node (lf 16040468655) (lf 4697784332) (lf 16040468655) (lf 16040468655)) (lf 876621) (lf 12885426187) (lf 9371981917422762115126)) (node (node (lf 1564735) (lf 104459913445438) (lf 1564735) (lf 1564735)) (lf 17249018041) (lf 116553870278680) (lf 136352327729216)) (node (lf 120960239378634) (lf 3309863) (lf 9150395803058917769260) (lf 139653278580836)))) (node (node (node (node (lf 581639) (lf 16844898316) (lf 581639) (lf 581639)) (lf 53331750363153) (lf 3506491) (lf 94565114118188)) (node (node (lf 10847144912193109417990) (lf 1130507971886301232) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1843421) (lf 94560952975371) (lf 126455917625396)) (node (node (lf 169328347856932) (lf 114361557975060) (lf 169328347856932) (lf 169328347856932)) (lf 1666396739890462770) (lf 136347495776267) (lf 981901273039798330)) (node (lf 175926223028272) (lf 1153061709118619886) (lf 868376) (lf 125358016593996))) (node (node (node (lf 1812127763) (lf 137999044345882) (lf 1812127763) (lf 1812127763)) (lf 186922681647124) (lf 3342663) (lf 9150566939844758159404)) (node (node (lf 90067113590792198824411146) (lf 138004682702958) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 16376463589) (lf 1026906483658555403) (lf 1144014369366425654)) (node (node (lf 105015642742935) (lf 828759099599880230) (lf 105015642742935) (lf 105015642742935)) (lf 2040053) (lf 98959939239960) (lf 1144040757645852730)) (node (lf 55531042086981) (lf 3449251) (lf 100066027552796) (lf 136353669906516))) (node (node (node (lf 1269787) (lf 134701985955876) (lf 1269787) (lf 1269787)) (lf 16644833494) (lf 3473755) (lf 819754095341912116)) (node (node (lf 12617908397) (lf 138002668699728) (lf 12617908397) (lf 12617908397)) (lf 66527500738633) (lf 1144013269854748683) (lf 9371900852629469298742)) (node (node (lf 1414164371814629418) (lf 12348604484) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 16712130775) (lf 116553870163992) (lf 117660629778496)) (node (lf 99740291233317385788735498) (lf 3408153) (lf 8265123215508996046876) (lf 139652607492186))) (node (node (node (lf 6375596055) (lf 1130514568285077542) (lf 6375596055) (lf 6375596055)) (lf 15101305037) (lf 3375481) (lf 7822338320538517733428)) (node (node (lf 12819226791) (lf 127550328307724) (lf 12819226791) (lf 12819226791)) (lf 630829) (lf 14227767303) (lf 139650191573046)) (node (lf 69823350956087) (lf 2056411) (lf 1026932871938015256) (lf 14227767368)) (node (lf 14765654221) (lf 3309867) (lf 819749697295401004) (lf 16643981418)))) (node (node (node (node (lf 614411) (lf 134705744510988) (lf 614411) (lf 614411)) (lf 15034097870) (lf 3350935) (lf 8412634126500250615852)) (node (node (lf 1450151) (lf 1130517867491098672) (lf 1450151) (lf 1450151)) (lf 17248821457) (lf 116553869885451) (lf 139650057355316)) (node (node (lf 134152768102578) (lf 101165136658454) (lf 134152768102578) (lf 134152768102578)) (lf 2007251) (lf 864776894657298456) (lf 1144031961552699450)) (node (lf 12953575609) (lf 17249067257) (lf 1144050653250650136) (lf 139651667968076))) (node (node (node (lf 46732801155093) (lf 138001058578458) (lf 46732801155093) (lf 46732801155093)) (lf 52232641372183) (lf 3342673) (lf 9150611975841031946284)) (node (node (lf 1409195) (lf 1130517868430622782) (lf 1409195) (lf 1409195)) (lf 61029808136231) (lf 94561892663303) (lf 7896071254737473241142)) (node (node (lf 9076626847213796245654) (lf 936849888703545382) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2023543) (lf 981883680853491736) (lf 17046683706)) (node (lf 56630687899719) (lf 3244301) (lf 7822284264148849655836) (lf 125358687682646))) (node (node (node (lf 14631010459) (lf 138001460477988) (lf 14631010459) (lf 14631010459)) (lf 1558297154224275530) (lf 3440993) (lf 954862082686664756)) (node (node (lf 4228259887) (lf 1130534363923857512) (lf 4228259887) (lf 4228259887)) (lf 16712016103) (lf 12214255627) (lf 8265123229802647207990)) (node (node (lf 11584834533905444192282) (lf 130854232637508) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 17114783927) (lf 954868679756480536) (lf 9371954901322555981888)) (node (lf 14631403723) (lf 3391773) (lf 9150566931048665137180) (lf 15033253984))) (node (node (node (lf 1835164) (lf 1130534359494672422) (lf 1835164) (lf 1835164)) (lf 14832738461) (lf 3473785) (lf 8412670159695316156468)) (node (node (lf 1369129474381430828) (lf 101166478606348) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 140203773452495) (lf 981902372551442443) (lf 954868679756480570)) (node (lf 96114251522628260181950494) (lf 2105589) (lf 116555346771992) (lf 15033172040)) (node (lf 7449747535) (lf 3309873) (lf 918828887084318764) (lf 137999044263948)))) (node (node (node (node (lf 9887797121271134789642) (lf 16443179028) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 6107603027) (lf 3506497) (lf 954857686116761644)) (node (node (lf 15637881009) (lf 134702926594110) (lf 15637881009) (lf 15637881009)) (lf 7181492323) (lf 125351036649483) (lf 963870381587251254)) (node (node (lf 34638307581975) (lf 101166210138148) (lf 34638307581975) (lf 34638307581975)) (lf 2023635) (lf 85769020735512) (lf 1117012562409111610)) (node (lf 17248559281) (lf 17249018049) (lf 7822230220953321111580) (lf 9150566961834990714964))) (node (node (node (lf 84023517438318590189256710) (lf 1130514567479771162) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12618104422856248573974) (lf 3490133) (lf 1144008871808679980)) (node (node (lf 26941055131661) (lf 134705744511044) (lf 26941055131661) (lf 26941055131661)) (lf 1071984270166999206) (lf 98960878764043) (lf 864791191127326774)) (node (node (lf 12953526455) (lf 855785096081817648) (lf 12953526455) (lf 12953526455)) (lf 8121147447) (lf 1116991671687872536) (lf 9371864829330008408128)) (node (lf 44535120453701) (lf 3244303) (lf 10469572636) (lf 136353804124246))) (node (node (node (lf 156132597514260) (lf 134705744511012) (lf 156132597514260) (lf 156132597514260)) (lf 1126020867820241098) (lf 3342697) (lf 1144013269854797876)) (node (node (lf 7449468967) (lf 93461307097100) (lf 7449468967) (lf 7449468967)) (lf 7181262891) (lf 117653516009483) (lf 1026920777712959542)) (node (node (lf 12685058221) (lf 114361558089808) (lf 12685058221) (lf 12685058221)) (lf 206716307161192) (lf 12885426200) (lf 1035933474525855808)) (node (lf 44535388921869) (lf 3227941) (lf 136349911810076) (lf 15301689444))) (node (node (node (lf 2885984291) (lf 1130507971483648042) (lf 2885984291) (lf 2885984291)) (lf 69825498701911) (lf 3219847) (lf 9150539922645040398388)) (node (node (lf 12953460909) (lf 12348604428) (lf 12953460909) (lf 12953460909)) (lf 131407076245678) (lf 1008926169741606923) (lf 1035933474257109050)) (node (lf 140200551833775) (lf 2007229) (lf 1008926169741606936) (lf 1117018059967332424)) (node (lf 6375989319) (lf 3506485) (lf 11543199788) (lf 137999849668620))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16443179020) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 16040714443) (lf 3391803) (lf 9371810775139363586092)) (node (node (lf 1368103) (lf 1130534359763107882) (lf 1368103) (lf 1368103)) (lf 1843297) (lf 3506559) (lf 123157382692916)) (node (node (lf 3959873587) (lf 104465953177620) (lf 3959873587) (lf 3959873587)) (lf 974899) (lf 1117018059967332363) (lf 981896874993221690)) (node (lf 139650796011694) (lf 1720444884563640414) (lf 15301640216) (lf 116561923440716))) (node (node (node (lf 5435957261) (lf 1103478675795738646) (lf 5435957261) (lf 5435957261)) (lf 14698602707) (lf 3211591) (lf 8412697176895033917484)) (node (node (lf 58826892337187) (lf 138002266783818) (lf 58826892337187) (lf 58826892337187)) (lf 134155989721314) (lf 954848888546885643) (lf 100062672142390)) (node (node (lf 11437512784544503480342) (lf 12348604452) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1859795) (lf 11543085080) (lf 1144039658134208570)) (node (lf 46734412161093) (lf 3252619) (lf 9150395794262824747036) (lf 126458065109076))) (node (node (node (lf 153933305790484) (lf 137999849668644) (lf 153933305790484) (lf 153933305790484)) (lf 16711950549) (lf 3359067) (lf 7084369478396991160372)) (node (node (lf 11812577450) (lf 138002266046538) (lf 11812577450) (lf 11812577450)) (lf 66527500755045) (lf 1026919677798285323) (lf 9371864823832450269238)) (node (node (lf 16711688377) (lf 104465953243198) (lf 16711688377) (lf 16711688377)) (lf 7986667575) (lf 12214255640) (lf 9371900858127027437632)) (node (lf 58829979639883) (lf 3293463) (lf 116558702215196) (lf 126458467762266))) (node (node (node (lf 120958896808090) (lf 1130507971215212582) (lf 120958896808090) (lf 120958896808090)) (lf 14832853197) (lf 3391859) (lf 9150449850652492824628)) (node (node (lf 11745452199) (lf 111055640625164) (lf 11745452199) (lf 11745452199)) (lf 876589) (lf 13690830859) (lf 12214681654)) (node (node (lf 35738356244535) (lf 1044939574134685758) (lf 35738356244535) (lf 35738356244535)) (lf 16712016057) (lf 125351037042712) (lf 9372062987713613070400)) (node (lf 13960323274) (lf 3326247) (lf 9371756731943835041836) (lf 15435907174)))) (node (node (node (node (lf 106507) (lf 138002265882636) (lf 106507) (lf 106507)) (lf 101553310987325458780586000) (lf 3522875) (lf 11543314476)) (node (node (lf 12282355879) (lf 134701986119728) (lf 12282355879) (lf 12282355879)) (lf 15101305041) (lf 100059182202891) (lf 12080463924)) (node (node (lf 169328347856916) (lf 127555697704980) (lf 169328347856916) (lf 169328347856916)) (lf 2023669) (lf 16643981323) (lf 14227767354)) (node (lf 21475369022) (lf 9445881521099734106302) (lf 139646433312792) (lf 126457528238156))) (node (node (node (lf 29138736029715) (lf 1130494776270176282) (lf 29138736029715) (lf 29138736029715)) (lf 186922681532436) (lf 3195211) (lf 9371927868729675431980)) (node (node (lf 90068884478223274941366282) (lf 138001460527166) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1892455) (lf 10469212171) (lf 864791188845625398)) (node (node (lf 7010591510958326464662) (lf 101166210383910) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2007269) (lf 864790088797028376) (lf 868410)) (node (lf 11953868503918762827842) (lf 3514795) (lf 954848888547131420) (lf 139652204838996))) (node (node (node (lf 50031738724379) (lf 138000520839204) (lf 50031738724379) (lf 50031738724379)) (lf 16644833492) (lf 3539291) (lf 100067638165556)) (node (node (lf 1433647) (lf 1103509466014089296) (lf 1433647) (lf 1433647)) (lf 1621353597059760200) (lf 100059450884107) (lf 8486466144289054965814)) (node (node (lf 1414164371814629402) (lf 111063023042628) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 16712130743) (lf 475160) (lf 9371909865326282195008)) (node (lf 120410416455883) (lf 3490073) (lf 8412697168098940895260) (lf 9372063002007264231514))) (node (node (node (lf 6375858207) (lf 1130517866820010022) (lf 6375858207) (lf 6375858207)) (lf 15101304989) (lf 3408249) (lf 918833287144243252)) (node (node (lf 16040583343) (lf 130849265844236) (lf 16040583343) (lf 16040583343)) (lf 1957999) (lf 14227767307) (lf 9372062982216054931510)) (node (lf 69823350956079) (lf 2105595) (lf 13690830872) (lf 117654858416200)) (node (lf 1695823) (lf 3178801) (lf 100067101294636) (lf 17046683754)))) (node (node (node (node (lf 9887652997286160605194) (lf 138004682096652) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 15034097868) (lf 3375425) (lf 918828889097732140)) (node (node (lf 1515687) (lf 138000521216048) (lf 1515687) (lf 1515687)) (lf 1859683) (lf 117653515730955) (lf 100060390441014)) (node (node (lf 134153036538034) (lf 936849887629803542) (lf 134153036538034) (lf 134153036538034)) (lf 2007219) (lf 954848888546885656) (lf 1026940568519524410)) (node (lf 12953575601) (lf 17249067233) (lf 774704904928591900) (lf 8043744303011894837332))) (node (node (node (lf 46732801187861) (lf 1130507970409906202) (lf 46732801187861) (lf 46732801187861)) (lf 12618104422856248672326) (lf 3375445) (lf 126455380754476)) (node (node (lf 1425579) (lf 138001460740158) (lf 1425579) (lf 1425579)) (lf 108203214782563847118798918) (lf 94561892663307) (lf 8265006136212335362102)) (node (node (lf 9076653869361651826838) (lf 101166210596902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8523817079) (lf 1026919677798285336) (lf 1144050653250650170)) (node (lf 98530627489893313900199942) (lf 3326221) (lf 8043645193033766928412) (lf 126458199326806))) (node (node (node (lf 14631010459) (lf 16442228772) (lf 14631010459) (lf 14631010459)) (lf 1558297154224275482) (lf 3490145) (lf 981883680853540916)) (node (node (lf 7449485359) (lf 82464848642060) (lf 7449485359) (lf 7449485359)) (lf 16712016101) (lf 105557411708939) (lf 8412697182392592056374)) (node (node (lf 12953559221) (lf 114361557975110) (lf 12953559221) (lf 12953559221)) (lf 16577781975) (lf 981890277923356696) (lf 1026926275271098432)) (node (lf 14631420107) (lf 3440925) (lf 125354795368476) (lf 136354475212896))) (node (node (node (lf 15033958556) (lf 1103478677137915946) (lf 15033958556) (lf 15033958556)) (lf 53332690034775) (lf 3506553) (lf 8486457135990288580660)) (node (node (lf 1369121227842879504) (lf 101166881308684) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 140203773452463) (lf 1008923970718318603) (lf 963875879145439290)) (node (lf 106115691372719) (lf 2105565) (lf 14227767320) (lf 1035953265466703944)) (node (lf 5302214727) (lf 3375413) (lf 981879282807029804) (lf 16441966604)))) (node (node (node (node (lf 81605370723245044590002182) (lf 16845832212) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 6107619411) (lf 3522881) (lf 116559775957036)) (node (node (lf 1908913) (lf 138001461477438) (lf 1908913) (lf 1908913)) (lf 7181459523) (lf 196619) (lf 981884780365168694)) (node (node (lf 11437260579116744491030) (lf 101166478606372) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 2023603) (lf 10469212184) (lf 1144034160575987770)) (node (lf 9445602264933595545776) (lf 17248821441) (lf 8043591149838238384156) (lf 9371927890719907987540))) (node (node (node (lf 84023517546408279781031942) (lf 1130517866014703642) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 135254360342678) (lf 3539285) (lf 136350985551916)) (node (node (lf 24741897609229) (lf 138002265882694) (lf 24741897609229) (lf 24741897609229)) (lf 1108013067185963174) (lf 918833285130780683) (lf 105565330604086)) (node (node (lf 136902151184567) (lf 101166881472560) (lf 136902151184567) (lf 136902151184567)) (lf 8523800663) (lf 1144013269854748696) (lf 8043735284817523802176)) (node (lf 57729259987013) (lf 3260687) (lf 112160655638556) (lf 139652339056726))) (node (node (node (lf 156132597514252) (lf 138004682096676) (lf 156132597514252) (lf 156132597514252)) (lf 1126020867820241050) (lf 3457387) (lf 7822284277342989189172)) (node (node (lf 11879702699) (lf 96760244633612) (lf 11879702699) (lf 11879702699)) (lf 61030076604459) (lf 119852807700491) (lf 125356540198966)) (node (node (lf 12685058205) (lf 1044949475108126800) (lf 12685058205) (lf 12685058205)) (lf 206716307161192) (lf 1116998268757737496) (lf 9371981922920320254016)) (node (lf 42336231399437) (lf 3162407) (lf 7527082324569524437036) (lf 1117018059967381604))) (node (node (node (lf 2886000675) (lf 138000118366250) (lf 2886000675) (lf 2886000675)) (lf 53332690001951) (lf 3416479) (lf 117659824472116)) (node (node (lf 105564995961004) (lf 111063023042572) (lf 105564995961004) (lf 105564995961004)) (lf 139654017433774) (lf 14630469639) (lf 105560230330426)) (node (lf 105565935550638) (lf 1810621) (lf 1026940568519524376) (lf 15435874376)) (node (lf 7449731143) (lf 3522869) (lf 1144008871808286764) (lf 134701583253516))))) (node (node (node (node (node (lf 188423) (lf 16845832204) (lf 188423) (lf 188423)) (lf 1712209) (lf 3440955) (lf 918828887084433452)) (node (node (lf 10846928735012479320070) (lf 134702523875376) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 23623114846) (lf 3539327) (lf 125356405981236)) (node (node (lf 12282405043) (lf 12348588052) (lf 12282405043) (lf 12282405043)) (lf 811091) (lf 15435874315) (lf 13690830906)) (node (lf 1581121) (lf 1720444884563640382) (lf 1144039658134208536) (lf 119860458373196))) (node (node (node (lf 5436219409) (lf 1103509462121775126) (lf 5436219409) (lf 5436219409)) (lf 1744981) (lf 3227975) (lf 981879283881033772)) (node (node (lf 58827831877675) (lf 16845832286) (lf 58827831877675) (lf 58827831877675)) (lf 134155989721314) (lf 963856087935844363) (lf 12214288438)) (node (node (lf 105015777091751) (lf 114361557975076) (lf 105015777091751) (lf 105015777091751)) (lf 1859763) (lf 1116987273641295896) (lf 126450951569466)) (node (lf 55530505183301) (lf 3293443) (lf 9371756723147742019612) (lf 14227947604))) (node (node (node (lf 18790686742) (lf 134701583253540) (lf 18790686742) (lf 18790686742)) (lf 15034138836) (lf 3391835) (lf 7896026217641687826484)) (node (node (lf 103365905588394) (lf 1130531063375659082) (lf 103365905588394) (lf 103365905588394)) (lf 57731273498697) (lf 12080021515) (lf 8043735279319965663286)) (node (node (lf 1116998273120780468) (lf 1044939579503476798) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 17114800375) (lf 1144014369366392856) (lf 8486466149786613104704)) (node (lf 99739700883462732043010058) (lf 3326231) (lf 9150539909450900865052) (lf 14630600794))) (node (node (node (lf 4228112411) (lf 134701315031078) (lf 4228112411) (lf 4228112411)) (lf 14832853149) (lf 3473779) (lf 9371810779537410097204)) (node (node (lf 12819226795) (lf 114354578161676) (lf 12819226795) (lf 12819226795)) (lf 827469) (lf 981901273039798283) (lf 1144014369366818870)) (node (lf 35738356244527) (lf 9445854497302812360888) (lf 589848) (lf 112157300195400)) (node (lf 120960239378634) (lf 3162411) (lf 819749694074175532) (lf 136354877866086)))) (node (node (node (node (lf 221195) (lf 138002668584972) (lf 221195) (lf 221195)) (lf 12396576851988690042896) (lf 3277119) (lf 7822338316140471222316)) (node (node (lf 15503646887) (lf 138000521019440) (lf 15503646887) (lf 15503646887)) (lf 1843409) (lf 3892510731) (lf 1144013269855191092)) (node (node (lf 1098981675520925874) (lf 828753600967917590) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 2056437) (lf 17046683659) (lf 1117009263874179130)) (node (lf 21475369008) (lf 1153061709118619838) (lf 16643981336) (lf 13691076684))) (node (node (node (lf 29139004497941) (lf 1130496975293464602) (lf 29139004497941) (lf 29139004497941)) (lf 134155184283858) (lf 3178833) (lf 1026915280154820652)) (node (node (lf 11678351531) (lf 138001460543550) (lf 11678351531) (lf 11678351531)) (lf 61029942616103) (lf 1116978477548142603) (lf 7527136373262611120182)) (node (node (lf 9076653869361651925158) (lf 101166210400294) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2007253) (lf 98960878764056) (lf 139646433312826)) (node (lf 11953940561512800755778) (lf 3178765) (lf 981870486714007580) (lf 119861129461846))) (node (node (node (lf 50031738740763) (lf 16443179044) (lf 50031738740763) (lf 50031738740763)) (lf 1794139) (lf 3318163) (lf 9371765743541136310324)) (node (node (lf 3288719403) (lf 138004682096734) (lf 3288719403) (lf 3288719403)) (lf 136904835916005) (lf 954863182198259723) (lf 117659958689846)) (node (node (lf 1414164371814563866) (lf 114361557975108) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 17114783975) (lf 136347495383064) (lf 119859653066816)) (node (lf 13826097355) (lf 3522841) (lf 8486484144393913319452) (lf 125359358771296))) (node (node (node (lf 15101075613) (lf 137999850127398) (lf 15101075613) (lf 15101075613)) (lf 14832804045) (lf 3424633) (lf 112162266251316)) (node (node (lf 1450033) (lf 12348325900) (lf 1450033) (lf 1450033)) (lf 69826438324327) (lf 1117009263874179083) (lf 105557948629050)) (node (lf 69823350956063) (lf 2056413) (lf 981901273039798296) (lf 14362001480)) (node (lf 5436465223) (lf 3211569) (lf 9371765739143089799212) (lf 1144050653250650218)))) (node (node (node (node (lf 9887797112474236461066) (lf 16441966612) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 1728595) (lf 3408193) (lf 112161729380396)) (node (node (lf 1908903) (lf 1103509463866605616) (lf 1908903) (lf 1908903)) (lf 6913040483) (lf 119852807421963) (lf 918834384642457654)) (node (node (lf 134153036562613) (lf 828753601236353050) (lf 134153036562613) (lf 134153036562613)) (lf 2056439) (lf 981870486713761816) (lf 1035947767908483130)) (node (lf 17248559295) (lf 17249067201) (lf 94568469331996) (lf 117661971955796))) (node (node (node (lf 30238650343447) (lf 137999044608026) (lf 30238650343447) (lf 30238650343447)) (lf 12618104422856248672278) (lf 3391829) (lf 11543593004)) (node (node (lf 1417261) (lf 1130531062570352702) (lf 1417261) (lf 1417261)) (lf 1108016365787996386) (lf 981879282806915079) (lf 8412580088802280210486)) (node (node (lf 106115288719541) (lf 1044936279760633894) (lf 106115288719541) (lf 106115288719541)) (lf 8121147495) (lf 98963160465432) (lf 12885491776)) (node (lf 98531217785703672605851654) (lf 3162383) (lf 105563585773596) (lf 14362165334))) (node (node (node (lf 1786011) (lf 16844898340) (lf 1786011) (lf 1786011)) (lf 1558297154224209946) (lf 3514795) (lf 12080070708)) (node (node (lf 3154468903) (lf 2416082956) (lf 3154468903) (lf 3154468903)) (lf 136355080093924) (lf 4832313355) (lf 119858981978166)) (node (node (lf 12953559213) (lf 130854232637510) (lf 12953559213) (lf 12953559213)) (lf 16577781943) (lf 1035933474257109016) (lf 125357211287616)) (node (lf 1679437) (lf 3490077) (lf 126454307012636) (lf 139653010145376))) (node (node (node (lf 1835200) (lf 1130500274902138922) (lf 1835200) (lf 1835200)) (lf 69825498701915) (lf 3539321) (lf 954862084163272756)) (node (node (lf 1369129474381430800) (lf 104465953177612) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 139654017630414) (lf 14362001419) (lf 1008911876090232890)) (node (lf 140200686117047) (lf 2105533) (lf 1117009263874179096) (lf 125351439925320)) (node (lf 6375989323) (lf 3391797) (lf 1026915279751823404) (lf 16844619788)))) (node (node (node (node (lf 1695919) (lf 16442228756) (lf 1695919) (lf 1695919)) (lf 5839151171) (lf 3547567) (lf 9150539918246993887276)) (node (node (lf 1908921) (lf 16443179076) (lf 1908921) (lf 1908921)) (lf 15504023779) (lf 810733698323546123) (lf 1008906378532044854)) (node (node (lf 11437512784544503578662) (lf 101166881308708) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 2056419) (lf 1116978477548142616) (lf 15033172026)) (node (lf 4765294659) (lf 3187075) (lf 8412526031313100505116) (lf 123159530176596))) (node (node (node (lf 1491095) (lf 137999044821018) (lf 1491095) (lf 1491095)) (lf 15101255893) (lf 3359063) (lf 139649520484396)) (node (node (lf 26941055082509) (lf 16845094982) (lf 26941055082509) (lf 26941055082509)) (lf 1108016365787996326) (lf 954862082686615563) (lf 9150449851752004452406)) (node (node (lf 16711622839) (lf 101166881488944) (lf 16711622839) (lf 16711622839)) (lf 8523800631) (lf 100059450884120) (lf 8412670166292385923136)) (node (lf 57729796874311) (lf 3293455) (lf 8043735265026314502172) (lf 123159932829786))) (node (node (node (lf 1279038238836817932) (lf 1130496976098770982) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1126020867820175514) (lf 3285391) (lf 8043645206227906461748)) (node (node (lf 11879702695) (lf 12348194828) (lf 11879702695) (lf 11879702695)) (lf 13355938164155175485482) (lf 475147) (lf 9371972910223507357750)) (node (node (lf 12684992669) (lf 1071971072872398928) (lf 12684992669) (lf 12684992669)) (lf 25233924214) (lf 1144019866924613656) (lf 12885770304)) (node (lf 44535388872717) (lf 3211559) (lf 810742498040643628) (lf 1144039658134257764))) (node (node (node (lf 55528894341157) (lf 1130514568553513002) (lf 55528894341157) (lf 55528894341157)) (lf 52232909938767) (lf 3359103) (lf 119858847760436)) (node (node (lf 3691421747) (lf 114361557975052) (lf 3691421747) (lf 3691421747)) (lf 1144045712428351662) (lf 15033171979) (lf 1116998268757737530)) (node (lf 139650863194294) (lf 1153058959936684220) (lf 14630469656) (lf 868424)) (node (lf 7449862223) (lf 3359031) (lf 8412580083304722071596) (lf 138000118136844))))) (node (node (node (node (node (lf 319495) (lf 138001460477964) (lf 319495) (lf 319495)) (lf 53331750395977) (lf 3473723) (lf 963864884029227052)) (node (node (lf 10847144907794593103878) (lf 138001058758704) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 23623114832) (lf 85763786211339) (lf 9371972909123995729972)) (node (node (lf 1482805) (lf 12348604436) (lf 1482805) (lf 1482805)) (lf 679987) (lf 868363) (lf 1144026463994478650)) (node (lf 175926223028272) (lf 1720444884563509310) (lf 15435874328) (lf 1026932872340865100))) (node (node (node (lf 1543675923) (lf 1130534358420930582) (lf 1543675923) (lf 1543675923)) (lf 186922681647172) (lf 3293511) (lf 119858310889516)) (node (node (lf 58827831894059) (lf 134705745166440) (lf 58827831894059) (lf 58827831894059)) (lf 16376439010) (lf 981870486713761803) (lf 1116992771199549494)) (node (node (lf 105015777091735) (lf 828755801064947750) (lf 105015777091735) (lf 105015777091735)) (lf 1728691) (lf 1144008871808172056) (lf 15435874362)) (node (lf 55531042054213) (lf 3318163) (lf 8043600157037493141532) (lf 1144030862041235540))) (node (node (node (lf 18790686740) (lf 138000118136868) (lf 18790686740) (lf 18790686740)) (lf 16644751572) (lf 3440987) (lf 8043600170231632674868)) (node (node (lf 12617883818) (lf 1130534361910591562) (lf 12617883818) (lf 12617883818)) (lf 66527500755017) (lf 1116991671687872523) (lf 116560447045686)) (node (node (lf 34638576050203) (lf 1071961177267748926) (lf 34638576050203) (lf 34638576050203)) (lf 16712130791) (lf 105557411708952) (lf 963875880487796800)) (node (lf 99740291179273090748661770) (lf 3375385) (lf 9371900838335818137628) (lf 136354072559706))) (node (node (node (lf 6375596059) (lf 137999849930790) (lf 6375596059) (lf 6375596059)) (lf 15101305045) (lf 3252619) (lf 12080185396)) (node (node (lf 16040452267) (lf 6308397068) (lf 16040452267) (lf 16040452267)) (lf 827437) (lf 116555346771979) (lf 136351656640566)) (node (lf 69823350956091) (lf 2089211) (lf 954875276826345496) (lf 13690830920)) (node (lf 14765629642) (lf 3195179) (lf 7084369473998944649260) (lf 139653412798566)))) (node (node (node (node (lf 352267) (lf 16845094924) (lf 352267) (lf 352267)) (lf 123709085573325) (lf 3309887) (lf 8043699245025388494892)) (node (node (lf 126456052433063) (lf 1130514568956166192) (lf 126456052433063) (lf 126456052433063)) (lf 2105569) (lf 105557411430411) (lf 136351522422836)) (node (node (lf 1098981675520925874) (lf 101165136642070) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 2007267) (lf 85765799510040) (lf 1144030862041055290)) (node (lf 12953575613) (lf 1153061709118554302) (lf 17046683672) (lf 136353133035596))) (node (node (node (lf 46731190542357) (lf 1130500273828397082) (lf 46731190542357) (lf 46731190542357)) (lf 1761367) (lf 3244369) (lf 125355869110316)) (node (node (lf 11678351531) (lf 1130514569895690302) (lf 11678351531) (lf 11678351531)) (lf 57731273252903) (lf 1144000075715018763) (lf 7822284278442500816950)) (node (node (lf 9076653869361651925142) (lf 909828290939273254) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 2007221) (lf 918833285130780696) (lf 16643981370)) (node (lf 11953940565911115726917) (lf 3195149) (lf 1116978477548388380) (lf 123159664394326))) (node (node (node (lf 1278107) (lf 16845832228) (lf 1278107) (lf 1278107)) (lf 52232909840411) (lf 3408225) (lf 864790088797077556)) (node (node (lf 3288719399) (lf 1103512766159634536) (lf 3288719399) (lf 3288719399)) (lf 15638257893) (lf 963870381587218443) (lf 9371909859828724056118)) (node (node (lf 1414162721943142426) (lf 12348801092) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 17114783959) (lf 139646432919576) (lf 9150566950839874437184)) (node (lf 119860593524939) (lf 3375389) (lf 119857237147676) (lf 126458870415456))) (node (node (node (lf 1573020) (lf 1103509463195516966) (lf 1573020) (lf 1573020)) (lf 14832803997) (lf 3449251) (lf 7896161325630509187124)) (node (node (lf 11215908654132681342992) (lf 101166210138124) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 61030076833871) (lf 1144030862041055243) (lf 918839882200645690)) (node (lf 69823216705591) (lf 2056381) (lf 1026937269984591896) (lf 14630469704)) (node (lf 6376005711) (lf 3244337) (lf 864785690750566444) (lf 139654620758136)))) (node (node (node (node (lf 9887797121270329483274) (lf 134701985955860) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 5839167571) (lf 3440961) (lf 8412670155297269645356)) (node (node (lf 1515697) (lf 1130534360165761072) (lf 1515697) (lf 1515697)) (lf 7181475939) (lf 123151744958475) (lf 954863182198292534)) (node (node (lf 1499191) (lf 101165405093914) (lf 1499191) (lf 1499191)) (lf 2023651) (lf 1026906483658555416) (lf 14630469690)) (node (lf 12953559217) (lf 17249018081) (lf 7084360458003596869660) (lf 119860995244116))) (node (node (node (lf 47832447000599) (lf 137999044624410) (lf 47832447000599) (lf 47832447000599)) (lf 12618104419007622332438) (lf 3424597) (lf 1116987273641803820)) (node (node (lf 26941055131685) (lf 1130534361105285182) (lf 26941055131685) (lf 26941055131685)) (lf 9076870068535266394278) (lf 864790088797028363) (lf 8486367065097252634678)) (node (node (lf 12416639157) (lf 828759099868315690) (lf 12416639157) (lf 12416639157)) (lf 8121147479) (lf 12080021528) (lf 1144019866924679232)) (node (lf 98531217821735768159698950) (lf 3211535) (lf 9150449837458353291292) (lf 1144031961552863318))) (node (node (node (lf 1286173) (lf 134704133701668) (lf 1286173) (lf 1286173)) (lf 1558295504352788506) (lf 3457383) (lf 1116991671687921716)) (node (node (lf 4228243495) (lf 91262015406092) (lf 4228243495) (lf 4228243495)) (lf 7449960491) (lf 116553870163979) (lf 9371954895824997842998)) (node (node (lf 12953559197) (lf 936859785516154954) (lf 12953559197) (lf 12953559197)) (lf 2039929) (lf 105560230330392) (lf 9371972915721065496640)) (node (lf 44535388921925) (lf 3195173) (lf 10469851164) (lf 126459138850916))) (node (node (node (lf 2617548835) (lf 138001058709546) (lf 2617548835) (lf 2617548835)) (lf 53332690001999) (lf 3187075) (lf 116560312827956)) (node (node (lf 11879702701) (lf 12348588044) (lf 11879702701) (lf 11879702701)) (lf 139654017630382) (lf 1144031961552699403) (lf 1026926274868150330)) (node (lf 140200686117039) (lf 2007261) (lf 1144030862041055256) (lf 15301640264)) (node (lf 7449731147) (lf 3424565) (lf 94565114003500) (lf 134701314785292)))) (node (node (node (node (lf 1687726) (lf 134705744510996) (lf 1687726) (lf 1687726)) (lf 14430150867) (lf 3227973) (lf 9371900847131911159852)) (node (node (lf 127555698294950) (lf 16443179078) (lf 127555698294950) (lf 127555698294950)) (lf 1876069) (lf 85765799510027) (lf 1026920777309962294)) (node (node (lf 11437512784544503578646) (lf 104465953177636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 2056403) (lf 1144000075715018776) (lf 1144037459110920250)) (node (lf 5033746499) (lf 3195139) (lf 810733701947621404) (lf 125358553464916))) (node (node (node (lf 1753239) (lf 1130531060154433562) (lf 1753239) (lf 1753239)) (lf 16711868629) (lf 3424599) (lf 9372062976718496792620)) (node (node (lf 3288703013) (lf 134705744511046) (lf 3288703013) (lf 3288703013)) (lf 1108016365720846502) (lf 963869282075574283) (lf 12214403126)) (node (node (lf 12953526453) (lf 936849889374634032) (lf 12953526453) (lf 12953526453)) (lf 7986798679) (lf 864791188308672536) (lf 116561118134336)) (node (lf 57729796874309) (lf 3211543) (lf 8412670146501176623132) (lf 8486529214475047567450))) (node (node (node (lf 156132597465100) (lf 1103478676869480486) (lf 156132597465100) (lf 156132597465100)) (lf 15101305051) (lf 3482023) (lf 864790091615698996)) (node (node (lf 12819243183) (lf 4563566604) (lf 12819243183) (lf 12819243183)) (lf 876645) (lf 136347495383051) (lf 126456051843126)) (node (node (lf 864795044384964764) (lf 104459913429054) (lf 864795044384964764) (lf 864795044384964764)) (lf 25233924200) (lf 112155286896664) (lf 1144019866924957760)) (node (lf 5167947789) (lf 3227943) (lf 98967589650476) (lf 136354743648356))) (node (node (node (lf 1315106069726666786) (lf 1130517867088445482) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 69825364451415) (lf 3383707) (lf 9150566944242804670516)) (node (node (lf 3959857203) (lf 130854232637452) (lf 3959857203) (lf 3959857203)) (lf 1144045712428351662) (lf 1117015860944044043) (lf 589882)) (node (lf 139650863194286) (lf 2089087) (lf 1117012562409111576) (lf 16643981384)) (node (lf 14027448523) (lf 3424567) (lf 864785693569187884) (lf 134701985955852))))))
set_option maxRecDepth 524288 in
private def p14087 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x20f2053c9af014e20c2078c33b04f20e1a053c0f1009a029a078c17303e20724200847f08260bbc44483a110a2062407843a183e2226a177c1f1016a02c443c80b9100d060e07f810882e707c408b8183016a02c40b9887883070d9c0268182839307240f8c1f1135e02d4058882c83e326bc17781f102ce20a405b882f106203c6186831d01320a941d086b90db201f407843a1827204dc32f807d0ea50bbe4d7836702de058c3af830d06420c741b3882912fe02dc346882f00fa1f741528099106107c61b387ea83d70fec20e847506b907260a689af1062025c41780b7105105ce40380bb10a103c609c813f0c91013607580df0099033641682db107102260768367009a03ac0c189bf01e203b402680eb06ce045c0bf8185019a0224010802502e60804406417386ce0bea092c201003d033606680cf10b902264d780ef07de119c1ef81c90c520d9c092808905560bda092c1c906ce20ac17d81eb1372019c43640f181da013407583670306023417b407981e201e43fe40f588ce0f7a078c0bd0172211a069c00500360f0401d40af932e052a055c47f080101e605b87f4809b02bc0f889af005205cc06981250c5203d405580f10392219c0fd82ef00f20bb4026439d88f20eba026c36906ce1f2439880a5009a03ce4db80f280f304940b9807905df00843fc4079805204940b980d305de03cc1f5839d00f10bbe05b884281e300a409289af03e202ac07a8629005201ec003817301a60d9c1d080f100520ac40b9836906ce0bbc1768297101218ac2fd8021009a18921d0c029056205cc05b8854815720ac158883680f30f940558079108503c605583e507ce0e741d083eb07ba26f408b817d030a03c207ac1f10052049442e82b110f503960c280f4815f039414b80ae900b02ac1ee847907cd0646003819083e305cc0f889af004a0084402880c87b70a3403841f187b604944d78173005207c44d7880586de0db4146806300e10f6e1ed863f81ca02ca1edc125062a0c7415f89af105a0ee41ed4425804202f407943db86d21f0c393804b0ba90ee61b7836d00c50e9e1dc801a8747119c21241f183920c5418e82bf01a607c40c883db073a0fac3f18727014a03ca0f8c00f01a621ac415886d03e2019c3f18727003602941de83a701e50726003800910cd064603d808682e705cc1b3817d0322221a0b9c12500520e8c4488861052e26fc43a807b01b2001c08b808507ba0e8421589af105e0a5c4df88751002002c44981c90c7a05cc00f463d851a01d20e4c1fd03fe223c44682db033e093c0e443a390c20a5c4df887500f603640038117010a0f7c1d183b91002002c01181f1003626bc417806711250496014836701d20a5c092817f030604e40468887100a02e41b386330c6a0bb431e4125852e26fc074836710ee04940c143ed875e11e41f643f183fe007a1e0c3c108ce0ee21d3c3a707e118a6006800f105900a60148127112d00a6014836f01da030407280a711511896067800706ce006c4dc83b9030a0e8c0be83df022e0212310c47707b512d6093829786de0322094c479076d049e1b380df032605fa014c8a90052029e1b3819102fd00a64df88830052037c44b80b710b500a61b380a702fa049c1b38369025218ac053817f01d205f44dd89bf11060c8418a8161104e04c4014813d067618a41c2896d12d5029e0c289bf11060da409485f30c4a029c25a89bb001e272406f8897119a26d44e0412982520644454412986ce05f409389bf110604a41b3817f01d205f431c85fb137626cc3178321062a209c0988029027a04dc10d863f0bc60cdc4b580ff052e11a423f84608253233400789b1030a18844dd8367136a271c0c18117025221c4003807b01aa02141ef83a30772006c0c98813112d271e4da80cb01d2037c4388897000e27064dc88138042204a4d8c9c10c4318844664029938e00a44d849c986ce060c09c88a8938f00141b3817d02fe045c06580e9007621c41e1807b010a27161d383e08c4309fc4d9862f063e0c5411d82df0c41270e1f0801b074e0ef24e0c367024e05f24dfc0e5015d26f603d8084937723341b4806700aa21024dcc0ef136f006c1f58477076926d60fc88c093670c7418682a6936321044d7c36900a925c61998970824f049c4544997932e10021d5c22908720d741d58472935b0cd416383589357012c02c49a9887203fc1d583f90215269e1998386931b263420049a588d60fd623d83f4934711ac1ae410f865e043a4d0c217045108ce19f81b10465043e082810e933f0c1c085499d86660d724cdc4370451106622983ab0832062a4ccc33d070d0ff620983f788fe0ff21d4c3f703160ea420b499788fe0fca4cac0fd0215264e01b811e93230f4c21bc46f086d0f2e1d583ca931f10cc221c47f0885263623f846887ff0ea41ff811e887b11fc21e498b87a6262623783f6930f0d0c01b8234930b038c056498384da0782228c46d08de1142151c32b054526061c8836492ff0cbc09f8153021925f61b3839512f705541be442d84d20792210c3670e590a46105842108ee10b2145c29105160df24bcc27102ba0df24bbc27106f925d607380ae92e709a41be4297852e0c224b8c35b12df0e144b6c46908fb11fc23e496b866e0d724b4c33906b9259e081816302912596139821b04a1) (q (ReplayFast.packedGroup 6 0xf3a0a7c0ff029d066e07c819a80b70034005805a87af05cc1ae43d584060be21e8c21904ad096e14b825a879b0e7421143c38046077400b438985120e221dec26f06f90eee0ad808883330a3410941978332065c1be43b7862e019a1dac34f075b0e4c0b843a584da0df21cfc19d03650e3e07f8148871b077400a42fd81d60bf218dc31b02f50e2e197832902890e26147837c86df05f40bd834f063703ac0e141338612062a077c393069e070a009c021019e01dc05e808507ba18841ce83eb002603bc02b818500dd04ae095831b026500ee035803a86db001c21a4085800e021200bc00b002d00660058018836b00240da40138016004a0e3c011038d06ce00481b2836f00240db4039800a00e20e2c01103890056005801486cb11bc21f431d88f60f42186c46707b10c2620e841a85ff107420542fb883a0fea16dc41d07990afe22a84528553115421c42a788aa0f52152c45f08b50a5e22f845684b311fc12c42818822116213ec4110861000e23c800284bb11e41eb425b88ca0c2212cc4610611000e1cf8002845b0ca44c04111865e0442089c32f022507d61b3838e83cb0d9c1c541c386ce0e220b8c3670719051e1b4825a822b0da412e410d86d20962072c32b0551033619582a681630cb411640a9865e0452044c32f0219019e194836480770224069803b05020f0c0338170811309fc13e83bb02e101e6146807280cf113420740658016008405e80128053000c1d283e0803726bc00d8029012620c2014c01b0052006c071836f00ca019c04980c11146051c1b48887114a093c2f980b7109d019e00d80e3012621da032c091003500a6049889a803700a441c8011019a20cc41e801b10820e04418830d063a0d9c04e8829107e0a9441a82a10fc1006e419801b105620bc100883d0882146422e882900ca00843f8406580ee001c1b3843501e60aac05b806505fd006e419882b08ba20ec00d829680cb039c416401b906614644178007107a006c1da847707d600940724029819a0194457802910c6003403388b303ea093c44d830d063a01e445582a705f62144444836f06d221e406080b70c460a8404440799112214403b80cf000e0d9c4588025086a0aac03c80e705ed01e6444802510a221e405b80f280cb019403c88c711860e0405488c710d20c7418a8367056e231415687e680f301e420080b0810f001c04340a9813a228a032c06500f7039c0594065819a1174032800d00f221a443e800700f6051c054401b804a07bc00d40a990fa223c1b7836906ce031440580b9004217cc05485fb07ce11e41db801b0502230a03cc0cd03ca01e415f8147019a1174032800d06de0da406283e5017200842f984b10bee093c0e1886d003601ec1de42bf828e0da41b78893049e030442585f30176200203cc45d00ca21d442e8881000e07d400687fd0042006c1da8477075a0f6c010800d00ae01e400941e5819a0dbc1b68369018a079415f814707ca0b6c44888c90172093c2f943e586de03141b48801101e093c03c85f285b70da40ec85f10e0602e41278892857f0dbc062836910ea1ff4440887f049e076403c860e819b0f942b8858b019a0afc4578029915a00a412788b2857f0c5418e82bf028e0b6c43488bb118e0ac439342db828e0d9c23682db0e5a0e04222446d862a0c7415f88c1119a093c04d8369028e11b438a8871055e23422c5c0e1063a0c541b3809b05760bda2b8c09710ed146603589af107911b61b48367028e0e0438d406780ca019c45940298052218c1b4831d062a0afc15887c2885711e421543c180360f0401c446386d2074a06ec0dd003d117606880d710c1111643688cd063a0c5445e82bf05621c92014c029116d0bee100836701ce0bea066c045019a2102220c1f9106d10d64e1808687770eec00d440d88f6118c18443e9851a08421ddc3bb08ba1032094c003003604a41cf43bd877a02a422683e8883f119c20f4429882210a2210c3b90319104e10d827304a5100e0b3818888030dbc06480c707cb036c05943df88f6100a1e3c43108220eca1dcc173082d038e07180b2875f0eac29a8675005e167a1d5c3ab005a00c42e043ab8ae200cc28c43a5889a0e921d0c21907550dae228828485df0ccc1ad41f188f611120b9c46f08d9049e22084550905029e23d8434811703fc0854045935e0112044c09d116901160448833011601140c283a103e21082022c0a7011220cc04582ef024e0dbc060836b06de049c044883301160ebc0cd813f07720d9c05080e301ce20ac420841302e61a342c586e501fe04640a7840108fe0f1c022408b8772049c4178089106603440538321062a045c045882b025a04e409e813707be0284073884106ce01d420983e502e61d7a209c84102e610821f2c36702ce1a342c587ed01fe053c200847f07e611a4085896b00621edc11e87a687bf001c416862900f620144de43b98112049c053883306de0d9c1b580b307720f7c2fb863902ce17fc09c819a87bf0dbc06043b990660dbc06082ee875f0e8437d42ef86ce0ebc2fb4297877201ba044c127014e26bc41782970111049e05381270e560d9c4d7883305de059c3f543af8c7205bc2f443a186ce0e840b1816f0ebd0e861b386e502ce1ae2177c75d01f218d20f8c1690d45029e053872a8393269408441738702) (ReplayFast.packedGroup 6 0xd140e180eb0ee5228e0ac8088913700cc0454897866e268a449c31b07592246075817a911f26ac4c5808a86b70fac1ad488d87260d9c1be488981fe11fe016847e8397072c0864887843200bc441c229132226aa0bbc177003d115e22b86bc8f1f1fa4170878e910309d44cc453d82ce14f243fc35505751bae3758762896324dc258891a90fb25044a7838112a117960b481670bc921ee0b3814a8c9b058c326487986320aea231c93911ea02f448f43a988c6006a098c03f026104261d48108823f0cf408f46eb8e66058c37546bd82ce062a353c6a70d791a4e0b3869290eb088c43a48638666218a35ec6fd02de1af234cc16702d21a622a7c1630a9d1abe378816f0d5d1a9e0b481670d4d21d6132810c8c87190c0b7864e8d731ae42ab80370e8d211e19983390dd1074e10181d2858b0b143f246238c460e12381c133101d08d6107801e824f0cec01b8703024e08d23a9c2e30ea51f6e31882e30fb518d617382df0c6918de17382df0c6d1f3e3e787d488a703f4018810a870f114c1c348438286211a317c84305c60b7c317487184ea09e43d6464586760cf4322486d8316115e22b810a90d70fd41e4446580621192434c0fd08d9219e018847090c725bc1ae486185d618b242ec0670692091242dc21b04e6261a42ac2d30b3d1e1e01887868c2700c423b45dd8c261772129c21904a521463d282e30c35073e0e78831840618b20f3c83103cd036e06d80ac8c2b0ccc23f45e98bd20b841718614909f1f1417186268c771fa4171863a90970b8c2f54215842a02c2423c2d10b1518b61c8862c90871f6417386348bff0b9c2ff4841805a200241fc0ed031920f60188228907700c44034619805e14ea15ac30b061e0ad2238c46504550a5e0d882c706ba11c414b82b2868303f41a082588c2f185c16f86188b270b7c2c941c9839225a22c9c2e70b251e1e23285f28cd704f4033462d868a070a309c2e305c2176a308c6110c5a0b9c17286128c5b18b417487868c230b8416f82e30c2117762ee82e90cd520e60198806906f03b406048078602201a400c169100104ce0998484839303f40e443d987b21bea41ac2df0a0120ce045810b01fa1a7a3dbc1550f6d1a8e1af846b07ea022c08580fd0d4520c60e981ff03d11146142845106b10f5e202833307ad20be0aa844c905b1df416f87768ef71dec3f4412382c6048a415c3910ee520a60b48122904f0b7c3f0481382ba1eda1d0c333074111661948458884310841ae43a180620e82407c33d02d20e12233c39308cd20361ca81c2862f0a6419a83169017059c177898d071d202604589a505dd201e1ae880588d60fd4053871490030ea44ca47fd85a603923fcc2cd05791f3e17687ce8feb0bb43d1451f806600c428f47f185da1a223f6c21907a2263c11347e7831a0ee41ad473d85be1cf23eec02f07411136194844c8f870a6417682dc88ab09e40b384548f6f03e406447a7826610ea3c4c2cf05451dee16f87de8c9319244b447798e4e1d723b9c34502e11cb639285d68e4f0b7c3aa472585be174a38dc2df0f3d1c564cf822888bb1a1416f868a85870b0c22e438d80460e32382c27103d11c0e0b489988a670e5429946fb801a003c0a746e585a6050c116453382ea14ca36cc6d90fb20b943c646d985c20b7c3c4445b8ef2116c3b9468d80ee035c04242f78442051a0d6c1bf054206b217ac2f5003a0bda33ac219044d02fe1958302807301a4118803880ff02fc03f465f864602c200bc0bd002d064603b808481ab03540c841eb83d6022a324c46b07ea265218bc35904b211a215ec29d05450ae615e8317057118e610f862b84da02c21c1c333070518a60b389a6838b067c0e2448389060d7a312c3a9011508b61a2822c8ae30d2c09d85708c470c24242462187ea042a307c26506f910fe21f80888bef0a7415d45f3806226821fec3fd031517c603b80d9010d14ce1a881e4885b0fac1af43318e0a0b8439540ef866a10b43f18331076a03bc07585328bd31e3417486348b7f0b843c5442d866203bc19a85bf04020bc410182e1085a1e2a2dfc331076a03bc075801e8b3b0b842dd4331866a0cdc3d983390d9a16740bc8393066214cc0e1459d86620eb2299c2f1003d145e299859d0a2e00c42df459d805a00cc2b745338a661674017867088cf0d340e14303873625ea180c3010606119a2e0c35102ea118211dc2230475167e0a18570818b0574062458b868e15c61cc8066838307044a54519805e2682258c0bd11e1120e23583f501151206018847f83d6042a23dc0fd005a042a23cc2c1054511de10c822886870d0c4c9446f87f20aa44d0446d843200c4233c22908cb042c17d843a88c30e540b843ff87fe1202129c27504a5117e131844081bf037c0c9817a88bb0b243bd445b858e0b0c3bb412387d625a208dc11b0606048a22cc39706f90f0600283c087770e4c0e14105820a0eea22bc989082d11560788453850a0afc241444d87320df2222c333074111061118146887f0c940664439844202c221ac167029910c613c8284823f03f40b4811e822304140884423880a2624045441d886e101212ac27504a9106e006801107a2104610c899b088d103e085840b86060d72200c22102190fee195837c87d70ee40c543e7854e0f96019805c87c305840c543d98156))) (q (ReplayFast.packedGroup 6 0x11da0c3c1870a3a00cc28783d7009615b20c3c1870aea22dc2a44187900e15fc2a6847701fe012c21980ab10f5052e057823d04821f7c0ae815906f60dd4213814b044e00cc4038235069e05c40b08033100e1f7c154871901160fcc1fa80ab082a0e3c0c380a101da030a154c0330f4e11da11ac5910e66221c3e54227844e05841da83c70e1e223c3cd42278ae6086601681730e1a223c3cc41738316105420b83f502e6103a0a5c6770296147c017834f038605c429885290a5a03ac0b0804b046a086411387ed086602ac0a682d9075508d60d1852f046a07a20a5c14b0cb214a4329834f02e225bc0b087a682970a0c154834f02e205840a5867f110e14e2154c681110e14ea0a5c14b0a6a0fac1ae414b88ee012c21982a9015611cc205814a884f05740ac85a102b209040ae823d0fbe109c2e385ab0b8a144422d85128a2303bc0f54427850614442e885150b5a14d421381ea8a2314443ad85ae8a23110c1d0851c888726a423b43a1900e00c428d40af847a09043ef815d02b205541d080af0b6216dc2cb883b0a2102be11e83750886151c41c873b0aa21d0c378802d069e05c407f804b011605840574443847a1974332865b0c9e14ac10c834f02e2012c4b781610866110c0558257029a0b643454547847a09041ba874f0e8214743b186fd08ee0d3c0b8804b0866058448d43a182aa05640ae83a10a8e197432d86630a56111601784448a8f0e842a3874f0e821bf4443855a8a8f0e8419985a30aa615442a385b3843200cc44145a3805a07ac40386f0874316cc2d885b70b2e0e84288451d8a3a168c017802d0cf114762ba851d006614e2320c16902ce1902326c64d0cb10f1e01683c6876f0edc2c642af834e0aba37bc35704950f5e1eb86f68fcb0b7c39547df82ba0dec2f347bb8796011a3adc8070a1f1d6c2d580310a1d1d6e019802d0a911d5e41387ea8e971b6c16f86e28e6f160c16f85888e5308f40394085819e01dc07a80848e47174c342879f10721f7a2f3c04f088117962f285e68e2301240a342b3809e0aca37bc16711591bd60b780f0810b035c04246eb82aa1d6a191c32310f107160f981c4836707b40d946e182b2044a301c3930c051006130840081130b4c04446b7866e0a5a35ac6bd07722672359c1630d41117e024845e8d6300dc353c16f02060ffa350c10306851a7e134888c8c330cac4b9460f92d60ee435e40c182aa03e406042cd859a15c21f7c7e505da1fa2100c201042103d607a83ef084917fe16f85fe8a7b0da430742d7806e14f2074c2d30ae1023e074808e82930b5c0a44603869a0bc617881c28bf702e425845f185a219aa2cdc34d02e10c6e18d81708a8b058c0b787368a7b00b4021886b13290b1634c86b083f707ec16282c9058e1f5a162c2c50fbd0d6e0b1835a8a6b14d419987c8821f0564087453581de1ef222dc45b005e00c42d0445b8b8600b433b4427805e00c42cd43ab875614d21dbc5d9005a1a3a1d3c2730f750b0e3de88710f9104be18c8327025d0abe01989a9045501361b3804d02fd0a0607e83b7112d046629e854502d205bc2a34029804e046401441fb88b60b0c3bf41b58506082a042c119010906ce0dc839e824b099c05840d581aa024c46e40d591c2235c0fd88e9055e237c0dd819d11ce07e40da8427138a035446c81b311ba025c46a812511b506ce47588df03f623a446b81b3037623820d9c8d5123e0a02092c0e7024a239400f8077019e009410188e711c600440f680090bf606cc21383a3138a0e9c0428069022e00f446941b7836e0ac421389c50be106ce0d9822f11ce08c401f88d28bf706e446f41fb813a23720dbc2b1033a07ec0db45ef884622b22f6c6b70e52058c37045e78dba1d5c0b187228bcb179435a816f0ded17960b481670d3d157635b816902ce1a822a7c54f0bce17bc0b786028a9f17942f681630bf5151629e854f0ab914f629e85448b4b1a9c37545778d6605bc37a43c78a3e15da106c3c7041914fe146824a8a7b14f429f451f8a3e18642d2469d82ce05a434e469382d21a4a364c6c90e1e058c3a146cf8e221b3c0b1874a92df08640178228927325a44c68966926f09ac446445781fe115a48fc8d50542237a0cdc1550335246e05588ac91a309b432f462382ce188c35e42b786520cb412340dd81ba0ada466c89510b22044009886e9193033c043429183da0a440d9435b86720d6a463c2c90f3d20de09c812c8b47171401885a28eb7050c0cd418982c6259c0c480a1106d0ef6196815d077919ae1a5866a8df309bc058410f826e043a092c0e702491ade3ad86f902de1ada462c17105e90f8e183823685970b7c3be42ad8206052a140c2ad0be20f8c14082ca8f130a743c448c3800a001c090462184be051a1dbc0310c410ace130844081130504159808906ea0edc15142b3864a0a8a12dc25b056504d60a98135021d06ce0f9819f036506560ca818f06f90bde13082f691830e5445ec157065a0ef2237c46f011522ee0b0817086d70dac4b543ff86760ffc07848b781fe185245ac357049122ce1ef88ac916300cc4ca48af81fa11fa456c0ff029522ae132844c82930f7c0a448a986d626b2346c0ff04b1197e32f80cc805301dc014868c914b056c08940178042005a3b9c3910ee500ee002803a88cb17cc07f84648ee7) (q (ReplayFast.packedGroup 6 0xfdc1ab85570d721d1c3ac81b101ae08dc11c8161060a0a5c17583810ebe07d4233c39304910d0610e840b047a03bc192c35904cf14bc23a42158f6a06c410a80370b1108560208910839311a410a8340805707240158648843b0874133831791a217a2133c62f043b0d5c124821d081608f4077835908e60f2c19282670c9616a42a1802d008d099e13380ef0a7203f42338215062d119e2c384670ba914e6330835b0ca90c9634586e30b12119c2eb421d86ae087412440cd819a0c94370421d84ce087207ac3990dd500a606780f4800f001c0144467867222ba076c0ed0bf5102e20584398f121d2a205c40b0f12119a015c3f701fa230c01543af8a2e0b7c1d7440b81de1e241af846b07ea10e420582df10661cdc0168724881704842058737005a1cb221cc1210f121172205c0ef0d461a2a1f1c02d0e6d0486090843902421e2408781590aa10d0e06383eb01ee02ca089c113064e18aa14dc04f0c4109660d381a50acd08760ac840a82431e2431740d7806e0f8c1a140878eaa1e7c29c8684805700ac1fb80370686048403b80d7010e0f74001829b043a0962233c62f06720d7423a83090f6e146c3bc42518fb21f5c3f082ed04a10bce301846705e6007a230c037023d0d361a6860308c115463bc874b0a9b0ce421045498e361e92210c4210a8f03b4064453b8f0a0b843e2433781fa1a92164c55d0bd908f619a823c855b1ce40b187068547056c054429385460c94452423d866e0ce436540ef858203bc072882c81df03bc16082c9058e03943eb40ef8f1203bc416421f843e18141708608843f0b8c174876481df1e24156821f05260b2408286db01de1d542c1823d0f6225a423483f70d661c82077c1050db603bc2c184390d0a22bc03685d2857b1a2c2ef86610a8a1952077c0ef108d0ab616082bd0c5d0a4e16082bd0592041436d87cd0c5e0a4c3aa81230e410a4e16481050db60ce410f82930fc210e4342839506ce160c45783bd0ba50a4e16481050db625a4234872108fa05bc44082ad0f810a06195869e843f087c082882d05921e7c36d82810eaa25a4235847507be0c2431785390d0a056429d4281905a0b2408286db0f3e0a4c3d8862f08720a02230c17708c10a0634282810b0515160528938852720b416481050c5e00ec3cf86db052610e44b4846b08ea0f7c18487550db614ee0c4872085271b6c19c86850526160a29cc969107211d429785d289030ce407e84808a6305741fd447986ae091a206c0430d150ffe2df87e2822304dc088435585c6177a191c355011a17da082c32302090f5e428883b074b1624171852286470b04072429d8fc60b8c319421f853a11e210bc2170d1907ae2ff8530826b0b7c3d24105820a0b244164105826a087c0828357047a0ffc3914105826a087c082823d0d0a1e7c2c1803103d61f841998293885a1c820f5c0ef03d61c8209ac53906461ec42c183370526174c3908889026a1a12191c7b106aa087c3aa896b08ea0c240c58161075a1d543d887e10c1e1c82149c35703f60e943d8833705820234082868506461f0410d896b0e4211ac07f840d052621fa191c21f06aa0b041d6832302c21c844b5862108d6012445943a5843e01b40828685011a1ec410f826b058225ac23483a50f820c8c1eb43a588fa1f8413f83a487af1d543f087210e220f5a10fc3ff043d14e61ab81fa843f1a142c188b510761e7c10f862b0db114c63a985fc87ff043c31742ad82de02ac15642f7806e0ffa156c2f7055914be184851a85ef012417b416d82da1aac0b685450dd905b60b681630d261b02296c6b312ce181c052876a83b703dc00f41d783b614b40ec81d711ed14b64a581dd11f5076e47e895703b62532295c36711810bc61a782f08a530154031451f82c60ff4350451b907e0faa063c15d018d06a60d4855e8a2700b431245118c16143e171877c88ef055c1b388aa888b013c08a441d809625bc20e82ac887304fc1c1423b848e0d3c01e823a8833106414341ab833a06aa216c03103d5102e2058112884f229419386f8870f0cf40b78386884b098421c440f926e092a205c32701610fbe07e878687db0e441de43eb82ba03221e6c3cd11fa009447943cd8042008c49f43c7816e23b21e1c59d0bad0ee6169866a871f0e3c39a43ab876e1cbc3b0868f08ae1fba1d2c7210eaa18a43f0438f8efe1e04333880b0dfd0e0e0ac80a885b71f3c3e8412d930a26fc09642d983660f341e142a9865a0e92128c96912da203a11ac45b0a3600cc29b422787de1fba082c1370209086631b87da83ef0d441d641f18cee221c29b418782c6062a0b9c01707da10920b6c6930e0100ee0aa803b02ba01ca057c167015d05ae20a88bb0315052e45d842c82030a4c06640d38b6a19840168558815f062c1dc82ee80870b84336403b8fbe05740ac8241047a02bc0a5803b0b42010c2e8851d0b8a110c2d740438d6a1d6c2d5403b829602bc1208159047a1f7c117815d0076010c29486b50a71010e02180d30cae111432940d3910e1ad433f40438cf21ad4328403b830e00b422b8173108205ac0b682190e1a135c384833306ba1854210846b08d211cc1838101063a07c423e83cb00be010c010803b01a60e0c0fb8250843300b422b88070e3211dc21d82db008d05ce016821902e6062c38c8415014e) (ReplayFast.packedGroup 6 0xd141c8882d07720b4c35f859f0aca1cd428f81630eda21b411f80310ed1021e043878101ea20b2043c08704a61dc4110873501d218ba043c2530ee2021c41682970f020ee41cc8258852f0d9c1f642598e6a088622a823f0ed9021e2dc802d111e022c3b783f9054e088413080870b71094e120876d04a6090c3b44253809a199c232856482730134333413182160c1c41e40f587220ee2048c09104920d2c09880f506e60dec033809b019104c607a824504da184207ac249048a04c405840918c5e09241a5809500ce0dd404880c8818303040748247018203d4129801b91a2006a07ac0c101ea1edc12c40f581d20922060c0c1031e03d41cd8289056e0df2092c92d03f224ca060c0c1048e03d409c812481eb0924060c0f50c7e03043174293921224140dc890681eb03d4317428f86d2098c417412f86520d9c1c88978824b00fc097812484cb0d2c1cb806684b30e6c1dc863a82b30e540ac42378066104411b4253859e0c8a128c98b00bd086607c821882630d2c1938130832f069c334414f80560316026804581de0d7c23582df07be06a4128827104a60cb431a81570d16018c0248045032e0314050814f0e55094e1ab824b00da06a2041c0830571094614f86d8846f012c12941a9805603bc02682df0352074411b825104da0cb44be829f0ead0946345829f0e5a20e43d24237846a0b9c2c981eb0bd60ce423f8522846b0b9c2ef41a985be013434582ef08d60fd40d441eb81fe0cda0e8c0d70db107262b4856f0346158a0c3c259030d06a62c485d702ff11ec3714175869e2032090c1570a79035e3c4801b8242035c1ab824b024204dc2f4817503a209ac147801b0a6105d60ae828f019904861ff8335009a10340ba82e1024105d61e18331111215aa0b6c01d02fd05660ba88c50a6505060198301100a0d6209fc61b1162165209bc7b70bd104862eb872b11121622089c1c902da06c4164410f8f0a0ba431340898f461e540d88768809b0134044810f024102260a0804d01520d141c8831a809b01341a18088809b01340a0810f011104460d88910809b01341c18089822218ea026c089026e013413185e6809b044409f804d02b2044c0444137815204dc08881ea809b01340888218809b013404488d1026e04441258269076a179c0b081a8809b013404441c38406070a044c6d9022202243c741e592ea26fc0f241eb8e5e16343b086e70a3e1ee2091c1230ac9044608881ea809b2344123401b809a006a0bcc1f70132097c0bc83d5088907ae054802a82a707ac34e8576828308d40a98141015200ac3b087ef0dce05a41138702846b1e24054802b02a605043bd421f80561dea10ac353048d06a639785d90dce16343d4841d0f8d061e2b081a90ac5054e0a980890429054e054815302b2061a10ec21d02de05a4377421d8d2a059c356421582a6056431741538546054a103c7ab0fea1e920f5c71f0ea2058c36b41c98d9e0b140b786990de5062636486af02ce05a434b4187805618ea0a9c153065e061c45183210711061e09080a902fa18bc3c482f500561694113894682a702a4039413f8bb21ea43e3872f110e1632054c13f02a602a2091c581040e15aa090c0890c5d00a603b80291191034e06987af0faa09fc16140d390e20e9c16140cd86d209941fd409986a20eea043c71100b100ae04386e30056021c425402b810e10e4015803b010e1aec36f83350841021e04c808702461caa04cc75d010f0ce401580ef01320d64235831d019a021c19c82e310a20e942f485950fba00bc427845f00b1021e0438317019b021c06680990056034c077833906b211ac1fa818701de0ce41ac846b07ea0b8c17081210bbd056e11a845b0ae5034e069802b00761532090c9950c7216ec016856a81a703bc19c835908d60fd404c866101a6265204cc0ef010e0264090815b01de0b8c1ad85f882b7056c19c835908ea0c2423583df06ae062410a88290e61061e1718851074a114c2ef4121830e03bc19c835908d60fd40908851074a114c15e418783920266043818703d6056c149821d013210fa10ec15b01910856213815b0656103a0f5c2e30c01061e090873f0ab21204330412181ae021e317872705be021c0908251030e0894015835704960ed41c9836e810f0b7c0c38225010d061e0c3862f067203bc1ac847506121c9c0ac85470319061e10a81eb01de0ce41ac847506120b7c0c382e30be90856077833906b211d4184846b07ea085439e82df0ce2265428d8516842b00ac3948727039303bc19c8324805711e401586bf0056072410a8357043a08dc0a2874b10960a64137835702ba1b340d886b705da2284374846707f5085601586e2839300ac20586de81af09bc32f402b80561cd420580d7005608f4077835903921bfc23483f708d60f7c2a2852d0a41072630482e70eea234410f402b846e0854015829901ae0874137840b047a03bc1ac81c906a908de213821c8057085410e840b047a109c28280ef06b211a43d986890056161a10ac0d7043a102c1ab8427028a085414e40d781ae1cd406b821d081608f4077835902ba11d4184846b07be062437f40d786ae08741a08427028a035c3a481b10ab200dc01f891081af102c11e80ef06b208741a080d7084e198423485050aaa00ac3a240d7847a03bc1ac8469087a)))) (q (q (ReplayFast.packedGroup 6 0x340868257060a259412a800b022a091427b852b0b8203ac25241158022003c11f84ef02ea135c17586fb080e0a9416e84e6821b111c225836505fe1bec4218505021a136411f84d6821b086c139823309a9042e0068011001e0f4420d8449054a042c29b802f093a055c08684bb04e21134345836705be132426187c30ff21412086c011001a1fb40d184b88217004400683d108960bfc22384370c261bec24640f18982125407884f1047e139401884db0207108c37d40f1892a13041cc800d01e2139426d86fb08120a9c02a84a7016309bc45e831f016103c623284da81bb033427f84f901ba13cc10d800d0022013412b868308960bfc37d871c81bb02a411f86830f3a125c018841a819b033406e850a81d704e426740e19086141206ec39906520da428684fd09ba0374268804d01c213ac11f80c081c3003400584c50df6048420483e709550376006800f020605bc0a8840505fe262424280f109ea02a411f84c509d6114c24d40cd801a002c02680dd098e137c37d8409054e033425683e5084a13b2066c0cd0a060b7c28440cd82ae0e5406640dd809a131406e847701d603842e084ca81c3037423b80e101d60d1400686fb08120a9c17380550932122c166815881d703841a2800b02720b9c42a849881c30d141738855095103761948395024212ac1b4800d01ba0984417848909660f6402a40dd801a002c070805d01ba0f4a070c03309d5037621b8989132a042c18382290b82133206dc32d0495035e11f8639019707443c740af8ef61e3c0a2863a814704dc40c881b06f90266172879e810301343394063827a08fc048406184c6072a02cc0170d1d0156016805880a70bdc1838126809f04141af401b8f12006a021c03b01ad00861b18908802b1fbc0b3876080130bcc004809907260d4412f8021002a080c08a810d00c20c4429e40398a4a1784018861c804305e4004c009007220ac010821e80730084448802107760c64310806f00c20e4c1dd830b0a790026010839304be002408683190635002621280090c5a08ea004c20305f20e4c12f836900120c6431080390a62013a01cc20300120c6431081cd009a0084140806102bd0086010806d02ee0eb418c829a80430e4c12f836900da111410181c303ea0c2c0ca40178d16010c00c85a10caa005c33e802103e1008e0a280d6802f117406b8655002e192c081802b01de1a2c011869105de05bc235814912e1008e345826308ba0cac4be8354802f03bc345826308ba0cac1aa80230d22005c1a8897d02961982011c0230d060084077835f08d600642d08473057e0c7413184310cf61104024815b00b1008e345865501de0d7c1aa84750612098c22e836906560c0c3308023015e1a42011c3e103ed008620688d108b90066345845d028a0d5200bc373072a0e4c341802b020a0d7c23982bf050e08140f44015803e00261dd80eb0759000e07080dc8003000402a800100ae005c477400180e20f6c4988003000224b401c892f050623bc01181d9052206f40c28934800708bc01f800180c624044868027007224bc496819f03e600240088001077e10ac1ce81c5038e0934499824f122a014c02b88ef002a008400c8003125202d405180db124d0006496890d1202009c000406380c624c40ea819880c700e449781d911dd00060008062807323bc4958039045e24b40408931002e008c0ee81b303da06e402b83a3085e06d4038408183fe0fa201cc00b12562404000803f121a009c499806901020fc4065892d024a00e411883c5078210a4010839f125206ec04d8934810300fc48689331202009c4958001126224b40dc81ed007208c41e28429073d005e498892b125a07b40ee81b9002d018e01c89328003000449883db00ab0a3431e82110426055c0ff827100c60154200887504890006000892a802f008c1068014800300040dc892c800323bc48c8901002e24d415081dd010206ac186841f035a00040d741ab83ba008c1d8842f071a082c02b828300e1005e0ee8023013624a400b83b107660e8c20f827d125a07b40d581b3041608941178283048902060f78932800300040188080830b24ac01f822f013624b448c892911de02f416c41839042207c1be4163865625da0a7c347042900ee072803b05a626cc195897311a2053a01dc2d302c600ec124416385a626cc154824a829f00ec1234145828a05741958705041e0a2c25a83a8828b204c03a4139805a094423d41378a2e053c28e40c7809a1a2a050c357020a03140a240458dce011436d408782ae0cac1b3839512ed017e043805f01de1dfa043c05f01421cd404385b90efe1444133835e814302843c0882d06560d9c04385b9072a055c4bb8136814320b405087350152199c02f877f0666035c37f88d10ed210b42b240a180be1dfc177846b07ea013433380a103061bfa050c18500be1dfc177847506120dfc04385b90dfe0e3c20180a1016e031c30540878272017c3bf81d105961ddc468805f0efe03bc0a0876880bf159409c86ff04a603fc194877104421cd41cc80870ed200c4238846d01161dbc1fc8121054e143c2dc860b051e017c0ef8766810f03fc0b18781010e08fc35f876d02de0bda110c1630f0203fc0b3886d006208843b4416382c61bfa12cc03102d604c61fa80a70261058e026866701fe) (q (ReplayFast.packedGroup 6 0x3741a2805f006e210c0a1885502221efa003c04d0052001c3238537006e1a9c32940078052001c2be802d0b4e1ac42d64007800e15044ca83f308fa1bd42a5400784f20cec02f802b0b4e00dc4ca83f3087a08e40d8800680570b5c218844f07ea022c34d4029809a1a0c2e486d10af203f423d83f307ee014438e400790861732001c32b0652001c16a809d012a0aac0014007800e0cac19482b503f622fc035802a804b00940234003800621340148884804b016c1e44007800e01f4001837906520cb4197809d0192009401c8975005d0096001837901920ddc19583710652060c40a8817103a035415080bd0c61001e03e800306ee0de41b8832d065e0094003803d013a0324408889510b2060c05e8088807b0cb4012832b065e041405087a10b0a1a1c24086dc800f0bac03e886300be0274049808d071600f40628085058e0204003885300d606fc42b4007800601fc4458823102e217c0d0800680ff034403f88650fee068c0b9407f80ee23241ee825d00fd02160018811112a21644378085104902360018117020a2332044c5270c3e00c42f1408186560cb4463407d80062214195832900fa0b544268095055600a60008029100501f644e88a700be06ec44f402f800600bc3ff87f3016e1fea035c329065a14fa015c05f119606e445c4003856e000c1858313005601ac41b8193000501ae015808d00d500ae0018329012e00ac03680da80570ddc195837906e20ca4196832f0145000e04d802b00d603ec187830b003a000a015c07d00d60dc401580f703b60bc40c0402b805601f41c5402b80d60dc42cd807d11320ca401585a480fb01ac187830b011a026c15d406b80d60ca419582d480d70cac194806b043201ac03e808906520bd4040408986520cac0fd4081844e233a03ec329065a01ac1858371065e1ea402c876104b21632035c0ef012e229a02ec7d905da1f82028c33b02de264a025c22d009a20b4120879f00120374194839306ce01f4044866f05a202040d8804b12f20174035404b809a1944004859900a2012c48b4089845a0b443cf800901ba08b4160824101121e543d1821b067e0a5438580ff10c2096a03ec22d04821e7c16880891246037c03e861681bf013411a406b8d1619a407681c0804b037c0278475061211cc15f810d0202010c085873f0f3a03bc3d287a309d20b8c19a818b0fce034402f88a9050e01ac0f7802501e5042e085804d022a0e8400b411581de01340a08016821f01341d7410d8f12040a085c04d010e008c081c04d06ae016439b883b0a910406080826b0206057400485288207013408083d700321772080c04300dd00ee1c9803a81bf010c0154061809a005a022c34510aa1b62008c4b100220f1c4794043808a0e540218060810f0d5c1eb805880c3021c2f4804500c20e541b38619031e0ed2030c5e901be0184043817503a6260c37b40df810e08040ba4087808a17a404385c1003603bc02687890201011631785c10216037c02680ef018a01841ab839502e20d3c1af8469087a1f3402285830f82216c3d840df8206170406f83ea821701b4081c04d0b820314081835703f601142e9804d002e0d7c23583f508f6160a081c34d0c5e0e541b381550dee0aa40e840618206018408586d880c30e54131897d06220c2c030817702e1040e085862e82030d5c11e835908d611a41fa885100b20a74086810102050436171813f1095040e39581030f69042e08583570012092a085c395065604841ab800905660922081c33f042d02fe0b280f2801709a44d980be800f002c00340f9801604a207ac00b06d903ce00580f281e3092406b824a81db06940cb40dd86fe0372075c8550af5038607086d50f9201342be867d01ba1f041c8834506ce03ac3a6825902d61e5c1fa847b0b9e0ef4468810e81d703743e086e50f9103863e480dd01ea1f0206ec04d0cfa017c06e8797034e15f443380ff0e2d037614f824300c608fc3d6857d0daa1f24026867d05ae173c1c88367077a213a05dc5cf017320e43cb40ab8c4e0b9c3e0408f85be1f1202dc031026100be01780bb017a21ca017c84501722122008c4b101da02ec48e400d8ae2162c1cc819b01f2023c04f400b801a002c1af80ef0015003e0268058801b1374026846b07be1bec00b800b802214342858391068a002c006802f09a6016c18e816a80170034005849e801b002c00880dd001a12bc026849d0df60f7c2858391068a05aa006c0110a160034007805b079e02ac37d814d02c220ac02684c881bb002c017800d0942013425b86fb08120a9c02a848e8023141c0178011001a003c26e843509c10046008800f080e0a9416f87c30a0a14043fc850a8017142c017800a819b00c43ce400b89c2002c26e8167001a003c0a683df082a1af2005c50d07220d1406681e50016003c415877302f604f447840cd819a141c0a28834819b138c170850680bb00240e7402f819a142c0548243005e12f4248806d094600b408184d6805f02a4120802f00ba01b424e405d848202a4017805d00da121a02ec241015200bc018810300da127a017c02f07a6262421b805d00661c5202ec5370a3212fa017c00d00160f9402e802f0a6d033606e80cd0a16013400680f1021603ac248823f0926017c10d82730826111c1b2823301c103ae08584c50022) (ReplayFast.packedGroup 6 0x18400b806a800f00240034003800600f2043c00302250216001816c81030994003407d8006054a03cc003043901d61dc800680e7000c3bc406f800601ba038c003063501b62f8800680d7000c2f2406980060462031c0030a9d0186001818880bb18b4003405b8ffa001a02cc22d000d01561c8800680a30e5c003404f868a001a025c0030e7d011e001817c808b000c33040418006199201dc0030eb900ce00186ba805f0d8c003402d86c2001a015c0030c82190a013c02b002e081a002c00300ea001c002811704ca025404d892511fa0004009893e800b001c01482410082244c4928909129a0014013895900d2254c047819d03f2256c04a809b000224fc1e68077019e03e2014c00300e9008e121800680430904003400d827a001a005c0730007001c0a180070042002c001804d07322174169815b001a170c2e980171209003600383990016008442e82d3005a008c0108135002e0b7c2c48021009a000c0ad822b08760bec016817f000e03a400687e50e410036003800d01d200b404583f9079600a44828021002e011c2b94029805a0084011c79f002a160a006c00701d200840878003800e055c0018045025e0e641b381630c5d000e0108023001a1c2c0018023004200340148783013203a40034029800e0d2c01081570732204c3d2861b05ce0294017879e8047001c0118003069601b40ab83990a9600a440985890a460b9c0528583005f00cc0b140298ad600842b9812300720a1c22780a70051008e036802300da1602011c02d004200543ce400d802a00b2001c0230b1e008c01080030f5600b40068031002e11c2006c0ff01fa1aa2001c007004600341698007004200b41cc86dd0f3e21a40014023801a01b40108023009200ec3cf802d00b6113c3e6828504ea00ba01dc023004201b401682e7005e07ac025803b08da021c363404b902617e2024c2d3000d008e003800d05a61cda006c0070046055c006844d04e217a201dc02d009a008401284430f3900be0038399000500b6016802100160912016c007009a0d2442a845c8053001c0268021073208ac33a800302b5009606686828047001c18a859e8043001c010824300e1008600383990161007e4a8895d00be255200ac0310049003e1688007809a001c1bf8059001e0082003c00701ae0924027805100c600ec065400f801603c2003c0cb009e003c025807900ba001c2d98060800f01f4003804b00520184046807900ba00bc00a809d0059001e028804d00b200bc03189b3003e01ac0268059009601e402e807d00c2226c11b83f900520234153800700920154011407d80c2012c03e805d009a0164040846e805f092c011805d00c200c4221802e8043012c0838084801700840288021001501fe04481c88043050c03f80a112162414051828d0041028e02f890681432414047890680ff01b4026815b0152090c036807e80a709e40b4805280cf091c0a78066813b0124003405f8372017a04bc20900bd024e0df805e811f06ec02f4007828e001a046c223000d006600c840c81130a7c0c3408784ea0e1a011c0230b1900560118014810b008c1d540818046147203fc023076d01f601187b880f3008c2ec406b80461f4a031c0230fdd0186011872e80bb008c3d4400b8046032c005877a80a3008c31d404f80461dea025c0af00470744011826d084a079a015c05d0fad008e08580ef00c2008c241870a804700ac0818023009a056a021c425000d000e0018006807b045c10e82ac8073068c02f4033864204b443b402d806617ba00fc2690059002600f82890c5a0a3400481d303c2011200fc397068a224c09e828d00be0d141d68039072e01343b9822d0526026c4df8011003e20c41dc81e303ae00f429180310bb500e61448345072e05c401c818f02ba01ba01ec243009500e61b38458805f0024003400380060482016c003060500ae02680868053098c003c08f000d006e07e81690211001e3e080070036189c0a2853a803702d44274017834e017a003c57d00be005c00387c6802f173c014802d002e0a0c29a835d0f7611ca003c029002e090c00d8241000e00943c94007800e005c1218029003600ac1b18397008e0f24335801b07ea265405385f30d8900ae03c8292802f001c02687bd0e9a19f42e784fb0e2e005c3e388390f2e074446880ab0f8202d40d4804f01ae11cc23a87ad057e0c2402f836b050e062c0c6827b04ee082405f4017809a19f438b80070e9a173c07081670a2615f2003c84f011e00bc00b802b0f8e010c3e48007020a00e200bc02b0f8e005c00581d080731c4c2e583e31011005e3de8017050600ac3e3804301a6001c01587c7020a010c3e4833308a100be01580610f8d005e01587c7009a005c06b802b01761f1a015c007073200a401583b900be1c5c2e78797055e1f02015c00700560e641dc80628057013433e80070486017c1cc83b90056090409d801b10360302015c04d0a6e15ec2a5856d055e145200dc02d006216f2003c00700361f1c0d487c08037001c3e380290b9e006c05c4029809a19f2003c04d0cfa001c12087ad0afa00a41f786d48053001c1218796800f001c11f8349009a15f433e802910aa1f02014c05f0daa1e5c07e81a710cd001e3d680070f92010406e834501d61f2406e83450052215436940298f92))) (q (q (ReplayFast.packedGroup 4 0x2600482ed018d002600482ed0075002617682ab06fe0024006858900a6114c16d8023040d00264c48008801b16243da845301ae081a004c169082e062a000c02f0001001e0168000800b01bc014828d0f121c1436c4003801a000600080d7001e001c02a800300ea0242000c00f000e091400780590136001404a8000800b003c0038009000a004c02f80108027003c003800b124224ec02b801c8023000c08b893d1246004c47c400f800600a4028806d0102025400f812b001e004200fc021007d0046001802900460144036802100ea009c040809500020a34002801f00be0ac400887b2803b033c1178003022e06441ee839d00ca23e447b805f036e001410088fe801f021417e400984020172001c02900de008c010800700a2011c001809b00ce03941468005001e021c004894880070a340014011921e253c118894880071c14001400f9282017c4a14003800a000c0038047004601a44a0809300fe01244a24003800e000c061807b01c602cc04f801d001e073400f81d70079000e0028007008e008c0268003128223d4481846303ba176c018860c800701340038047004601840318003002200e405680e7002a21f4348403d8f1a1e44176878a804f25540138948805700ac32680408007000c03c86c2802f09cc13f87d48013) (ReplayFast.packedGroup 3 0x34005800500620ff4025400f801a00140058031000e0182002c00f000e001434880450d120cf400486230ca9003e001864a8017003c001804d0c960034026800f0cee002c010804d0006003c003868b00561a443228011006e2684219847d07ee0e1408d82eb01061fc2008c00b00420134007867a8017003c02680190015003e008800f000600ca008c01108ae003c00186a48023003c00380030dd1003e007805b00e5003e400800d000e00543d5400d801a001e0278007000601c2006c003001a0a0c014400d801a008c03e400d8046035c3d78023008e0004021801712be258c04789608013002400182ed0dc5)) (q (ReplayFast.packedGroup 1 0xc400387ab001a001400580310096003c36380fd0266203c19e8999001207f4008811f08c2047401a879501b2006c0108077004a03d404b84188023) (ReplayFast.packedGroup 0 0x402d8737009a000c006800b000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14087 : (runProg 6 (evenMask 217) (s14087,get4 s14087 0) p14087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h68 h76 h79 h80 h84 h93 h99 h100 h108 h111 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u80 (R u71 (R u68 Z365 68) 71) 80)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u66 := (R (R (R (R u68 (R Z189 u67 67) 68) u72 72) u76 76) u100 100)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have good : Claims4 f s14087 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z6060 u70 70),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z2013 71),Z3589,(R (R Z5244 u56 56) u120 120)⟩,⟨⟨(R (R Z888 u2 2) u20 20),(R Z6484 u111 111),(R (R Z888 u2 2) u20 20),(R (R Z888 u2 2) u20 20)⟩,Z2415,Z3883,Z5396⟩,⟨⟨(R u57 Z1245 57),(R (R Z7097 u28 28) u74 74),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u57 Z2940 57),(R (R Z4683 u56 56) u120 120),(R (R Z5531 u93 93) u100 100)⟩,⟨(R Z1604 u79 79),Z3231,(R (R (R Z4886 u56 56) u76 76) u120 120),(R (R (R Z5706 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6164 u74 74),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u121 Z2115 121),Z3642,(R Z5281 u117 117)⟩,⟨⟨Z1023,(R (R Z6544 u28 28) u99 99),Z1023,Z1023⟩,Z2576,Z4071,(R Z5426 u93 93)⟩,⟨⟨(R Z1365 u28 28),(R (R (R Z7523 u28 28) u82 82) u98 98),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u121 Z2960 121),(R (R Z4772 u76 76) u100 100),(R (R (R Z5574 u56 56) u93 93) u120 120)⟩,⟨Z1714,Z3320,(R (R Z4949 u56 56) u120 120),Z5778⟩⟩,⟨⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z6292,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,(R u108 Z2274 108),Z3722,(R Z5313 u93 93)⟩,⟨⟨(R (R Z1124 u82 82) u118 118),(R Z6652 u99 99),(R (R Z1124 u82 82) u118 118),(R (R Z1124 u82 82) u118 118)⟩,Z2666,Z4283,(R Z5453 u100 100)⟩,⟨⟨(R u84 Z1435 84),(R (R Z7733 u28 28) u98 98),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u57 Z3033 57),(R Z4805 u76 76),Z5615⟩,⟨Z1879,Z3425,(R Z5017 u117 117),(R (R Z5825 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u80 Z681 80),Z6408,(R u80 Z681 80),(R u80 Z681 80)⟩,(R u126 Z2380 126),Z3833,(R (R Z5349 u56 56) u120 120)⟩,⟨⟨(R u71 Z1165 71),(R (R (R Z6894 u70 70) u74 74) u99 99),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u62 (R u54 Z2780 54) 62),(R (R Z4459 u56 56) u120 120),Z5502⟩,⟨⟨Z1553,(R (R Z7779 u99 99) u111 111),Z1553,Z1553⟩,(R u108 Z3116 108),(R (R Z4839 u76 76) u100 100),(R (R Z5650 u56 56) u120 120)⟩,⟨(R (R Z1971 u98 98) u118 118),Z3505,Z5206,(R (R Z5861 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z6076 u70 70) u99 99),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z2048,Z3595,(R (R Z5254 u100 100) u117 117)⟩,⟨⟨(R Z942 u20 20),Z6500,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u108 (R u80 Z2493 80) 108),(R Z3983 u76 76),(R (R Z5409 u56 56) u120 120)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z7132 u28 28) u74 74),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4715 u117 117),(R Z5543 u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z3258 u111 111),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R (R Z5740 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z6240 u82 82),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3651,Z5290⟩,⟨⟨Z1044,(R Z6568 u28 28),Z1044,Z1044⟩,(R (R (R Z2612 u82 82) u98 98) u118 118),Z4099,(R Z5430 u93 93)⟩,⟨⟨Z1384,(R Z7578 u28 28),Z1384,Z1384⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4785 u76 76) u93 93),(R Z5580 u93 93)⟩,⟨Z1729,Z3333,(R (R Z4963 u56 56) u120 120),(R (R Z5786 u56 56) u120 120)⟩⟩,⟨⟨⟨Z599,(R Z6358 u82 82),Z599,Z599⟩,(R u108 (R (R Z2293 u76 76) u100 100) 108),Z3738,(R Z5323 u117 117)⟩,⟨⟨(R (R (R Z1128 u70 70) u82 82) u118 118),(R Z6680 u111 111),(R (R (R Z1128 u70 70) u82 82) u118 118),(R (R (R Z1128 u70 70) u82 82) u118 118)⟩,Z2680,Z4311,Z5472⟩,⟨⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z7741 u28 28) u98 98) u99 99),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u121 Z3047 121),(R (R Z4816 u76 76) u93 93),(R (R Z5622 u56 56) u120 120)⟩,⟨Z1897,Z3433,Z5029,(R (R Z5836 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z723 7),Z6428,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u126 Z2388 126),Z3858,Z5363⟩,⟨⟨(R u71 Z1172 71),(R (R Z6899 u70 70) u74 74),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u62 (R u54 Z2792 54) 62),(R (R Z4577 u56 56) u120 120),(R (R Z5507 u56 56) u120 120)⟩,⟨Z1560,(R u126 (R u121 Z3156 121) 126),(R Z4853 u76 76),(R (R (R Z5669 u56 56) u100 100) u120 120)⟩,⟨(R (R (R Z1976 u70 70) u98 98) u118 118),Z3524,(R Z5218 u117 117),(R (R (R Z5869 u56 56) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6094 u70 70),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R Z2081 u72 72) u100 100) u120 120),Z3613,Z5262⟩,⟨⟨(R u84 (R u68 Z1002 68) 84),Z6516,(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,(R u80 Z2500 80),(R Z4011 u76 76),(R (R Z5416 u56 56) u120 120)⟩,⟨⟨(R (R Z1338 u74 74) u82 82),(R (R Z7250 u28 28) u99 99),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,(R u121 Z2952 121),(R Z4738 u76 76),(R Z5558 u93 93)⟩,⟨(R u80 Z1638 80),(R u126 Z3291 126),(R Z4903 u76 76),(R (R Z5751 u56 56) u120 120)⟩⟩,⟨⟨⟨Z456,(R Z6256 u28 28),Z456,Z456⟩,Z2207,Z3696,Z5301⟩,⟨⟨(R (R (R (R Z1074 u69 69) u81 81) u93 93) u117 117),Z6584,(R (R (R (R Z1074 u69 69) u81 81) u93 93) u117 117),(R (R (R (R Z1074 u69 69) u81 81) u93 93) u117 117)⟩,Z2632,(R Z4197 u93 93),Z5434⟩,⟨⟨Z1391,(R Z7592 u28 28),Z1391,Z1391⟩,Z3018,(R Z4791 u76 76),(R (R (R Z5585 u56 56) u93 93) u120 120)⟩,⟨Z1773,Z3375,Z4981,(R (R Z5804 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R Z6368 u82 82),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,(R (R Z2316 u46 46) u61 61),Z3760,(R Z5330 u93 93)⟩,⟨⟨(R u7 Z1137 7),Z6712,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u84 Z2701 84),(R (R Z4359 u56 56) u120 120),Z5481⟩,⟨⟨(R Z1473 u61 61),(R (R Z7747 u28 28) u98 98),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u121 Z3057 121),(R Z4828 u76 76),Z5637⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z3452,Z5034,(R (R (R Z5847 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80),Z6448,(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80)⟩,(R u126 Z2394 126),Z3862,Z5376⟩,⟨⟨(R (R Z1204 u20 20) u56 56),(R (R Z6972 u28 28) u70 70),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,Z2868,Z4591,(R Z5511 u93 93)⟩,⟨Z1579,(R u126 Z3200 126),(R (R Z4864 u76 76) u117 117),(R (R (R Z5690 u56 56) u100 100) u120 120)⟩,⟨(R u7 Z1987 7),Z3550,(R Z5224 u93 93),(R Z6040 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R Z272 u2 2),(R (R Z6130 u28 28) u74 74),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u57 Z2089 57),Z3618,(R Z5273 u117 117)⟩,⟨⟨(R u84 Z1014 84),(R Z6534 u28 28),(R u84 Z1014 84),(R u84 Z1014 84)⟩,(R u57 Z2518 57),(R Z4027 u76 76),(R Z5422 u93 93)⟩,⟨⟨Z1358,(R (R Z7491 u28 28) u82 82),Z1358,Z1358⟩,(R u121 Z2956 121),(R (R Z4747 u76 76) u117 117),(R Z5564 u93 93)⟩,⟨(R u80 Z1652 80),(R u126 Z3303 126),Z4942,Z5766⟩⟩,⟨⟨⟨Z515,Z6272,Z515,Z515⟩,(R Z2214 u44 44),Z3713,(R Z5309 u117 117)⟩,⟨⟨Z1079,(R Z6622 u98 98),Z1079,Z1079⟩,(R Z2662 u99 99),(R Z4267 u100 100),(R Z5439 u117 117)⟩,⟨⟨(R u84 Z1425 84),(R Z7688 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u57 Z3022 57),(R Z4797 u76 76),Z5607⟩,⟨Z1819,Z3385,(R (R (R Z4999 u56 56) u100 100) u120 120),(R (R Z5814 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z6394 u82 82),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,(R Z2342 u111 111),Z3800,(R Z5339 u93 93)⟩,⟨⟨(R u7 Z1148 7),(R (R Z6889 u70 70) u74 74),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u54 Z2729 54),(R Z4387 u93 93),(R Z5495 u117 117)⟩,⟨⟨(R u126 Z1544 126),(R (R Z7760 u28 28) u111 111),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z4835 u56 56) u76 76) u120 120),(R Z5643 u117 117)⟩,⟨Z1928,Z3491,(R (R Z5054 u56 56) u120 120),(R (R (R Z5857 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u1 Z817 1),Z6460,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2407,Z3868,Z5380⟩,⟨⟨(R u84 Z1219 84),(R (R (R Z6994 u28 28) u70 70) u99 99),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R Z2874 u117 117) u120 120),Z4623,(R Z5516 u93 93)⟩,⟨Z1597,(R u126 Z3206 126),(R Z4876 u76 76),(R Z5696 u100 100)⟩,⟨(R u7 Z1995 7),Z3569,(R (R (R Z5232 u56 56) u93 93) u120 120),(R Z6052 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z6062 u28 28) u70 70),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u71 Z2019 71),Z3591,Z5246⟩,⟨⟨Z917,Z6492,Z917,Z917⟩,Z2454,Z3885,(R (R Z5400 u56 56) u120 120)⟩,⟨⟨(R u57 Z1248 57),(R (R Z7128 u28 28) u74 74),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u57 Z2941 57),Z4687,(R Z5534 u93 93)⟩,⟨(R (R Z1605 u79 79) u93 93),(R (R Z3232 u61 61) u64 64),(R (R (R Z4891 u56 56) u76 76) u120 120),(R (R Z5714 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6190,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u121 Z2121 121),Z3644,Z5286⟩,⟨⟨Z1030,(R Z6548 u28 28),Z1030,Z1030⟩,(R (R Z2607 u98 98) u118 118),Z4083,(R (R Z5427 u93 93) u117 117)⟩,⟨⟨(R Z1366 u28 28),(R (R (R Z7524 u28 28) u82 82) u99 99),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u121 Z2961 121),(R (R (R Z4781 u56 56) u76 76) u120 120),(R Z5576 u93 93)⟩,⟨Z1723,Z3322,Z4950,(R (R Z5780 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z6352 u82 82),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,(R u108 Z2280 108),Z3733,Z5314⟩,⟨⟨(R (R (R Z1125 u70 70) u82 82) u118 118),(R Z6664 u111 111),(R (R (R Z1125 u70 70) u82 82) u118 118),(R (R (R Z1125 u70 70) u82 82) u118 118)⟩,Z2668,Z4291,Z5463⟩,⟨⟨(R u84 Z1438 84),(R (R Z7734 u28 28) u99 99),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u57 Z3034 57),(R (R (R Z4810 u56 56) u76 76) u120 120),Z5616⟩,⟨Z1885,Z3428,(R (R Z5018 u56 56) u120 120),(R (R Z5829 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z703 u70 70) u74 74),Z6416,(R (R Z703 u70 70) u74 74),(R (R Z703 u70 70) u74 74)⟩,(R u126 Z2382 126),Z3835,Z5350⟩,⟨⟨(R u71 Z1167 71),(R (R Z6895 u70 70) u74 74),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u62 (R u54 Z2781 54) 62),(R (R Z4543 u56 56) u120 120),(R (R (R Z5503 u56 56) u117 117) u120 120)⟩,⟨⟨Z1554,(R Z7794 u111 111),Z1554,Z1554⟩,(R u108 Z3117 108),(R (R Z4843 u76 76) u100 100),Z5652⟩,⟨(R (R (R Z1973 u70 70) u98 98) u118 118),Z3506,Z5207,(R (R (R Z5863 u56 56) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6080 u70 70),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z2052,Z3596,(R (R (R Z5255 u56 56) u100 100) u120 120)⟩,⟨⟨(R u84 Z948 84),(R Z6502 u98 98),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u80 Z2495 80),(R Z3991 u76 76),(R (R (R Z5412 u56 56) u117 117) u120 120)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z7135 u28 28) u74 74),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u121 Z2949 121),(R (R Z4723 u56 56) u120 120),(R (R (R Z5548 u56 56) u93 93) u120 120)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z3259,(R (R Z4900 u76 76) u117 117),(R (R Z5744 u56 56) u120 120)⟩⟩,⟨⟨⟨Z443,Z6244,Z443,Z443⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3663,Z5291⟩,⟨⟨Z1046,(R Z6572 u98 98),Z1046,Z1046⟩,Z2613,(R (R Z4111 u56 56) u120 120),(R Z5431 u100 100)⟩,⟨⟨Z1388,(R (R Z7589 u28 28) u98 98),Z1388,Z1388⟩,(R u126 (R u121 Z2996 121) 126),(R Z4786 u76 76),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120)⟩,⟨(R Z1734 u2 2),Z3337,(R Z4969 u93 93),(R (R Z5787 u56 56) u120 120)⟩⟩,⟨⟨⟨Z609,(R Z6360 u82 82),Z609,Z609⟩,(R u108 (R (R Z2294 u76 76) u100 100) 108),Z3741,(R (R Z5324 u56 56) u120 120)⟩,⟨⟨Z1129,Z6682,Z1129,Z1129⟩,(R (R Z2689 u20 20) u56 56),(R Z4315 u93 93),Z5476⟩,⟨⟨(R (R Z1470 u30 30) u61 61),(R (R Z7742 u28 28) u98 98),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 Z3048 121),(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),Z5624⟩,⟨Z1899,Z3437,Z5030,Z5837⟩⟩,⟨⟨⟨(R u7 Z725 7),Z6432,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u126 Z2390 126),Z3859,(R Z5369 u117 117)⟩,⟨⟨(R u71 Z1175 71),(R (R Z6900 u70 70) u74 74),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2825,(R (R Z4579 u56 56) u120 120),Z5508⟩,⟨Z1562,(R u126 Z3195 126),(R (R (R Z4856 u56 56) u76 76) u120 120),(R (R Z5676 u100 100) u117 117)⟩,⟨Z1977,Z3545,(R (R Z5219 u56 56) u120 120),(R (R (R Z5870 u56 56) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R Z268 u2 2),(R Z6100 u70 70),(R Z268 u2 2),(R Z268 u2 2)⟩,(R (R (R Z2082 u72 72) u100 100) u120 120),Z3614,(R Z5264 u117 117)⟩,⟨⟨(R u84 (R u68 Z1004 68) 84),(R Z6524 u111 111),(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,Z2507,(R Z4015 u76 76),(R (R Z5419 u93 93) u100 100)⟩,⟨⟨(R (R Z1339 u74 74) u82 82),(R Z7252 u28 28),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,(R u121 Z2953 121),(R Z4741 u76 76),(R Z5560 u93 93)⟩,⟨(R u80 Z1640 80),(R u126 Z3293 126),(R Z4933 u117 117),Z5753⟩⟩,⟨⟨⟨Z459,Z6260,Z459,Z459⟩,(R Z2210 u44 44),Z3707,(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R (R (R (R Z1075 u69 69) u81 81) u93 93) u117 117),(R Z6592 u111 111),(R (R (R (R Z1075 u69 69) u81 81) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u81 81) u93 93) u117 117)⟩,Z2634,(R Z4199 u93 93),Z5436⟩,⟨⟨Z1392,(R (R Z7594 u28 28) u111 111),Z1392,Z1392⟩,(R u57 Z3019 57),(R Z4793 u76 76),(R Z5586 u93 93)⟩,⟨Z1787,Z3380,Z4983,(R (R Z5808 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z650 u69 69) u73 73) u93 93),(R (R Z6370 u82 82) u98 98),(R (R (R Z650 u69 69) u73 73) u93 93),(R (R (R Z650 u69 69) u73 73) u93 93)⟩,(R (R Z2318 u46 46) u61 61),Z3762,(R Z5332 u93 93)⟩,⟨⟨(R u7 Z1139 7),(R (R Z6884 u70 70) u74 74),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u84 Z2707 84),(R Z4371 u93 93),Z5482⟩,⟨⟨(R u126 Z1539 126),(R (R Z7749 u28 28) u99 99),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u121 Z3058 121),(R Z4830 u76 76),(R Z5639 u117 117)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z3454,(R (R Z5044 u56 56) u120 120),(R (R Z5850 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),Z6450,(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,Z2402,Z3863,Z5377⟩,⟨⟨(R (R Z1205 u20 20) u56 56),(R (R Z6982 u28 28) u70 70),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,Z2869,Z4595,(R Z5512 u93 93)⟩,⟨Z1584,(R u126 Z3202 126),(R (R (R Z4865 u56 56) u76 76) u120 120),(R Z5693 u100 100)⟩,⟨(R u7 Z1990 7),Z3563,(R Z5227 u93 93),(R (R Z6046 u70 70) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u7 Z317 7),(R (R Z6132 u28 28) u74 74),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u57 Z2095 57),Z3619,(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R u84 (R u68 Z1015 68) 84),(R Z6536 u28 28),(R u84 (R u68 Z1015 68) 84),(R u84 (R u68 Z1015 68) 84)⟩,(R u57 Z2524 57),(R (R (R Z4039 u56 56) u76 76) u120 120),(R Z5423 u93 93)⟩,⟨⟨(R Z1362 u28 28),(R (R Z7502 u28 28) u82 82),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u121 Z2957 121),(R (R (R Z4748 u56 56) u76 76) u120 120),(R Z5565 u93 93)⟩,⟨Z1654,(R u126 Z3306 126),Z4944,Z5767⟩⟩,⟨⟨⟨Z519,Z6276,Z519,Z519⟩,(R (R Z2241 u99 99) u111 111),Z3715,(R (R Z5310 u56 56) u120 120)⟩,⟨⟨Z1082,(R Z6632 u99 99),Z1082,Z1082⟩,(R Z2663 u99 99),Z4271,(R (R Z5440 u56 56) u120 120)⟩,⟨⟨Z1427,(R (R Z7689 u28 28) u98 98),Z1427,Z1427⟩,(R u57 Z3030 57),(R Z4798 u76 76),Z5609⟩,⟨Z1821,Z3386,(R (R Z5009 u56 56) u120 120),(R (R Z5815 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z6400 u82 82),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,(R Z2344 u111 111),Z3806,Z5342⟩,⟨⟨(R u71 Z1158 71),(R (R Z6890 u70 70) u74 74),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2735,(R Z4391 u93 93),(R (R Z5496 u56 56) u120 120)⟩,⟨⟨(R u126 Z1545 126),(R Z7761 u28 28),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4836 u76 76),Z5646⟩,⟨Z1931,Z3498,Z5197,(R Z5858 u117 117)⟩⟩,⟨⟨⟨(R u1 Z823 1),(R Z6468 u99 99),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2408,Z3875,(R (R Z5387 u56 56) u120 120)⟩,⟨⟨(R (R Z1232 u72 72) u120 120),(R (R Z6995 u28 28) u70 70),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,(R (R Z2875 u117 117) u120 120),(R (R Z4637 u56 56) u120 120),(R (R Z5517 u93 93) u117 117)⟩,⟨(R (R Z1600 u79 79) u93 93),(R u126 Z3209 126),(R Z4877 u76 76),(R (R (R Z5699 u56 56) u100 100) u120 120)⟩,⟨(R u7 Z1996 7),Z3570,(R Z5234 u93 93),(R Z6054 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z6064 u28 28) u70 70),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z2030,Z3593,(R Z5247 u100 100)⟩,⟨⟨(R Z938 u20 20),(R Z6494 u28 28),(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z3886,(R (R Z5405 u56 56) u120 120)⟩,⟨⟨(R u121 Z1265 121),(R (R (R Z7129 u28 28) u74 74) u98 98),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u57 Z2945 57),(R (R Z4699 u56 56) u120 120),(R (R (R Z5539 u56 56) u93 93) u120 120)⟩,⟨Z1606,(R (R Z3233 u61 61) u64 64),(R Z4893 u76 76),(R (R Z5729 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6226,(R u7 Z344 7),(R u7 Z344 7)⟩,Z2136,Z3645,(R Z5288 u117 117)⟩,⟨⟨Z1032,(R (R Z6560 u28 28) u111 111),Z1032,Z1032⟩,(R (R Z2608 u82 82) u118 118),Z4087,(R (R (R Z5428 u56 56) u93 93) u120 120)⟩,⟨⟨Z1372,(R (R Z7526 u28 28) u82 82),Z1372,Z1372⟩,(R u121 Z2962 121),(R Z4782 u76 76),(R (R Z5577 u93 93) u117 117)⟩,⟨Z1724,Z3325,Z4951,(R (R (R Z5783 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z571 u4 4) u16 16) u28 28) u44 44),(R Z6354 u82 82),(R (R (R (R Z571 u4 4) u16 16) u28 28) u44 44),(R (R (R (R Z571 u4 4) u16 16) u28 28) u44 44)⟩,(R u108 (R (R Z2290 u76 76) u100 100) 108),Z3735,Z5318⟩,⟨⟨(R (R Z1126 u70 70) u118 118),Z6668,(R (R Z1126 u70 70) u118 118),(R (R Z1126 u70 70) u118 118)⟩,Z2669,(R (R Z4303 u56 56) u120 120),Z5465⟩,⟨⟨(R Z1443 u76 76),(R Z7739 u28 28),(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R u121 Z3045 121),(R Z4812 u76 76),Z5620⟩,⟨Z1893,Z3430,Z5019,(R (R (R Z5832 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u7 Z719 7),(R Z6418 u98 98),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u126 Z2384 126),Z3839,Z5351⟩,⟨⟨(R u71 Z1169 71),(R (R Z6896 u70 70) u74 74),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u62 (R u54 Z2789 54) 62),Z4559,(R Z5505 u117 117)⟩,⟨Z1555,Z3119,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),(R (R Z5659 u100 100) u117 117)⟩,⟨(R (R Z1974 u70 70) u118 118),Z3517,(R Z5208 u93 93),(R (R Z5866 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6084 u70 70),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z2053 u56 56),Z3610,Z5258⟩,⟨⟨(R u84 Z952 84),(R Z6508 u99 99),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u108 (R u80 Z2498 80) 108),(R (R Z3995 u76 76) u93 93),(R Z5414 u117 117)⟩,⟨⟨(R Z1336 u82 82),(R Z7217 u28 28),(R Z1336 u82 82),(R Z1336 u82 82)⟩,(R u121 Z2950 121),(R (R Z4727 u56 56) u120 120),(R Z5549 u93 93)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z3260 u111 111),(R (R (R Z4901 u56 56) u76 76) u120 120),(R (R (R Z5747 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨Z452,Z6248,Z452,Z452⟩,(R (R Z2187 u74 74) u98 98),Z3689,(R Z5299 u117 117)⟩,⟨⟨(R (R (R Z1072 u69 69) u81 81) u117 117),(R Z6576 u99 99),(R (R (R Z1072 u69 69) u81 81) u117 117),(R (R (R Z1072 u69 69) u81 81) u117 117)⟩,Z2620,Z4115,Z5432⟩,⟨⟨Z1389,(R (R Z7590 u28 28) u99 99),Z1389,Z1389⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4787 u76 76) u100 100),(R (R Z5583 u93 93) u117 117)⟩,⟨(R Z1735 u2 2),Z3372,(R Z4971 u93 93),(R (R Z5793 u56 56) u120 120)⟩⟩,⟨⟨⟨Z615,(R (R Z6362 u28 28) u82 82),Z615,Z615⟩,Z2295,Z3756,Z5326⟩,⟨⟨(R u7 Z1132 7),(R Z6708 u111 111),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2694,Z4331,(R (R Z5478 u56 56) u120 120)⟩,⟨⟨(R (R Z1471 u30 30) u61 61),(R (R Z7743 u28 28) u98 98),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u121 Z3055 121),(R (R Z4824 u76 76) u93 93),(R (R Z5629 u56 56) u120 120)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z3439,Z5031,(R (R Z5840 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u80 Z800 80),(R Z6440 u111 111),(R u80 Z800 80),(R u80 Z800 80)⟩,(R u126 Z2391 126),Z3860,(R (R Z5370 u56 56) u120 120)⟩,⟨⟨Z1182,(R (R (R Z6949 u28 28) u70 70) u82 82),Z1182,Z1182⟩,Z2836,Z4583,(R (R Z5509 u93 93) u100 100)⟩,⟨Z1563,(R u126 Z3198 126),(R Z4860 u76 76),(R (R (R Z5677 u56 56) u100 100) u120 120)⟩,⟨(R u7 Z1984 7),Z3546,Z5221,(R Z5871 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R Z269 u2 2),(R (R Z6114 u74 74) u82 82),(R Z269 u2 2),(R Z269 u2 2)⟩,Z2083,Z3615,(R (R Z5265 u56 56) u120 120)⟩,⟨⟨(R u84 (R u68 Z1006 68) 84),Z6526,(R u84 (R u68 Z1006 68) 84),(R u84 (R u68 Z1006 68) 84)⟩,(R u57 Z2509 57),(R Z4019 u76 76),(R Z5420 u93 93)⟩,⟨⟨(R (R Z1340 u74 74) u82 82),(R Z7322 u28 28),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,(R u121 Z2954 121),(R Z4743 u76 76),(R Z5561 u93 93)⟩,⟨(R u80 Z1642 80),(R u126 Z3294 126),(R (R Z4934 u56 56) u120 120),(R (R Z5758 u56 56) u120 120)⟩⟩,⟨⟨⟨Z499,(R Z6264 u98 98),Z499,Z499⟩,(R Z2212 u44 44),Z3708,(R (R (R Z5307 u56 56) u117 117) u120 120)⟩,⟨⟨Z1076,Z6596,Z1076,Z1076⟩,(R Z2660 u99 99),Z4221,Z5437⟩,⟨⟨Z1421,(R Z7595 u28 28),Z1421,Z1421⟩,(R u57 Z3020 57),(R (R Z4795 u76 76) u117 117),(R (R (R Z5595 u56 56) u100 100) u120 120)⟩,⟨Z1788,Z3382,(R (R Z4988 u56 56) u120 120),(R (R (R Z5811 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z651 u69 69) u73 73) u79 79) u93 93),(R (R Z6376 u82 82) u99 99),(R (R (R (R Z651 u69 69) u73 73) u79 79) u93 93),(R (R (R (R Z651 u69 69) u73 73) u79 79) u93 93)⟩,(R (R Z2319 u46 46) u61 61),Z3763,(R (R (R Z5337 u56 56) u93 93) u120 120)⟩,⟨⟨(R u7 Z1141 7),(R (R (R Z6887 u70 70) u74 74) u82 82),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2713 u100 100) u120 120),(R (R Z4375 u93 93) u100 100),(R (R Z5485 u56 56) u120 120)⟩,⟨⟨(R u126 Z1541 126),(R (R Z7753 u28 28) u99 99),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z3059 121),(R Z4833 u76 76),(R (R Z5640 u56 56) u120 120)⟩,⟨Z1924,Z3456,(R (R Z5048 u56 56) u120 120),(R (R Z5851 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80),Z6452,(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80)⟩,Z2404,Z3864,(R Z5378 u117 117)⟩,⟨⟨(R (R Z1207 u20 20) u56 56),(R (R Z6992 u28 28) u70 70),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,(R (R Z2872 u117 117) u120 120),(R (R Z4611 u56 56) u120 120),(R Z5514 u93 93)⟩,⟨Z1586,(R u126 Z3203 126),(R Z4866 u76 76),(R (R Z5694 u100 100) u117 117)⟩,⟨(R u7 Z1992 7),Z3564,(R Z5229 u93 93),(R (R Z6048 u70 70) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u71 Z332 71),(R (R Z6138 u74 74) u98 98),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z2097 57),Z3620,Z5275⟩,⟨⟨(R u84 (R u68 Z1016 68) 84),(R (R Z6538 u28 28) u98 98),(R u84 (R u68 Z1016 68) 84),(R u84 (R u68 Z1016 68) 84)⟩,(R u121 Z2535 121),Z4059,(R Z5424 u93 93)⟩,⟨⟨(R Z1363 u28 28),(R (R Z7512 u28 28) u82 82),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2958 121),(R Z4749 u76 76),(R (R (R Z5569 u56 56) u93 93) u120 120)⟩,⟨(R u1 Z1663 1),Z3318,Z4946,(R (R Z5771 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R Z6284 u111 111),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79)⟩,(R u108 Z2269 108),Z3716,(R (R Z5311 u56 56) u120 120)⟩,⟨⟨Z1088,(R (R Z6644 u99 99) u111 111),Z1088,Z1088⟩,(R Z2664 u99 99),Z4275,Z5441⟩,⟨⟨(R u84 Z1429 84),(R (R Z7690 u28 28) u99 99),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u57 Z3031 57),(R (R Z4799 u76 76) u93 93),Z5611⟩,⟨Z1824,Z3388,Z5013,(R (R Z5820 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z677 u30 30) u46 46),Z6404,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R Z2345 u111 111),Z3823,Z5344⟩,⟨⟨(R u71 Z1161 71),(R (R (R Z6891 u28 28) u70 70) u74 74),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2745 u61 61),(R (R (R Z4411 u56 56) u93 93) u120 120),Z5498⟩,⟨⟨(R u126 Z1546 126),(R Z7762 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4837 u76 76),(R (R (R Z5647 u56 56) u117 117) u120 120)⟩,⟨Z1937,Z3500,(R Z5204 u117 117),(R Z5859 u117 117)⟩⟩,⟨⟨⟨Z882,Z6472,Z882,Z882⟩,Z2412,Z3880,(R (R Z5394 u56 56) u120 120)⟩,⟨⟨(R u57 Z1239 57),(R (R Z6996 u28 28) u70 70),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2876 u120 120),(R (R Z4663 u56 56) u120 120),(R Z5519 u93 93)⟩,⟨(R (R Z1602 u79 79) u93 93),(R u126 (R Z3210 u118 118) 126),(R (R (R Z4880 u56 56) u76 76) u120 120),(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120)⟩,⟨(R u7 Z1997 7),Z3572,Z5241,(R Z6056 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6068 u70 70),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z2041,Z3594,(R Z5249 u100 100)⟩,⟨⟨(R Z940 u20 20),(R Z6496 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R Z3975 u76 76),Z5407⟩,⟨⟨Z1288,(R (R (R Z7130 u28 28) u74 74) u99 99),Z1288,Z1288⟩,(R u57 Z2947 57),(R (R (R Z4711 u56 56) u117 117) u120 120),(R Z5541 u93 93)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R Z3234 u61 61) u64 64),(R (R (R Z4895 u56 56) u76 76) u120 120),(R Z5739 u117 117)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z6232,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3649,(R (R Z5289 u56 56) u120 120)⟩,⟨⟨Z1038,(R Z6562 u28 28),Z1038,Z1038⟩,(R (R (R Z2611 u82 82) u98 98) u118 118),Z4091,(R Z5429 u93 93)⟩,⟨⟨Z1373,(R Z7568 u28 28),Z1373,Z1373⟩,(R u121 Z2963 121),(R Z4783 u76 76),(R (R (R Z5578 u56 56) u93 93) u120 120)⟩,⟨Z1726,Z3326,Z4958,(R Z5785 u117 117)⟩⟩,⟨⟨⟨(R (R (R (R Z572 u4 4) u16 16) u28 28) u44 44),(R Z6356 u82 82),(R (R (R (R Z572 u4 4) u16 16) u28 28) u44 44),(R (R (R (R Z572 u4 4) u16 16) u28 28) u44 44)⟩,(R u108 (R (R Z2292 u76 76) u100 100) 108),Z3737,Z5319⟩,⟨⟨(R (R (R Z1127 u70 70) u82 82) u118 118),Z6672,(R (R (R Z1127 u70 70) u82 82) u118 118),(R (R (R Z1127 u70 70) u82 82) u118 118)⟩,Z2674,Z4307,(R (R Z5470 u56 56) u120 120)⟩,⟨⟨Z1461,(R Z7740 u28 28),Z1461,Z1461⟩,(R u121 Z3046 121),(R (R Z4813 u76 76) u93 93),(R Z5621 u117 117)⟩,⟨Z1894,Z3432,Z5020,(R (R Z5835 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z720 7),(R Z6424 u99 99),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u126 Z2386 126),Z3854,(R (R (R Z5360 u56 56) u100 100) u120 120)⟩,⟨⟨(R u71 Z1171 71),(R (R (R Z6898 u70 70) u74 74) u111 111),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u62 (R u54 Z2790 54) 62),(R Z4575 u117 117),(R (R Z5506 u56 56) u120 120)⟩,⟨Z1557,(R u126 (R u121 Z3151 121) 126),(R Z4849 u76 76),(R (R (R Z5660 u56 56) u100 100) u120 120)⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),Z3519,Z5209,(R (R Z5867 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z6092 u70 70) u111 111),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z2058,Z3611,Z5260⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z6512,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,(R u108 (R u80 Z2499 80) 108),(R Z3999 u76 76),(R (R Z5415 u56 56) u120 120)⟩,⟨⟨(R Z1337 u74 74),(R (R Z7249 u28 28) u98 98),(R Z1337 u74 74),(R Z1337 u74 74)⟩,(R u121 Z2951 121),(R (R Z4737 u76 76) u93 93),(R Z5550 u93 93)⟩,⟨(R u80 Z1635 80),(R Z3261 u111 111),(R (R (R Z4902 u56 56) u76 76) u120 120),(R (R Z5750 u56 56) u120 120)⟩⟩,⟨⟨⟨Z453,Z6252,Z453,Z453⟩,Z2189,Z3691,(R (R Z5300 u56 56) u120 120)⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z6580,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,Z2623,Z4119,Z5433⟩,⟨⟨Z1390,(R Z7591 u28 28),Z1390,Z1390⟩,(R u126 (R u121 Z2998 121) 126),(R Z4788 u76 76),(R (R (R Z5584 u56 56) u93 93) u120 120)⟩,⟨(R Z1738 u2 2),Z3373,(R Z4977 u93 93),(R (R Z5799 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z646 u69 69) u73 73) u79 79) u93 93),(R (R Z6364 u28 28) u82 82),(R (R (R (R Z646 u69 69) u73 73) u79 79) u93 93),(R (R (R (R Z646 u69 69) u73 73) u79 79) u93 93)⟩,Z2310,Z3759,(R Z5327 u93 93)⟩,⟨⟨(R u7 Z1135 7),Z6710,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u84 Z2696 84),Z4335,Z5480⟩,⟨⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z7745 u28 28) u98 98) u111 111),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 Z3056 121),(R (R Z4825 u76 76) u93 93),Z5630⟩,⟨(R (R Z1921 u69 69) u117 117),Z3451,(R (R Z5033 u56 56) u120 120),(R (R Z5844 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),Z6442,(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80)⟩,(R u126 Z2393 126),Z3861,Z5373⟩,⟨⟨(R Z1203 u20 20),(R (R Z6961 u28 28) u70 70),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2837,Z4587,(R Z5510 u93 93)⟩,⟨Z1566,(R u126 Z3199 126),(R Z4862 u76 76),(R (R (R Z5684 u56 56) u100 100) u120 120)⟩,⟨(R u7 Z1986 7),Z3547,(R Z5222 u93 93),(R (R Z5872 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R Z270 u2 2),(R Z6126 u74 74),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u57 Z2086 57),Z3616,Z5271⟩,⟨⟨(R u84 (R u68 Z1013 68) 84),Z6532,(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,(R u57 Z2512 57),(R Z4023 u76 76),(R Z5421 u93 93)⟩,⟨⟨Z1341,(R (R Z7355 u28 28) u99 99),Z1341,Z1341⟩,(R u121 Z2955 121),(R Z4745 u76 76),(R (R (R Z5563 u56 56) u93 93) u120 120)⟩,⟨(R u80 Z1646 80),(R u126 Z3302 126),Z4939,(R (R Z5765 u56 56) u120 120)⟩⟩,⟨⟨⟨Z503,(R Z6268 u99 99),Z503,Z503⟩,(R Z2213 u44 44),Z3710,(R Z5308 u117 117)⟩,⟨⟨Z1077,Z6600,Z1077,Z1077⟩,Z2661,Z4263,Z5438⟩,⟨⟨(R u84 Z1422 84),(R Z7633 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u57 Z3021 57),(R (R (R Z4796 u56 56) u76 76) u120 120),(R Z5597 u100 100)⟩,⟨Z1791,Z3384,Z4989,(R Z5813 u117 117)⟩⟩,⟨⟨⟨Z652,(R Z6382 u82 82),Z652,Z652⟩,(R (R Z2320 u46 46) u61 61),Z3789,(R Z5338 u93 93)⟩,⟨⟨(R u7 Z1146 7),(R (R Z6888 u70 70) u74 74),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u54 Z2723 54),(R Z4383 u93 93),Z5493⟩,⟨⟨(R u126 Z1542 126),(R Z7754 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z3071,(R (R Z4834 u76 76) u117 117),Z5642⟩,⟨Z1925,Z3489,(R (R (R Z5051 u56 56) u117 117) u120 120),(R (R Z5854 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z814 1),(R Z6456 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2406,Z3866,(R (R Z5379 u56 56) u120 120)⟩,⟨⟨(R u84 Z1209 84),(R (R (R Z6993 u28 28) u70 70) u98 98),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R Z2873 u117 117) u120 120),Z4619,(R Z5515 u93 93)⟩,⟨Z1588,(R u126 Z3205 126),(R Z4867 u76 76),(R (R (R Z5695 u56 56) u100 100) u120 120)⟩,⟨(R u7 Z1993 7),Z3566,(R (R Z5231 u93 93) u117 117),(R Z6050 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u79 79),(R Z6162 u74 74),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u79 79),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u79 79)⟩,(R u121 Z2112 121),Z3635,Z5276⟩,⟨⟨(R u84 (R Z1018 u82 82) 84),(R (R Z6542 u28 28) u99 99),(R u84 (R Z1018 u82 82) 84),(R u84 (R Z1018 u82 82) 84)⟩,Z2560,(R Z4067 u93 93),(R Z5425 u93 93)⟩,⟨⟨(R Z1364 u28 28),(R (R Z7522 u28 28) u82 82),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2959 121),(R Z4750 u76 76),(R Z5571 u93 93)⟩,⟨(R u1 Z1672 1),Z3319,(R Z4948 u117 117),(R (R Z5776 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),Z6288,(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79)⟩,(R u108 Z2271 108),Z3719,Z5312⟩,⟨⟨(R u54 Z1089 54),(R Z6646 u99 99),(R u54 Z1089 54),(R u54 Z1089 54)⟩,(R Z2665 u99 99),Z4279,(R (R (R Z5451 u56 56) u100 100) u120 120)⟩,⟨⟨(R u84 Z1431 84),(R Z7692 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u57 Z3032 57),(R Z4800 u76 76),(R (R Z5614 u56 56) u120 120)⟩,⟨Z1830,Z3424,Z5015,Z5823⟩⟩,⟨⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z6406,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,(R u126 Z2377 126),Z3830,(R Z5348 u117 117)⟩,⟨⟨(R u71 Z1163 71),(R (R (R Z6893 u70 70) u74 74) u98 98),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 (R u54 Z2777 54) 62),(R Z4415 u93 93),(R (R Z5500 u56 56) u120 120)⟩,⟨⟨(R Z1547 u93 93),(R (R Z7773 u98 98) u111 111),(R Z1547 u93 93),(R Z1547 u93 93)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z4838 u76 76) u100 100),(R Z5649 u117 117)⟩,⟨(R u54 Z1943 54),Z3501,(R (R Z5205 u56 56) u120 120),(R (R Z5860 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z887 u2 2) u20 20),Z6476,(R (R Z887 u2 2) u20 20),(R (R Z887 u2 2) u20 20)⟩,Z2413,Z3881,Z5395⟩,⟨⟨(R u57 Z1242 57),(R (R Z7000 u28 28) u70 70),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2877 u117 117),Z4667,(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120)⟩,⟨(R (R Z1603 u79 79) u93 93),Z3211,(R Z4881 u76 76),(R (R (R Z5705 u56 56) u100 100) u120 120)⟩,⟨(R u71 Z2007 71),Z3575,(R Z5243 u117 117),(R Z6058 u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14087 ok14087)
