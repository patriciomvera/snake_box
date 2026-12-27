import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s46689 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506545) (lf 155653) (lf 155653)) (node (lf 6375858207) (lf 139649520484396) (lf 6375858207) (lf 6375858207)) (node (lf 5704884293) (lf 6125039685380314759180) (lf 5704884293) (lf 5704884293)) (node (lf 13134604253569890156580) (lf 7674737344151785357360) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1269899) (lf 1026919680415924276) (lf 1269899) (lf 1269899)) (node (lf 2751782949) (lf 8634031101774372962380) (lf 2751782949) (lf 2751782949)) (node (lf 1495239061920055308) (lf 118757188206612) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1144042963649282222)) (node (node (lf 1812111379) (lf 7527046284777389129752) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 855768599447978010) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 6125039693076896153626) (lf 1744981) (lf 1744981)) (lf 3260687)) (node (node (lf 1677910025) (lf 100066027552796) (lf 1677910025) (lf 1677910025)) (node (lf 450601) (lf 7010510420318724866056) (lf 450601) (lf 450601)) (node (lf 53332690034767) (lf 855777391849848868) (lf 53332690034767) (lf 53332690034767)) (lf 3260743))) (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (node (lf 88521156264080) (lf 119858847760436) (lf 88521156264080) (lf 88521156264080)) (node (lf 1026937276495052932) (lf 972868788372684812) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257863) (lf 8191246185913173721150) (lf 15638257863) (lf 15638257863))) (node (node (lf 7526974222789667537028) (lf 1053944576715079738) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 127554691580040) (lf 125358553464916) (lf 127554691580040) (lf 127554691580040)) (node (lf 6375989319) (lf 7674755343157132083220) (lf 6375989319) (lf 6375989319)) (lf 974931)) (node (node (lf 46732801122323) (lf 7527091320773662916632) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318390276241) (lf 999903578733396030) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232641372183) (lf 7453250302382673575962) (lf 52232641372183) (lf 52232641372183)) (lf 3375389)) (node (node (lf 972865490711134356) (lf 126454307012636) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12550758555) (lf 1044939576281907208) (lf 12550758555) (lf 12550758555)) (node (lf 140202833862875) (lf 999907975236206628) (lf 140202833862875) (lf 140202833862875)) (lf 3473749))) (node (node (node (lf 2483200005) (lf 837753102903230488) (lf 2483200005) (lf 2483200005)) (node (lf 29140078370853) (lf 7896161326730020814902) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436383241) (lf 7453367388276404027404) (lf 5436383241) (lf 5436383241)) (node (lf 131957033566376) (lf 1044946177512521798) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 1433745) (lf 14630871130) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 126458467762266) (lf 129205167022243) (lf 129205167022243)) (node (lf 7584096337) (lf 972865490508840982) (lf 7584096337) (lf 7584096337)) (lf 7986798679)) (node (node (lf 99516071190661) (lf 8265105198911463276568) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170899) (lf 5534689829625983565832) (lf 12148170899) (lf 12148170899)) (node (lf 999917878962176150) (lf 118757993512992) (lf 999917878962176150) (lf 999917878962176150)) (lf 3260711)) (node (node (lf 120409073868947) (lf 102265856147496) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523341879) (lf 5903624713299868942348) (lf 8523341879) (lf 8523341879)) (node (lf 193520556818464) (lf 7453340380972290916390) (lf 193520556818464) (lf 193520556818464)) (lf 3277151))) (node (node (node (lf 1630343) (lf 10470088732) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 112162668904506) (lf 96218610196643) (lf 96218610196643)) (node (lf 120410416439491) (lf 7010456383720266088468) (lf 120410416439491) (lf 120410416439491)) (lf 16175128783)) (node (node (lf 3288604689) (lf 16107044875) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292621) (lf 131956831289446) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 7305766419586253045782) (lf 1728595) (lf 1728595)) (lf 3260675)) (node (node (lf 84023517546408279848181766) (lf 139648178307096) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228309015) (lf 6493974564656153624584) (lf 4228309015) (lf 4228309015)) (node (lf 50033349713947) (lf 7674728328156437577760) (lf 50033349713947) (lf 50033349713947)) (lf 3277113)) (node (node (lf 88521223397517) (lf 100067101294636) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 6493929530858903093260) (lf 4765294659) (lf 4765294659)) (node (lf 6913024067) (lf 7305793452179133595690) (lf 6913024067) (lf 6913024067)) (lf 3408231)))) (node (node (node (node (lf 548875) (lf 3473779) (lf 548875) (lf 548875)) (node (lf 6509830175) (lf 9371783757939645825076) (lf 6509830175) (lf 6509830175)) (node (lf 6778560517) (lf 7231844329804901122060) (lf 6778560517) (lf 6778560517)) (node (lf 15571132642) (lf 8191264192615101841456) (lf 15571132642) (lf 15571132642))) (node (node (lf 42334217805837) (lf 12080021515) (lf 42334217805837) (lf 42334217805837)) (node (lf 2751782921) (lf 8412724216084984234060) (lf 2751782921) (lf 2751782921)) (node (lf 114912724033677) (lf 972870987932844052) (lf 114912724033677) (lf 114912724033677)) (lf 202317723467824)) (node (node (lf 12013707411) (lf 8412490000317058220056) (lf 12013707411) (lf 12013707411)) (node (lf 1564847) (lf 118757994176544) (lf 1564847) (lf 1564847)) (node (lf 12544308434414017740820) (lf 7231844337501482516506) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3227925)) (node (node (lf 88520954929301) (lf 8043735265026314502172) (lf 88520954929301) (lf 88520954929301)) (node (lf 335897) (lf 6494019600652427411464) (lf 335897) (lf 335897)) (node (lf 53332690001951) (lf 127554757672996) (lf 53332690001951) (lf 53332690001951)) (lf 3457353))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 125356405981236) (lf 1335331) (lf 1335331)) (node (lf 6912925767) (lf 972870987395973132) (lf 6912925767) (lf 6912925767)) (node (lf 15504007335) (lf 8191291221909447508030) (lf 15504007335) (lf 15504007335))) (node (node (lf 253969) (lf 13691314252) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 131955623329876) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712335) (lf 1044949472692011028) (lf 1712335) (lf 1712335)) (lf 679987)) (node (node (lf 46732801187861) (lf 7822257240352062128152) (lf 46732801187861) (lf 46732801187861)) (node (lf 797232803100295312) (lf 118761215402064) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 103367511432038389123694614) (lf 1044931880908357658) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3490077)) (node (node (lf 1269787) (lf 139648446742556) (lf 1269787) (lf 1269787)) (node (lf 1532085) (lf 8191237149027105013768) (lf 1532085) (lf 1532085)) (node (lf 122610245099727) (lf 122060286967844) (lf 122610245099727) (lf 122610245099727)) (lf 3408215))) (node (node (node (lf 13221568645) (lf 1008889888743620632) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275589) (lf 116560447045686) (lf 55528894275589) (lf 55528894275589)) (node (lf 1663051) (lf 8191246158425383026700) (lf 1663051) (lf 1663051)) (node (lf 199018785882154) (lf 127557845958726) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 1433735) (lf 1144037459715145824) (lf 1433735) (lf 1433735)) (node (lf 8633913990596238000266) (lf 139652607492186) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178595533) (lf 765694402843934742) (lf 132505178595533) (lf 132505178595533)) (lf 2089087)) (node (node (lf 117110136348821) (lf 8265123213309972791320) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824099) (lf 972858892499451912) (lf 12550824099) (lf 12550824099)) (node (lf 123709622509781) (lf 972870988738150432) (lf 123709622509781) (lf 123709622509781)) (lf 3309867)) (node (node (lf 8043618171440365453450) (lf 8486466136592473571368) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140200551866551) (lf 6493920523659648335884) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025179297) (lf 8191246172719034187814) (lf 123710025179297) (lf 123710025179297)) (lf 3408225))) (node (node (node (lf 92919001325701) (lf 1026913083346157608) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005338443943) (lf 9371900854828492554298) (lf 127005338443943) (lf 127005338443943)) (node (lf 8634004080183119200394) (lf 972862191839690772) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 17114685671)) (node (node (lf 10805715085) (lf 6198808653873847435288) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 139654083887216) (lf 1433647) (lf 1433647)) (node (lf 5839151171) (lf 8191210135125922136086) (lf 5839151171) (lf 5839151171)) (lf 3383707)) (node (node (lf 118209782161559) (lf 6641602571436743295004) (lf 118209782161559) (lf 118209782161559)) (node (lf 65425170161703) (lf 7674566185375712411656) (lf 65425170161703) (lf 65425170161703)) (node (lf 1558295504352788506) (lf 972886381901168672) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473723)) (node (node (lf 10805813389) (lf 112161729380396) (lf 10805813389) (lf 10805813389)) (node (lf 13624713411) (lf 972859992279531532) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 1044943976610185258) (lf 15369789635) (lf 15369789635)) (lf 3359083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 8043735278220454035508) (lf 6509830173) (lf 6509830173)) (node (lf 125908377182403) (lf 972865489837752332) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 7305793463174249873470) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787525) (lf 1144013270727770164) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288670217) (lf 126457528238156) (lf 3288670217) (lf 3288670217)) (node (lf 112713499443340) (lf 972881983049285652) (lf 112713499443340) (lf 112713499443340)) (lf 16174948529)) (node (node (lf 14161207443) (lf 6862999526919656341528) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672361) (lf 118758665265194) (lf 62125695672361) (lf 62125695672361)) (node (lf 117112149942421) (lf 972865490777276442) (lf 117112149942421) (lf 117112149942421)) (lf 3277079)) (node (node (lf 119307817394327) (lf 116558702215196) (lf 119307817394327) (lf 119307817394327)) (node (lf 1414164371814629418) (lf 972874285662470152) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364418639) (lf 936845484885409828) (lf 69825364418639) (lf 69825364418639)) (lf 3375437))) (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 6644129827) (lf 9371999930721760002100) (lf 6644129827) (lf 6644129827)) (node (lf 963883583311200390) (lf 972874285930905612) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132506789404901) (lf 972886384317087812) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 385035) (lf 14228185172) (lf 385035) (lf 385035)) (node (lf 90068884532267570048622602) (lf 125358687682646) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972615) (lf 5903651740395191353366) (lf 14966972615) (lf 14966972615)) (lf 1728691)) (node (node (lf 86321931657363) (lf 8855355973274968883224) (lf 86321931657363) (lf 86321931657363)) (node (lf 1080961228892078224) (lf 5903588682303826657288) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122610110881991) (lf 7674728324857902694426) (lf 122610110881991) (lf 122610110881991)) (lf 3277089)) (node (node (lf 50031738740763) (lf 8264916056523206393896) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482909) (lf 7674755336560062316552) (lf 1482909) (lf 1482909)) (node (lf 1008928926708973774) (lf 1044928583178731558) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3359067))) (node (node (node (lf 882786900221427845) (lf 1143997877564981272) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1368103) (lf 123157516910646) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 127557845483532) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 127557845991498) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 15435874311) (lf 1187857) (lf 1187857)) (node (lf 26941055131661) (lf 131956428636256) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178579089) (lf 7453232285785140805654) (lf 132505178579089) (lf 132505178579089)) (lf 210015244501054)) (node (node (lf 7822230220957885309074) (lf 8855446045267516456984) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3557187621) (lf 7231799291609604079624) (lf 3557187621) (lf 3557187621)) (node (lf 123159866687700) (lf 7231979448788838760480) (lf 123159866687700) (lf 123159866687700)) (lf 3522861)) (node (node (lf 18143888236557) (lf 125355600674856) (lf 18143888236557) (lf 18143888236557)) (node (lf 139650796044462) (lf 7453151215494289850380) (lf 139650796044462) (lf 139650796044462)) (node (lf 123709958062240) (lf 972874287944171562) (lf 123709958062240) (lf 123709958062240)) (lf 3539297))) (node (node (node (lf 756683911430455428) (lf 963864887586111532) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005875364007) (lf 125356808634426) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 6272613642368306118676) (lf 1679437) (lf 1679437)) (lf 17114685615)) (node (node (lf 11879456905) (lf 8412417942723020161048) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 792710508083281932) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 7674728322658879438870) (lf 14295916739) (lf 14295916739)) (lf 3260681)) (node (node (lf 7896026202252887867526) (lf 94568469331996) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 747672307484622856) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 972891879459389472) (lf 120410684874907) (lf 120410684874907)) (lf 3350935)) (node (node (lf 2214846487) (lf 119858310889516) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 6493947545257412608012) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 127557845729322) (lf 15504007331) (lf 15504007331)) (lf 3506539)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 88521223381137) (lf 8412679166894570913844) (lf 88521223381137) (lf 88521223381137)) (node (lf 125908377182341) (lf 118756651335692) (lf 125908377182341) (lf 125908377182341)) (node (lf 1612353544697462822) (lf 8191237178713918963774) (lf 1612353544697462822) (lf 1612353544697462822))) (node (node (lf 112710479093893) (lf 12214951990) (lf 112710479093893) (lf 112710479093893)) (node (lf 128104984289417) (lf 117661971955796) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465223) (lf 972885281584218132) (lf 5436465223) (lf 5436465223)) (lf 958563)) (node (node (lf 1220629) (lf 8412526029114077249560) (lf 1220629) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 936845487368699952) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 972894631594852500) (lf 118757590859802) (lf 972894631594852500) (lf 972894631594852500)) (lf 3244315)) (node (node (lf 119307280490633) (lf 8634085118581622439964) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819325099) (lf 7305766411889671651336) (lf 12819325099) (lf 12819325099)) (node (lf 105785658228184424395685918) (lf 118760006991908) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3178833))) (node (node (node (lf 4630585349) (lf 774702708119928856) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 8412553067204515938358) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489704943750) (lf 7674701295563557027852) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957033582820) (lf 1044949475913236548) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 647215) (lf 14362402902) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 9372026971011221946454) (lf 102815948431523) (lf 102815948431523)) (node (lf 6510223439) (lf 972862191973908502) (lf 6510223439) (lf 6510223439)) (lf 958517)) (node (node (lf 117110136283283) (lf 8412670144302153367576) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 7231754255613330292744) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631447) (lf 972888580521803802) (lf 122609976631447) (lf 122609976631447)) (lf 3309861)) (node (node (lf 85232590957989897410068490) (lf 98967321215016) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341815) (lf 127557845450760) (lf 4228341815) (lf 4228341815)) (node (lf 1144036915530088654) (lf 972874287675736102) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3490139))) (node (node (node (lf 581639) (lf 954848891969896476) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 9371981917422762115126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509478091) (lf 972859992816402452) (lf 129206509478091) (lf 129206509478091)) (node (lf 17114734827) (lf 127558248759390) (lf 17114734827) (lf 17114734827))) (node (node (lf 5435957261) (lf 15704580202) (lf 5435957261) (lf 5435957261)) (node (lf 1351106279510458380) (lf 128658162139236) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1080978823360118928) (lf 972870988067061782) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3187075)) (node (node (lf 1237015) (lf 125354526933016) (lf 1237015) (lf 1237015)) (node (lf 12148170901) (lf 5903651732698609958920) (lf 12148170901) (lf 12148170901)) (node (lf 123159866687640) (lf 8191210140623480274976) (lf 123159866687640) (lf 123159866687640)) (lf 3391797)) (node (node (lf 1279039888305635340) (lf 139649252048936) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 516129) (lf 1044916486805815308) (lf 516129) (lf 516129)) (node (lf 1859683) (lf 7453340383171314171946) (lf 1859683) (lf 1859683)) (lf 3457381))) (node (node (node (lf 221195) (lf 918833289358835764) (lf 221195) (lf 221195)) (node (lf 8486322024707362447494) (lf 128655343566906) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 44535388872717) (lf 7305631310497920057364) (lf 44535388872717) (lf 44535388872717)) (lf 1144046262452797614)) (node (node (lf 14027202705) (lf 6346436649659320827928) (lf 14027202705) (lf 14027202705)) (node (lf 11879702695) (lf 765694407877148694) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 972888580253368342) (lf 14430134419) (lf 14430134419)) (lf 3244301)) (node (node (lf 18143619768341) (lf 8412526031313100505116) (lf 18143619768341) (lf 18143619768341)) (node (lf 104465886920854) (lf 891787497707962376) (lf 104465886920854) (lf 104465886920854)) (node (lf 120410617757850) (lf 792724797103849508) (lf 120410617757850) (lf 120410617757850)) (lf 3522881)) (node (node (lf 4228112411) (lf 8634112148975479734316) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 7453178237092054122508) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1044939578966261808) (lf 1876069) (lf 1876069)) (lf 3408241))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 100067638165556) (lf 1318945) (lf 1318945)) (node (lf 6778626117) (lf 6272613637970259607564) (lf 6778626117) (lf 6778626117)) (node (lf 1603345245796859940) (lf 972886382974910512) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 1400971) (lf 1053941278180196404) (lf 1400971) (lf 1400971)) (node (lf 22542605918217) (lf 116561923440716) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082885) (lf 972868788909555732) (lf 114912724082885) (lf 114912724082885)) (lf 1974385)) (node (node (lf 1812127763) (lf 7822194189957278826520) (lf 1812127763) (lf 1812127763)) (node (lf 1433771) (lf 891797396467007514) (lf 1433771) (lf 1433771)) (node (lf 46734814781461) (lf 6272613645666841002010) (lf 46734814781461) (lf 46734814781461)) (lf 3293455)) (node (node (lf 2214797333) (lf 7822257242551085383708) (lf 2214797333) (lf 2214797333)) (node (lf 450585) (lf 7305658325498614562824) (lf 450585) (lf 450585)) (node (lf 69825498701915) (lf 882798990016725028) (lf 69825498701915) (lf 69825498701915)) (lf 3342663))) (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 123156108116120) (lf 9371927873127721943092) (lf 123156108116120) (lf 123156108116120)) (node (lf 8412670172895966150788) (lf 7010528436916257636364) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 1044943977952362558) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046280383705464964) (lf 12483354682) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1044931881915957384) (lf 8634112170965712289876) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14027448523) (lf 972888580119150612) (lf 14027448523) (lf 14027448523)) (lf 974899)) (node (node (lf 29139004497941) (lf 7822239225953552613400) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030833321) (lf 936857581996605510) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104422856248672326) (lf 972870988335497242) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3391773)) (node (node (lf 972861642219094152) (lf 128653330300956) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911276699) (lf 7453367386077380771848) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025162959) (lf 118760812396580) (lf 123710025162959) (lf 123710025162959)) (lf 3490133))) (node (node (node (lf 4630814725) (lf 954846692946640920) (lf 4630814725) (lf 4630814725)) (node (lf 55528357437477) (lf 8265096208204882935862) (lf 55528357437477) (lf 55528357437477)) (node (lf 180325276237892) (lf 972885281047347212) (lf 180325276237892) (lf 180325276237892)) (node (lf 1925227) (lf 972891882009526342) (lf 1925227) (lf 1925227))) (node (node (lf 1695889) (lf 1144034161180262490) (lf 1695889) (lf 1695889)) (node (lf 6862972516324592599178) (lf 128657491050586) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510223377) (lf 8191075027137100775446) (lf 6510223377) (lf 6510223377)) (lf 7986798647)) (node (node (lf 117108257235077) (lf 8412679151501408124952) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550856883) (lf 5682263782215928414216) (lf 12550856883) (lf 12550856883)) (node (lf 972895731106496662) (lf 127554086535200) (lf 972895731106496662) (lf 972895731106496662)) (lf 3309863)) (node (node (lf 837755303000948874) (lf 9371783751342576058408) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 69823216705591) (lf 666609713080860684) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457250336) (lf 7674701309857208188966) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3318163))) (node (node (node (lf 1122313) (lf 10469212171) (lf 1122313) (lf 1122313)) (node (lf 100616656707747) (lf 8265096210403906191418) (lf 100616656707747) (lf 100616656707747)) (node (lf 129207314800843) (lf 7231817312605183361044) (lf 129207314800843) (lf 129207314800843)) (lf 16175128751)) (node (node (lf 5436088337) (lf 16107266160) (lf 5436088337) (lf 5436088337)) (node (lf 11611234445) (lf 139653412798566) (lf 11611234445) (lf 11611234445)) (node (lf 5839167571) (lf 7453340372176197894166) (lf 5839167571) (lf 5839167571)) (lf 3293443)) (node (node (lf 84023517546408279781031942) (lf 6346436651858344083484) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691307031) (lf 7010483398720960593928) (lf 3691307031) (lf 3691307031)) (node (lf 1558297154224275530) (lf 972885282389524512) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3359035)) (node (node (lf 10537361557) (lf 9371765739143089799212) (lf 10537361557) (lf 10537361557)) (node (lf 5033730115) (lf 7231799293808627335180) (lf 5033730115) (lf 5033730115)) (node (lf 6913024035) (lf 7674728333653995716650) (lf 6913024035) (lf 6913024035)) (lf 3424615)))) (node (node (node (node (lf 286739) (lf 3506547) (lf 286739) (lf 286739)) (node (lf 2214830105) (lf 8412634130898297126964) (lf 2214830105) (lf 2214830105)) (node (lf 55531042086981) (lf 7305631306099873546252) (lf 55531042086981) (lf 55531042086981)) (node (lf 127558718603460) (lf 972891880533131312) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 80999653353768227677749252) (lf 12080734260) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288670245) (lf 8634085144969901506636) (lf 3288670245) (lf 3288670245)) (node (lf 114362968260804) (lf 972874286467776532) (lf 114362968260804) (lf 114362968260804)) (lf 202317723467824)) (node (node (lf 14161191059) (lf 8855211858086892765208) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 127554087198752) (lf 1450033) (lf 1450033)) (node (lf 1531287650685190164) (lf 7305631313796454940698) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3162391)) (node (node (lf 84122774184073) (lf 8265096193911231774748) (lf 84122774184073) (lf 84122774184073)) (node (lf 1405152774043533336) (lf 7231916385199915925512) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 69825364451415) (lf 855780690384781348) (lf 69825364451415) (lf 69825364451415)) (lf 3490121))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 9371972909123995729972) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 1044928581433901068) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 1044949475510583358) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385041) (lf 13691347020) (lf 385041) (lf 385041)) (node (lf 58827831894059) (lf 139652204838996) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893198023) (lf 999917874464931860) (lf 13893198023) (lf 13893198023)) (lf 13651122103079349665842)) (node (node (lf 46732801122309) (lf 102264782405656) (lf 46732801122309) (lf 46732801122309)) (node (lf 1080961229026328744) (lf 127558247948382) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122610110882003) (lf 7231979445490303877146) (lf 122610110882003) (lf 122610110882003)) (lf 3522845)) (node (node (lf 32437673631771) (lf 7527046293573482151976) (lf 32437673631771) (lf 32437673631771)) (node (lf 1532077) (lf 1044942874816839688) (lf 1532077) (lf 1532077)) (node (lf 140202699612375) (lf 15571025956) (lf 140202699612375) (lf 140202699612375)) (lf 3424599))) (node (node (node (lf 10000375941) (lf 1026904287253135384) (lf 10000375941) (lf 10000375941)) (node (lf 88253503491431971867082756) (lf 9371900852629469298742) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 58829979623499) (lf 1044946173620207628) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630361895557480490) (lf 1044957172628963398) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695879) (lf 15301640199) (lf 1695879) (lf 1695879)) (node (lf 8633913991695749628042) (lf 125359358771296) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353743) (lf 792716001010810902) (lf 132506252353743) (lf 132506252353743)) (lf 210015244697694)) (node (node (lf 117110136283269) (lf 119856968712216) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824083) (lf 5682272789415183171592) (lf 12550824083) (lf 12550824083)) (node (lf 119311441764505) (lf 972874287273082912) (lf 119311441764505) (lf 119311441764505)) (lf 3391789)) (node (node (lf 981886983751221386) (lf 117659019165736) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140200551833775) (lf 7010429357724455305228) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025113761) (lf 999917875672891430) (lf 123710025113761) (lf 123710025113761)) (lf 3440993))) (node (node (node (lf 92919001391241) (lf 11275395112) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875314855) (lf 117660227125306) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634058124478226456714) (lf 8191048004439824875540) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 15772475599)) (node (node (lf 11879456909) (lf 6641530511643681980440) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 936823497136144392) (lf 3288719403) (lf 3288719403)) (node (lf 5839151123) (lf 1044939577221431318) (lf 5839151123) (lf 5839151123)) (lf 3178761)) (node (node (lf 118209782145171) (lf 7527046286976412385308) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841255) (lf 972865489569316872) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066955) (lf 8191246169420499304480) (lf 122610245066955) (lf 122610245066955)) (lf 3506491)) (node (node (lf 10537312397) (lf 8412670155297269645356) (lf 10537312397) (lf 10537312397)) (node (lf 14161584323) (lf 693631310845132812) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 972888581595545642) (lf 15369789603) (lf 15369789603)) (lf 3391851)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 6509830169) (lf 8412670159695316156468) (lf 6509830169) (lf 6509830169)) (node (lf 125908377247941) (lf 1044923083875680268) (lf 125908377247941) (lf 125908377247941)) (node (lf 1612353544697692230) (lf 7453367415764194721854) (lf 1612353544697692230) (lf 1612353544697692230))) (node (node (lf 95118293082253) (lf 12214255623) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318121824393) (lf 128656551526476) (lf 97318121824393) (lf 97318121824393)) (node (lf 114362968211596) (lf 8191210134026410508308) (lf 114362968211596) (lf 114362968211596)) (lf 132506789224625)) (node (node (lf 12013756563) (lf 7822230218754297856024) (lf 12013756563) (lf 12013756563)) (node (lf 7583703085) (lf 999892583617118250) (lf 7583703085) (lf 7583703085)) (node (lf 119311307415701) (lf 765696601867190298) (lf 119311307415701) (lf 119311307415701)) (lf 3293463)) (node (node (lf 119307280507017) (lf 117658213859356) (lf 119307280507017) (lf 119307280507017)) (node (lf 1414164371814629402) (lf 8191147077034557440008) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364418591) (lf 118759067353124) (lf 69825364418591) (lf 69825364418591)) (lf 3391821))) (node (node (node (lf 872488965) (lf 702645113813434392) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 131953475846196) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 1044931879968833548) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608659625) (lf 1044943978355015748) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 385031) (lf 14227767307) (lf 385031) (lf 385031)) (node (lf 90068884532267569981440010) (lf 126458199326806) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695943) (lf 6493947550754970746902) (lf 1695943) (lf 1695943)) (lf 15168323762)) (node (node (lf 99516071190675) (lf 112160387203096) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 630578717038575624) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 1044942876024799258) (lf 122610110881943) (lf 122610110881943)) (lf 3178789)) (node (node (lf 50031738707987) (lf 8412490009113151242280) (lf 50031738707987) (lf 50031738707987)) (node (lf 1417373) (lf 972891877848776712) (lf 1417373) (lf 1417373)) (node (lf 1144037465621479638) (lf 7010555472807673069606) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3391835))) (node (node (node (lf 73735) (lf 774704907143184412) (lf 73735) (lf 73735)) (node (lf 56628540153895) (lf 125356540198966) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 5682272796012252938260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207851638955) (lf 999917878491463760) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1140957193) (lf 15436144742) (lf 1140957193) (lf 1140957193)) (node (lf 24741897609229) (lf 9372026976508780085344) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353681) (lf 8191102048734865047574) (lf 132506252353681) (lf 132506252353681)) (lf 17114587327)) (node (node (lf 7822230218758660702340) (lf 123155503644696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557187605) (lf 972859992011096072) (lf 3557187605) (lf 3557187605)) (node (lf 1008925627905638552) (lf 7305766425083811184672) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3178801)) (node (node (lf 15944730714125) (lf 126455112319016) (lf 15944730714125) (lf 15944730714125)) (node (lf 139650796011694) (lf 7674512144379207122956) (lf 139650796011694) (lf 139650796011694)) (node (lf 123709957996704) (lf 8191147095726255112234) (lf 123709957996704) (lf 123709957996704)) (lf 3375461))) (node (node (node (lf 756688309476966532) (lf 1080958477897957420) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 6715398561535624495238) (lf 9371972912422530613306) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388921925) (lf 6493974571253223391252) (lf 44535388921925) (lf 44535388921925)) (lf 17114652879)) (node (node (lf 14026940553) (lf 8855139800492854706200) (lf 14026940553) (lf 14026940553)) (node (lf 4228243499) (lf 891789699885613068) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 7674737329858134196246) (lf 14295916691) (lf 14295916691)) (lf 3293449)) (node (node (lf 963870386017198214) (lf 7527082315773431414812) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 104465887019174) (lf 765686706262540296) (lf 104465887019174) (lf 104465887019174)) (node (lf 122060489244874) (lf 8191291205416773091360) (lf 122060489244874) (lf 122060489244874)) (lf 3375425)) (node (node (lf 4228128799) (lf 8634085127377715462188) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 7010456379322219577356) (lf 15235342531) (lf 15235342531)) (node (lf 15772442819) (lf 7231979457584931782704) (lf 15772442819) (lf 15772442819)) (lf 3539307)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 123705863938201) (lf 8634040095779488186420) (lf 123705863938201) (lf 123705863938201)) (node (lf 1026937276964839618) (lf 127552744357900) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15638257891) (lf 1044942878440718398) (lf 15638257891) (lf 15638257891))) (node (node (lf 112711552835717) (lf 1144014370239397942) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768366002312) (lf 8265123246295321624660) (lf 96768366002312) (lf 96768366002312)) (node (lf 6376005711) (lf 1044942875622146068) (lf 6376005711) (lf 6376005711)) (lf 958547)) (node (node (lf 15944596496403) (lf 98966247473176) (lf 15944596496403) (lf 15944596496403)) (node (lf 97318524526761) (lf 118759067918384) (lf 97318524526761) (lf 97318524526761)) (node (lf 117112082825364) (lf 7010510430214329516058) (lf 117112082825364) (lf 117112082825364)) (lf 3277083)) (node (node (lf 119307817394313) (lf 123155772080156) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819325083) (lf 7674701293364533772296) (lf 12819325083) (lf 12819325083)) (node (lf 105785658223678075989245982) (lf 127556100014116) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3375445))) (node (node (node (lf 1409392645) (lf 810731504870522904) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 8486340043499488362550) (lf 15235113123) (lf 15235113123)) (node (lf 5436399685) (lf 972881982512414732) (lf 5436399685) (lf 5436399685)) (node (lf 1080992019110461608) (lf 999917877686157380) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 81605370723245044590002182) (lf 14362435670) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204227498147) (lf 139652339056726) (lf 129204227498147) (lf 129204227498147)) (node (lf 6510223437) (lf 8191048005539336503318) (lf 6510223437) (lf 6510223437)) (lf 8523800679)) (node (node (lf 86321931657349) (lf 116558433779736) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282405043) (lf 7453115184498247565320) (lf 12282405043) (lf 12282405043)) (node (lf 118211661586583) (lf 972891879056736282) (lf 118211661586583) (lf 118211661586583)) (lf 3162407)) (node (node (lf 102814874558611) (lf 6863008542915004121128) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341807) (lf 1044957168468213768) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 1044931881713664038) (lf 1843297) (lf 1843297)) (lf 3162463))) (node (node (node (lf 1122439) (lf 954848892238331932) (lf 1122439) (lf 1122439)) (node (lf 88859811120682653817520134) (lf 128655075131446) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410282221763) (lf 693635708891643924) (lf 120410282221763) (lf 120410282221763)) (lf 16175161551)) (node (node (lf 2214731785) (lf 15704612970) (lf 2214731785) (lf 2214731785)) (node (lf 1351104630041640972) (lf 131956697071716) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8855446076609906966672) (lf 1044928582104989718) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3195139)) (node (node (lf 47832447000599) (lf 126454038577176) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148162708) (lf 6493947543058389352456) (lf 12148162708) (lf 12148162708)) (node (lf 123159866671256) (lf 1044939577892519968) (lf 123159866671256) (lf 123159866671256)) (lf 3424565)) (node (node (lf 1279038238836817932) (lf 8412526040109193527340) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4228259873) (lf 5682272791614206427148) (lf 4228259873) (lf 4228259873)) (node (lf 6913040483) (lf 7674701312056231444522) (lf 6913040483) (lf 6913040483)) (lf 3506533))) (node (node (node (lf 352267) (lf 954862086109429812) (lf 352267) (lf 352267)) (node (lf 8486322024707295297670) (lf 131953878499386) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495239061920104516) (lf 7453205263087864905748) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1080992568866095278)) (node (node (lf 7674638256168252833928) (lf 8264898033328603856920) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819243183) (lf 909809595953266710) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 999917874599149590) (lf 14698569923) (lf 14698569923)) (lf 3162383)) (node (node (lf 1677910037) (lf 8633886960198017777692) (lf 1677910037) (lf 1677910037)) (node (lf 855784546461073558) (lf 118756382900232) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 999919527894007962) (lf 855775192826560548) (lf 999919527894007962) (lf 999919527894007962)) (lf 3547567)) (node (node (lf 6375596059) (lf 126455380754476) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 7674539165976971395084) (lf 1613893) (lf 1613893)) (node (lf 55531981545509) (lf 7305793455477668479024) (lf 55531981545509) (lf 55531981545509)) (lf 3441009))))) (node (node (node (node (node (lf 155659) (lf 3391859) (lf 155659) (lf 155659)) (node (lf 18144022470681) (lf 7822257255745224917044) (lf 18144022470681) (lf 18144022470681)) (node (lf 6778691653) (lf 6493974566855176880140) (lf 6778691653) (lf 6778691653)) (node (lf 128108474425541) (lf 8191246178216592326704) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1663115) (lf 12080021511) (lf 1663115) (lf 1663115)) (node (lf 3288670247) (lf 117661435084876) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082829) (lf 7305676346494193844244) (lf 114912724082829) (lf 114912724082829)) (lf 24696987728)) (node (node (lf 10134659219) (lf 7895981166252251250712) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 792721503199559712) (lf 12819226791) (lf 12819226791)) (node (lf 1531287650685304900) (lf 6493974574551758274586) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3326223)) (node (node (lf 1677893641) (lf 102265050841116) (lf 1677893641) (lf 1677893641)) (node (lf 434217) (lf 972868788104249352) (lf 434217) (lf 434217)) (node (lf 53332690034719) (lf 891806189405683748) (lf 53332690034719) (lf 53332690034719)) (lf 3408201))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 123156108116112) (lf 8412724202890844700724) (lf 123156108116112) (lf 123156108116112)) (node (lf 1026937276964839556) (lf 7305676342096147333132) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 128108608413863) (lf 972888582937722942) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046286980976582794) (lf 12483387450) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 127555161366664) (lf 126458065109076) (lf 127555161366664) (lf 127555161366664)) (node (lf 14027448519) (lf 972891878654083092) (lf 14027448519) (lf 14027448519)) (lf 811091)) (node (node (lf 46731190542357) (lf 100065759117336) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030833297) (lf 999907976779907142) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104422856248672278) (lf 972874286870429722) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3440925)) (node (node (lf 972865490711134344) (lf 131951865233436) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015911211163) (lf 7674728314962298044424) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862871) (lf 118761215098916) (lf 140202833862871) (lf 140202833862871)) (lf 3539285))) (node (node (node (lf 9463472261) (lf 954846693215076376) (lf 9463472261) (lf 9463472261)) (node (lf 55528894308389) (lf 8486457137089800208438) (lf 55528894308389) (lf 55528894308389)) (node (lf 180324605132808) (lf 1044942875085275148) (lf 180324605132808) (lf 180324605132808)) (node (lf 199018786078794) (lf 1044949476047454278) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 1433739) (lf 15033491552) (lf 1433739) (lf 1433739)) (node (lf 8633859947400709554314) (lf 131956025983066) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 101553901350691461298487312) (lf 1044923084546768918) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 7986667575)) (node (node (lf 117110136316053) (lf 117657945423896) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388643) (lf 5903624711100845686792) (lf 12282388643) (lf 12282388643)) (node (lf 999917878962077846) (lf 7010510433512864399392) (lf 999917878962077846) (lf 999917878962077846)) (lf 3162411)) (node (node (lf 981870491076804746) (lf 112161460944936) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 96114251522628260181950494) (lf 6124985642184786214924) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 193520556703776) (lf 1044939578295173158) (lf 193520556703776) (lf 193520556703776)) (lf 3342687))) (node (node (node (lf 79790579942186610048679940) (lf 10470121500) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127004935774371) (lf 8412670162993851039802) (lf 127004935774371) (lf 127004935774371)) (node (lf 129207314768067) (lf 7305604288900155785236) (lf 129207314768067) (lf 129207314768067)) (lf 17114734799)) (node (node (lf 5436219409) (lf 17046757502) (lf 5436219409) (lf 5436219409)) (node (lf 11879686285) (lf 131957099724906) (lf 11879686285) (lf 11879686285)) (node (lf 6107603027) (lf 7674701301061115166742) (lf 6107603027) (lf 6107603027)) (lf 3318163)) (node (node (lf 100615582834835) (lf 8264898035527627112476) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307680295) (lf 7231844327605877866504) (lf 34638307680295) (lf 34638307680295)) (node (lf 1558297154224275482) (lf 1044942876427452448) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391803)) (node (node (lf 10537361549) (lf 102266124582956) (lf 10537361549) (lf 10537361549)) (node (lf 5033746499) (lf 7453160222693544607756) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 972885283060613162) (lf 15504023779) (lf 15504023779)) (lf 3457383)))) (node (node (node (node (lf 548883) (lf 3539315) (lf 548883) (lf 548883)) (node (lf 53328528777241) (lf 8855355988668131672116) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289283) (lf 7453205258689818394636) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369781444) (lf 999917876343980080) (lf 15369781444) (lf 15369781444))) (node (node (lf 81000833945388945089052676) (lf 1144013270459334708) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26940786647049) (lf 123158993305676) (lf 26940786647049) (lf 26940786647049)) (node (lf 936861435992506508) (lf 7231979442191768993812) (lf 936861435992506508) (lf 936861435992506508)) (lf 16175145169)) (node (node (lf 10403111059) (lf 94568200896536) (lf 10403111059) (lf 10403111059)) (node (lf 7583703087) (lf 114357061681188) (lf 7583703087) (lf 7583703087)) (node (lf 119311307530437) (lf 7453205266386399789082) (lf 119311307530437) (lf 119311307530437)) (lf 3211543)) (node (node (lf 119307280507029) (lf 8412670146501176623132) (lf 119307280507029) (lf 119307280507029)) (node (lf 1531963) (lf 7305703361494888349704) (lf 1531963) (lf 1531963)) (node (lf 52232909938719) (lf 882802288551657508) (lf 52232909938719) (lf 52232909938719)) (lf 3195211))) (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (node (lf 2885984291) (lf 126455917625396) (lf 2885984291) (lf 2885984291)) (node (lf 118211393151171) (lf 7010555458514021908492) (lf 118211393151171) (lf 118211393151171)) (node (lf 15503777959) (lf 999917877283504190) (lf 15503777959) (lf 15503777959))) (node (node (lf 647185) (lf 981901276328181844) (lf 647185) (lf 647185)) (node (lf 90067113590792198824411146) (lf 119861129461846) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 127557845549076) (lf 14966972619) (lf 14966972619)) (lf 1859795)) (node (node (lf 83417800140907063963435012) (lf 9371783742546483036184) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961229026328720) (lf 5460866824533992112136) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441748167) (lf 972881983451938842) (lf 119311441748167) (lf 119311441748167)) (lf 3211553)) (node (node (lf 32437539397651) (lf 7822194198753371848744) (lf 32437539397651) (lf 32437539397651)) (node (lf 1532061) (lf 972886380290555912) (lf 1532061) (lf 1532061)) (node (lf 140202699612367) (lf 127558247759908) (lf 140202699612367) (lf 140202699612367)) (lf 3473751))) (node (node (node (lf 13221601413) (lf 10201653272) (lf 13221601413) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 117659958689846) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979639883) (lf 972891878117212172) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772442827) (lf 972891882277961802) (lf 15772442827) (lf 15772442827))) (node (node (lf 1695919) (lf 15301927012) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 126458870415456) (lf 1417261) (lf 1417261)) (node (lf 132506252353741) (lf 855766396733521942) (lf 132506252353741) (lf 132506252353741)) (lf 210015244697662)) (node (node (lf 6641530511650192507012) (lf 9371927857734559154200) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 6863008549520194945170) (lf 5903633718300100444168) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709622509721) (lf 8191147090228696973344) (lf 123709622509721) (lf 123709622509721)) (lf 3440941)) (node (node (lf 1286173) (lf 119858042454056) (lf 1286173) (lf 1286173)) (node (lf 105015844192430) (lf 7231790286609372577804) (lf 105015844192430) (lf 105015844192430)) (node (lf 123709622460577) (lf 7010555475006696325162) (lf 123709622460577) (lf 123709622460577)) (lf 3490145))) (node (node (node (lf 6198790635083801870468) (lf 11274616843) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059360931) (lf 119859250413626) (lf 100617059360931) (lf 100617059360931)) (node (lf 8634058123378647646346) (lf 720657306655916052) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 15772475567)) (node (node (lf 14026940557) (lf 6715317487938654404632) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 666609718516678668) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 7305793441184017317910) (lf 14430150867) (lf 14430150867)) (lf 3211529)) (node (node (lf 819738705199775878) (lf 7822194192156302082076) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642841239) (lf 8191075019440519381000) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 972888580924456992) (lf 122610245066907) (lf 122610245066907)) (lf 3522875)) (node (node (lf 720662262378037388) (lf 116559775957036) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 6125012663782550487052) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 972891880130478122) (lf 15772475619) (lf 15772475619)) (lf 3441003)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 6509830161) (lf 116560312827956) (lf 6509830161) (lf 6509830161)) (node (lf 117111747289221) (lf 855760899175383052) (lf 117111747289221) (lf 117111747289221)) (node (lf 1612353544697692198) (lf 7674728344649111994430) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 112710479126669) (lf 12214919222) (lf 112710479126669) (lf 112710479126669)) (node (lf 128104984289447) (lf 131955086458956) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695823) (lf 7453367392674450538516) (lf 1695823) (lf 1695823)) (lf 132506722107568)) (node (node (lf 14161240211) (lf 8043591147639215128600) (lf 14161240211) (lf 14161240211)) (node (lf 7583703081) (lf 855780694075883568) (lf 7583703081) (lf 7583703081)) (node (lf 118761551708356) (lf 792718200034066458) (lf 118761551708356) (lf 118761551708356)) (lf 3326231)) (node (node (lf 88520954912905) (lf 119857237147676) (lf 88520954912905) (lf 88520954912905)) (node (lf 1414162721943142426) (lf 1044931879700398088) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105784551419033653416149022) (lf 127555160375332) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3457357))) (node (node (node (lf 1409359877) (lf 702645114081869848) (lf 1409359877) (lf 1409359877)) (node (lf 12013854883) (lf 139650057355316) (lf 12013854883) (lf 12013854883)) (node (lf 1035945575395639430) (lf 7231979437793722482700) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404841) (lf 972888583340376132) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 385055) (lf 14228217940) (lf 385055) (lf 385055)) (node (lf 96218878664867) (lf 128657222615126) (lf 96218878664867) (lf 96218878664867)) (node (lf 1827023) (lf 7010456384819777716246) (lf 1827023) (lf 1827023)) (lf 958565)) (node (node (lf 117108257235091) (lf 8043735262827291246616) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421747) (lf 6272523563778688778248) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 972886381498515482) (lf 119311441649815) (lf 119311441649815)) (lf 3195173)) (node (node (lf 85231410240267290920763402) (lf 8633850937998068514856) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 102266662387868) (lf 1044949471886704648) (lf 102266662387868) (lf 102266662387868)) (node (lf 1144037465621479630) (lf 7305703377987562766374) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3440987))) (node (node (node (lf 188423) (lf 810733703893778460) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 9371972910223507357750) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813212455107) (lf 5903633724897170210836) (lf 113813212455107) (lf 113813212455107)) (node (lf 129207784521898) (lf 127557846040656) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 2214731789) (lf 15435874315) (lf 2214731789) (lf 2214731789)) (node (lf 26941055082509) (lf 139653010145376) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898670284) (lf 6494019608349008805910) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 17114579134)) (node (node (lf 7822230220957683957892) (lf 9371954879332323426328) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557072917) (lf 8191029983444245594120) (lf 3557072917) (lf 3557072917)) (node (lf 1008925627905638552) (lf 7674701306558673305632) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3211569)) (node (node (lf 18143888187405) (lf 128654135607336) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019321196298414) (lf 972858892767887372) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1013431976446263456) (lf 1044931881982099498) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3391845))) (node (node (node (lf 756688309946753158) (lf 11543830572) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8486285992611741450374) (lf 126456320278586) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388921869) (lf 7010483405318030360596) (lf 44535388921869) (lf 44535388921869)) (lf 17114652847)) (node (node (lf 11879587985) (lf 85772107743256) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 936825696159399948) (lf 4228243495) (lf 4228243495)) (node (lf 14698602707) (lf 8191246163922941165590) (lf 14698602707) (lf 14698602707)) (lf 3178765)) (node (node (lf 963870385950048390) (lf 8043591149838238384156) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 104465887019158) (lf 792708304429416456) (lf 104465887019158) (lf 104465887019158)) (node (lf 122060489244826) (lf 999917875270238240) (lf 122060489244826) (lf 122060489244826)) (lf 3408193)) (node (node (lf 6375612447) (lf 123156845821996) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 7231817308207136849932) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 972881984928333872) (lf 15772442787) (lf 15772442787)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 123705863938193) (lf 117659824472116) (lf 123705863938193) (lf 123705863938193)) (node (lf 954875284410613892) (lf 7305658327697637818380) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608643271) (lf 7674737351848366751806) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112711552966797) (lf 981886982677020730) (lf 112711552966797) (lf 112711552966797)) (node (lf 127555161366694) (lf 119860995244116) (lf 127555161366694) (lf 127555161366694)) (node (lf 5302214727) (lf 972886381095862292) (lf 5302214727) (lf 5302214727)) (lf 958515)) (node (node (lf 29139004465171) (lf 9371756720948718764056) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030849709) (lf 127555160940592) (lf 132503030849709) (lf 132503030849709)) (node (lf 118761551593620) (lf 972868789312208922) (lf 118761551593620) (lf 118761551593620)) (lf 3293467)) (node (node (lf 720660063086346376) (lf 9371954881531346681884) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550824107) (lf 972881982243979272) (lf 12550824107) (lf 12550824107)) (node (lf 123710025195735) (lf 127556502716452) (lf 123710025195735) (lf 123710025195735)) (lf 3391829))) (node (node (node (lf 2483134469) (lf 810731505138958360) (lf 2483134469) (lf 2483134469)) (node (lf 1017911383730471075) (lf 102266795671606) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 4765294601) (lf 8191210129628363997196) (lf 4765294601) (lf 4765294601)) (node (lf 128108541542568) (lf 127557845942340) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1187979) (lf 1144031962157006934) (lf 1187979) (lf 1187979)) (node (lf 129205167038635) (lf 123159932829786) (lf 129205167038635) (lf 129205167038635)) (node (lf 7583965261) (lf 7010483406417541988374) (lf 7583965261) (lf 7583965261)) (lf 8523800663)) (node (node (lf 99516339658901) (lf 9371900836136794882072) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550840499) (lf 7674476113383164837896) (lf 12550840499) (lf 12550840499)) (node (lf 122609976533143) (lf 999917874867585050) (lf 122609976533143) (lf 122609976533143)) (lf 3211559)) (node (node (lf 120407060603027) (lf 100066832859176) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228341791) (lf 5534689831825006821388) (lf 4228341791) (lf 4228341791)) (node (lf 53332689952801) (lf 7231979452087373643814) (lf 53332689952801) (lf 53332689952801)) (lf 3211615))) (node (node (node (lf 1237127) (lf 1053928084040663068) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952419553286) (lf 131953610063926) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206375243971) (lf 6125012668180596998164) (lf 129206375243971) (lf 129206375243971)) (lf 16175161519)) (node (node (lf 3288473609) (lf 16107044871) (lf 3288473609) (lf 3288473609)) (node (lf 1351106279510409228) (lf 139653278580836) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1080987069898670224) (lf 972874286601994262) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3227907)) (node (node (lf 84022336846697872777953286) (lf 128653061865496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 972862191034384392) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 7305793446681575456800) (lf 1794139) (lf 1794139)) (lf 3522869)) (node (node (lf 1279039888305586188) (lf 98967589650476) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 401441) (lf 675616912335618060) (lf 401441) (lf 401441)) (node (lf 7181475939) (lf 972881984525680682) (lf 7181475939) (lf 7181475939)) (lf 3539301))) (node (node (node (lf 614411) (lf 954862086377865268) (lf 614411) (lf 614411)) (node (lf 1384489) (lf 9372026955618059157562) (lf 1384489) (lf 1384489)) (node (lf 1495239061920104460) (lf 7674566191972782178324) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1144046262452601006)) (node (node (lf 1204243) (lf 92369177608216) (lf 1204243) (lf 1204243)) (node (lf 1450159) (lf 936831193717538838) (lf 1450159) (lf 1450159)) (node (lf 14698569875) (lf 127557845565462) (lf 14698569875) (lf 14698569875)) (lf 3211535)) (node (node (lf 18143619768329) (lf 98966515908636) (lf 18143619768329) (lf 18143619768329)) (node (lf 450613) (lf 127552475922440) (lf 450613) (lf 450613)) (node (lf 1826911) (lf 891803990382395428) (lf 1826911) (lf 1826911)) (lf 3162439)) (node (node (lf 4228112407) (lf 128654404042796) (lf 4228112407) (lf 4228112407)) (node (lf 5704818755) (lf 972862191302819852) (lf 5704818755) (lf 5704818755)) (node (lf 1603345245797105732) (lf 7674728336952530599984) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3457393))))) (node (node (node (node (node (lf 286731) (lf 3424627) (lf 286731) (lf 286731)) (node (lf 2214846493) (lf 102266661453876) (lf 2214846493) (lf 2214846493)) (node (lf 5704818693) (lf 7010483400919983849484) (lf 5704818693) (lf 5704818693)) (node (lf 127558718603460) (lf 972888581998198832) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1155085) (lf 12080701492) (lf 1155085) (lf 1155085)) (node (lf 26940786663433) (lf 119860458373196) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713566560397) (lf 7674611227969055965204) (lf 112713566560397) (lf 112713566560397)) (lf 24696987696)) (node (node (lf 10403094675) (lf 8264916047727113371672) (lf 10403094675) (lf 10403094675)) (node (lf 1433767) (lf 855771897982861344) (lf 1433767) (lf 1433767)) (node (lf 1531287650685304852) (lf 7010483408616565243930) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3195157)) (node (node (lf 2214797321) (lf 112160655638556) (lf 2214797321) (lf 2214797321)) (node (lf 434201) (lf 1044926382142177288) (lf 434201) (lf 434201)) (node (lf 69825498701911) (lf 118758664650788) (lf 69825498701911) (lf 69825498701911)) (lf 3424585))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 123156108083344) (lf 123157382692916) (lf 123156108083344) (lf 123156108083344)) (node (lf 1630279) (lf 7453250294686092181516) (lf 1630279) (lf 1630279)) (node (lf 15504007367) (lf 972891881472655422) (lf 15504007367) (lf 15504007367))) (node (node (lf 7527046286980775231620) (lf 1144016569262653498) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1400875) (lf 128657088397396) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 8191291198819703324692) (lf 14966989007) (lf 14966989007)) (lf 811059)) (node (node (lf 46732801155093) (lf 9371765728147973521432) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030800529) (lf 936859781019861066) (lf 132503030800529) (lf 132503030800529)) (node (lf 12618104419007622332438) (lf 8191147086930162090010) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3473693)) (node (node (lf 972865490711117960) (lf 9372026939125384740892) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 855786745484361882) (lf 972885280778911752) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202833862863) (lf 999913472794427428) (lf 140202833862863) (lf 140202833862863)) (lf 3359063))) (node (node (node (lf 10000343173) (lf 981868290979348504) (lf 10000343173) (lf 10000343173)) (node (lf 55528894341157) (lf 8634031089679745056822) (lf 55528894341157) (lf 55528894341157)) (node (lf 180325276221448) (lf 972886380558991372) (lf 180325276221448) (lf 180325276221448)) (node (lf 199018786078762) (lf 999917877820375110) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 1695883) (lf 15033524320) (lf 1695883) (lf 1695883)) (node (lf 8633913991695816810634) (lf 9372026973210245202010) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 123709085573325) (lf 747680004066017302) (lf 123709085573325) (lf 123709085573325)) (lf 3113076)) (node (node (lf 117108525670533) (lf 9371909843336049639448) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388627) (lf 7010429355525432049672) (lf 12282388627) (lf 12282388627)) (node (lf 999917328870719638) (lf 972868789714862112) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195179)) (node (node (lf 981886983818403978) (lf 116559507521576) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 105015911309487) (lf 6272559594774731063308) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025179345) (lf 7674728331454972461094) (lf 123710025179345) (lf 123710025179345)) (lf 3375457))) (node (node (node (lf 92918464454789) (lf 774711504212951080) (lf 92918464454789) (lf 92918464454789)) (node (lf 100617059377319) (lf 116560715481146) (lf 100617059377319) (lf 100617059377319)) (node (lf 8043708269824413548682) (lf 7453178241490100633620) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17114734767)) (node (node (lf 9731940489) (lf 17046790270) (lf 9731940489) (lf 9731940489)) (node (lf 96768634470540) (lf 139653681234026) (lf 96768634470540) (lf 96768634470540)) (node (lf 6107619411) (lf 972881983183503382) (lf 6107619411) (lf 6107619411)) (lf 3482023)) (node (node (lf 118207768879251) (lf 92369446043676) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638307581975) (lf 7305631303900850290696) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224209946) (lf 7674737335355692335136) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3440955)) (node (node (lf 88521223348365) (lf 9371783753541599313964) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277955) (lf 7674521151578461880332) (lf 13356277955) (lf 13356277955)) (node (lf 15772459235) (lf 972886382572257322) (lf 15772459235) (lf 15772459235)) (lf 3506535)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 2214830097) (lf 112162266251316) (lf 2214830097) (lf 2214830097)) (node (lf 125907840311491) (lf 7674566187574735667212) (lf 125907840311491) (lf 125907840311491)) (node (lf 15571132612) (lf 127557845778480) (lf 15571132612) (lf 15571132612))) (node (node (lf 81000834017446539126980612) (lf 1144013269854748683) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2751766537) (lf 125358016593996) (lf 2751766537) (lf 2751766537)) (node (lf 114362968260748) (lf 7674701299961603538964) (lf 114362968260748) (lf 114362968260748)) (lf 16175145137)) (node (node (lf 12013723795) (lf 9371720692151699734552) (lf 12013723795) (lf 12013723795)) (node (lf 3288703017) (lf 855777395541000234) (lf 3288703017) (lf 3288703017)) (node (lf 119311307530389) (lf 7674566195271317061658) (lf 119311307530389) (lf 119311307530389)) (lf 3227927)) (node (node (lf 88520954929289) (lf 8855392004271011168284) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576050203) (lf 7674638242969750470664) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451407) (lf 891809487940616228) (lf 69825364451407) (lf 69825364451407)) (lf 3342667))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 128654940913716) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 7305703363693911605260) (lf 127008023044291) (lf 127008023044291)) (node (lf 1044962122311188646) (lf 127557845893182) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 253963) (lf 14227767303) (lf 253963) (lf 253963)) (node (lf 90068884478223274941366282) (lf 123159664394326) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695947) (lf 1044957169273520148) (lf 1695947) (lf 1695947)) (lf 1859763)) (node (node (lf 83418980840616371656237060) (lf 8265060162915189489688) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1080961229026295952) (lf 5682227753418909384712) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311441748119) (lf 8191210137324945391642) (lf 119311441748119) (lf 119311441748119)) (lf 3244321)) (node (node (lf 50031738724379) (lf 8043555127638289121320) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482925) (lf 1044943974328483848) (lf 1482925) (lf 1482925)) (node (lf 140202699579599) (lf 7453250308979743342630) (lf 140202699579599) (lf 140202699579599)) (lf 3490135))) (node (node (node (lf 13221666949) (lf 10201686040) (lf 13221666949) (lf 13221666949)) (node (lf 88255274414891845003001860) (lf 119858981978166) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 58829979607107) (lf 999917873928060940) (lf 58829979607107) (lf 58829979607107)) (node (lf 15772442795) (lf 1044949476315889738) (lf 15772442795) (lf 15772442795))) (node (node (lf 927837190414745734) (lf 15301959780) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 26941055131685) (lf 128657893703776) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085556881) (lf 118757322424342) (lf 123709085556881) (lf 123709085556881)) (lf 1720444884563509310)) (node (node (lf 7822122132367603810436) (lf 8412724187497681911832) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482805) (lf 7010438362724686807048) (lf 1482805) (lf 1482805)) (node (lf 123709622493337) (lf 1044931881311010848) (lf 123709622493337) (lf 123709622493337)) (lf 3457325)) (node (node (lf 18143888236565) (lf 123156577386536) (lf 18143888236565) (lf 18143888236565)) (node (lf 139650796044470) (lf 7305577262904345001996) (lf 139650796044470) (lf 139650796044470)) (node (lf 123709958062288) (lf 7305703380186586021930) (lf 123709958062288) (lf 123709958062288)) (lf 3514795))) (node (node (node (lf 684626317392527492) (lf 11275427880) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005875298467) (lf 123157785346106) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478159274122) (lf 6125039689778361270292) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 17114685647)) (node (node (lf 10805715081) (lf 6862891440528599253016) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 720652914045222924) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 7453367393773962166294) (lf 14698586323) (lf 14698586323)) (lf 3227913)) (node (node (lf 963853893275631750) (lf 8412490002516081475612) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 100617327796375) (lf 1044923083607244808) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 1044946174962384928) (lf 122610245001371) (lf 122610245001371)) (lf 3277119)) (node (node (lf 2214846491) (lf 117659287601196) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 6272586616372495335436) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 999917875941326890) (lf 15504007363) (lf 15504007363)) (lf 3457387)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 87046200935750735069642768) (lf 9371900851529957670964) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840311429) (lf 891789696731217932) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400238163494748198) (lf 972885284402790462) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 112711552868493) (lf 12214255627) (lf 112711552868493) (lf 112711552868493)) (node (lf 128104447402121) (lf 139651667968076) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465227) (lf 7674728321559367811092) (lf 5436465227) (lf 5436465227)) (lf 974965)) (node (node (lf 7748434236364146507923) (lf 8264952076524132401176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583703057) (lf 909823889604427824) (lf 7583703057) (lf 7583703057)) (node (lf 118761551708308) (lf 855768595756777498) (lf 118761551708308) (lf 118761551708308)) (lf 3195163)) (node (node (lf 119307817394325) (lf 8412724189696705167388) (lf 119307817394325) (lf 119307817394325)) (node (lf 12819325107) (lf 7231979435594699227144) (lf 12819325107) (lf 12819325107)) (node (lf 105785658228184424664121374) (lf 882809985133166628) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3490125))) (node (node (node (lf 2483101701) (lf 756688302966505483) (lf 2483101701) (lf 2483101701)) (node (lf 15235080355) (lf 7822257256844736544822) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575865442438) (lf 7305766414088694906892) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132506789388457) (lf 972891881875308612) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 647199) (lf 981902375571374166) (lf 647199) (lf 647199)) (node (lf 129204361732267) (lf 131955757547606) (lf 129204361732267) (lf 129204361732267)) (node (lf 1712209) (lf 7674539171474529533974) (lf 1712209) (lf 1712209)) (lf 958549)) (node (node (lf 117108525670547) (lf 8265096191712208519192) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 6493884492663606050824) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631495) (lf 1044943975536443418) (lf 122609976631495) (lf 122609976631495)) (lf 3227941)) (node (node (lf 85232590831888008332066826) (lf 94569274638376) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 999917873659625480) (lf 1564735) (lf 1564735)) (node (lf 1144037465621446862) (lf 7453277330577507614758) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3473755))) (node (node (node (lf 319495) (lf 810733704162213916) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 126456051843126) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 7010438369321756573716) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175161575) (lf 1044957173300052048) (lf 16175161575) (lf 16175161575))) (node (node (lf 3288473613) (lf 15436177510) (lf 3288473613) (lf 3288473613)) (node (lf 1351106279510458404) (lf 126459138850916) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1008921229322190992) (lf 7453250300183650320406) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162371)) (node (node (lf 7822230220957885309060) (lf 8486529178191163850776) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11363716796102272647188) (lf 1044917586049024008) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119311374647448) (lf 972881983854592032) (lf 119311374647448) (lf 119311374647448)) (lf 3309873)) (node (node (lf 1279039888305635348) (lf 131952670539816) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 516145) (lf 8191020978444014092300) (lf 516145) (lf 516145)) (node (lf 123709555343520) (lf 7231979454286396899370) (lf 123709555343520) (lf 123709555343520)) (lf 3424613))) (node (node (node (lf 106507) (lf 11543863340) (lf 106507) (lf 106507)) (node (lf 8486322021408760414342) (lf 9371981919621785370682) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 42336231399437) (lf 7231844334202947633172) (lf 42336231399437) (lf 42336231399437)) (lf 1144046262452797646)) (node (node (lf 14027071633) (lf 9371648634557661675544) (lf 14027071633) (lf 14027071633)) (node (lf 11879702699) (lf 999876090942701580) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 7674755344256643710998) (lf 14430134467) (lf 14430134467)) (lf 3195149)) (node (node (lf 1253401) (lf 8264952078723155656732) (lf 1253401) (lf 1253401)) (node (lf 100617260679318) (lf 882780298319003656) (lf 100617260679318) (lf 100617260679318)) (node (lf 122060489179290) (lf 127557845647392) (lf 122060489179290) (lf 122060489179290)) (lf 3473729)) (node (node (lf 2080595991) (lf 125355869110316) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 7305604284502109274124) (lf 15235375299) (lf 15235375299)) (node (lf 8634112179769926238370) (lf 8191210149419573297200) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (node (lf 123705863905425) (lf 8412697181293080428596) (lf 123705863905425) (lf 123705863905425)) (node (lf 1026932878448541828) (lf 7453232280287582666764) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108608643239) (lf 972886383914434622) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 6346382602072256233604) (lf 1008908580441292858) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1044931881915957384) (lf 123159530176596) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6375989323) (lf 1044943975133790228) (lf 6375989323) (lf 6375989323)) (lf 974947)) (node (node (lf 46731190509587) (lf 6863008534118911098904) (lf 46731190509587) (lf 46731190509587)) (node (lf 132503030849705) (lf 118760007442494) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 6494019610548032061466) (lf 1761367) (lf 1761367)) (lf 3326235)) (node (node (lf 7969714099905612644488) (lf 125354795368476) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550824091) (lf 8191210127429340741640) (lf 12550824091) (lf 12550824091)) (node (lf 123710025195727) (lf 118760543928356) (lf 123710025195727) (lf 123710025195727)) (lf 3424597))) (node (node (node (lf 4630618117) (lf 819738704393715736) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275619) (lf 112162400469046) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436399625) (lf 1044939576550342668) (lf 5436399625) (lf 5436399625)) (node (lf 131957033582760) (lf 1044957172494745668) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1187975) (lf 14630838362) (lf 1187975) (lf 1187975)) (node (lf 129204361715875) (lf 125358956118106) (lf 129204361715875) (lf 129204361715875)) (node (lf 62128917192781) (lf 7231844335302459260950) (lf 62128917192781) (lf 62128917192781)) (lf 8523800631)) (node (node (lf 117108525703317) (lf 8043744270026546003992) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170915) (lf 972854494452875272) (lf 12148170915) (lf 12148170915)) (node (lf 999917878962176198) (lf 127557845598234) (lf 999917878962176198) (lf 999917878962176198)) (lf 3227943)) (node (node (lf 120409073885339) (lf 9371765736944066543656) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341883) (lf 5682263784414951669772) (lf 8523341883) (lf 8523341883)) (node (lf 193520556818512) (lf 7305766428382346068006) (lf 193520556818512) (lf 193520556818512)) (lf 3244383))) (node (node (node (lf 1368199) (lf 10469212167) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 139650191573046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314784459) (lf 6272586620770541846548) (lf 129207314784459) (lf 129207314784459)) (lf 17114734823)) (node (node (lf 5435957257) (lf 16107233392) (lf 5435957257) (lf 5435957257)) (node (lf 11879686315) (lf 128658296356966) (lf 11879686315) (lf 11879686315)) (node (lf 1080987069898653840) (lf 7231979443291280621590) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3252619)) (node (node (lf 84023517438318590189256710) (lf 131951596797976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228309031) (lf 720650709586149384) (lf 4228309031) (lf 4228309031)) (node (lf 52232909840411) (lf 7453367399271520305184) (lf 52232909840411) (lf 52232909840411)) (lf 3211577)) (node (node (lf 88521223397525) (lf 6863008545114027376684) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926021586976) (lf 6272568601973985820684) (lf 175926021586976) (lf 175926021586976)) (node (lf 7181492323) (lf 1044939578563608618) (lf 7181492323) (lf 7181492323)) (lf 3359079))) (node (node (node (lf 1155211) (lf 981883684142137396) (lf 1155211) (lf 1155211)) (node (lf 26940786663461) (lf 139650460008506) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495237412451287052) (lf 972865490374623252) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1144046262184165550)) (node (node (lf 1543675923) (lf 6715389545532692463640) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 720660610626617370) (lf 11745452199) (lf 11745452199)) (node (lf 8043744303020015894674) (lf 720660605190799386) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3244303)) (node (node (lf 2214797335) (lf 9371756723147742019612) (lf 2214797335) (lf 2214797335)) (node (lf 3691421737) (lf 6494001586253917896712) (lf 3691421737) (lf 3691421737)) (node (lf 53332690034775) (lf 127554489204772) (lf 53332690034775) (lf 53332690034775)) (lf 3211591)) (node (node (lf 6375596055) (lf 131952938975276) (lf 6375596055) (lf 6375596055)) (node (lf 6778560579) (lf 720652908609404940) (lf 6778560579) (lf 6778560579)) (node (lf 1603345245797105700) (lf 972885283463266352) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p46689 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18421b443180c210c275ac3ef1d693f4e02487ba9ccf017c7334fd1808a039c79e4fcf86123db279ac05d03123cd27e6c5f3005d1d3e3ff874e9f9703a41104c7b80ba063c0b64c0d981a07440e78bd0981b30340e98c7a80df01740c780ef00dd3f262e684dc9f8f1724111443980c210e27e2c5b50b6e3f0e27a85789f8303dc26c4fbf86c63cca668c35f06c233423c7c7710f1d1d0e254848e8dc7004437187429f7b02047d64fbb8056005c210407180b601c27dcc107005d3ede0b281168e8f1d1c1594e8381063a0a7dac0491d211c0618186808ac3158474240bb8e0202ea7d9c4a5019d3ec62738e8a9f5b03e47acc4a7019d1c3e7ac808e8dff0a6403846fb80a602ec02986fb0dfe204c40786eb0e1e01947d6815c9f5f17242a14fad84fa0d741394fab80f63d8a3bfc7170efd3d067a080ba9e370bc478d4fa981f23e9a3c6c8150f193e9e04182f7019d11ae042846a9f4b0c940674f4381763d0c0af446f810a11ba7d1c05f05f2033a7cfc1f900f23e7a7d0c4a70b713e7e08183671ec53e76061832e9f3700cc0474f279e4e02ea382c70501753e66029817d02bd3e5e37d80ba9e3f3c7c12c48059036201435549bb877e26ea7cac693065d3e4e0298283006e01927c8c17d01b60a1c1768f3380a63d243e1874304ae002c0018f329e93014c37987131e913d067a0825c8edf1fd43b74f37802202ec79b86da8e931f0c3a44f8f85fa1a027c6c05d0a6605ba3c1c7710f053d667ac80ba8dfb1bf405d4f8b81d60ca27c4c6ef0df10ab61c782ac9f0f139c2bf85649f0b0bec1e84f8380f60ab27c0c8290ecb206c3b24f7f860a0f42371c7c30dc53df617c82729ef720a43d9c81b0f651c0e38180ba9ef31ebc3e7882e8f3b206c3ce4f7784ce0dca3b9c26b06e51d8e3b987629eeb1af42c386ce9ee70ce41e183929e2b03a478a4f7189ca3a127b7c9f10b1627ba7b6c4a9019d3dae25a85b49ed3011c0394f5581ce3d523a3c0bb1e6e1d1a3a2c8130e893d9e2e385428e7f203c39f4f658e5e1bbe40786ee9ec7015405d8f4302c53d8641387629ebf03dc2e682268def205437b4f199e320c62742c6ab0d8e3a144014f5d8d9e20963638e8510491ba63e986e9104a1b3a7a6ce710fa53cb63558f2d0fa50abe03d8057045e3d34157873d1eb720543a34f419e821cfa7acc6fb10261bd27abc0d705aa0c627aac07f008a027a7a9c6ff01753d462da853e8dcb1b9418c4f4f895a16e27a6c22f04b13d2e1f2852108553b060c08f168dbf011c76046d980aa0374148818101761bec37f86d90dbe1bac3878f4980ca00040ae4f47810a128c06747578eae02ea7a2c80f0e1d3d0e3878f41901e1bfa3abc7011d7e0572372c6e50ead3c5603f81e71e291c2e409870a9e5f015401b80db02fa3c5e03280bb1e2e1baa38dc7f50e351cee797873a9e7f07dc0ae4f3d80b601ba79dc8130e7501b602d806c8e2f205438b477d90261df279cc0bb0e2e3cde40a86fc9e4f3c9c38141c78102071a79ac10502d91c4638887f50e813cce0ae80651e631c2c797c8130dd51c1e40a87069e5b209c4014f1d81063c72759c0851d653cae1168f2986aa01041254f2784ae3c9637287429e470c141bb4f2190521fae40d87ea9e3f1d0c05d86e50e053c7618082c6839702040e54f1b845e095a0e5c10d03953c6605d87531e2f204c37d4f158096027a039c05b00e53c4e41687fd8d0e1b9e37387fc9e2315f42e94f0f80923a52786c4b709153c2e04081ca9e1312c42e74f07846a08dc3594f0582d20dda781c09509253c0604a83fb09253bfe0d781d68eb3206c3ac4efd88be123a77dc0f704493be63608ef78852148a77ac3d1019a16da779c345005d3ba636385c31dd220623b9c6e90ee53bc62e086b709c61f2c3cf85069ddf1afc3674eed8b7e3bae3ce8ee990361f22773c4ed0a963b9609f8516900f201c3554ee38e4a1e7e408879e9dc31ee43e7876a9dbf1e6c3d8c8270f613b7607a83289db7148c3cd87a7904e1e9a76cced70d651d6e408875a9daf00a401585f69dab08ec18182c49da70c041614ed185fe0b12767c41309153b3622f848a89bf1b2c3428825104e1fda26ac4d50186137a765c6b709c61412764c0170056107274dc3ef1d353b1e04284ab07de11ba762c1891d8704140a64ec180b603bc0ca806e8f031e0475fc7f50e213af630e86b29d77031c065802e9d731ad43018eb78d8e1f5c408881c9d6b018425584309d6712b42374eb193fe0eac53d4eaf81de063c1104ead8d2a0bf4755c4b5019d3aa608584fe9d4f1ab42a04ea593de0eac53547bb81de016c0cd806e8f33065c2ad44c5893613142cc879910261eea751c0bf04493a862e58e9f894e137274ec0f506593a6e04284ab08cd3a3e04283e91d1d3a662528e9780c20f9c2194e9580b603cc0384e938b96129c2da4e9180b603cc0374e8f8906128c2334e8d894a10c2745c44b1d13158c743c6c70f623a1641388169d070c0c1634e8184660b0a73fc44b0c911f5640d87d49cfb0b5c73dc6c70e9e1ffc40f4e798d6239de13583769ceb112c2b44e738c5a399a738c827104939be08a81c49cdb13c4279802e9cd70c4c3454e6986720ee41c84e6784660bfc13d4e658afe398e27385629cc312ec72d4e5f86260b5a72ec4bd09822a3272dc4290885) (q (ReplayFast.packedGroup 6 0x43861f78432884b17f43eb87ec8837106c00d8424a1bf2034373868aa1bb03b405150db809a121c1f4841ca1b31abc30650d78b06170286ac4ef0a2d434e22f904ca1a31e743ea85fd0d4a1412867c4ef0a3543363c987c8a197205c3e28648a19305a42a350c7867642da28cc4ed0a31431640687e50c95430e3568608a18313b428b50bf86760d6a85ec45f0af142ee209860ca17313342eb50b782d20dd285ac57d0ae942ce28390b18f462072857c79f0ecd42b622f8572a1571ca440e50a98f9216fa853c1690a961502852c1bf0ae9428e2f5802ea1431cac0ed509f89ca1ed43cf8506a13b0c041e8509b8d3e17f284cc1470a35425e2f585e9005d425625b85bea12713bc2b94fa5863a3e92848c21d0ba5423e3338665019e0874846c4d30ba5422e33380ce843b0874067508986260b62843c3090cf5421609481daa1070fec24550818fca203283fc4bd08f941f67b08720a0f718dc83cc5e70c1141de40b83371ec20e526e0c7950f6d338e10881d899a3338c66883631b8141d625384d3019d41ce257867aa0e313942b4506f8f2a1c9a836c07f01d2033a835c61520d31f7c4015067809a02821e2c38f078933a6235846f07d2124a65dccbb03ee33a265dccbb196a07fc6974cbb83fa07e41008cbaa02703dc8094ce983f607e4674506581ee3d62831c0550a42203c3c08162a0c30114050505f85fa1a4482ec4a90cf5338e6688ce2a0b716a482cc4f50ae5415e08681c2a0ab15b4737505386c20572828c329065a1a3c150472d81161cb410b504f82260cf40e1502d81e20124816504d89ea16742b9504b82da05d429981a6a093041c0ef81c2a08f070c0e381150ae5411606684d89e4f01e402b82f503f23c9a7e6c5f51f99410e31386b2a0830bec196503f8b4a173a81ec0f5044140ee1f983f10d6540e61d8814e8e8f01ec179838f0e8d40de1b380ff1e361c440ae50359f221072819c4a5086540c62768514a05f3ab42e7502d853201c2815c22b1f261cec12b5029896610ca7cac0f91f29409e7f88392a04b0bec1e650238b4a1b52810c01500e1407e2f38606a03b0eb41e8501b85fa0ca280cc35f1e35405e02e80cea02b176c30050138b960892808c38f03f206d2807c67f0cfa40362f68654a01703c479e50098cb6033a803c10502e9401602e8fce8e5b1bdc39650039f221082800c0171e793ffe7f883909fd312d47f44ffd87ce10c27fdc36d0d653aae1848eaa8e13179c32a412d811604b438486f89ff30d8c79f8ff78e2209727f2c04b1fc93d967b282169feb12c42184fe98da63fa27f9c3370721023623c808c80233afc0084ff19ec2205a7f7c3e70a6210c27f6c02d083d3fae29081629fd30c2433f4fe786ba0f327f2c1eb013d3f8e36985b89fc30c241e64fdf820a05b27eec7790d8d3f6e0f4809e9fb33adc3004fd79e361c4479f4fd58f5e20227e5c0e700e13e7e1c683cc9f370f9c20f4f9981da12240514f97830a01927c8c3ed07d61aca7a5c0651e623cfa7a0c8250d953cbe0778195008e01b278fc81d104f1f342df482388f620863cb881c903f079c7e546fb80be1bea387c0770e1d206e02b8f1e9033015c7a04815808e3cf2409c1f11e5d0ab603d82ac90230bd47cf480f893e3d2a37fc0610dfd201e0f88f988fff07c47c847f580ee3e6a157c2f1055d019602980648c031ad430041b580f206d212bc05704ad023e03b808e836f01e40db41b980f206e2045c0770115114603e845088570164215425b80ae096a12fc05704bd096602b825884bb015c12e416380aa058a0afc05502bd058602a816082bb01540ae408d80ee02323f7c4bf08f50d5e35c83568a171adc28545098d6e1422283c6b70a0d0ace03d82b288a701f422945058d6e1412158c07b0561180e35a86028bfb1ad42fe45ff8d6a17fa3f4c811100d1f8e40887e28f5720443d5478790221e1a3ebc8110fad1f3e40d88188f27206c3c9474b90361d2a391c81b0e451b7640786dc8e6f203c39b4709901e1c223bdc8131f2d1b5e40986d68ef31dec3bc476d8ef61db23aec77b0eb91d463bd87508e571dec39547cd8f9e1f323dcc7cf0f711ebe3e787ae8f471f3c3d147978f9e1e5a3c5c7cf0f151ca63e787288fcb1ffc3f747df8ffe1f923cac7ff0f291e263ff87888fb31ffc3ec46e1904e1b823e2c8270fd11f0e41387de8ee31dc43e247398f861ce23e0c7f50f811d863fa87608e631fd439846db902a1b6a39ac8150e691b1e41186c6903b2084363481990321b1a40bc8170d8d203640f86c69017207436346ab901a1aaa404c80b0d55200e40486aa8dc3200c35540118dc2004236ec6dd00211b6e36d80108daf1b5c0084f1b80ae3c6a79fc10300aa3cfa7bec05f1ef93b560418ed49da3020c7684ed381063b4a746c0611d193a8607b8ea088cf021423340a780fe029a051c07f014539ce02f8e7284e7017c1394469810a11a2236c08508d909ee02f827a84ef017c13b427580be09d213cc05f04f10b2e04182ca8587020c16142c581060b12163c083058d3a060418e808593020c164443380c210ca0b6c05d02d905ce02e817282eb01740ba407580b601d2050c07f0141027e03f809e814b01fc052417180ba05c20b7c05d02dd39be0408e6e838b02040e241c38102070a0e4c081039110d60308434886f) (ReplayFast.packedGroup 6 0x2fdc68581d318152fde0ea81cf17ed44c635486a30a452d16385815c968707dc89843bb87760e42598c875110e091c4664b2f965e2d1459681d116852cbe5978b3103a62d62597c1d5039e2cba907c2470c053a8e2718ef8977710fc5dd413d834a068c09e8ea2a41b35f41468db4a41708446b452058196018402e85b7240a16d2904c06100ba13b42a1520780b62eda902c4f50a852d060bf8b40a4072d340bd8b44a403053c1d8815298ab061c0c2818118a947fe12f871102c543de1bc837706860f426e4d0f70f8d33d6030805f00ba33d41b18dc890ab1b3c413c827105d20ce42a8832a3fb017c02e83c906860dea8fdc05f00ba0cec1bb51f98bca18ba7eac6c11faa3be28fbcf3102c13efe0c08fbea3eb1ab4358823ca3e70b2c1d582c4a3e314540a951ef809201ca8f6cebb086547ae06180c10da61a028f4c48723cf0fa423351e58202074c0db51e38ada3c2a8f0c3ad013d477e2af81b8a3bb07dc0818162a3b703a40f0809ea3b313dc8ebc3f70d6547560c4816ea3a7013c20f505b88ae416a8e8c389070e26e28e7c4190c1947360f18156a39702742475189895e19341fb846898c316948118549214231848c485cf1e6a0db4276853f0a2a47268218e98a38f13d4351869f0aea15cc0d48449072645dc32251c5835211242bb498d901a24e63f2864492331dac3dc856490f71f943db485984de0dca421cce9091d20ee41d884311e2049c4c64843824604a449c483b923225e40928a12906720cc42181291075215643d8855024e216243dc125024621ea8e1c05d02de008c06748ff80be09d401280ce91db23fc04488eca38302248d051bf89da1aca8dec405237717742fe51b982d246de27a857321c2151a8dac4030bf9434620290d08a071a942818600a367117c24851b18bb617f423d91af8f2e1f6a8d6c089235720343ca8480a3531774212c4250c89469e2c18562904320843f751a58bbe19128d1c095091d46860ee8ee30a11467e2a790d4a33b0134053500d810a020c806519b8fae1fea6bdc3611af5466636185df1d09465e1fd8490a32b1adc19c83c31ffd464e25e8684a323176c35a8e8497cf0214040857697c746445f3847317c5464623a847719e1463e1f28f36a31b12fc78f518ba21a17028c4c4ed0b4a15028c3ce710d992026404917f8f461412629c5070f462022601cc031a0e0e3c62950a18a9243026eccc6d03a22f0a61fcc3f05a6366a6c5d0a10d8d314e03f808118a6341a616c2d3059e30b260acc1505a2362a6d7c08500fe13342474c718bba17fa62fc085010216842bb4c038106317c60181d103a631c2601cc5f00fe020c5e381cf1805344e03f8083010206bc0448d1317e20b3c5f7487d8896158a42dc4e50a0d21160428081196120f642d887d107a04a4422487d824a048c43e485b906a215c093885a99af0aa42258dd919ae0d9c6d74d158bba0aa4225864a9a2701fc041808117d6344c1688d14996313bc2bc4c53a2fe0d9c6298cb103aa2f6a8c2c4ed0a96145a8c1c6f1230300cc032517d8afa1b528abd17d22ae22940118175018a0f348c088988c37186c359518190ca0ce4042808123021db41c981af1f8623028c0c831230623040d79180a307021404084f522c615ec473857d1ddd46060408b010d8d45f68be88a4a2ff01fc0408d0118ba07545f6517d877222628bdc80d22f31b9c34251778fca1da28bac7fd101945ce4068d038fb217f262fc07f010602045f78d0303aa317a8b8c7e50c8d45be1548d0291370ee41df889aa2db1794359516b855245a68408646a2cf209436651658a9a31828b1c085010213d42d5857a9a0f01fc0408bf39a0e2fca8a4cc9103a630ea683d14918ea074c6034bf397e6341a8b0c76d0725457e0d79026a2bb1374247515b9a5a355c0e88c3aa2b302140408fc2a2af0ec48aac89906fa222a5fdc1d5039e2fea8a9c08500fe123a8a8c0c7017a13728a7c6e71019453627290b2a29742c42824c618b4a17425f9cc6103aa2fca8a4c1cf03a22f2a8a3c1d3182122762c1889ca28b0bfc1198274a287013405151418d3e1a94291513f82d213b428a913d8a82150c2588e96a2771f3c41491269fff0aa47ff423b847208ec35951398f661f242e0513780f60bac38150dda1ba0ecc05051358b9216da899c0f909b544c60818f42a25f35440e88d2aa25b439c237512b850608ac1255129874a070a893c6bb0d99449607a80cea24712cc21b51218d26129426c511f8056441c736814e972b447c5ca82891b75447e1428291170d44762028eb8a23713dc1f986b2a2230174888511989ea429288bc5dd0c01445623a84731799444e3cf87ec9ef73dec2b2511180c21512887c0f701d22f4a313c3f30c4e10ca7c4c62d04f5022e7c4808aa21b1f3440e510b81060c04067510981fe040c5df4f4380aa3d0a883c5ef0d65441606680c304ea00640385103821a05d2880c53121ff12c421b50e18956438287ec3a506020f32837c089090241bc0ed50fb8f7220bc3db87e50c8a0cc634f86ca86570cc4060832aa1f313642e950f79ce21b2a87ac5db0bfd43ce2718506a1e31854877c7c30fa543a627190e8a1db1704875c7cd105d43a67ba85070f3e20aa873c4f50ae9055e08381c282a3055c00b81508e471c8c3e450e589de1452871c6b51019))) (q (ReplayFast.packedGroup 6 0x22440e93978f2e11fa9cac3f727270fa43065391883a18329aed35d14294e263ed87dd0eba1e8c9c48356a71f4d644be538d86fa29429c5d34d12f94e263548508a70f03b405053858f46142a9c1c3f70bed4e0625b85cea6ff0df451f537d8a8e14fc0b4855aa6f712bc2345379870a27129bbc1a921cd4dd62f286310c114dce27e81c10ae94dc62518468a6df0f2436a4ef18b0e3bc29b6d0b10a154dae2058ecaa6d30d0c88353678b0e462a9b2c3ef095611a29b1ce271c3e10ec70b536194524aec517535f895e1a029aec37d14914d6e1c289cea6b30df44c0535786fa293a9aac9b90702280a9a9c4e71d094d4635d8ad6a69f1af47ae534d870a259a9a5c2110b06462a9a4c5dd268f3adc2ff498d8bba26329a2ca79134606bc561494f8422082c4a753438c720a729a0c57f23154cfe3eb9116a67b1af42c58f5ca67711bc2518492a6730834886529d810a00bc0a6929ca66f0e1c4ac5335826a3eda7dcc0850a2a145c1f48fb8a133105484c53338fda1f5c8dd5331820e0532997c6b514514cb697088869dc33b841ca50a98f6642a2995c38513ad4ca61c38960a64f13043425325870e2572991c4f7005d4c86285850506aa140a98fc6bf07821b3298ec3f708dd4c6e41786caa6330a0430a53178f461f6a989c4af06064c4a94cd2990d321a6c325887b0ad14a6640b90c50f624a6298ac3f707d2181a989c2cb005a11ba988c54d0a7d4c3e08681c4a61b1aa4283530b87f61832984d1d908dd4c1e2ed8736a60b08440ee5303a1560772980c5db22e5427e84f91a6a5ff42c428452fd89824432743ce87234d4bee3fc8684a5f31aec36552f781f20cba97ac129024e23da8d3c4e5234d4bce2828523087616fa978cea90d654bbe017834b25db13e435952eb8a8e14fc0b3855aa5d313948388edf0a094b9e5648ae3157610a42bf8e469ad735ac5b652e589f205ac2a34a4786fa291a971c38513a949fe93f81a4a5c30df444a52df9fba0f7a96ec4290c254b6e2ef86c10dc14b663f487ed0c954b5e1df8a70a5ab101476552d387f612dc24952d182b21492967c37d14a54b361be8a5aa5971f9441686cca593105c30652c7934a04a455452c58d6e2852961c41709254b06108910ca57f3d843e352bd880a445a95dc6b5255d4ae610881d6a56f130486f48eb842623aa391c2110b8a1c8c0eb52b584660bfc1654c7398e60f5c63a52b38252084463f52b18c621a02957c5dd21894ab635b81291b154aae181867c9ecb036c7b2472d81aa1cb23a3c1f90e8d3efe35d8612985b0a247df4c15985a30528d8c40323614aa625385b6a27f152c89f506383fe418a1e2c2f3078940de0fe9036a54f03cc40a4e33896e38ca919c03d2465488e9118e48a3bf07ec8ef512b806e44aa046c0d90119448607c9120a54b0bec892505383fa414a156c2f30559203e02c880ea4bb066c92e525581d649527c4c3071f114a8e1e08eeea1bb03b486e46ff81e21bfa3fac0d30fe9496630f92589f9701147e54ed58c9e3b52740c2ff1d014a8631a8432a53f11ac23484ef253b0fa428d529b883e145294cc6a50ad14a5e0df8576a52b12d4949c303019d3fbe2588feea52312fc2df528f8d722032946c1bf24c94a2e73d82d8a5130d0c1b952878d7a1b2a942c24321e94a0e17c8278a47703ac91d4fdb81d23f6a7cbc379112902a6357862e806b0d8c0c0828901fe00d47cb815d016a02a439dc25d0e7601927cbc03505121c4c75f8f250de209740558f96a5031ac41bb527f82e6401c0d3527d81da029293dc4af0606194433d527984560a0412b5277896a1b4c2da52758b56439a921c40b222d45268a48d2ca28f490c8a38d10a4e731545a9817b169149c636086bd15c549be07c80f50ba938ce21f8e32a4db03c4197522197724884724526b825243a2045c033011549a68cd8686a3c704548f147118e220582933c22b05ea095a830c0e720c125b602381050316053a4b5c96b12de102c4b6526589de15d2931c6b31f2249862f8802ea4bf0f9c746523d8c4240a2768c2331da1022e069808b00c948369068287247949760778074a4b7061c06d8064a3e312b42b785b48cf3006c1f491d9067647c233bc677019a19e2878c5db21e243d292cc6ad052a3c1c17c8274a4af08ac12b824f0e6a1cf292ac2e124a7013404f52519692060462c524f80923cf239bc3351d09093637c8737049949362728504a4971cf412b510da21a1712924c56f0389491e0f880e11e8544de7c18749226d43f61ae90fc8f031e04215524589fe1aca921c1d5039e2ff2920c54f044148fe0ff852102bd38ce71984411c8948f61418d8ea4770b9419452398c0e2da6356851a96cf13b428d4b6596ca2da421d8b66a46f032405f82df065948d61b387fe9ecb05f47b28064a4670b5404752318b2a1dc438a522f855239a2916c06100ba1ab42a3522b875a0712914c6b10a8d489e06e828705da1dec7a186eb00020192912c43f1949488e21e8e3ca44310fc72a521f803a004c1d783b3029940ae117881a97630a0c81547558e6a1d5259ecbb108ee2cf26b0d1410c2535766ae843f1ac135ce7b28f929ad735cc21f8d6aa43b1794304521b8d5a150a90cc21110c1485e320863f242b179430652138bb617f2908c0331e2d342e00e801303c647341d4815497ef) (q (ReplayFast.packedGroup 6 0x42ac95c53f98d724fcc84093f8a7f718dc30753f9a34a2b329fbc5eb0c114fd626685d31e2a124a9f9c5e50c62181a9f8c35505b94d8610988f4884b1cdc277928d26e615d49b083ab084a4fbe22493ed8d7226329dbc37d13c14d8639b928d075613bc9b98575084a1ae422489f726c24edc26685cf0a9e4cda9dbd28d133e1ae4277857503522b2c40e881704221ca43e292b90232048c28b93b72316161c56e865f27d7469456b5361933e06a47dc8a8f27d22b2a212c1a908924cbc4ee8a2927d64d842ee84cd0ba610942e7536192fa28a49978a27101620749b082110fae1ca40eb81d902320b4c28d83fb222d4fae4be81a91f72283c51393e9811220743948ce2884b153c11080e909260fec212529d84ca17c411e51d38a2a43541f491d283b7207404487290f2e076a7dcd3e508d200b4010801b253a153c7dc53e58186128c23fc5d32482173a0edc47f03b64f7e1fd81190a354ede4ac854b156125ae3f687e30c291cde39b896b154d3c868d28f21224d25ae4b593c727ca4f7c35c8737101a0eac3ec93b713d94f9e1a183a6a7cb1cdc55053df8e6e28524b4d1a51e424be239bc96b278e1cda41dc7d925091cde4b5883b0cbe4dbc4b48a2f0d6e2b6456f8a5b1586176c36184e50e6d4f5620293b9a37a45fc3ed53b589ca282e2718aac92d325a44b593c692d3282c41d936f0d6e11249da483b92d220ec9dc53d18bb2181a743c40b2295276e202850492d325ac9e3896b1d0e4ecc41d83ab13b625a29d9c4a327a9276e2e986b713b613949ef821b27ca4ecc9e8812712b14f964fb93e3880a452a9efc9712766267a4edc9f127662afa4b4c3ab1d0e25ac4b484cd0ba612bc4b9c46f13b633a24b4c3ab107611241d6897312d13a1e4b593c71d0d4f76272914aa70b09ac9444e87875620ec4b5844927ba3a1c9ef9384a7c30d4c74253df8d6e205c3d891a7075a266a9c2c4490d6e27c49d993849d0f288474383ad12ed4f761d689a89d0f1adc74353db870a27329ecc80b0eb61f5c9ebc3570d4e17fa9eac4cd08d520ee41d896b145e04a435b914d15854f4e04481dc907725ac9e3883b02521adc4b593a327a31adc8a68abea70b1adc5658e87157d28ae2029384944b03a404f4a1f824a247250cd3cd26bd276e00d8fda90771adc9d186b712d611244ed880b102e1e7c3d893c7039a287c51584e5234e158c512858b099a28642e7854d1076141a9e3d395095e11ba4edc6b7089211b41d5939513b54e160949389222d291e9c287da948b00647be4a418b0e1b2a4b5c96b26de4f449e993c7148e197c9b7837d0892291452085df0d8210a432287ed0fc6184a9e9ca1527a325ac9e893c1a78228ba9e8d3d1075a4dbc9ac844902521adc405880d0f3e1f9432286a50a0d4f4632f84490d6e20343f286450bbe28b29e7c7df0c254f1e93a839b0da94f069b792cca76f091c63853b5931a4b3a970c3270d2925e62ef92dc92d725e44b5844925c21ae4553880d0fca46949ba8aa4a147183c304841721454b864b58a14a57b12dc8864979875625ac50a8979154d4ac635c93b292d725ac95e83ad276e115c9e093b5099a173c2e992b1278e155c0c892e0a79b0bf434a52e1810a4b8431b934ca5c31a549e682fd25c2033a9e6c6951f464f129e5c6370d293e3e7c78694a793084c88652f38f9a1ebc3d186bd25e54f0e2c38f5ca76b4f044b592bd075a4edc35b937308b6021422489a310c2207440687a30fca46944d085e50c62181c1fd841706fa3b2c017898113260d249da52f389c6161c97953b792d64f0c26685d304064edc9e053c78a9a0882958c0c101ea4ac434a53c586860dda9e1d3c1257a1adc9e18449159e20343f291a526ea2b329e1c211276f04a435b86c7103a1cac3d193b703ad4f0695e8a2f0d6e112440687e5234a4dd451653b5a76a13d429f916d21c14ed62ad855109ea45b48dc514b8d6e452a95ed3b5257a4ee61d689a2a57b4ed41d593b9075a25f44b882470d6e20343ec92bca7730eb44cf53b592d64ed49dc93c1099a173c56c83870d6e25742a6880b156a1e7c96a53c182521adc567821110161b1c3cf872b21e6075c9bb8ab4a61b4c341ab53bf82d215029dcc96b276a1adc9d193b9259d4ef626685d2a7734e949dc53bb880a14229dcc1290d6e115c042844910161b1c406879f0e561f941c291a5119a274456b93b90c6a09ac266869525124a942e953b9959643cc95c937715614ed65058a2ea75313342e753a1864e0c7c0674a0ba74a28a248bc2110416245a4b5c96b154e4ec44b583ab142a25e635c89ed27662a824b7d3a1101525ae1d68a0b13464ec41d583ad141625ac2248987255e267a4b5c6b712de25ac9d7497392e625e4957c40b0d6e207440592af0f2e1f5c23f82d32485282e1d58a0b0d6e11244fe93a91525475e1fa91d694174ec450553a7901a1f948d24a0b94160eac9d386b7103a1e8c09493b501124ab49dbc1a90aea138428353b58d6e2a3c9d9c24726914e9e4f493a713ed282e50593b1a72a4dea9d7c5dd22e5282e1d58a0b0bba1adc40587d7141e4eb620585fca75703e41944a0b8d6e11244edca0b13b64ea6044881d0f2e100423f53a78816177435b9172a74b1adc9d1c80b0fae46f29d0c7d723694e7e3eb9242a73b12bc067539b8d8e022439581dca733) (ReplayFast.packedGroup 6 0x1d1e1178746aa270efc8935511897a437aa83c4bb2a0d543e58c90deaa1b0174a85c3d106f1542627e8574aa0f100471b5355a8264d52a82ca33062a26e2a81c4fb08d111562478ce908aa3acaa80c4e529c533b60ad89e096a333c45a8843f19d953fe0b68542a9fb17748da54fb84c647d2a7cc1bf0af153de35d8ab29f6328745108a350b1628745108fb1141d53d68e8891aa9e718e414f54f193f6091c5165329a65228d2a77c247048a26daa76c3e7086953ae2ee8644a9d3112c54250a58b424292a73c9ff048e28ca97dc7d525f553961c38a14a4d3090c93454e3a8d6205aa4ed49d05b9538635e86bf14993dee35e858b09ce3dec36554df818616e2a6ecf2d21e9536e27284e7153139d626784c7019d21ee43d8e74a9b3116c01754d78d5a13c454554d5870e254aa69c6b324c317bc93054d1a80a00baa67c40d0a353de67bc8524a99b1aa42b254cb8232532aa11c3b7216d505ea0b9422a9970fec28e53efa7de2882a64c4490ac5531e51a94c586fa297aa61c4f7220d5286a508e5ea9834e3451352cda59a28baa5fd37f141d52f69ab8a20a6931ad43e7881726921fe43e28687059e528a999d333294544de1759136a73f1ad49cf54bb870624ea921d317248552e63ec91169b83370423d5187a30e1fdaa5bc0bb0f821652a5ac449096e123a934c31524d231c2a59c6bd09ce162c7bd86cea9631adc7ae54af866a1b143f454ad8afa3d72a55c78b0fb543b687686ce86630cc4323541589ce5052a54c4bf2219529e1db86d09b9337242e04ab9958e3e1c55c493f8b06161c49f54a5870e2532965d2cb2947177432342db848e0b6ca50d49d18e1527e35e93c2a93b1d443ee549b880a49329e4c4c12791526620293dca1a3434497d5171901a17748b854978afa4292a4ac5df0d86094c30a54938b5a115c2bb5491895e475c237548fa0e2523643d8644a91700b427f54898a124c5c8dd4cb1837e32c2a43d0cd08f55216225847aa73f4e7c40554838f4e205aa40d03b087151fe35a9348a8fb4c5c3014e35880238dc71a8475188551ee25e847aa8f3030c2db47778dce1ddaa3bc4291c9144ce89980f9019a0cb2400c8010b7d3c362248f0ca15342a42b15475895a11aaa39c4f70d6551c6251846aa1071124841546f87b23d72a36c31322e951ae3d885649ddb100425d8eed249951a63da94678f3e4932a32c58725f120063e68800a8c710048a5546188964692a2fc3130d0d51761fd914aa8b71f0c3fb54598f9e20a43685457895a11a2a2ac4011d95514e25b857d0b7d51461ec918a8c171794305544f89ca112ca26c4010976141423d944b8f2a1e82a24c40127b9511e0b4837aa88b112c9745443803200b420e544180920a7a88cc5ab223150fe2f5860ca87b3b1c29f52c381324b0aa1dc6bf0d9950e626094378622437aa1acf350a8150ce55e84e5153d504e1be9412a8630e1447e542f894e115c245542d895a16daa15c31321bd457603f8085017a031c8ae542989c6452aa13c4d1091d50962ef8646a847246c1c18a02a81b1454a06851aa45b16d491654218ab21452a0fd1030339507625a85b0a837030c2d8434b86920d2c01754198bd608f2a0bc37d070e2492a0ac57f1d15504e1c289bca6774cec24853e5902e1ec473a53c787d211a29e0c3490bd61aca9a5c57f21523992983c94b1dce2ab2946c44b12d14a1e2f585e523d93ee62c592869b1712a426e4d6b89c21452545c62f096610c2518c64513e71a7c3664999a41e466c735497388523efa39bc4bb23591c8e1f4846c884b148c3d587b4872f012c04f41db8e6e076c4b98425145e1c8c21281db0d72266432f936f072e2ad45618ad915be296c27386c5260d0e5e3328396933310940ed83ad15ce1ae456189a326962b3a4bdc2110b811c8e9e381db8e6e076c277857526e64a34212808527ca3ee426685d30b9e23641cf854f044203040748493082a498c9e0868083b7109451783ab0e6e109494684ef0aea06a439186b90892076c54989a327d227f20edca8b1332076c4f94723884a4f0439184250e6e4a3422b941312f60eac51783fb15b227f450dc2471d7125ee39b8425251a4dcc27785750e462b3c28d85150926012c0a6854b0332065c75a8d8b146225ec50d82110b0e35aa6c5c4ef0a36124c043811903521ae46c589a2a82713bc20983ab27e6146c249804b013e030434047238e6e13bc2ba8425251a120c28d8119096e06a456787231345504618f829aa81f09b41e38378a5c74b8c51753ed80e20692212c737084a25cc9f653ef870e252a9f6c42508924fb49e3932f131a28a29f6c42527de4f1c224936f27da4b3a9f7c3ad27dd503609f8558a817293c1e08ac8a80b17c435953efa7de5012a04c04b01d6027aa03c58b0b062abaa02c6b9084a4f1c55f8add15964d2c4cf540387823d72a00c099082a124a9ffc21123154fe625d85be92e70eb44b953f5827e48e28ecc343237d25ce1d58972a3a73d54249439788de1b541cb91d892e74ecc2e993e512e51c9e27791d2884b109439393b0927302246714727884a1cdc277857503524a3422484130a364fcc08c93f912fa28b41d585df27ea289c95c89390e4d4fe639b842507561ae420993f3251a11249fc93a713414fe620984ef0a364fd435c81190aea06a422493f927fb)))) (q (q (ReplayFast.packedGroup 6 0xb4c6c94c1998320b3c16a8c28983330641688d8693bf0f041df89deab730efc1c955b7aa9656c2adac68d091d56ce05e80c5065154260de950885ef0bdc16355b189ea1acaad7d39508dd56b69ca8468811b033404655ab8bce1a3c30455a985ee0b0aad3d55323d154c6533953127ba29b2acbc65b2b2e566aad2d55d2b470bec194408d81860ca201fc03f01194946928818502f62d4aad0c10d02d953a655694e91569567e1f4802eab3b4e54236559b8bce5554accc019005a4e4207fc0ff02bd565e9ca8466ab2b0c041655593aaae2772ac8c3f508cd007e1d8801eab17282c28d558982de0dda505c6ad0c19007e505801f0c1a1ab4983c51b027e47427d8d407260e161c55e4a0b875a0ec4962801f27e63f2c03f953b26aa54340f4860d0d5a1abc2f485eb0bce47440f281eb2b0e06740b2802f01324b8ca7b8a0b2aa211242bc958a9417547c962857d0aea282c7d88385229610044e25141aa8a20a441587ab2b12564c1c295911396274c2149140ab2728747518a2cab230e1419b89cb09c62012ac7c9d3070a28b2ac6c9b7070a2772ac5d58b1eb94b1635c92c4a9ef49c4a7b558baad20efc5059531229556265358ea314e9561e0b48f052b0b0dd4ac1c30504e950b6a168578aadb29ac4f7956d1439560635b90b2aaff0c24340557d8852379aabdc4b10865392e7258a00aaf314845a152eb94fe0ee452f522d8d5a4bac916557786761aca700c45b091537f65c78dfd087a38027a8c0cd08663d42916cebb245a00baaafc4fd037a557cabad4570af1282ea6d8a0aaabf15cc2ba8469037a3aeaaacd4db14162a72a93d52726b54b9e2d992e6aaa354ec971954daaa20e14aa6555192d2274aaa6c9691459549ea8f92e32a4e0e14507944f1441549e4e6944f1389007e1d6801ea3d3553434a4f99939e12ec4e2401f803e18c41d98f9923d153d6aa586b299a3297c5738a971592112c66848c391921aca00fc8c3059a3e6400f91e98d2a4f347c54ef38d6e558200fc8c3059a013400f80eb01460ca420782f905f60ec4026955f26a9007e1d8801e9a9b0f9c8f6401f91860b347cc8d4d003e436c243914301d2554200fc8c3059a3e646a68605009a01fc0f28fdb0ba612d400f87092aa61a0405180c9060e103ca7a401f91860b347cc85d70ba612d4026807f1de60c0c00f802d23d2107404a80ce938706742ab49bf937e0ee44e151e98a1a08ea6a6c60511860b346a690db07d2121c8a180c323d24d5427782cd2286030c05f804d00fe552c8df95269a9b35349aa49bb878226eaa9ed04b03393bceaaa82c89a9b181446182cd009a01fcaac84130822450c05f80c301d25574aa58ef3237e4d6ca9d90932a7a3532ab9c3bf2adb0cdc7ff55678f0e20aaaacd5591efe230c16695592ace3a041fd953b2ada1544ab595692296138cab8ca1d2adf0e144e5556d80fe013402f954b06ea05a48e8555baab62aaaab5cdf51b320b3c6ee5569877e299aab3c02d081e09d40609142aab3181446182cd009a01fcaac955d0146103ca86954b213a08f4017956586ee558e08886b2aabb03041e85559809a01fcaac840f2ab955861df913aaabf01fcaaed50d2a960dcaaadd4291575556646182cd009a450c20e80c1005a0b0c3849552a6db1adc9b65557940e0aa45174e4b95ce0aa453f48c38766230c075901a9777392c5dd8e56a9eb4d54aa5823d005e4bb4a7a48c387663e644618694aaab1954aa7c65d0585551eaa384b5037a16d2461c3b31f32013403f86051186436c1f48487228602fc06180e9076247a49aa954b237e553caa8c5d70a9e4742aa7c4ef2a4f16dc0f2857491870ec446148c9867e0d0401748c3aaa2553c30283b31f32013403f95572176103c9aa950d2a9623247ed85d30bae556425a85570d02230c183823c91934d54a9d8f9907f63f2c9ad902903ca551c2bb89f10b062324a9384e12aa95566359853906ea3dfc1bb554b868a552aa86c05f01925432aabd54f0766554c8a14ef38b6a16dc7e281bd1de646fa7ccc04d1f3114be29786b2a9eb53d42dc555593fa27ec4f289dd13da177c35d83370d722022aa9c0c101861a02aa8d54f07663a0aaa7c6050766195432e9145058608e41d8954126a9230eaa488c30d023aec0b2950a9187032418488c3005d553625484d6aa970d1c0175549860e09d269fcdf11c5e0e3c69f5547896a3f12aa2c6cb0da21aec1df8a74a44f015c9135543860e09eaaa0d09d06e554fe25d85c4a6b74d6c513553d8b06394e2c38aac9193391c5db843f1ca5230e0b28378917b2324461857f117954ee51a838513b154e627c83470d6554de273858b1df154d6736802f026e145aa99c169277e151427b8432a5cf4b9c56a553194ce1004530552f86fa28f2a96c16906f154ae29f95298d620dcaa93c55b2192154283bc6b920ed54965368e69149d546e98f951b0d99548e510858b1439396e25e8e5a9ab30f5c1ec8d4a92930efc1c84941877224b249fc93f1292162c4a04947929a15fc4a34d4d9a9a0f5c1ee8d589a9b37dc1ec8d4ca9eb13f42bc5431809e10740a9833b1f214746a7a91d128615486a908381070623f2a90c925071226f2a5dd4bb1491547e4e38385142954761e0951b877e28f2a8cc3bf07223e0436855178212042c35942198432033aa8ac22703d9) (q (ReplayFast.packedGroup 6 0x7842ad933b1fa2488e9118bb89ea34384819848a985307842ad801f01ce334431b93f7081e30a4aeb86ad0bca4fd47a89509037a55ec2bc84570b6e05ac90d4f518d5a30a42ad8f510b664b9c99453f5a7ea030418f8f3d05493d467a893f5289b05ac2a1957b0a814fd613d9597064e0a72973ce531cb13f16aa592ec985300bc969808100fe02f4a8a41e181ce007c31b81e108264fd20f0c3ad2b4e007c0738cd10c6e4fdca9186070d5a1abc2f481e12bbe00bc75d8be7810202147e28be683c3007c31b95230c0e17a435786ad27e60eb49fb946901ce334499d807f005e04c40f0811702ca059c2a8843525ce16cc2a883cf28990786098801f0c6e181c2f4933b19a204340f08c290aa20682614c5e90d5a4fccaf1848b099240cc2da8c28aa47007c0738cd10c6e4fdc20795d70d5a1abca9195df272656eaaefc1312a1206f408b857902ce115c2db5523abae1794a3495232a8f03140638680aa47575c35786ad01ce103c1fd83ad003e18dca348cd1214604c4aa3811702ca059c2a89522aa8f1abc08695df021a1abc1e794c72a3a579472994912a8e154471655e58bca40a435695e32a8e30a2af1cec71d66151aaf0c16506ed577e1bb956706e957761be8898abb705a49df95d98d620dd2aebc01f2ab718dc30455238b660f3caad944d9ca6547471651978826181a668c41727f5039e1d9801f0c6e4fdca2695d12ada039c1d695a719a2211401795352a12171c34a83271d59334600f80e70c6e4fdca2695d12ada0eb4ad39197282e4ca466895232bab17945895523875a18dc83c95d52a4628845168a2f251a283aaeac6b9070e24acab0895aa32f37fc2a7807f2a69334607383ad003e18dc9fb944d2ba255b4ad38ee70a92573ca9a40e7803e18dca26956d2ba24fdca3483ad2b4e039c422919681cf007c31b944d28d20eb4ad393f72ba255b466885e501ce505c58991bf2a96573e42783871115039e1d682c91dce2c4c2d994c729c2039a589c26b1515039e729951d16263d72051c0e70145569ea86932c99a3007c31b944d28d24fdc1d682c919a2569c18f860f2b9e1a02589c6b92b262c4aab6c5e90822181a668d44d003e18dca0b8ee70b6604fca34959d075a0f3c9fb86090d5a145cad3831f04f60a840c98cd129c2394cab6544da6ea5132ae9d3930af135666ac954d9bea0f746ab5531aa9a183aa26c01f0c6e183c00f944d0c6e5532a5ac34d1f2151a683d801ea89b007c31b80150026005c9fd804d0092013c30482a1054a179c17c830b064e51341d69469296a155ca9884cb019d54c699492c523121a0425a904d0ba6080ca9887cf077e1dd41ef544d803e18dc9fb93fb00920a9415082f904f6182400d86910d5e0eb4a269029244151362ad944d0aa1574620c93faa83f507c0f655cf8832104400f831f0c6e031c065954b07a2566c06584110832031caa58ebb2a6a573c2ac816b06e9573e0b295cd8c1256d63578374ab3717acaccc2630479565e79e82a0aadb54745908f5caacf099c1e8555189ca1422a93c199054552d618f83270c6e52d430486af206a0054a93821caa9b10742f48608a8d3086c00a804f03da51a47855527899640baa5ac5d70ba23ef40f6491f877e247aa34c0cf0996167c2e9544d82d24ec61e88374803f0ecc00f53799cda53d2983c4ef09e63c2a969c04f02a548b61a38f0a9ca7501c7298abca32f557c0174fb18bd656623c5c3431e0904ee0988fb6803f4dd41d8813b003e1e2c20993070826124c356868d0c0d1e2e09d801f23a21e2c1d68dfe8f1704eca9d91d11dce53dc09f817726b63c441d6878b07f6146c27791a72b8e3ec4971844b2aa11e2e8cb86b9070a20744e989cb0f1639828cbca2d143a281c2c38e61077e559c3675141897642a62c38f1e9bff04fc10d854f0ba207b48f1851682774dd41d8813a9b0f3ffc55a413ba58a54ec09d83ad1b0e13348e8951f0436175c2e9854d0afa53dc8a04d8782764b1400f8d8723a24ec410d951f25c63c44854904d0a9a469c2eb844b096e37fa6c3c3ad258a565c8e8951f1b0e153478890a9903a1e8c854838528aa2872854d45513953c469bc8a0e9bff4b1440e8797080211ea411c4b71e2104ee96293552a76007c9ad91d12a3e04ec41183ad25c642a48d3881d0f9a37fcaa694b50b7d42a6971951f0b065534224919727b9208eada844908be469c272858310464b4c85451a7a7b62882411d469234d04ee9ad91d12a764b149aa813b075a4b8c40e87cf0f9a20a4a9388231bff15f42c391b914d60efcab64823a5f216fc25d8a908277547c8e8935b26aa54ec00f85e72b5656341d6950d2b3611249ca959702761544411922d070a0c3c50784011bfd48b64e589c509c65132411c3fb1046566460c83bf1da648b209dc463010a46e4adb91f1027607b432e8218ab930cec8834d8784360eb46c395c92b350b5e15482d6ab97167487355c98ba215bc0f655b5ab6a41e2ae3c5e70c1957162258f20ab8704fc8cf55c188522aeaadfc41109e2146aadec6a30d9d208e5038a6109761ae441155bb8af20204017559f870227826c3c5e71846566a6c0c4bb2219308e306804f1b0d305660a8dcd18460b546c05393810a567a916cd991bea0b5461d4d87a7264e42614c6ad0bd64df42a391572459306660c8dd11862) (ReplayFast.packedGroup 6 0x145cb36c1570af159ae00c8fecacd3012c0535667897a1a2ab32c4130a293f167e2802ea05f12d4817566388be4a5ab30d54b24c5564627a9590969b07dc0f78b4cacbf014c06e82eb01754cd6277834303824cd2b2ec4ed2cb705a42a14f798d7a3de436756598a9e1472051c0450145429e27690a6acaf42842a49655809e145276dcecb09c63b6ab29c3c306720e4243ec4e710f959460b481a2ac9f0c9c32b8274ac9b041c085857489bf1aec26f564b899a122a1afc35f04b95926041830328d12fb60ea81cf17d9591e903896084bb0bd412e56458cee19ecb21c4b50da928c618182ca904b590c3f2864514621a644125643905a203434b86ccac83129421b4dbbac820a041458dbaac8336541428d7eac7f09ac14e563d8b9e03dc2e8563b8d6e1f3a684cd0903a6073c6044d0997ea07546844c6598ca2f3a62ecc5d178958e65ea8c6903a231fa637cc6303a231da632cc7903a2319262ecc5d03a231bab1bc9d11372091c4db42418482090c5145635919e21dc123888a849b00f416a824d246558a601b9628ac6705fc0c38b52ac632e440be8cdcabcf0a1caf3415f8206057ab17c2fd1f5958b611d82c299530e948234c9f995210fc64f562b895a479ab14c28d00c9589e07c84d8ac4b04440ba53c789464f1ab11c4490ae558860e1961d802e5872b0fc33907252d060c1820318aa2d02b0ec02b083d52d6016802b2969331e1af8cc69b7f0d8c6df407581e601d2b0dc2e104795866086816e9d87011c761561789560fbc21c499d81f20a4c03848f791ee2674105895491ef084c10888f6ac2b0fa4a2b543d8bca50f2b09c5a10ae958460828170ac1f0c1c13c560d82d20692b05c57f0b815826b03954b1e09581e2f7842f0c5d58169fb860f0c120d6c1f6804f026600bab01c6ad0aea15e41fb9456abff1ac42a0519b897a100c342919b0bf941a6834861286a7138c1a955f98926137422c8490abeb09441b955f38fbe20b2af6c5e7287b18cc30452ab860e0a72903d1271e9a43d28bec7cf0fc145e619c8ce307721c848b8cf61072543de759943ca0b316ac82c50d18d6a45c27f5ca5706fa28b27accf0704ed3ba6041807f05ce219a6e5c6251d2d2ea6079805b1eb12cc607785d691b3020c17f80ce919b07fc7f548a98ca24aaa3dbc0ed09461214050801b08cd1da625f8ee882a7054c44388b91b961ae45d488c500be01741be8385112a21ac8fe837906ee0edc358876911b21edc45492fd11bd22a63db88a30d72443425d88a921a221d41da82a9027e3fcc28d876707f6104c3eb88cd1662445a868c05f00b63e5e191829a8f6f017402d82032bfe48623b4c05f00ba0ddc35888c50ed2196446f4769a3fa228caf6805f00ba0de426083b722f21da43db95fb1fe606a415386550da611247328575117d372e4438ba900be017402d8551034a068c1018119265a0de41db88b900be016c1c288b110d643cc3d287792bf20f7a67ac4c121a1334e3ce87849753221c1c3884c916f0edc8be41539172054c45b81770ab122de0a980cb0b6e2314064805f00ba22dc6e58ba921ee22525d4c8e50d7a046402d8cf51f2e22c42898cd310aa10fc21d8ba89f2f239466990e89b9757d446248b7909a032c2db88c500be017402d819d04062394afa85c10f8e39c47ba83b719a63e5a0a9c05d00b6054c0d192511099054e47280cb0b6e231400e8013116e05540a988b90b0e481c02e8cfb00be372c0bb805b034a0a241b181df03ce34f462780d300663d2a45bd5f3116e032c2db80bf00ba016c9039605109a04fcb015605830233eaaf9c0cb0b6e57cc90384ef0aea0174b0288611dca077c67d884d02fa35d2b02c01d002607340a680bf00ba016cb01c225034957ceaf988c4ac030ee4afd55ff827e0672afec1af1f0d57ee19b8392abf30c2c14d4dbf86c236fa45ec43d1c7122de46288bd0b0e160c45b55f78eca0e4aafac8e52be7161c45c4cd380be01741b0835f19a557c60aa81a2abdf04a428555ed80be0174af5c6af06ed57a619b86e0a76705142a852678f3a3b2a674d3b319d11b8e11586e324cd43c635d90f0878b07e41e2409d813a1242989c651262548ce06b9232a65f1ae499751d5820a475288fc02d223d19e61fa86788eaf01543ab505185fa41426b9c0db1ae5579e3a086f100ca000c12c4b4380f22d0aaf2c6b50f9d578e2d285d2abbf025422a55d7809e3b240a755bb84163b8aad3c14527a1565e027841caa4711cc6b8546981ee3db29e8c54f0a2d4d7e18983dea117199484552e788ae15ca771c4e5024a141c7718efea05f0bf48924f518b42174a1a9c80b0f3e141c8a5835307f64f447424eef8b063bba0f0c04d009e07b2073c0c1018619f200fc3b101ce007c31b81e1075a40bcad384131ea140be26693cd27e6181c24585e726bd3d4600f863701ce07842668daf0d2a0c9c81792e71ea2155a973c6370d2a0c9c10d8ead0ba53d462668695064e4f346d780cf0b4612bc2e981e9091d078600f80e719a218dc9fb83ad03c2104cab686070d5a146c09b8c292b4e00ba614c07f010a12420f0c3ad2b4e078400f80e719a218dc9fb8c2927e6181c35685e91ea24b9ca349515005e5424a1785b6aa2b02040428578a8d3156c8ac921b005e05aca0b52e781ce30a49f9801f0c6e181c2f48f510bce))) (q (q (ReplayFast.packedGroup 6 0x3040f8817d2e1a2f14b88849709325c3c5e88bcf04ea09ecb0b827d06ba147c0328f312d795c4606880f1165a03d45e0970d178a05f40f8803700f6030c0609715179e5c4413a827b04fa0d7403288130dd60bcc3858bcb02c20dac28f9480ae2b03c459680f92e2710fc5e95711805a030c219570f892e126424d8bd1179e2f5c29b9616ae1b07c41788c2cac9f05dc0be816d17793e7e17582cf1f3e3e0a8f5c1130d6600ac0148081060a017c314827b20522f3c9728eab1fd247acb278bc907ba5c2eb758bc0ae131c2cb84835d06e22ef40c08160ae13399cb83c62317b15c168ee8bbcae0730b45e257018c860b2a005c00b04b14416312910508655bfe02d80f1019d3cfe1ae83711e7e2ef2b7ec0f92de62f4ab7dc3ab14615bc603d82f31ea53e36b788b2d092a05a47c68bd309322f3cb7ccffd2de711045e64f8dade22cb405680b9092a05a40bb873b179e12847c68bd68e770d747fe964108622f34308903b00720dbc5e282890e753e360b296f317965bbc7c68bd49f530bb41788bc91f522f1ab7bc4a90da6171c2db56f382d2017424a849d09422f445eb80850da63aac2db85c72de55bc60b4818f2de22f4cb778bcb06da5bd45e783092db15bd681d8e8cade305a4b7856f382d25bcc0d380f32de22f4ab79d10f2de3126424b8bcf17a25b54b0b56ef87b22f027c6c1911f195bb6b148bc2a05b10ec8168bccad9f5b8c5e0843b2d9d16663648598add75b8c88756e98c4a2f62b73d6cd17815b6625096d917ad5b46b718bd2a3870a5c5ec4f27a4ba2f52748d6d117a5039628f96e71d2203945de4e918a3e14845ea8bd703363f4c2e485b1219e154a072c0ef031e05bcb0c81732386005c5df835d05fa0c2418183071d2201b45e48bcb178e2f145e9827d01ca08bc79356e78a3e12d45eb852117aa2ef40cd816f002e1eeab72c2ef17955b8e21f843b165a2f547e98bccada35b44b70c43f165929161498a4500e159e625696789e7f05fc79f502b80f640aab6fc77b10361bac001925aadbb09fc5e153c789064f1ab6dc27f059e0aba807c4a700b603cc88583090da63aac0428bd90d1a403ab6cc49d09322f445e9808517515b5e1ae83d2adab18845ec56d3875a3c2a146c28d17855b4621d8bcd17aa3f4cb64504ba09605cc2998bd4a09706a48258b2d03262f52b67cbcd17b240b681696cd87ba2f22825c063087a10fc5ea8bcd17a62f640c88533094e171c82585b1002e00ac08781110d66181420f84830af15b2e1408bc2ad930f745e056c78a6a2f52b62c39907663b4a7d7cfaf0a8d5b0e7879216ad8304fc0ab52eb8a2e3b940ab4ccb864e1a5407982a4974f332c5d3843f1c6d332e21d843d176529de4998387141d29ce19c8ffe898b16f42624a59851a36aa52aca770772296251dca55077229ca51cc3c1077e28e24f3c3c1077e28ea4f1c52d0d65277e4ef89e30772279a29bc5371e0d25064a0891e924f0a9413c491f923e249a5f0cb6b030233025eed51d25d524f649e82d3059e2f8249ecbdd05a2332a47dc8fb12795afeaa58374992f445464b4ca1ad7e328423b8bd2ad7f11e42398bd0ad7b05f40b056bb9d1a006c4ce56b98e1a3d6c15652f582d215426bfc04b02a92e1e0278154943f0124038497f87d210824b2cd7f051e2e1a47dd2f5143e25fa474c8e90426082c4b248e991f608444744a698226070a525ca4b077229a2901c03d03a21cb27bdc4e70a4531560d78f7a968331545a09202975710fc21d8baaad6f10841f4848eac73084477f55f1a6ea09ec14f5147802a57c2686c2112a7d319e19c83b91ffd309e05e822497f312fc2e24bef811204a40ee48a1ad561ab4a8a488389ca049428348798552021403f8083010202246138bef089606bc450485790fe215c43c888308962fe2606d1472c712fe6042807f010230346338d0d03aa2fe2633c08500fe02046068c66ad6b104c61456b182de0dd2900c84f118e211445a80bd004600541138213240201fc04081ed18fe0494432548d889652342b14be7818e2f9ab29d4830a45263635a898ca31f0aa4b298dd99f024c7a636c26b05453196044848098b73d847344c05980a074c6824c019bb2316a5ffcbff19fe074c63641ad893a463a0d5c1ab035a3cda5fbc1d318012cdeb58886e966b2fdc6324b33966a5ad459982cf166d5ad616882d316e9305603f808318295ace06283ccad630e1444556af817a4082689cd1311815ab6041808107924f9ab55c08501061952b54c4ed0a92150a10bc1d1042d2e262bd88c096e7144c210480f9ec257ea3bfc80f0efe477a59acb3516e60b545c456a7a1c240cc24754d9a1ca13bc2ac851b028604fcb36813529b15a9613583230c6a0a725b4c41316d242eab51c02b09f65a860e18578ad3f124c24783fb2d3b11248d4569b881a116c248569988ae167c2b956978106021438456958bd642eab49c29303395a4622494eaad1f08ac141825a890b121407684a309b15a3679685fcad171224833568984f60a6ab43c29903455a162698946ad072644093897cad0304a45164955863e099c1514947843e175a49fc93f128e2552b3fc33705520e52b3ec6bf0786459ab3dc6cd1e9a31c2a50c2a9294159e61fa856b08dd59dea8b802eaceb0ddcab291bf02dd59ce35a93aeace30f249c2566f89de) (ReplayFast.packedGroup 6 0x2ac07e802b00521b2436986b317ae07ec5768bd1093e157c05d87030e0a1c6c3e08f250f1e477c2cd838d0a3e3a441658bc71fce3c6a748c6430bda114c21a83e5179d1dbe011874701662f14b6e8bc92dfe1dba576c64d2ddd1dbe1448b2c8e8f1d1c2598bce8e8f5cbc06183651796008c80243c59ebe2f52179c49501fa00a425984b5095e2f3c5eb8bd10abe477c1f282f286cb02cc5e28057021a2efc03c80ab01fa00a40fc862b201e1c6c1b28495096612d42578705179e2f5c5e8878f0abe477c1f2838f1d22114a1b2c111021e0d941b4c61b17b10d96011801d019e403c38d862b021a2efc0fc80b3178a044408780fd005600a4b67970106ca2f44b7291f31d662f1c2ae91fe86cb00ac315810d177e07e40598bc5021e0444011801d019e5b3c807876f0e3603f40148aed0e8e47cc3408bc70d920e3c1e286b303720da41b285d90ac11d1e02b86430d66193c3a357018c5604345df80b3178a00ac08781110046007406796cf201e1c6c07e802917ae5c045e891df071e2f1c8f9864f0d655c065df96e52ddf15d423756e580ae190c32887478e8e2f1ab67d6cf17ae128424f8bcf17a25b8621a97370d655b3e88a8bcf09322f4cb67849d17a15b3eb6784d123121aca88ac53d0869403e315810d177e07e40598bc500ae01e4088810f015600ac05d911517ae403c24c8497179e2f4429e90432c2d403e015810f022204345df81f900f202ac0598bc500ae18ac05d8023003a1254067911517ae2f4c8878fad201d5b3e33d91eb8c9a1aca88ac4a1179e410c814462b803a008c3154e918c8647cc5e3462b81a2037c06784a917a502ce3158bcf01660dc45e58e9101660dc45e5801d004651a4b774f3fa21e03e4b734781a3865b82315c0b3021e0444359816b005618ac21a44518c561aca179c453071a5c02059c111021e00a413d86b30163187c5ec40ab85d200a405880ab2e0e09ea055c0b12e0e0d1c1ae82f3179e02cc32180b1017202ac174802b002e0074011802904ea09f4b578bc905d60bbc5e38bcb0c9e19441b886b317a22ef4736811507ca2efc8f58b2d01ca0a5c5e08bc320f23cfc386878d0f021084228911517a547ae0c08f4bad9a3d2a7f1d6af04e90bce0588fe3068e0bcc5e58371005618b421a84f923d6045a179c347016602c401582f3178e18b432792ed08693ece00e802301e63eca7f1c0b100523e22059c0b30eff12a42598bd30e3f5b3c5e740b381620ba400e80230052033c05982cb178e0bac5e497070cf60c9c13a40b380460ba400e80cf016200ac00b8029069602cc36e827b0cf609d4340832707925b945e446dd8c521aca059c02b0046007400b834b071a02c417480fd0052044427e811509f22ef42378bbf17a202cc308862d179e165c3bf8fe317ad165e1d58ed1074d02ce13d8681079247cc9f340b1978a0bd41788bcb178e0e645e282ed1792008c17480b12dfe2cb417a8bcb003a5cec5e982f1178e00ac01482cb0c9e0f3484e834725da19a421a8f9481632f1417a8bcb05d202c41e882f1178e0bd41cc8bca816312bc5e884b3179e0f9425a8bd7003a5cec5e982f1178e0bd45e580b9016a02cc05882e901fa00a4364866f05960e341d28bc3177e08ac2af91df0e321c7c36e8771006e165c59685bd2e615cee2548fa8ae6f12bc326912cae6b5cd411a823713c62f52b9ac02d0869414e5e0815903e2414c0ae819d17960d741e683a9282d1dee0fe86ef00aa037cb788bc70dd600143bd82f505de2f145e49735165a5cdcb579144ae730f6407a8bc0ae6f18b47ca573585265c1c8a2525988822f347c8843f179e2f645ea92590c4a278c21a46ff89660bf4b7f80150dfe2f62b61c2990d265b0a7b6c2fd1ed93d7e0c88f5eae6703948168bc08e235ba45e2425d86ce1c4412e40e3a47a2f6206fc0df01c65c9ab98c0e517815cbe5e996cf887e5b3c5964e9197a610fc7488b2cae5b12845e7849f17a20fbc91e572b8d221372b94c23b0595037607080dd2e4f2f040728b2cae4b0394b735723886e2f3ab90c62504e95c7e0c08b2cae3b05fc5e057059fee2cb2807d00f17815bce375870b20a55b3601b8bc2ad5f0a545ec525d86c22f2a882c3db1795403e1ed8bc8a0030bac5e497072d793fde1478bc29f2b10fc5e74f279d2e5bca5d4c29722091e067488bcb01ca2f040bf81f10f022f145d487411d7e0584290900f17ad2ea693c82e905da2f245ec82991f291e060728bc102fe1e0414996cc8f030c1407980e5178207c4b578f0f00e22ea45e6801917ae0f8413a85210c221e040b04e9181ca5bba438c361177903965ec8e91179e03944384e91ae3a21c65e58bd510e24972072cff7178a3c9c14c8bc901ca12a47484ff781de3fdc8e180709fef470c00c83052e0e09d27c1cff702c121c614c83d7179103960778bc30456094402d910b178e0bc4793827d05322f241739001059e095c39e87411eb63afc7c1838d2e3a2f3c18496d9019e039404080152d6621c45df8f3d02d25c12b8ec05b01de0c2491e84b3004e033a800c35d01de2f141b18bbd18f6063c800571b87b62f028ffc38f0371001e002800723fd5c665eb97178a622f520f9c1f103e65c565de837117955c461b881752ac7043cab1570d845a0bc41418258ad7b03c4596803701ea2f0407c8bd301a2)) (q (ReplayFast.packedGroup 6 0x33c0f880f3165a05f40b1851f17aa171c2d8856f17a201f4b6686fa82c700245eb800f177e001c5e78057177a02ac07e8f4300fa10f45e88bcd0ade3a3a059c01d0046034406f80cf094e2f4a004c00f177e00240b1835d005202cc5e2830504f6045408986dc82c702cc5e28009060a015c5de81ff000e2f3c290800f177e045408980ab01fa058c7b1807b00fa2f1c5e883a503624ad20b1c02901ba0da40b18bc8801302cc5e28029179608bc00480dd17920be41b481638c223f8a004cbcb000e2f3c07e8057177a08bc46687150f063d140598bc503fe14840078bbf0226015405580291ec65bc40048bc708560bfc308837504f502ce0598bc900ae2ef40ff8007179e14840078bbf015603f417e862b01763d0c7b1816302ee0d741b38bc1179603d41e681bb044102ee0078bbf005600a403d807d178e02ec5e8416381662f2417e862b00ae2ef40ff8007179e148405580fd037102ce02b8bbd03fe001c5e78521015603f406e80b3165a03945e08163037305fc7a14163805201ec03e8bc717a2058c0dac6511461058e0078bbf074a4412059c0dd016502ee25786510596070423740b380ae2ef405581ff1859003e0038bcf00ae2ef402a80ab00f207dc05d8bc507a62f240da80dd0c2202cc5eb8521094255e438281770f0610ac00783e110362f3413e828723de2cb2059c1631796008c1e98bc90166007417980cf01762f1402b8007179e2ef436981b909325b648878b2d17825b5c3ff41b982c62f2c369802307a62f24059801d01ba0bcc0678057177a07dc03c81a900aa02ac07e802b002e1bf438b836506ba0f541c6834b0372045c2ae84f929bd0d961e98bc901ba0d920b1c3d3179202ec5e28057177a0d9c0b143d381762f1402b8bbd03ee02ac01182fd0c560bccb7f8c2d16590bce0038bcf09525cba0dac057177a02ec5e28363179202cc05d8bc5000e2f3c02b8bbd003a008c0da849509325b64067910f165a1ffc5e041b59792058c5e580dd00ae2ef40fb8079000e2f3c05580fd003a008c7b1851f0a422f5c5ea84b51d563fa436996f7226a2f4c07d97330d29058e05980dd01762f1402b8bbd03ee01e40038bcf00aa02ac01483d30dfa20440b181b50e2e1e3428f8521178e0e345eb8bd505e60b2c321865117a20f94229855d0b621724b8d43d3800e2f3c02b8bbd003a008c24a8499019e2f4c079910f165a48d45e040b381ba02ec5e28057177a07dc0038bcf015603f401580cd06120c0c5e58bc706ce0e3c05981630372128424e84990aba2f5c5e88bd308de19c42dc8f6b09f23d9a12fc25f04562f0a1b4c007179e015c5de80fd003a008c06880df019e2f4c25384a317ae418c5e840bb80525c1c05d80dd17920be47f140bb86d2015c5de80bb05fe0c1417c8bc717962f241b08162817701e402b8bbd03ee02ac02a81a92e0e0da405d8ebf000e2f3c07e802904f609d41ae83470f023d8c466811717a6147c5eb84fd17aa129c1e2c5c70b610da60038bcf003a008c250849917ae2f4c18394691f5a5b9a1b2c057177a07dc03c80ab01fa1d5c36c817f2e4d06d60038bcf00ae2ef403c81f701fa02ac7b18bd50a422f5c3ab817700aa1bf438b83db036a2f040e68fc682c7001c5e78057177a01e40fb80fd01563d8c5ea852117ae1d5c0bb80550dfa1c5c80881cd07b63f1c5e0400782c61c4402b8bbd06c6001a0b1c02b0866001c1ae8057177a00a4066827b06c62f12003c00709622f5c02b8bbd092a07fc2528bd301be03f405584ab17a201f43ab81770186005c79e971e800f015c5de80ab0056005c21884330a3e18440038bd302c62cb40728fb301e62f040388f3d03e209f413481771f062f120b1c365179200ac218851f0866015c5de80fd06d214c45eb81ff02c63afc0c080dd0c2202acaf3871086d300ac21884f900ae5c5c2a04365800e2f4c00e8023056703e47b64007805610c4b8c80df005610cc308843109f2147c02b8bbd015603f40ff849b1ec601e40038bbf178a044c22842579b962f62117c05710e10436183862d04f610e41ae851f23b902ce38e87490e321cfc1178367055a0c3c12b4057815603f4015810d021e04445df807901660d9417e830906060c1c5e48bcb178e2f1406e838f00ae0da41598bcf222a2f5cb708bd123be127c79c42b381660bf45e48307178a0a141848bcb06062f1c80c80b3060e2f1402b810d177e0c245e58303178e0e3c11782fd179203741b280cd00f202ac07e802b0e7a1cfc7ad87171ea60acc0dc849d0c860f121b4c111021e0da21e2c55d08de2f421b2c0b3019a04345df8111021e00ac0fd81ef17ae2f040728b2d06ca2f3c21f83c517a50d9629e8bd91d7a10e20d8c6530d6502ce3b78023003a1d1c06780d106ca2f2c0598bc500ae04345df80790222043c055802b0b361c6c32191eb17a21c0cb6786b30c9e0f4c5e3835d02d608bc78d873d0e7e3d6c3c68f53056606c47484703821e044438d91eb17a2166c30890430e062f3a38dc59b0e8e0d945e58111021e0da4abf47038ede008c00e8747019e03441b28bcb01662f140868bbf015603f424e870317ae1c6c0f7970a8e3701e440c835d20951c0e02b807903f6206405d835d0e360f541c691de8b371dbc011801d0e8e033c0688365179602cc5e28057021a2efc03c8111021e) (ReplayFast.packedGroup 6 0x3e7a001c00500062f14057800901a2039459680532d9a3c5a057c00700f601e45e38bbf0466015a001c0e5165a02ec5de81812d96001405780030163002405d8bbd03e22f0488781ff17ae03945968441179a5b8c5e78fef17a9000e0588bc92d9602ec5de800901a2030c0728b2d00a63d4c78b92270e7e000c28f825908521844b9140af81762ef400480d101ca2cb403d8079015e2f1c5df90fd1e6502c605d8bbd001203440728b2d01ea2f040f88c2c800b02ec5de800901a203945968bcb01ba2f2407a8bc102fa00145e2836706c9001605d8bbd01ca2cb400480dd179203d45e0817d01622f2c0688bc3006e037c4098065000a5bca06fc0e5165a002407c8bd304fa3df411a925881bb0394596828d01ca2cb4b6680bb177a2f2c0fe80e5165a014c00480d101ba3b0201cc0e5165a00e406f40dd81ba2f0a06fc00901a20394596800708820194887825e81bb2f2c0728b2d01762ef40c080e5165a001405d8bbd03fa0024068836104ad02c605d8bbd179607f400480d101ca2cb41ae80dd178a058c00281b9179a2f0c0588bd3221e03e45e08bc902fa095a058c0091786039425b80b101f6002406196eb01bd095e0ae8f312c5102c605d8bbd0012039459680f501622f04135817d033a0a3c41b41b98012039459681b9179203e42208bd2837300241b4910f2e35058e05d8bbd03fa0394596835d02c61b645e440df84ae2f3a06ec0bb04a20de205dc009017603e45e980df01ca2cb45ea85351f2902ee06f80dd01ca2cb4004843f0175037e06f82fe82c75ce400440df800e002406180e5165a2f541398ffd01be5bf407d40df800e05bc0bb81750012034406180bf01ca2cb407c873b17923a34b208fa905de17bc0dc8bc4815703d40d34009800e0bcc5e7800902c612c45eb81f503fe2f045de80df0155058e06f80ad17a60bcc5e780e52df22cb206fc00905e62f3c06f8bbd03fe5c6206fc2f301bb5b1c5e7400980122f1c04182f3179e01843bf9292801302b45e9800905e62f3c06f8163178a0bb40728b2d050e0374815861108822f340d8c3e7205100265ea81b1177a12541798bcf00c2037c0728b2d07a62f5c24d849f17a62f447a390e10012198c7e48bc087a70bcc5e785312daa448a1b4c0e508822cb20d8c2f3179e001c1b481b102dd0da61798bcf000e3e340ba81b18a7a2f5c24d81b086cb2ec45e14273832205ba0b1c163060a2f2c1eb80de82c7058c0d8c0ad17a5058e5ec871f0c4a12cc0f940df97922f6417f80df178a0be4312816281bf2f0c0568bd317920bfc030827301ca2cb406f86eb1e765c345e384b31f4d037e0728b2d01be001c7c98177030206c45ea42ff979e0bce07282f3165909ce0728b2d04e62f3c179c0ad2e2509ce5ec861104e62f4c8908e9921c21242139c4b301ca2cb43088f26836306c45de425fac9e2f02117c7390de507ce03080cf004e10ca0ddcf0704e906e6b888bca81cb03945ec41b18a6a05ba072d725015a2f4c0728bc10dfe40b45e7416397b20a54b9a972081b744045ea40b181ea2f040c380b12d5e4a0a058cbc3006e03d45e080f917a6014c06880c103e60a3c5ec8065052a1bbc13a91452e1e2f1cb7896bd2e2902b60568bd9096e02c405dd10f2dcd02c60588bd481670f9c91e40b18d1a12a426e8bc90b9a5b22056cbd90d1a12a407c80ad0c225b0c3118621165a2f145e7805309b213741448bd50b8e17345eb8bc12e5a07d406d843d179a120c5e880b100fa2ef4b6f805d1f5102b65ec84a901f20bf405d8bc520be1a345ea84dd0b8e17345eb8bc103ea02cc59680b1177a017405640bb852a23fa059d6ff05324082058c0db185a3ea41789237178d02b615996970c7102ae0b7819117a9015eb629128801f2cb405680b70172015c055962f001d02ae0038025002a009c0428bd117b212745e7862123d9015e02f9702801f2f045e4910517822cb40078bc5092a002436980570b6e02ac8f88bd1093a5c5c5e740ab892a1b4c2db851f02fa02b488488071d7e1bc4b7640578b8e41d47f486231959003e05680b7017230b2004c30706122f1491a8bca800f00ac0038bcf001e2efc089811500121254250849d17ae2f442b791eb08dd00260078bbf00ae2ef405580fd003a008c0048bd702c602c405d84b5019e02cc5e9910f1f7a03cc5e08bc9165a05f492340b3816200245eb80bb0166058c02b8bbd015603f40d88bc103e206e20d8c0072dc62f3a058c1b102c602c45e28057177a02ac07e830906062f2c5e381fd06ce3eaa0d8c0dd0361058e0048bd702c6037405981b185fa2f220b1c007179e015c5de8bd50a3e00245eb800f177e0074011816303e22f040d890652da106c62e480c1019a16c40de822482c7015c5de80b1178a0d8c0d88bcb00ae2ef45ea851f00122f5c05580fd02c602ec0dd971d0ead06c60038bcf00ae2ef40588bc506ce058c05d842900ae2ef405580551ea61cfc058825f1789058e0b1807b06062f1a0b1c2fd179203040588bc500ae2ef402a80ab01fa005c7a987570e7e05dc1818bc71e3609f4143806d165902c61838163165a003c5df81150056005c00e80230052470c1398275016253d20b1c1b102c506ee25a86d3226906c60038f9482c700245eb80b3001e2efc02b8bbd015603f400e802300522f4c83284a71782))))) (q (q (q (ReplayFast.packedGroup 6 0x3a3698b85fc9cf713c41b294ce9ce742c4a2a4dc988264fca6e0c6bd09c6148c3d7931a9b1303ac22a4d738bb6184a6b0c09708a9097e12f8e4299df58f426c85ce958f0c4c78992f8948b1ac41a183450386574a0ebc12903ad269e2eb8f0f033d1df620d8421009a123a375cac7035e269a250ca3308570df452e407780ee014c069921084ab12a4b95400d81a600cc03286eb0e161df403b805303fe128491f85211e2e00340b082550855267625280f300b60be44ce96bb148a005495290652bb2150266ac0891cf60b72664d6fb05cd330e22f966d09fa053c027804b236530b62ed92f92be63efa615c655060619fa5efd1870d092dce81786949283013c5b9493d928224f45ef453f89de211485085490b3a572c8269657020e44449e385410baa3cd482b853f0686498c8704c1b87f6261c20991bb133d304ea1a85d097c30b0411e4bd9866e0d5a5ebc37506ee0c140dd4bd5860a09ea5e9c1af04160ee477f907d2c3d2f46225887b0c892f3e0d7961e979b3c1caa44bcb868642da402c33910092f262d591b8978f16ac27a90ac978b20347ae87d921351d6612387d50eb24f5a5e1c40526412f0605a86ad21792efe202936c977b0efc7ba4bb183da0eb49834bad9f9a19525d2cf130da12e8e299817296db0d942fb8ed700320532355c5db0d821aaa5aac57f1e3d2d16277845f2cda146a596c6232c1d2bb636087a70f863582508c82913131d943d994cd07250f5625683d492eb32446458c59169231fc91a8c8292d72e9423a8ba292cb2f8c6774941810e24f466482d519a9247e81d8430919b0064014814e90e30304110483783e23d9240dc04f2005206607480a49027013480148119e9a46ea3ffcfe10da906b618283cc80fb01f40d6478f844a1e3606083cc8f070aa4a12478182164c8a3bfc5a30baa1dee25285448eef051428b876f8d620d6a3b1c64722ee0e423abc33b2b9253423a9c1571f851d268558efe8e8f041c0e24745982611dc6b2473f80964e1a39dc0e90096028239cd03b08691c7e1358f052a5a05a43c586b10d5e15042a1955d096210bc06794f505f61c76034829a8e37547452f47198b063722388c58322721592382c3b91cd21d8c1ef47039ca62b5237fc4bb290e54fa37dc96505120a045be46ef805a1b6618182c28ca717d405a465183324a9a315d49d0bfd0fde1fb846c8c3313b42788b128b7b1974804459b882a146a298c33b02820d6a255c33b216e126e1d483d0892b0cec7824453875255721f0c2e707564c4c24743d587d211ba1e9c31326be1ddc343436b897a45ea1b4c12521650d96015801b02990c6618c89890246284218cc125024e25d217fc9ff13ea12fc4f442f5810a017c183939c85e7021425680ce800f001c6198c1b059e30aa178c34324590af615e8cc303022db215ec18702fe2d52146c4290c3109ce8d285df12d5097e5d38441175909662f685e70c71095e5779302846b01dc17582d11e3106e62258dc110f905f63329685019d058e37a87530fea12f418c40e5ac662f82071c1a9071e15e42248f2081bf18dcb0240dd89da599206dc5590a2d02ee3ea85dd18e20d4440240b9857a195205bc02f0bea0b0405ac45f0ca902c60178e6d299d02be24580ad8922015e076809e80731adca80400f9ca61b2a005c309019d002648f83c11281001e0038dd505a63652003c2d505a23622002c2fd0d220cb2001c6770cfe12bc32a400181762ef4007925d00162f1400280bb177a03945968003178205f4000800901a203040038bc3006e40040328bc70dd608cc38580572212414a007c0e50006002400780ad01f5003e0058bc5000202ec5de8009001e2f1c8008bc2801f003c5e5800b178a001405d8bbd01ca2cb40018bc102fa002406880070466015c7a58bbe801f002407c8bd3000a02ec5de80e5165a000c5e0817d000202e405a80d12d9a0194375877b1689002e00280bb177a03945968003178205f400080b50012034406080bf000e5cec17a82f117a62f2c5e383631e923c940058bbf074a44a40e68bc31ae60eccb4785bd058e18445eb83d10cb23fa2005c0bb177a0d8c004800501ca2cb40018bc102fa03447a5400581ca5c12001c009221e039459680f517923e5400082ef17960bac5e382ed178a02d405d8bbd0012034406180e5165a18b4739836b2902060428f96ed2e121baa000c0bb177a002406880e5165a000c05b80df000202c488740018006039406e800901f6003c5e88bc1015e2f3c05d8bbd165a00145e280010dd61c2c79d8eb521c2147c308800b100d003e05d8bbd01ca127c0074001978200145e280bb177a0394596817d01ba002407d8bc901b6000c0578bcf01a2019401c8001179a3a6492f86110a3e579c75f8806800b2f0c05d8bbd01ca2cb40be80dd1792036c00480d1018258a4375874501c62f1c1ed80051795038e06d8003015e2f3cb748e6681bf03745e480e5051a2cb206ec003016e02ec5de800901a2039459680f917a602c6058970281b7000c0578bcf06ba036c5e280dd092e2f441f780e281bb02ec5de800901ca2cb45e9910f01f22f043ff8bc881b700240588f3f17a502c60578bcf09362f5c31680da815f02ec5de800901ca12642508bd3221e003e0078bd6800703945968ff701762ef40728b2d030202c40014005845a) (q (ReplayFast.packedGroup 6 0x125c65186e30e1e1fd424c86f9193a3d1429b83ef02191b8e238847923ce326224bc475092d05e61d58f810766071c1d781511d26303403f87b705c60b9482580ed100e033c18388330dc6344465c8d2d1a4634646928d1d02f209fc81b46e380f2073c0808cc11aae35b46a08d4b1ac6351c02a83e300820d9c13f86e2906731fc64883db1915201e0a8805b00be20cc4ba456782460494502420fa2e20ecc7fb856726c245c47c0851f07660ebc1d585a5038e223c2eb891d1122082c4a681af041e40c40a888fb18d1083e1078fb520962d746068bfd0066013c0a680fd020a32e44038ebf0de20e140324891923a45c444783ab1f020ecc0e385a50ace4d844488d10923b0eac2d2891d0acd223e7c083ab0b4a0ecc2b3936122e2088407a888f123b0e1c4964497892e1c3a447c5a510e20f440e3888f1a5a22460d794a4911f52940d7888d87ae34922b3d36122e23e0428f83b3075e0eac981857d0b4a168c0e38a2311222474504888f111a082c77181af142e344482990a110e2172c110814d02323b1489283d11a76034407e8bd31dfe32e46928d2d0e420bbc1de87b11ec6125c2b35303a2e24c0a9c3c4ed0a8145c61d983af295645c41d785491f020ecc1d59387070e481449d894b1256216c19b81af0f363d84adc51718a923e041d783ab26c24e1ca2c81292aca169436a83b7070e252c8b8892aaacb258453f95bb159151661c3893aa70f28545038a212b76246a9b0c3b3075e52aa8b8c85b066e06bc8b8879aa6970cdc0d783930aca22dc994530387663fdeb1e82210ba13e061d983ab1f02572c82b859d09ea0ebc7fb854d2696505a902d2052d0604940918a14a40b24ec47a812912353fde1d58f8107664e1a7c6c59d09ea15027c0c3ab076648dc27a83af1f0215d42be8f8d1fee4b144d493ff15a923ee09188fa9fef3e341d583b3246e0ebc99483ab075e0ecc7c08fc309ea15d47c692370a9648147fb94c69f1b3e047c652d1940e0e1c4954ff79fee14f486a84f50a2a013c1f495152a9656dc91b813524c24c0a7c6d45909ea15d42be8fc307560ecc1d79565077e3e34abc851507d24d843e78f5d25a21f2435f86bb2b7a25ec5289009159956f64c09009134155e627a85750afa0efc7c6854b26c13e3634b86b90d9e289c7c6897ca6c34d84a7bd4d5144d4d863e787c9231625ec9b0545989ea15d41d783ab076615f49629565077e51627c0c3b3075653dc2be9237075e3e044d48ad529a228d27c0c3ab076653dc2be81a9075e55941df95790d2e1a743678f812b7155e61df88171eba3d8435195b8aacf0edc1ba556594de261450394d184225342aafd5bd2b7154ae84e82e6a69746dc2a38a6926953dce7f88f72aa030ee4b0f54f789ea0ecc1d590570a8e29a482191b684bb07f412e54e3ac761f2435b840109764db42e281d52355534635c918aa99b29a476c81c2a95f4cac51954ab92fa0e1c47a549d93a2521e1c28a28a8d33f448f78075092550d656692f915a950c630695c72c054f5e2668694a46f13d42d59275246e15cc25790570c4e151a9cecf8d2545260e1fd93fa91df54bc5034127a73a260c09388eea73b04a40918928a70f167492f536b8b3a4ea292ec4f50b56497493a534b88a20dda991d09d256a0de298dc70105cd4c5e14a92b505cd4c4eb0e96a09fef435427a90630a8604147fb530386ee0dd4ab38bd6a5a313d4a8a92938a96461490490fca50f254410888f2a5072b4410889a4a4bf13d4873925da0ae15028c4d1890ae549661c289c0a48f0ebca8f523f9ec247ca42ac4bb10a948de27a9275246b29a4359522d947646da913c1c32b95484620084bb0b8a3bacaf74a3b8a66415c8734a39947228ea8ffd2b920fa47ca85ac1a9216947ce1df95faa3d725641c38a28a3bf1ac4b94410f821e05d28e1c6b122bf08ec5185139a1fa145a890c1130391447e273858b0a454456a7086c514bd443e225934aa213139c212887ca20b394c56450fd826a050c017509b82ca598210bc1ef042d3f3e07b8fce94831af4520506588b65a8a03dc07b2cbd4066014901884ab03e412a41ad86e206b2002c0f900093b0e0c58ec2a0c7152cb2e48a9895e22a246cc05f11b11cee36494f683cf079c39d505389da595a825c0ed2d1540b6013911ea0573b24a1848098d6e2022810c3472ac9406600b955ea0231ae4a57500f8bd24a1a804c345280900d66478ce5006a370a07fd23101fd401e32a84b3252540060749066842f035410b4ffd85f244927fbc14d02a2013c872415f83ee057a7f7c04d07d2121c20f4ba78ade3aca12fcba704be38c27f3c6af0e713f8e1cd8f849f8f05148c24fbd8b7e3c342b14fb382ca06727d5c30d0d0d3ea6a558e609f4f176c9b5931727593e7e21382512a553e562c388549f2715e40f2848e9f1b43ac4bd4f7d898217127b6c135212d3cfe2c38f3e9ed7160c42a4f6789c24b44aec4f6584de08f27afc4291db53d4e0928c989e971adc8a64f498bb217f27a1d625200e145a79fc3c31eb93cee2a78ee49e73099c135867a9e670dcc1ba930f0b2d3cc60d794e29e4f179485d47fd87ae1ff21b4c6b706d1304e2a78c129e3743949e390929e2f086c2e94f138672457a609d0a7214213b4609496f8d6a176c4b74ec1a77a087c8454ebd809a3f6a748c54d0a89) (ReplayFast.packedGroup 6 0xecc01981c70a9a05dc2dd851f1a4a014c1ae816919720f5c1ee8d2d1a22087c80991111a7a1514aff81ff1e0a01540b083051a721c541e8849f0ee21662029c0330a9a00441d58f810766071c69283d71fc234b2008c0330a9a05dc7c083b3075e0044b1e85d1222201e403d902300a605a40c7807701fa38346fa8e07172208043db8f4726aa52f4a638c3105d209f402c407780661534008805302d201e47c083af01fa01dc70640fd80661534008805302d20eac8ab91110565014e03d80790066153400891112c7a06a407081770b763e0428f83b3075e0b342a28cbb094a015407e82df05ca03fc174831b063a040c0298f0f092233ba081c1271c49014e0d48cbb02ce06ac116810302be33ec5f48b5301a6014a081c70d0e2a3d6c3b882ad021238b207fc54d0a8a129488881770b76147c067801500460554081968701fd040e348832e81ff39646568cfd1ca2157c24f80fe80f701e4019854d00224444b1e81770b763e0428f83ab00f63f842a28ea7277e129402a910b0caa03f417d905f0d2239e497b40fd9c1a381c0868cdc80f300cc2a6801122221744b1e80e10b763e041d580fd00f657fc2a28ea700f20154a39923d1ca101ee0b49157200901e688881771f02147c1d795ff0a8a12948858167020633ec0fd855f093e04243de87c10e2e01ec5a9819518b201e48f28f0517d20c1483641038a3e05dc8888545094a442c0b382eb1d4e112432a8f8107660ebc16681f702be1c3438a8ebf1eb61cd43b88109020606dc5a1807b01ae2edc6278195008a01c4655827d1e5606aa0dbc44d05623f3c0d7885c8207057c386871703ee040c0db8fcf002a008c456887f02aa04a465541679bde3364086c1fb02cd03f6019854d002217440bb85bb1f02147c1d980fd0f6e0b8c1eb810c835736a466781678abe127c918815e824f37ac6d18cf9045a5ae40af410d9c5a38946ee81fb0abe127c2ca87bf0f823d1403d815f173a3abc67340fd8066153400891110ba258f40d481770b763e0428f82cd07ae38b40fd80fd19ce15140af80550e2a38943b881098abe127c2ca40fd987605dc0b48f35031e45245ce8291011501e667d80778abe52f202cc58f00ed01567a383ef1d8e19b4819405380f2157c24f94b71686014c5a9401181c200cc2a685a50b960434008805500b20f74618405987563e1409340558066153407085cb0b4616941d983af075601fc17280ed0356016c02280cf00aa35fc0d08169008501560158167034204240bc8043879e3562008c07902ee3e0428f83b3075e0b3460887b705c60b948258d6d1a9235046a58d63045a0a2c02183e3035601646bf8ec301fa330402a801102bd016603c81a118fe14f40808f291ad21ccc02c86d6835706940d381671afd04362e585a30b4a0384019854d0b76043208dcec9170d04361d983af021a06840d2805b008e03cc0aa802300560424067817907560f3c1d7811b26a905e679196be821b0ebc9628f81075605dc1668169079e455c9ae9355297a1394086817903a642ca0bcc27d00ba0b340458b6b01e6033c08dc31b1ab1043627281d103de1cb401d90b281c300cc2a683b3075e0eac27690a1182640c482580e100ba05a48ab94b521fa08ec1738fad06364d52070c54d2062304c2e590a102ae04d463084ed02ee147c0d28f0f04fa038465c8d1103e205e474c8611021a347412e83631a5a046c7c14179a0c60f3c08ec3d91a5903862a690312142304c63085cb034a3c3c825813509da05dc0708c1117d2047483183cf024f0f6461d411d84fa147c74c8611021a308412e8ff9023630ea070c54d20623c3c13e90a100b6304c2e5813518c213b40bb85bb0a3e5aa474c8611021a047407083790e3e047e06283d0823b057c3898f451e4a1cbc10b8d4706be3fe46ab811b85d20f42086cf0708a209ac1a640e1879e339c1ec8cc080fb034c8c04033806642841d983af20a60534084810522e2083c3648f8100fa0384086811b09da46fc30e85428237173c2d190a120a6053408290311d2e5aa2086c3b3075e3e048b880332142487c03e8871041e1b24829814d020a03842e785a3004604242768b730a86410c33f40e19d264e1a03ed0a120a60534084903109da175c8e490a120a6053408296a88067083c364936122e23e041d983af07560b340a893030b46071c086805d0a7a01f46348c9d00f2016401985d7181a31fc3db82e305ca412c0f78ca3191232046458c99093a0f94175822d008603840d59136806701641d583b3038e31a402e82cd10e2172c1108eaf20da0f4465280d101ea2d248a480010932322c01981f905de125c38786e3194501f61d583b3038e0ebc0a886c9024e05e40d78d3500fa21c4836853707a2452203ec05907560ebc1d9812702f206bc41e81c702a2175c60687b705c60b9407680cf05d2344469c8d251a4634640708041045a0474102811b00f9047602c811d1226081c08f807c823b016408e820700f905e618c893502522452086c3ab041e1b24086816386120f42086c3ab1f020ecc98181c70b460ebc0a8820f0d924d848b8851f059a05e42eb822101a203bc07480f5229214dc6348c59191632945a48001021a0bbc6418367050e477438581628a6f0efc093c567024e2442086cc6918b2322c6528b49000207e402a82ef0066))) (q (q (ReplayFast.packedGroup 6 0x57ba0fcc16102f201dc09482111f020c8c83d8abf080a57bc3d2879d0e561f240ee85c5010e12dc1f0417982f206a403b8161025208441d582cd035e083c3d2879d0e561f240ee80870b8254fc2e290d70afa298425b84c114fe123c2498eb10cb219940fc420f82c201dc0ebc12910b505e61d58f8100ee08440b0812903ae1c943cf817910b629b48ff8ac882f30eac7c080770422058409481d70e561c943cf87211ec205e41db87d10daa15f44bd4179abf6216c536416184223e0403b86b9075e0eac1078179153a299c0d7838726ba05847f895fa84bb1aec2c186ce82c30eac1d98f811276071c0b4835d14ce22d4458827d0a3e0edc1eb83bd2ad254b455582670daa12d406780d1064201ac6828cb316b603a40b08bf11d7e460a0bcc20f07663e0403b8039075e0eac12e8287070e05e40d794bc82f313b4108817906fa24942a581350a2a07240d885431e6a3442143c25d042200441d98f8100ee00e41d5913f0446071c1c3894b035e0a1c03b835519fd0a1e0d7884d109e0844b1c91ff0e4225847b095fb076e0f5c36a8d05096a0c8418d80ce84bb01dc01c83af07560df4968913f1479083e01c83af248e474489f9354811f0c8c83d808e840310144044123841a3b8a07ec1af2a0101de7c083af07660eac4be8a21140e06bc03b8123075e0ecc008807712fa03f451341238f66159434d87ce80ef0ebc7c08a210022289c2be8583146a1b541db80770ff2048c9938a3282470ebc008857d1f0228845138583146a1b541db83b312fa084401c8a2d00ee1dd41ef830b0fc216142c083ab140e06bc4448885059a1a0c32c8a2f0bbe048c13e808f265e20748b4872905d6338c06b8f18824747449aa89b9214e0a1496286150d8e1a8c8b0408f876618dc9fd93cb27ee047203bc3af0756281c1d9897d035e1d941c9869d0f9d00e60088f81075e0eac1008077144e28845038211035e00e42be85810b0a160c51a86d50cbe0edc3348a2f011e4b7c1ef869d2bee1dd2047c3af14660eac50381af0422222444282cd2a0a0c5c186943d0dfa4cbc51486f7103a1d244c687290896338c01d808e80730ebc1d58077140e08047c08a21035e004451383b30072262407ec7c912f500e65038a21035e289c108888b110e0ee450181c700722854102822315fe462a03bc3ab00ee54bc1d58077114a228c07e83af040a4b4203bc0fd1f0201dc46088bf070e4d5c102894a80ef0804008807701fa048c46288c706fa294410294d481fb01dc0088f8104020ebc1d5828701fa083c55e8a9f28664e349ad81af287a09ac565952d076e0972091c21102450a1e96883871296254c49d81af2c7213948ff87210f623d849a5425d880a57ec8578508841f0e147c0820f26ae2a744e6943d157e33d4b528ac4841f080410880fd00ee048e35c874881fb0e147c083ab14da299c4e0943d293229c203bc6b907663e0410083af07560464094812300ee481407e8337075e05e4a8f816904d60de41db90268247080400881190252048c107821107663e041d591850446252c49581af06aa071c67f420f953e46144a9420180220ecc4cd83af076608044be838510ca2184a558967040a50f44c8899f19ea5a944d2420785c6183486d8654840b13b480481fc84030ebc1d9897d07664d620ffc4bf0d1507f627691850a96418c87e81fb87ce14520fcc3e9225907de39a824a83df552c01785f5237d06de1fd93dc83571304960418f87f6571a0bcd417230a4d720b3c1af1ee5049e191860f27ee41e49e5811da0963322086c5a50ffd04261dc8044820701fc17340ff894a3c2207ec1af153a04a451040e1a0c20b9a06ccd0710c902ce1d580e080f30efc0d78eff0e4239c47b0955e80b300ac00d815480a755ec90d4045835e1394019c9192c3d00461d580330a9a004481f8053008a05a402f80610192150c1e886b1288d011602c80330a9a00442e785d7207e168c10f805307563e041d981c7016601e40b481a301b201142a180a1abb20c149404045818a05a41d583b3008a006c1f783e707e6401c24580712646028418d82e6808b05a41d5807b008a55ec138837901c33e14a9540d982d2087c2a683d1019e5764a968083004e3ebc5d48d3e816705a410f854d20a640c4904906307ce01ec1e880cf2a5a020c6e58d3e80b300cc02981690a9a00442eb821f0b9e168c81f83ab00b2543403c90532062418c1f3807b114a033a03dc0c52a9605e203cc3ab2a1a0ecc1d780791f0a0f4484e83051e0a0d1c6bf82e680f305a41d983af2b6a54b4a9c88d902aa35fc00a8ffd05cd0166019805307561534008903f0bae173c2d183b3075e428402c8077930a281c0948a6680b332940b18c9100b22d2402d952d07ae322c4528ffc80b310fc2208c9d193202cc65640539f020ecc1d783ab297a014c47781af271d01561be897c80a700cc2a683ab1f020ecc0e38fe11a5a014c5fe82e51119014e019854d07563f847c083b3038e34b468c83af002234ec9aa827d297a173c2be85d702ee147c06c803d00724d74850819503122d7465c806506c207f48fb401187563e041d98033038e0ebc070801100a6153402c80551fc2408c696951d298d01662a691651a223e1408e405582d2404c88885452bfe3a9caed84a51e0a54e4952899d228d014e00883ab1f02) (ReplayFast.packedGroup 6 0x264c27380b3075e25f41d58985066e21844328655054e0aec1c883bf135219a44d0832f0d8246444cf432f882210649bc431dac563a3c8f385cf0ba6030c920405587660ebc02a4317875e0ecc0318995062e467ca5543198bb646d218bc3b3132a13bc059886110ca0eac1d7897d009e0df44c094ab026a5a841f493932a960c3615d85f52b31038e2d086d481670ecc1d7897d26b20ecc4d183ab016600ac27883e92d42038a059c3b3134602cc071c995076600e44c3830d089619141d783b312fa1ae484040b3816614341d989a30072018c07185a126f615ca071c3b30a1a0fec01c8987075626141d7897d0022264c4d486bd01c62684a1e841f133e005cb4e96a081670ecc4d183af016652aa186c5dd0bbe267ca1e89a081670ecc01c898707f6018c1d7897d0756261419b86b910c221940088993062e02cc4d086c10bbe0c3427084ef0dc21fa44ca87910f6a21f4225857d270211ea186c3170a2e1acc87e85eb2cd5038e2ef833713520efc79087630d9a112c41489950eca13bc07191f281670ecc1d5826b06e60c34059955d20cd0c36339830c862f1ac41a29138861b09ac1b983cb019e0c8405dc06b053500e603183b310c221941d7897d0022264c1be8385295626044b3854f00721b0435e89a1135209ac18c867301761054206954b06e60f2c0678e75128d00e603183af076652ac2a7897d070a259c1be8981061a267c43088650022264c18b803913460c644d0831d081a18e421a9476863b145428e84f121fa0aeca7d431984d617b4810831d0a2a147435884f1063243f218ec415081a552c0178319857608f201cc3b300c60c344cf83af295625f41c289670a9e0df44c084710756261419b86b910c2219400889930c86177401c826b017610542068c1b2a961f4c1bb86e109c2426a05dd0e50a2a147435686b109e243f499d82e3047900e62ee89a100721f8496e40398d721f5405d80391ad50c5e1d9886110ca00444c98323099a4ea434a85d70afa18d410f89a1211610a44d48d732be64be2186c06307660ebca5582ef8a9e0826b3286ad2175018e1d9886110ca0ebc10480632d2a42ec5b485e921fa52aa156c3b3075e4e2a031c3b3075e25f49a683b3075e25f435c86c70766267c104899b075e25f41d58985066e1ae400889930eda018c4d2830d13421b042ed84290492265427782ef070e57ec47a938f03520ab485e83fb134608548dd42ef9342267c4c283bf135219644d18d73299a1f842bc87eb2d210926273857f1fa9085621486c10fa61f0c6b9420f84c60a82031c3b313360ebc4be86b900c64bf2104c0630766266c1d7897d0d72261c104899f0f9e1f241078bf91349083e1d9801113260eac4c283af12fa1ae43e78829177a26a44b7865f134108261d9898700c6266c1d7897d0756261419b86b90022264c10789a10d8208243b694a9134a08542ec85e71d0a139c4ca96030352415cafd9601076e56d44c0421587660ebc4be955b269908261d983af12fa1ae436341b3868e3eda031c3b31336084c47a821504120ebc4be83ab130a1ae442f886310c22194008899300c6083c4cf82ef061a26941be83d907ba260418b8119028604d49308319132a4cf4363881d13521d743b687b90cd22f64afd8ff31cca268c11f82490366113422782ab1e6d0c66277906529e90c5e238886110ca13045aa868b132a1fe427790650faa166c28d8c1b29ea17b44d1430d87660ebc4be934d0766266c1d589850022264c31a83230cbe1a544d484b70d7a0efc7ca42ef8766266c1d7897d0d7200444c988171ce20bbc4d283d91eea0bee32f89a885df0ecc1d7897d0d72266c4c387cf0ff20ac625f83dd0d15083e1d98161875e25f403bd43d2699018e1d9899b075e25f41d58985066e1ae4008899313420df41c283d91302259c031899509ce15fc77c8fd50f5617642ed87cb133e4fe403b4063876600444c984291336084c47a8203075e25f435c886110ca0eac4c284ef041e05844cf82ad07f64ebc4d1845f217a59b40d49057033a57ec03187670f0e1112156c4ef10c22194872851b29b206341a2826306ed058600883ab02c1083e27783b313360eac4c2886110ca0ebc4be898712de267c156820f0ae615e42be81a927f24afcafd42ad8a3618340a18f6c841f11241d983af12fa1ae41fd8821134a0c8c9e5907b278d06de2fa823c82c3104cb4a94d880ef42ec4c3403993420fec2099213133d00461d983af007201dc0b0801113220df4a55913f130100461d981611f02265403b86b909ca202c3cf801113b6267a008c3b302c23e044ca81b702c20ecc10789871f022654008899b2b8e513c4d1420f80ee1ae41d981611f02205c3e2880b0f3e00e44d08995041e26940db95c713464694143cf0d22f5083e1d981611f02265403b924d07f64fec9a641f98c7e41e20b0c0111f0201dc01c83ab02c229bc55e81af070e4e344a9913f153e50cc09481f90ece1dac3cf87290f721424842907107f611dc043844909222a320fcc1af2bf647cc1db83d915aa1b5477f857d28d61c820bcc7a310b505867c0807702f24f6c7c0817900ee0584108820f03f24844543420f82c23e040bc807702521ae456193a303564db455f8983158907e60b08f8102f2084403b81f9158a130467a85c5157e1f24ae3879d07f6)) (q (ReplayFast.packedGroup 6 0x2da4cec0131d9a13442de43a5802642f40e090ad08be0e945d68eab09a22626048848e92eb029c8ce804b0a3525ae8ce95c692cb0bf44a3c0eb0659239647283a52179239605a85ed1fd1237e85696630d5a231245fc0132d2e179c45f95c691a71fe4a2f48c588be02d46548576917f02d420b82c1073a1cca45cc5a10d5a19342b940b78026107c85e81c1016d22c635988a380263f3244ac54f110f004c2d08c5f0b3121d610f8f5090d7089493f4861abca1fe2426c5a10ba1203e35386468e43103428a454381f23e8a1f2d56302dd0f8e4b58b3882a72d5c0c38cc4827b0f946638ccc819706040bf8b6e8193138cac040bf8d62150a03cc43d1acd0186202805f8bb63a3496a405d8d62146a02dc3b917e500d686e81ec804318ec5ca401d8bb6340a009c13d00f2018400e80cb019202fc0108013112a0e0443583a9079a228c1dc897512ca10f421f83e302a600d421488b90a96153421088c50c6e0ec490c84dd044a355201ac05f00ba016c01088d30c6a18cc4a0819d128e00d20a9c05f00ba262466f413da3f60072030c01d23f6017402d807900c2069203cc89507062132030c20300c2007402e805b0346086c08c8145027a44442be859d0b4a0ea443088bf11ca01e4451413d8232007445c88611162138c28383af0f361e9443a8f610e56077444a80c907520f3445183b91cd20b4c6cc4061803a017402d813d017e017402d822701ca213200ec887003a017402f932d06f20edc940805b070e21340d181a50232080c0a991fd00c2228c824821b2c26218445f8eff035e203c390415380ba017c0a9932c803b017402f932d003a054e9e2950c803b221c02f805b070a0e1c435884d00c2153c15088b102a6017402f83790da647f445183b700b6007445f885b0f421e6c3738f612bf606bc430829b1e2e0c2c34784b70d12237a00ec05f00ba47f4940805b003a584c0e1821b1a1606720a9c05d00b60464094819d04362182030c387109a017c02e8379250201840a990630da64df24bac06100be01744ba498986c636f24c1c3a90ffd25d66df8ce092cb017c02e805b17020d8c5a7494d850a2dd24a3c0cb017e3f2249ac5df0ec50f8e02f805d07c63712496c40509c620223c8c79119cd247635a9300923313bc7374915811212ec2018480917b23ec5da88bd1c89244e68d83631969244632a83032c5923ee7198bab175d23662099238915b11244b4489183820ed2447c0ef0336287c28e488da7824bba431c8631801221644281d303a231f2442c001039e303a43fc081019d218e5ff81d5039e2faa42fc75105ad2176b6981ec907b487421048339c7a392421d8e54894b12945f948079c160f746b847f5835e52ca3f4cd4f1866074469447d18a86486c35887b48e8b1d146b747c1861e0c544ff47bf8d6a1adc55047bd9cda146a3dad4731f891e4671685211c3d1dc6526838113951cce359872f89fa13ec017472d94a60e044e8472594ba0ee453d471792ce0e044c0471581ae00ee01d81008e270fd4ae4470f97c625945f2847919ed1c2e52e838113ad1bf64eb8313136d1be60c586e3820a05ba370c28f24b51a462f3866d185518ae2888ea88c3b177ca4645998daa17447e785ce8b2b2e1c306458f880651ea2c2c06b043e03ea2c0c95f070e28ca2b3c5590e4d1596131829a83e32d345ac81f1169514f60c0817b168d14de62b8185169d12961ec83b707ae3014639449fa4560e9a24ece811e3a0dca08bc4fd022d1266041929487470e8c53444978be617d487e444f9d9a514c856444d83b6424a1f2c3631af5014e0298ea687c70d8c67543bd80b6011cb3b43679eba2f1435f840514910d8609881ec86bf0dc45ea432f848e481a096c59f0aed040608081d302590c7681786d4862f03e426e42fb899a1a5424780eb00ed058618782430c5502ce2058a47275901de24792530915018e2738055835e2f4201cc3b300c626840b0899f00aa00e42ee8657134500e61d98161133e00e44c884050022264c03189a100aa138c1d7897d0756261419b88090d7a0bea031c3b302c2267c0088063132501561d98055130e00444c980391322138c1d780b30d3e1b0435e89a1135201dc339831702c2267a18bc99110c2219420293dd0bfa26543ed85a10f461b542848309240a39d4067821f0ba505861d98011132602cc3608161134101de1d98011132602cc36089a1007226444d283af12fa266c67a8076855b3b2c669844281670ecc01c89910022264c27180b322960ecc01c8991075e25f4202807780ee267a059c3b300722644008899309c60ebc4be83ab130a0cdc35c89a12322267ca1483fb0c1a176474240638d8200e44c884e3075e25f41d58985066e464202ac3b3007226440088993075e25f435c8e7280730ecc02a8063075e00e428a854f295500e61d98055062e269401c8987075e25f41d58985066e1ae4008899309c213bc15693fb133e02cc32b89a10d820c642ed8f2c8167261c4ca83370d72268c0598816862f0ecc01c8987097a1a141d983af12fa1ae48a7405587660ebc4be8055269902ce27387b110fa162c4d4865f25b6268202ac3b3075e25f435c8817076600444c9831709ce02cc1d7897d0756261419b86b91ec201542ec85ed0dc21b044d040558766018c01c83170aba0c7402a89810022) (ReplayFast.packedGroup 6 0x4a56787860e8a8b13d4873857320ae4d942a2528584ca47d2933c40b1011498e358834129fd24860d7944491db23b449052618d5a59b26f5c3391bd5496e209860ea4a7199c13d52478afa341279ac57d1e6949062d0924094fb537c2e946eb8dd629f2920c3a30da948f62f29196a473104419f8f20a46315f4226522d8a9613b439092929e173c2c915c5a10ffd389619c8e24a43f0aa48a586a522d1446688c810c9d4f3324753521b8cce153c0be51898d5a16848c4521981860cb2070c0e10549484617e82a2a4130c848fec06b054947ee38491f98cde119a8fbd517029d47962f291f907ce2a2a8f1c02f196a51ca1bdd645060e0dea8eec6af17ad47263328667238b332c06751838b5646da748c1691d21460627c944ca223104488851739802145279dcf3b281945c60998cb4a2cb0aa4b3f91c50c9144e689c92f8a29f1cbc2b95147980243f289cd1a50afa588a89bc1970b9d44b62f485eb1e41449635786ad0dc62f5a888c5e508323eb2885cd190ba543f667a93d088ff12d423f411da7ee183c83c811ca1bb179ca9c50db82d62f5a859d517034542bea2b81daa147106465a509b805e32d484bc40f0c0d3206307840f190142462648492a11f132434a508daada104c46c86070bd633d2845c54b01b942162f480528993134426480cea103030c11250759dae545a01ac3ad006941c62718e86a0db0efc99e504588964e9a50cc4cd14320bea81fc1292b0140de66780cf09a21a52817ced72a7140b61ec85c0a04f161c10890eca0174354803d2652c9a070a45bd18b116e4b7a7fec4ed0a8d3fe693284ad1fc13fc60d081a5008e3a527f4d0cf2c4249927f0c4ef2cd93f6e60086b29fab415c1ba4fcf89de1aca7e6c1af27c93f267ad802e9f8b011c28d4fad980232e27d2d26710513e0e0c883769f030f1c06744fd89f613f423481c30aed31ce00d8c729e43052c7904f799ee6145c28a840d19e93dce2788c0119ea105428e4f6d8be21ab42f78cf50a2d2fae1a1928917d6165a7b1d08d019d204e2458813091d36266c493d68c5b18b42a24f47a0a63d1a7add6550a2d3d1e20f90308a771ab429d862e9e8b331403482a09e6b11248494d07827e341a796c10703913cae2ee916a9e4b087c0054f238b4a1662790c139005d3c6627183689e1309ac77085310ead3bfe2c584e706e60ddc1db81591ef13b861a395e0822f06f408b4edf8cea19cc0674ec58e5e1d5a760c165005d3ab681095889d57161c8764ea78f021aca74cc4f7198d3a4e083814e9d1b30043904a1187863bbc2c181af14211dde2a787769ceb15248184e738afa4ef2736c2a9259539462c18f5c9c8b05148cf4e338cd619b40674e2585523712706c23b0591381e10882578112095a6ffc6b522e537be2d887fe9a430aa46904deb85524b6243dc1af09ce21ea6e2c44b09ce06bc77085689b7f0fec08c85189b53156486a487b90f634526d1c2a9294535fe22485789af71f4c3e294a29adf052c09c8d6b89da331a6b3c3fb1d7135862be85989a97051485f4d478b3600ba69ed29f2d412ede2d58bb69a7303048224d2586360c840674d238182089268cc0c304412cf62d780ce9677478c68c44799ac6548c6b643e38e1e06041f18b3d08e611e459d4d1da83a1b5268cd0931e15344622f8cb09a1758c46a54d07a13202c2682c7272125340e17e832c99ff0a84805829c99f70a8414e804920151866356861899f30a74b7f82a0806b37fc79d813f0a9e086c28e85d70ba2013424491e3006933de07580a482c3176c04481608f7b0224608401380261ef224cc013093121fe009887e8fa3004c3e8473380261cca397c0130e5d166600985988f6b004c3da44978026125a446c013111907f600981fc840b004c10241ef802607ba18ec013063933d600990fc80f7004c03d4ceb8026426a66ec013200d29160098a4499b3004c7e74cd380263b025b9c01316e5333e00993a0975b004c5d640df8026037a179c01305e51e060098780999b004c8484cc980264982663c01329a51c7e009871e998b004cb0448c38026230a3abc0130ead05f6009817c8b7b004c2de4cc180263d1a159c0130565002e009800a8163004c0584cbb80265afa65cc01329e932d600990969967004cb174cab80265922654c0132115086600982189947004c9c94c99802656da645c0132a69232600988c89913004c73a4c838026552a1a5c0130695320600990a298fb004c9314c73802640b2634c01322493166009910a989f004c9524c3180263e92610c01320d90876009821c9837004c83a4c1380263eb2602c0131d59033e00980ce805f004c0174c01802639b25ffc7eb0fc12ff61e4902297e317cca394bebac320dd25f4c343079242da5f2c2110f92582a5f1c5a121592f562d096132a0615da5e8c1a90aed2ede916925c976b004c8474baf896e39aa5d5c5db0d8253725d4d0470aed2e0615492ba96df44341ee90de96bb046485f4b5b802636bc26686591ac2422a5abc07716ae027a5acc4cd2752175c22a80e91fb601dc5abc01b1d65220e0d7888316a742bcb0f485f90be31c25a6d08329d52d2e3be848a968f4a14121830f10bf217c3ee4b43889646a22b1d24d1dbe158a1c9c3b707252ce6014948a9447176c9a94a1788162472504c3a12179281620689db882a)))) (q (q (ReplayFast.packedGroup 6 0x12fc86f4e53ad762b72091c9a515522b1453d895f02462b42381ce530e064414b5fc57f15753d1e4ff8ae514f62974554919515d12a6e2a48e751f223d1a521c5491cea0f9c7a3498b8d6a1d22489ca431536262c0d7891298ef403463b56bda2ba228a074c0e909195aee4cf8abf14e2059c52956b9854a189414d567facfe296ab57d4e315a15aa645e8b2f24415a8e72e8a9509762b42498c93118995a7631f901e894f129c26c4b2f8a26575a141c283165d5a464e689c1138e259c47e8123139d09ce361825304e55a3eb1089d49c23389c2208e16973338445cc843d08823872708ce15172e10fc70852ed8952317263bc5ed194109ce225827298c72cd4597843d1a12000463b81d118c532869768e99005d325e8f38c2a992b110421f8dfa98f3328464b8c9498ef31dc21e8c789d4317b48df477b9d421dec26c48f9972a001c47c568b8c7e1822b43c48b21c222f2b14d6071992230a705c4c112a535e66bc89fc94cb29941458b919722382c21f8e029cab17948924bf7812a137249ece3d1caa11045dc490b818601da484c8fd2c5226f20adc15b127924062f8823d06062fda2c7c9091216163c480428390c60a0c5f64b99973210ec5cd4cfd9aee05fc67e533994a62604528933914b92546311829a926310fc623492f9262254425e892ead0b196c233567f95ce2b644d18a792cfe2b0ab41c95d07c62a4a7b7cf6f140159fe35a8166926312ec2608930acef10348ae8f20acc70a6414980a8acc3571c65187089367397454a8aa92a0e2b4247cc9b311f12dee02791f694cb2dec6d2843f1b3d26d60278420936726cc4da896314ca26b26dcc57f1df12e165c2828505122e425c2cb85052236e2b2fd12307f1054e55384011525032e0658152acbb1efc40e8ab5154e2b3c9798ae6acaf1b147af5655a6da2a9ab27ce3d1772488c22096411ca9093e015801b029d08be117824ea2a313548a88c80ac1f10c412f4d7993da583c4fb4cf385220a3c1448d7897172e2c21d8b8c96a306045a88441087a33ca400c4c1100159264e5842913a558ce55b8ac50b162ba2b18c94512c244545ef533989821ad499c562f8d5e0fe2b14c15b139558960ad8a52ac472a640ad8a48ac43271422589ccac3f1f0c3cd4a65824a583a4f5ca65055227aab07c405148e46f297ec99112762a7c1068b0925f9582e15489ecac13267c5388a53008a2afa100c5dd04012006400868aac0b0bf433d5601880246b2a3ec40528fa4b52afbd10107f157c635b880d0fb21014af4c5fd0d4a452aaedc4bd2bb5579e25e95e188020ab2059c5db0165576e200842905593e362a681691f19574e66793caab9332d464191beab7b592c2378eb31a324ef2adbc4cd16b6174a59dd4df0ba914fe2798b3a83bf428473a904d2b96167429f93c703bd55e66d7866702f955d6ab285a1175212bc2348bd50056070aab2c3c901c52d363ea87eb169a46ea43ac6730cea322443a80ceaac7133422a93a8aabf13bca5283e90af1552e1a19065190554fe88383bb999232e2155c2ab077554d618992b6aa570f5c343552387f64e62a86cf15013e133c2eb5503ad6a2da485d8135028632d286cd0d906b54dae08c958080bb01741ad42d787ae0b5a818c54b20612d5e2a690b9099a4dac9d4821f16ae115295cc54d257153ee2a68f22a5d306bc97449838b4a260a2a2c59d07521512a7ad0b91e2a4ebaa6ec5e50e654ae610d90b8a16b25ec85a92b8a9b302f4062832ca9ab490435954d3ad6a5a547b99664a99f037c9fd8015004e36bc20e54c7aada451aa5bc63705f64f5c2578ccea967153c28b81a309e605d206fc0df0d5e556a6c4cd8918095296277957524c9528e1fd9672a917103c700547b8bca46faa35d2170c1d51662ad94fe941b12ec506545388222322a23ceb303b504de0a38137196920162ef8804954718dc2668daf05f64f5c9e68327095e033a540caa306322a0283ad075029d511662e84a91a32578a544d0e120b1245e2608a8885f30be413d48eb922e23aaa19cc01057247d2a0ec4291bd144b685d96b5225a2da2313c4b30c4d4c0e3589302a5b3317c96c41278c6e049a842c5e521094f9635c87cea77f1ae4af44b5b8b422d6a88fc6bd223d4ebe26684928c570fac31546e1806e1b8280cc02b2031425e2f49096821f0db4087530789e2533a975c6b51015291631b95f08cf300ac33c4235868e291206bc0d704691aae35a86aaa47b4c1c9754cb38676561a4cbd697196525de3608978929f18cc91e48f1929e23c4109899691d723ac4bb53ad897a39aa9d3c04b2675182e319860aa743388c5d0843d1c354e4e0258047262e0a6a7fccfe108d2055c7fc538f86360a72920c6b12482584a9c3cf91009e108a9c0c6b31f221444acb537989da42848298139198d026604c8050a6c3155c443535999923f6a9abc0c5093545668ac84f5198d4d4e2ee876287ab3b1c1ea8546a6970d6c996c6b1299e4c0a991d0230a9a5acc7915263885e498a981c33f1e42166c46452f7896e437a977c4f11e41421e132908683bf077c2ea52db8b4a175296cc5a10ce619d466652cb82e258442798516a57f139c2c58f30a54b00ac2345087857208f2680c57f22113176843902297ef12a433e4a5583b615da4f3c9e714a9249e49382a297db31745f68bf71a01) (q (ReplayFast.packedGroup 6 0x244433e8d5517ba5cac28d8ca300925c4431c82f8ae2319b4b88572b8aa2497ab88c5170a361564651804912a23a74b79c1750339355683c86332b8e550c61e96d10092325e17e829a8cfb0ea41d7804306b61abc358891106820cfc26a83cf076235541f996d105fa19f4a2c8c8f17ba325a647d5430e3a30f233ec4d50cfa323a6aac3a9075e010c1ad86af0d6224442248341067e13541e783b1287a2f74647841b0f7e5be470a8e5d05fe26949cc8a94991f0f3c28b851b0a964674651822300922e945a7892f191e355461c96e983aa23d25d2c54b02d919f628b851b0a96328c1118009009205b45a04043974a19dca1e804307522f7426a83cf075e50f42f7841b1e8e5be472e8e148bdf0d648df814b027217c466485ef1d76031433e4ba586b22e94021933f8bce4e04ae3404387520f3c021855117ba497e20d8d5badf2385a021c3a9076205140a582230ab25844b7996e91e7a03c40214ba589aa0ea41e783af2e524cfc5d283f3192e179cae3804f083a510c1f49710992f18e420d874487e7438481483f3085a30aa5d2d33f2e520ea41e783af0762051409c82231ab641e42f395c72d2e10442898f212dc20f3c7158c9724be15f40b6818112be2584486831317495b8614c8d589c5703340618003065a08cc14d4d5b844613541e786391c56356ca38892ea67f5ca41ac83a9079e0ec4a1e85ed1d424cfc11191f70ab65b840238186ae530ea45ee572782f6337ab8bd71714c140ee81d8ebb29015c96555913b1549351665e83631a8914f607d80ce8a6f14f429b5723a54e29f2b90cdd71b2e0b4c61a571f9a06550c14e571d8cfe5a266819689060e0a6ab8dd2a70bad5c661c18a5a95a706fc27d84650af12ae655c8ad2ae2f28fc4f4922f152546568ca8a749bbb154470b97171bb946564fd8adf15c6465452b5717880a582a877d67315bd17fe2ed861321de17fab05caa72c16299ab8ac4c1159d58be358962e8e8b388c3a28e2a9b0f29c456e8a5313ee361c5504503901a4db48a587d90a055c4e2f986ef8dde5b12b88cc2b019a5b4233fc0c1018619fab63c67711460314b63570f8be6555290cd36d1491484690c83072421486633f9219124d5c360799222ae1701ac10f81a4a73b2a7c9ce8a9d0b062aaab84c0f906595c1e23283f8a73b2a7c4c88aab273a2922714ca9f155212fc541486b8aa221aa5d0c1af22f1298e5d08e2b087e388a489c91314c52e7e5cf8e21087e38a2b82cb97186a44bc045495192a20a92716c5510b661c0c716533f8836135499f96f9adee5be4550533f9c2a26cc72e819725063542483c9071555324e5ee8c929bb7202c99f8ddaae0729c456e951315ad2a0635a880b28fe3ae43eb84051501292eb7b96731bb528de52583bf078228dab80d501153a5bf60d7899085f30a9417c82a09bb72a9c54990711569324e5388a5315b20ce464941539c2e054c6ee49eb8836135472e8e151bb6054e0a996f72df227aab7dc6d90ca95be62008405151d5bde20184051505591e43b82a91149361e8ca8ad89a5f29ac6c389ee992729c47ff89f6913f227c4f64c3dab8e328c4884b218e0616cc5908d2f192630f40e9899313524cf44ca4461a60e5b3cb508461253d036661380d8960f256cb238958921f2aec5558f191351241ea7091669207240c487490584462c1a481c903120e43a448256ed8706297aafbc92512c223d49ce8952a8e3082cb7250e387062972713cbf32dc92c1e35a88f1160d387e35696ab180133861e782232de22f745a742bd879e211415e4b9d95c62b342c38ab28e8b10ec70d470f8e1e05fc3a24b51870628fa453cce12dd9227e5538fff14cd22765f988f491371f64871485187c621266a98986908f0f3c43d8bdd0303339c0c08b9c9083389c5ce843f1c3d20fe5a88b32906b20d42e994752bed20d6b209470857b455c06382230b6a20d45a782bd1136227c44e88a6906b20fc4248851108220d45088846ade71c9c7f04b1f879e088c58f8187973a061c6ab4b1f87061c6a539c90d125624944ae8b1f14e55bc6495892506720024486892b12b2257435a8ffe99af268c4c28995130225c466b89869aa7298451f8bd3150d3386b728ce1087644bc61a4ce19aa605fc67056ed99ca05fc6aa56d78d6248e428a43d38012243447a895f12a608441e94e11818209ea5b1ce1117392d3e5b1818702fe2d3a5b1ccbd03022d8a19ec33d11921bbcb6b53478d6a4d1a8add15b11e95bae6519554ad9f00acb6756e9879e156407296e7801224fab72c38313015b8e5ce843d1c3d24fe2d9893f1c595b8626a855b125e389ab44c32d2d115b7e63890f515bd21ee4ae88f5128a252c4958959126621ec4864bdb9322299c4f68a83153a588c04481af17b55b769da9580a8e351c41fc56d988ca3f82b04d60915415b5e35796c511915b56567858715695b4e8328be7005d5b46161800280c7264454e8a671506018c54c56cf88ca5a82771caa912be26945628ee314f55b361f18a61130e2a0c7718a86808b2aa452e89a5158a011453d56cb930e2a0c543804514c153ae9b68a991556264454e92bf14cd4faea7593eaad931aec5ef56c78be63aec33f56c588ba195284fca5f1492293c84f8a50a85b50b42ba5631ac62257ab61ca9515b62b840598aa8ad772b0442d8aa4a20b) (ReplayFast.packedGroup 6 0x17be1d48bdd079e0ebc1d885ef21420d6ca5986b106825a840b8853710f6213c99645ef87522f741d783cf076217bc0a581452c223f8428988472a1a060424784b72c6104f6a1e8085278e0fa41148513027a1b7c2eb4229810a0d6c9968722827b1ddc2898f210bae099481e829a822350f4004800d07620ea473a811100ba052c0a28fe1027a3cf436f9722827b39d41d48bdd075e0f3c1d8811902960514b088fe1027a12dc0c3c0f72c6104f624580a710a221ea088c00d1cea0ea40048bdd079e3ad43bb811100ba052c0738f3c822339d45cc84b7094658c407b95a1259605c45d1811100565bba07bc1810b9a2d3a033cc630b9a4522004d5ed00120ea400685ed201a0f3c1d783b1027a0d6c358833f06822444114833d08be4484033806901ee061c74782af043e38ca157d53d0ba5019e22f83cf17ba019c1578f890c4621ac747804914c521ae31183cf1c350abe5ee83cf055e3fbc024829b05fa3a740b6883796822272157cbdd201a190c30883cf04fa061c6de8f550db20aba033cbdd201a0f3c1fd818700ce1ede8068e328f331f3c3c2422987520ebc09e835b067e57b400486430c220f3c1d8827d08362f743cc96f91b7a1b641144799a01a19ac7c486230e8a136415980f312a108a66cb8dd7055e5b6c67b8df2827b57b400483a90bda40341e783af07622f7409e86ef136a08a40998141005e19b413289eb05361b7c0cc954c84530c5c114826913d62542114c317192e21aa09ec3b107520034af6800917ba16ec1e783af083604f40a080a7045230d470b8d97007a09f40cb818d0332354466f8b97106e055c89742afae420abc6eb4229abda5be209ed5ed0012106c1d783b107522f741ac85ed079e233412796f9045204f43598e810caa19acac842298aae385a09ec5ed201a09f465086b3077a012c27a829b1e5a0bf4ad48e9d1fbe5c845a79704801304f4806876f0a36003485083a90eee17b41e783af07620d6c19f8341265a24440b8919d194601244a8866d1d3a413c5a08009113904f61d4800d0eee0f3c1d783b106b217bc0a596110f3219b413288ed2cd608a409e89070f6e5ca46cb47b7880628fa114c3b1075e00341ac85ef07521ddc0a587990cda099447696110c220f3c1a7827d0f6e5ca411448ed82961ddc435824b8a22154a114c229014e59ac61a8cdf1b7a00f41b1825b11da1cf4b728735147e022412547b7801a1ddc0a583af06b21e6413285ed047a19b42f783b107f621ac3db490794a60e0c4ac486b93d60c5c14d47b7847613bc287866b0b7233ba3ccd00d1802154e36e861b19fd0fce53882a913ed0f4e1f991228087387c28d400d87a600341ad83330086457499685530ced16d6249849101e633022a9c3a9075e50f427bc7bf1b0e2f74af8889e87a700341ad833f008645741d783b1067a13dcb8e83b1075e010c8ae800d06b60cf427b932d07521ac4357891108be448419f83411aaa0f4a27bcf550092019cafc43d381ee45741e78187009a0f4c4a8830b17e6267c3df87cf0ff21a1caf8898e87a7348c74e8950830f117c22c805101221edc5cc80cf05fa5ae207bca392be228da006c0f70cee0f4c00680f7008645741d483cf075e0ec427b81330282228c0c38f5500d61b7c0cc95f90dde00bc4da96e127ed061e02180f707520ec41d7800d07a613dc0a08133030e0a6c17e81751d3a15440d244f7844658442a9824f119a330c27b80e5008e3cf418b80c1136a179cb6844f7879e5b9a18bcf55254e124a006c0f70cee010c8ae83d307520ebc07b83f309ee571c20b840f076241e45ee886b026600bc2f381870bf211c41e7800d045209f46cc83171eaa0a6461d824d1be90c5e4208e2b062e0a6a006c04301ee0f4c1d483af07e613dcae384170762046483c83fb17ba21ac099818722ba103c01781770bce0d643cc852f033238ac14d8c2b28120c5c224845f02ae00320c3ce67030d00361e7827d052a16d45cf8907001a13049b68912801b2e6c6728c391c3a00346e14907879e4a0c6a2909e90d7179c1e782230ab62334b6882fd1ab113de07b804322ba0ea41e783af076218e45ee84f702660504451886b242113de2ad8e2e87a703dc0218145225a052c09c863919fe399c33b8187ad7a0c1c00140f780860ea41d783b1287a061c1e987bf17ba03dc6c3965d2746241a07bc3cf0aa250f45ee85ed09ee03dc435cf5500d657e437789b481ef1544435927f01ea03dcb5c884089ef0f3c11196111986355c673817f127d0f4e1d483cf075e0ec40a282230ab258445ee8d5719ce05fc1e94187875250f41ac804322ba0f3c1d783b10bde206c5ee81871b0e3d1c27b867d0266050474c9159005e4cec1328f5528120a6a33ec2232be24bf227bc3b106b2156caf88133028245649ce4187a87a206c8ae85ed0d6613dc27a8f2d0cfa061c0a08c770cda09944f5829b1eaa01ac2498cc1092127aea04832d120b03e42494187844623348fb83bd0096061c8ad467d8bda50f440d855b13c606645cc825512a117be1ac8ea10bdd010e1d483cf075e0ec4021835b0d620d0433e8e0d17ba19dca1e89eb0a3624148ce872316435a840e18b208e471c8cb0a8fe893d727ac7a3490597ba0f3c28b854b2de2241499c88172dda39c498f467d80860d6c1a0833f0d5e1ac41d483cf075e))) (q (q (ReplayFast.packedGroup 6 0x60607b8511025a060417c8f0719f506061d883a9075e04b407b8009030259ac3468186803b203400e90ee830f2f74289818721c2242c74b4187879e21020c0c2bd0a2604e40278f2119465c3c58f96f081ef06041d880f7119a093c00493fb023204b41d483cf075e08a47aa80470dbe0c5c953896d1e7a3a4c2e980c12af60b0c0c388a70bdd08a61d4800927f60ec407b88cd049e046409683cf030e0be4814868d1731061e4f38a371472176c2028a470bf906061d880f7025a0ea412783cf0ab62f7481483d3254e4d8a07bc009025a052c0c38e7501ee332c67f8f3d05f200b478384350a1e488a07bc139030e39d40b8812d07520ec400493fb02960f3c1d7822917ba092c73a80f729ea43940c040f79cea0f542878b991c1a133402b80f70bdd08a60c3814b02720d6411486df254e3cf42eb80bd0a1e22c2114c12d075200241ac83cf17ba05fa0c3c009030e332c0a58359025a0ea467f8f3d05f208dc1e78bdd1c5e15644f193a0830f052c09681870452092eaa98f3c84530ea4004818727f60ebc1d88fdf19c105fe347817f05360c1c11b827a830f0ea41d88223029604e41ac83cf030e0a6479e80bd1146356428786b2830f00241d48bdd029604e41ac812d079e0ec415e88a302ff1a345cc8b6313c6448a096c0090c6a0ea41e783af0762195c5ee817f0452061c1258ccb249e195c31a943d06b6106c3588341025a0bea125c3b1009e093c41e418787520ec41d780090cae05fc1148bdd0c6a0f3c307824b030e3d549d78bdd079e5be464687bf06b60ccc8e1889f0bde0494b7241878c6a183c1d783a90cae0ec41ad82a50682470c2a98cf7099a061c2454553a75e5be42f78b97030a3232125c6350c1e0ebc1d486570762332c40a88cd059204641529409275e5be46eb936d2c1508a65ee83cf0ab6088c53994711aad05fe1d4800917ba18d41e7817f0aa6092c27b83af07520ec41144181830221ea114d0a10cae18d4a1e822906b60bec358834102e25a8429b887a8aa705fc1d4800917ba0f3c02e83a90c6a183c73a83af07620d640a59611199633fc79e809f1d024ebc2f781810a1e154a2f7c90d12b224cc201972089ef01247da92e11e7905fe0bf824b07620ea41e783af0012195c5ee80d9044650f41ad8341265a070c8ce8e272de1092e1ac804f049505fe02e80090c6a0ec41d483590272052c6658cff1e7a099415e84851ad615620bdc17b030605fc62b417b98ea05ec65e44a78442175a251c5f52d8d12160a5917288eb3a7414d43ef81fe10da1ead1012c82442c21b43d3adc6385a12cc9430852255a0b6d7212e0900366a883dd1be50026004816d001a19da10bc41928a500361d783a9042e179c006835b0d620cfc1a08d54801b085c2f38009001a0ebc1d482590e1230ac33f8d031d0212a425a829b0dbe174a12cc04f06b2085c2f38259001200341d783b107520fa420e848307a61b7c2eb819916f50f4e2f383d31152000c130823c87a7179caa18c972da1085e12c8009075e0ea431c841b042e0d6cb8989b484b300241e982590c725aac20c841111920d6c28886b287a7002400683af042e0d6c423921082db002433b80090752571c31c821706b60f4c0b64217875e0ea4357833f2da20304b8f416d879e2f743a293a10ca238ba09eccb50c190446ad08e2680cf56845d19264801300341d4800917ba0f3c1d8943d02221efc03383fb027a085c1ad86b106825a840b6421788360fec3df83b1075226d4832816dacfe59cc729413d88361efc9e383e91fde26d4210835b002e0124358812d055e070c09e8175034617242ba967f2d3e394a09ec54d244e43da096d3c7025a3ad42ab8840825b489c0b683d480cf50f408887bf075200245ee83af0762019c096835b0d620ccc1a096a1122504b6033943d001a04443df83a900122f741d783cf076204b47aa86df09225be47098c350d8e1db4b8b84751c2a194407984a70ba104b61ac943d0f7e0ebc1d485bb076209f41f7813d02ee050402b84912df2365c5cb8c350d8e055c03e87791a561bc439882171aa20f7c10f81890b9a3f0480982d50ef604b47b78e18827b0464a1e88cd0592121402584912df204f2242c14f0216154a1f7c119287a122c5cc96f92d72502417b813dae4235e2033c3a9075e0024a1e811100ce0d6c19984f680cf0ebc1d880671eaa02142248111287a00341d4800902320d6402386df027a4a9c25180f3026613642f7889d20ca00bc1328900827b124c2eb85d30332093ca2b4067810a50f400681110f7e0ea40048bdd075e0f3c1d8813d06b61ac41998341030e121402888c907de019c476886b08b6244eb3f8e532746227a476c54d2622404c0d34067896e0d0403385572c6205c492840678d621efc93185c70a8e568451d80672cfe394c9d18990830f2e6476392271d6904f60428449022250f400683a900122f741e783af076204641ac813d0946061c0998141199217bc435889d20ca00bc132823d05ee0a6a44ec7bf2cfe394c95d881d2c161e8c9da93ba90d71efc5258c928bdf45649844187894612dc5ee83cf049e11bc2f79611030d17be8e695ca827b2e649b296b92812124a088d43d001200341d883a9022204f42f78049108e42841ad86b10682145c9e896a10f763ed453e8f3c908f051428986df2e35) (ReplayFast.packedGroup 6 0x206a006c12d07520ec41d780f702222f743df8177079e0d3c13e841b0de20034b7c8c93186a2e5c03e86ed0dee1cd407f8df321de2a044b7923281ff0a5417b8d971b7a5c84895400d87520f3c1d78009022203645ee812d083614cc1e98b990b9a1a4cb7c800c81a70ea41d883af001203dc08880d917ba0f3c0ea841b0bde0ec41d483cf075e002407b80d903aa04445ee8177025a15340698f5508361efc14c80ff0a8a5be461a8d971be60b544f08a0113ca25c40b389f081ff106c2a683cf0a664d8c07f835b0d624c448098d5881ff15341e786df1ab1034e20d80d3274224f415280ff09a60c7c0f941d58a9a2d5c6d78185899a175c0a9c21f0b79034e341827d08361bc41e9853301fe4a84b7c802d004e30d45cb82c9199e01f40698dd71be61bcc17582d10dc904b61d483b1079e002407b811101b20ebc5ee8153030a073c31a835b025a4f5c17d8eb52cc5073e0cc86df2172497a0c2c3a90012044406c83b1075e2f7431a8ccb054204b417a82fa825b0f3c0964153875e195c31a83b116ae04b6b7c841b1c3503660888009075e0ea40a9824b0f7e2f740c28d8710161f5c06c9725232a101490940d987520ebc0c281110012054c12587bf10161e7c1e78bdd1b0e04b407b86350762036412587bf075e0ea41ad86b106660cfc1a0889f25aa34bc33081cf1eaa01a4b699629108609a426441cf999e0a920c2c3a9075e00240a9812d01ee195c0bfc35b0d621abc19f83410dde5aac488802f08b201a4667829b0cba09ea0a9c3a901ee054c0cc86df17ba0f3cb708e2e82a700240a9817f0c6e4fdc17c417f82a60ea41d7800902222f7407b814102660d6409683cf0f7e0754299900307a630a40e7855082a70ea41d8800902222f7407b814102660d6409683cf0c6a50f415082652da638b440d8c291d4d04b6088800907520ebc0a9824b17ba05fc15e8153001203dc096835b02fe01ac1d483af049604445ee841b079e154c09680f70326066c088855107520ebc004817f0a660ec41e7815304962f747aa87bf0d621abc2a389110afa47c45f9899f06ce26a20bfc0f7025a01ac03483a907620ebc0048153049604445ee87bf08360f3c31a865723d2324c17b829301b20d6c6ee9607119104b61d783a9079e002408881530496106c0968bdd057a14cc0c2412d88360f3c31a812c82a7044407b800907520f3c1d781410306106c3df817f033201ac0a98bdd0a6e154e29993630cb6135a0a9c41b079e18d432b91e905ee2f740a941838c6e54c20bfc183075e044400483a9079e106c3df8bdd02fe0f4c299853799265be400e4533a1c240a4230c02d2e1d05fe1d483af0222060c5ee841b01ee0504099835900120f3c2a882bd039e00940bf82f8857b1efc0eacc932be25c920e7c8a313c606165cc868d2741060e088800907520f3c31a943d083604b65ee85ee822303dc3bb80f7028a04441d483cf07622f7406c934a8223002407b8145049646141d783b107520444b35961d0ede1ddc28b812d06b61abcb75891103060124b794183a10244d40e1926523cd04b6b0e919d079e1c8c5ee8b208223051402e40f7857a002407b824b022206141d783b1030613340968f5500925ada096c00901ee092c0888183099a36bc1d483af025a0af40c283b1039e21c468c8ebd091e0fa4210801904f6333c14d41cf97ba0f3c85c93bd0aae14cc2ce81c7106e013404f84212aa60fb4377418387520af400480f704962f740c283cf0762088c2ad8c911aae060c47a81d5039e30ec696804d14d2400a15ec185001203dc0888415260e0af46d78460857b061407b8111082a4c1c15e924f017a118215ec3a901ee06141d88111082a4c1c15e846191920d6a125d55b0d5e0d6a0bdc35b067e0be2088c185025a002408884f702f6510c17c417b830a0024096817b022213dcb3582f882f757441144111830a03dc00483a9079e0ebc1d886372c3a106c5ee876f0a2e0444850835b02f601247da8fd3249e107c2e9846129bd05ee85081710a6e145c8ce86af02f6172468c81c324ca21ec8f3891082f714dc47a904f17e5044607b818507520ebc5ee83b1233a0f3c1118111001203dc0c2863708361dbc28b855907520ebc096961d07625bc4afb857d06b61abc48890e1174a3ff2088c11102f5061600493fb049603dc096800907520f3c1d8855317ba061438a84cd2c9643849b1471597ba0f3c6ad418587520ec41d78009025a03dc1258553030a1c5426684931eaa5a1a38acbdd079e17beb7c8e1a830b0ea41d7812d04962f741d8800901ee154c1e7834f030a3d5414c93af06b65be41a08c8d0bde30d46cb8df3038631ec16a8d2b2e4e1c520c2cbdd079e0614266964b21c22e620c2cbdd079e5be46468b970de206142f78c3511ea17342e481d3173234ac87090468de349f40538b99003640a22f7cc35191a35440c196e88aa70f3c111855b17ba324470b8d57030623c447a8405039e075449b892922f2248a125c0f700b9060661f8dde81ef0ec407b8009025a013c11481870302211c004812d01ee013c114818106b20ebc1d883a90a26013c1e78bdd049600b4b3584cd2a1a5a9c420424b8272013c7c8841f1b5e00ba114c63727ee4fd20c0c0f7076206040c3c24f1369060607b804f06b204b409c851103023cf405e88b12aa5)) (q (ReplayFast.packedGroup 6 0xce4272820095f71adc57d893a9c0f5b7440b8a9d154e2a0c55287c528c1357e6af89249beb0e0c5244d15947a294c4f08a4f1a2a296a6afc92b0672357a6f9ca49153a2a645528aa114ce0994a6d86ab86721db43554afb8d6e2a7455396231506112c57d4d5f924a24cc4ad894512761b0c2ed84e324cd1876499895b128a252c4a9895d09ce15fc30e4ced8aae106cb7c8e3c997f084c4c9899b26822652604c20b1abe302465f94e9011233b2378c6f113c1377e42482232dca095e10982569bbb1ad42018dd71302268c4d08993130a265436185dd0672139cb464dd7841602246048513182107565a896e50426304463f808903a9370e2d08d1909fa2f542b992a50385354e092800119c202246a94d0f910a343a6dec5c90ffd36664b889a32692267a6cbc90d126623d470389529b0f58945584d5d933e294c55f8bd314e12c2e5728a9514ba2adc4ff89a5158a389453d418187720602478c2230d6a23c4585429f99ee3d5405280a7053e030400c827a9ab700bc06296b32c89079e0f3873f0bad355e35a86c7101a1db43ec9717236a0c642ee8ade9aab0bfc88689f49aa327f4b3989f682b726044b8815b1325085656f8ab5042a484a6a2c223197a254c47a893329c624ea65ec171197934b606280c70cf534ae8ce9443181a0b2460c89709a474ed48bf40b393d227ec4f680b313ed33beacb95c699cf438c4af41118e4a0442672c865109e229444c8bd3118133864f2890d13c225c45e989f099bf006c00c86710cde0b0c2338654997b15549394c9382d201ec5404c91a676012c02b809f0916030c98e4c8d8d6613fc3a2915d2b3200ba628d0bf02661254131802f1d7631748ae4037881e42fc027833b127e44b41d88b7b029e18140118cff006e189c126c665238900de89684710bf209f42ab8dab1be208b401b82931fa2383c1268c50806f36ac2fc827d069e0a945dc903d006e35da63ad60307a23f52631c57d1e81189e3568105289a156c31392ed1f5e578a62bc40f187f013c35991f72a2e1bbc1318f05122608f427f8d0324aa03e477e46e186764cfc85f422f8cde19c483d96970e12399c067806b02ea11d40d240378dc200dc1174c3b88223c8261ac217237d2fce7c89244975b1ac448892412c561ffa3c0c04f0bce5a5ca218ec90f0230f25d2c35b0d6248dc4888ba38cde479a5cfc33b005e098c5cdc16306e515961d8833b0cce19945db902f2612033c66784c9091e122c7aa8091081a15940174b978676199c33292372612204c264801514752d96193807696c713242454b4f84c6562259fc14b1d1a3c82462c14b02722312069cb3f2aa6034a59fd553013d2c86ad8938320992c7eac48ed71d592a061e890c68ea756c49c1875294fb16942a6953294e717dc978449ba18e1254133849a94971cbcb83464d86760ec485f8a47119a292c042864d0f6a2dec025849294c713446604a4b891e122c0259002948f4a9c00249518762254215fd0bf0272052c451833b07620ea427796cf1e42098c11e82bf07a20dca4c7c3d1131d28ee013842118511bbe45186ef005d00163468005054928e689b85d2921f3a0476995a9121e0de2494c8a1114624a251bc02f08ca2eb24f3c0bb019d26ce9ab96ab131f05bcada497f8272052c0178f910909255eb6c8f2092a30cec1b990bf07523e1448949438c720a9249fc3cb1eed14e629c8ff6926f042ca26493184ce0bf49a149298e66098caa0823c924716947fb490b9146242c359802d1d51244e1bb890f92da0a6a485c8a3005e475c32a89018ce20b0a476c31713d60a92462c86b0bee00bc3598511185122a67f091d71ff1227e85f814502961bbc44f48a7a17e05140a583b1067621ac44fcf2104c6227631c8cfe90d710348eb80ae9083071c7db483d91461accb3a8263180111064228440906f0cec661835a902b1674ae59057236d1dee128876f8bb618523aac4b518551cc6398874581c616841e5907317511cc619d85a118be22e45d4873324f65662372d5010dca39a2393c4ef029259b2391c4ef2d9e21142f68fcf067e0d0479097112d411c5645c84ef29a91bde2d088b9118a1b52379c57d21251bc61c1890c8dcb0a9c0d48bc08bdf1c9cb3742138416084c4cd455395b22a3c56b8add2b8a2afa2a2c9a327fa2b3a29bd0e1212655ec88d90fe8883228c7e743d396d635a421e8d6286cf088c478807996ca3574220807885db14547ad8f9a85d706f445142d58be2421a15ec90f12c109a64ac8aa115623c644cf4265954e27b4533922f1491075609289ec839f022494541678a26061a096c93d117a278c2ab411194f6269452e895f1552220c56240ff92b22a8455f8a712b76267a07bc5172182535a06cc9b32df238da03ec723262500364988b3e801303dc004811101b2533c00480f701b204441d483cf075e0ec45ee800d1eaa01a403580d3083601f42f740d3899a124c4bf807680fb003414c8297075e0ec47aa83a9001203dc08880d917ba1a0c1e7827d08365be40e78c351b2e36f46f98c8d04560bb416a8f290eaa3d5a006c00901ee036409680d307520ec41d7811117ba0f3c00691232742106c03e817f1431003600480f701b204b41d483b1075e04445ee83cf001a133407f955300ee12bc3408307282103fe1d783a90a662e640bf807d86b2) (ReplayFast.packedGroup 6 0xd3c2fc835b16161abc19f834122423a0c304860d2a8656741fd919d078a39742a884d5015636946528d71189a37b469d804101aa0b4c08043c59d0608041e2859902ea15f40d1829909ed018e55285df00c513de60c89e113f627bcb2b89ec878b2c2c741820104fa1ffc6de84650afa169c1e282af02ea01ac14c80cf08ee0ba41db8363130226844c9965713210d8e4318bed0082495cb658363097a221465b4477894a335a21dc031075e001410087770876355c0ad443b86b6085c02e4031a17e00c21b4c6590e610a7e525802e815742046f74031853e02ac018865906bf106c2a884d501b10a7e91580310cb202ac1d796f9083618e414f8c9b188a05c40e981c71a6505c64d08993132201844cf40ab80620ebc00285e720f6571c83c835b175a510c76486b10aa2323c6818299015500c6018817109de5b3c867841f0092196431c817a82e30ebc1ad86b10d5e1c520adca8f14e2267c5298acb157e27dc0448ba08063571cb4b821706b500160b88031000a056c19d88a9049e23341d79669023255d411181d50aaa0da4332846907f22c7c83a8017008e5ac41af80e487f34984aad4369800a00c40ad9575067605c4454855502320ebcb3481d5044612741098b091a9230446a082d31aa905c685f815b82b605c41b48555075e088c08c966903aa1bc4b728b5104261ef21b4c15b000a05c401884ef1ff204e40a58fe1005a328ca1041d58446365a0b8c15b000a00c46e1884d0aae1684803415b875e00140ad82231b5215540b889071abe07547aa80a7002e32f20b8c35b0d621abc19f83410c1a5a846a280491945056e002924106b500160b8811902b600c41d7833b093a00141b485552dba381cb058b1086d300c40ad83af040205c4b34833b000a088c09c814b2b12098c81d8f211802475c7c883f90bd221ec10985591ac62c246b68d69182232fc23b843b25822a32100c8db10ca229443b88ab10f223020b8d0bf02b7056c0028031023218741d796691bbe33820adc0050062056c30e96e51bea4ed41b4415b800a036e1ad86b101b500160ad8005006205c419d8b1f04c608041f1c24f14e5080685f817182b60014018817102320ebc07f887b19c221246f9840b276a14243d2872b0a0105c6002815b01fe00c41d7887b1be6155c20d84051ea608020adc005006205c41d7887b09ee056c19d8b1f127e199439c86e304c60cec24e814b07c63cf414b8cca87c711acb3483e3019e088443288771156233c2018dd687c702f419384d31e423e441f1883f13d11406b72820b27a5056e27b835909ee0464002803102e20ebc43d8d5d1092100c67096112cd2052c74186650e7211ac28086df108e3cf4604832702b5140608c88491aba33946ee850110e236f43ff862b1836097a280c11910923574b088ddd10e2346423585010a2a17344284501acd6144c17c827b05361a4c19384a689ef42fc1d78031000a21ec1ad805d0d620cfc890919d0a2e3a0c0b995431b7a33ec5a08299249e056c06083cd094905c61d78031000a21ec0b881190272052cb348359131613dc58f849d04c61b8c81d802f12fe475c7c886390a02032c79e92a701e2001c38789e88a0317343dd96a889ef046443d8d571ab905c685f80050062355c483406586b6017419f95430c7233ea002c3af0062001403288cd2cd20b240b8833b0dc6110c1bb44659c0e5b7434e8aa7153a2a645418a671322582c6e244438232155c815860f052a096660c825793de03244f64171849e11b408c961115f6381a032c35b217e1abc0b9860d2b3a0fec57d881d1a4652ea002c3af00ca18dc12593fb09ee448c2898005244101960188065067642fc09c958904c605c4696897e82e3052c09c850f0a261acc3078cb5052a219445288771a2622aa032c03100ca046409c814b19ca32d40b886b124725b5c4648dbd106905c608c8ce5029604e465a93810c1901961ad805d1a5a085a018c25706b200c412b834106760cfc358865900ca4904b50808508ca00bc67695c700923512032c3af04ae0cfc032865906761abc4798cdf1e7a5a22097d5c723f60fa4384406584ae0cec1d7912100620d040b886af175a571c66f80a701fe285c5ed8d532dc900c612b8341067605c419f86b104fa0d3c2808ba324825b3c4228223075e0d6402e96a1005e550c32c83fb233a085c2248031009213545a0829b125e070c18595a91a06110c06886890ff21fec12c87930f0e163c22380650dda1c1c097800105a6321a097c12f17f6343a479c0c31bdd110e11192871a1e23ca12cc7f90ff61f543c3860304b2110a5d1c25706b22e8a62dcc5b102d2e8e12b86af0d620ebc38ac9111746017212bc2570e2a1964676c63919d91c56ae395d706b5095e70a83af108a0d6c08c96690272052c41e871504461bc46cb96e504ae2d4270ac35b023238541278cef0f7e03fc40e880b0f461f5cb5d96f7242538561ad81190272052c70a8e17107a262e432884f114a233c460820b1315385e32c835b023233941d78ce11c2a59a409c814b114618e470b82f919fe0a4c73380069c2f00b470b8e6719fd385e8fc86549c2b4cfc1ad4a179266256c50b893a9c271b1cac0876d04c934262ad84332445300e8ab96b310ca2294601889898df34246378000840326044d08985132226544d1899f0d86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c23287e10d7618520fbc367000a00240318fc7075e0cec10090bf023259a41ea84790d6a2a6c0ea821308ca176c0fb446594ea26843a48ac087c72e7c00443d589da1194abb4367800a00240318fc706761b840188a9b237e046409c814b0bb217cc2fa88a3083e47b475d80bd09ae3cf40fb8366845b23341f14063845a00140318851003a11e2031c00500120f5411683af040211b4b34811900c60fec306943f121e2544221853122e1018eb6e80632ca90f561168005075e08042368139029616bc30e81450f7621441ea87030b66156471d43d5800a00241d7822d040211b409c814b0b5e187442887bb028a2124131848507aa163a428c4790d6a1e043e7873b0fc2100c5488a9312f22a122c7ced1003a163a424c46d028a00140048139107f0cecac447bb800a002411683af040211b409c814b0b5e1874b35833b028a059c4bf4781952e25bc571475f95ce0efc53c401d8d6a007230eccb52ab516be002822d0ced154e5de8ab488f301142a9422d800a0024370822d08da1efc08c96f929d511deb42955488db001401843638d6a3f62116c00500120cec018813d827205140a589b3107904be2c58f40808b4b5c56e403d84c6099cb684031a17e0022002c3af000a48dc01e80050cb20804097833b027a08b402293872cd2046401885012df20a64782853104c61ed42ec81f68533088c2ad81d50426358a018c03d045a001432c8201008a1994235866708365be40189669021a0cec8178ca909ee053c26988cd049e011c79195e30bee080cabb852f01fe5b342709683277224ea018d0bf006108b6097833b000a46fc2ec8c61027a00f432c81190402011428081f78d6a207440687290fb246d4546898714c258e4543413da17e04be01e8659040208b4022c24b27f618dcaad804f27ee1abc61d9034807b04f401e81f7027a04bc01e8005008a0cec49f90bf246e0464b34964504020edc14c8f050a6204cc13191e28533088c091855b03aa084c5848d551fba4d7a022c13d007a04bc00280450532458c92e83630ab50a66022803d025e04f426a820105320d8e0a08133196a04643dd860c853359a408c82230ab6093caeb81d508da084c23c8848808b001491b835b0d5e1824002812f067e16bc14c860d22420d04358813d008a44f463d8d2a85d33974a87404586b61abc3048005025e0cfc2d78299027a0d0401e86b10c1a06c4a2c806b00d246741fd959d2a86383489082010bf2135413e834f0336064c3dd84770a8e0edc2be8b3d008a0ba41b1899127ba26522d7d54305361ffc2d79604827b04bc0028bb7040200f409e833b237e176423285010d6a3adc3e791b50ff22a549938a8c88cb17a42f58f21217d04f60028bb7025e04f4116cd570a0104f610084ed027a04e40a58cb5186a183209ec35b042e146a097c12f0dc200f4002813d1f8e07da09ec12f007a1b84002833b17e207dc8df8bb70bea42fc08c898b1e4104be002812f027a00f40fbc41b09aa18e4b7c8e391cba38a44d296af152904f62f395c70f022e92097c03d000a3f1c5db812f0c7223c448388171ec21c1c4b78a95151a4f24499412f8bce571cb4b8c34807b00142d2803d021a317497684b31d22442a01ec00500621b8463087bf06760d6c08c96c328da02ca018c10d000b0ebc0028031028a04bc0a081772cd204f4232827d069e15440c1841b2df2310c41f835d067612741c5861d1bca1d7c01e822d05a607da41fc7bf1aae0102232c13d006259a40978005028a05040c18465067624fcaba820109ed119608c84650b4228e4265815717a91196b7c83c51be64ed428487a10f361f647b0971706321c1a09ec12f000a00c40a28133028204f4232833b06be40d43de860d106b080465a4465827a04bc0028031028a04cc0a0811906be11943dd87bda86218340408cb48f770fec81a921926da0ccc5538aa514ce582c2ef83b90ec504f60189669025e00143dd95751e5a080419d8133028a050481a813d03a11eee09780050062051408c922b08c91c3e35b8369a76a4bfa097c3af000a00c40a0812f0e1e0da432c86e1028a0d7a387c6590e1d1e9655890f315411c3e0978005006204cc0a2814124560d7c2f395c719de510c1f58c3c83a35be40e8470794ea268456080fd14ad1bfe56289a5152a27fc53d8089035e2fd2376ca71133e294c55f86931e2504be0028031028a04bc796966908365be432c81d08d2729c41dc8a5283a318e462281711a6607446b28197032a593a097d5c7025e510c4804031a17e00c2344cad915ae0854a12461d8f7e1ce480196f91bb6163a280ca8f15b229c44cf8abf042a06bc225929889ef199466780cf09a616121f9c2110dfd010656c8a7114a6319c4fb40318a0200c4020421587e62b62018c03109ee01f4b7c841b075e0d6c358833f068228c433296a1086e11242c791a90429163e56c8a7113ee2ac456b82a90852378206ac0d514a51406018804109ee01f4915835e80fb13bc03e90ce89ef0d6c35886af0682183421dd6a107d24dea020c031075e0104125843b078a37cc9da93e2878b2a3c56c8a71133e294c55f89f71c4a2ac2080c05119ee0a6a020c031075e10ec02087bf161637cc6cc88171ec21f14b8b8d1501aa102c9808a7501fa2b0206acad914e248bc4fb404188760ebc018800502ee) (q (ReplayFast.packedGroup 6 0x264454e8a9f077206bc1088b010f1e2bfa398c80b0d8e1e7c3b685092e0229220bdd36d14cd0196031806502f505c640686c70fb21db441b416780c6059c29880050f76419439881710232051443c87bf10161e7c44187a490f305140998531067600148ae8cb50c1a30fc24e8c8c8f77018c0b8814502ce3cb409988790f7e20743dc880b0f3e0464298833b0f762214438889dadba2122442c145067624fc40d8005185227ac31c8c8923a60a9243cc53106761ce423b8847196a21dca3688e2908f2fcc30647bb823222944f28a6712161eea0b8d0bf02cf018c4238119000a08bc0b8816710f21efc406880b0d8e1b9c3cf87790eda21c43558885113a43cc55b489d913a084487989ef149a0ee49af489da8be27d2442ca490dca0992441c6390aa210d4af884431c9121e608c800500c608bc3df9065110e168437b81970ba6384c26384e102ae5bbc5d448638f3e1ee4355886310e32644879899290c721248a68851a1e62ab2424ca99153a57f454f46ab94ce43cc535462795c22adc53d8aa915b6297439284e30d5505c631381670f7e1b1c3b6870702e21d7c48e840514ce292407e8a9c8e4b269453d872514ba2f3c56248378e0e20dc87a899e908f059c0bd80628d271a4cb0448378e0e43d43afca7114a603f455f417b8c720d6c19f954302f60a740358d028c4f018c002822f828a0d6c358932d27a245720b3c063000a44b40328119028204cc0b3822f0906457465a860d07f64db490c8a67154a2a9cb0583b9067224d2241c1330282221c2d08c5f032e32d42e9860d09062ea2117c6f708be1544117416780c600148968065028204cc0b3860d185232d2236d3b50a11059e1fd816708da53b4796946d08ef1adc5338aa515322a7421496fd1605059e4d28ab714f61c945548a5d02ce2b12236c9e113ca25c44f689ef13e20ee40b3cecb035e2d4a032c00506b6436435886af067e0d042078417187a356a031c00500ca018c313847702ce2f1c23690be82cf11dc313806300ca0cec00290bf02ce048c07f867d8ab619f20b3c93f0b4a3fdc0b3863911d911de23b862780c60194002912d067a42fc91b824f0c4e32443064627849e105c5bd8627029d04462148d3680c7019419d893f000a42fc08c811108ee233412782c30ebe20dc03187450bee41d4270855516f6012cac089eb183227b23afc7bd0dc6559c3af47bd934a257c1058ee28ebf1efc08c86c72dba1de44c889ed12760c4c10583de88ef019485f8119000a229c422898a8223019485f811906760014896833d02ae1b8c1bb8111044611dca498f3888ef155c23b81228223019419d8005067a3a0c85f912d049e1d1475486b3006e3242032c75f00ca0444086855b24ba03fc33e81228ebf019408884ed0c720986130814b19fe11e6783954284c301741ad8cfb067e550a032c11100ca339c48382610aaa19f2130c06501b6584408889070de2088caf287f919ce18e42ac8cfd1c1639aa032c11100ca155c443826087ab3d54a04804b0536384404f426181fe57c4a5d40658222019408c8261108a3392130c0650296227431c800507aa144ca768847167e0a94910826118263fda1eac31711da098417c4111800a44b4088810d0ab649741ea875f02450cf689695c70bce5a5c207841723ee1e041ad4111800a44b42ab811119ce11e43789201000a419489682230aae0cf43c0835b02324bf43ddc6b7102e1f140648ab314d61e0c55a47818d5e4b24464433da25a571c6618417067a0d6a23ccce70446155c23c92fd02324ed41ad914b0d5e4c2a088c005225a155c44383d502221d7ea5d86e18d6e51b230ec6390ab235da2ffc6591d0516be811858f8cce0f32242cd1910e219ea23cc22319ce11deb6e92fc87ab27844f2897113da24344f883b9110500161d8800486cf55a4b924299883613542ad80d8820f12f448b400587520012031d66d27061aca002c063000a041c1ea829906cd11b619d88cd0ea50d9e004833b2b6225441338c748533001400483af00c6041c018966902320f54370849b08365be414c816d82ae572a083c485020e11b408c8477000a002403184792df2106c1d78531014e05dc19d827d0b1e098c1338ed107a21ce41ba836720ae47544b6960302da1ccc359875f116a1384a44458f800a0024083847712a1129e21485fe890b041c2368133000a00240318531067624a223cc53106760d6c09990350f7911de0028d4b001111960a2835a820f0f542ab810708365be42368119049e10d4718936d08872a642148aa4820f0f54002806300120ebc19d86e106b659a446695d7059250c408384432b110f56031800500120cec23682bf11510d9e547899f13ee2ac456b8215011210a461242bf908a0afc00441f792a20022031c0050012018c19d81f71e0a099c54041f7800a0f540fb841b2df20d9c33b8009075e0804031846d2cd20464466824f0bee254413395770532554c23284cb019d1196aa984a70d0214ac8854367800a00241d7806303ee0f54236846509360cec4a88a47119a093c23b85d90cb609443df96690232058c1ba810512da053c00a85bd199e03ec10183670f022b72232c009075e1efcb7c87cf101a20a43ec89512e063d2401e43d583ee0014004806312a2099c5408005001207dc19d835b0dc240ac9fd867686cf) (ReplayFast.packedGroup 6 0x19a4363876d10161f5c020826503ee46f452d89a301fa2b0a0fbc81d0f464b54535405d8eee01720b9ca7914b625744d18bd3158504f619684a480bb00140048173287a0ebc334922b1d0607dc35a813d07f6017408c813902963394670822906661b1c3b680db00ca0aa40b38394845300146649359250a1aca0fbc21512b2361c57c8040827b59cc06d40e5a87a001206fc6b522f659cc25e8a9281b75c644ae40d589822d52069c5c72006034c8eb848a81a73acc2e38b4a815b1b04253406380f20f746fe8c95171500161d48004807b322424740058762001201bc3bf1cd900c652783831295007606a91770d11001600e8031015a00dc06980db00120cec00290bf12a2098c1338753007a41d4127806281b700241d780052ab63344551824b0bd2324c0a7855b126d034e00e8009006e02b401883af000a126c19e864c806f00dc08c80e5015a00c400e8009075e001406f87bf01a6202c40b879f0f621aac43880db0266050444e813d2da5036e3df880b0f3e1aac15e8367077e560406486a91a5d034e1d7800501b6050406940df803a002401b80e5015a0014018833b075e556c31b8cd10bd628644a8849d0aa2099c0fb813301be5b4c0e49357062d07de0a7810507a256d2072c037015a0014018801d00120ebc83d80e50266050451d86ef027b098c4a840e5815a00c483d87bf003a00dc1d780051986036c11185550b661c0c6ba88f707b21cec7ae40db8aae061ca7a40ad803a00dc056814b02720014004912d075e0cec462886b004a0f8a056c037029604e400280ad1f8e0074004912d00620cec41e82bf1b5e239c46b88a5119e230446386bb077e1ad472840ad815a007400483af045242fa056c01d00120cec09e803680c7013c9d3403d95020022018c01d0cee007400483af000a00f4018849b00c607dc133833d067602b4027804713d6250a056c14f020a4ec2031c33b237e04e40a584a2807b001400e8009075e0cec01b8063015a036c0998141094600f44988639200627ac14e40db8f7e046466187bd1016205c15e879f1ce25aec97c946d1edd02b600e803700c60014004833b075e571c2f3969718ad018e0028009075e051409c814b1366128c896889e806f00c400ec3af000a018c00e80e5015a196406d8b9700c6007407280ad01b60cec32c849d02324fec01b83fb01be4db445a40db800a0cec32c91bf029621ac89685f7004a1592056c0e5003a0cec49f800500c6196411480ad20ca199406d822d0266050451d8ccf005e098c489422da0ea013c025849314c6124206dc0ad00c6007407286590676127401b83f9010a037a056c063003a0394002865904520cec24e80db045a04cc0a0833b1476400c130802f23ae02b44094261805a098c648823c81b7018c00e80e5000a1964114833b093a556c31b87390bd2036c2a8803701be22eca3b88d6806f001401b93fa81b7036c17d4229867600140a281392b1244b413188c483031b8c1bb40e5a17e0076031801d0bfe039491b86590452098406f863700fe5acc44c887703022292114c063003a48dc32c80e5045209863df80410efa1014383417f9e560192072c063003a19940028fc7176e13b4072813902960d64130886b0d664a8432c8c910a2653fa072c063003a00142d78fc704460d6c02dc33f0f764cb200ec01d02fe0464031865901ca016c2a883d50f7e1df45df804087ab037c04083d482ff039402d8063000a05fc832801d0aa21a4a3bec7bf14ce2924b058c5a8d270d6c358833f2a2a1994aa188c900d2069c14d941118d105fe0bf8f2d003a0464072805b00c615441ea87bf0d250f5606f863701065acc18bcd3f114905fe02d80e500c6092c32c8df302f74ed49f1817a80b70074002814500b621149a5405b800a00740a2805d082a03940bf8057062e0204b59889910ca2294613805a862f4d2c002417f80c600740a2817f000a0c5c03f80c710850c5e00e8005028a4d2a0bfc17f0009039600e800500c6133407285a1248228e41ad40e59b5e037c3bb84cd01ca0d6432c949110250396266865901ca592c9d78f5501b600ac00d8a25055d03966d780df0eee1334072802b07d2123c7aa8ebd055d03963be80db8cca11ba00ec0630cb2036c11489072976101400e40db80c608a41ea89070ab2036c32c90e507f6007206dc0db2c220f5403180050ab208a448386b50446019436387070eda0fec18b80e511ea249407e894a8e0f1ad440686c70fb21db4909870681b70f5406d47bbaa86300a1eac063000a0f549b0855710f10f560318005099a0f542d092411ea24994824835a87ab00143dd88790a264ebc431802d07a921e632c8b5890c71964ade48379aba25623ddcdaf269508a60028cd10451018e1d780628f4b29d451e8a6714da176c3618f708ebf29c44cf8abf15961d7c83e96388d27202c431881c82f72afc55886930afe2b2a0b3d52518b606bc4c04065947a0e0c4954063800a018c0b38fc700ca0cec5e484950a62098c74090bf023204cc0bd87bf0f4a22d48a688c08f4b1ed401786ef27060fb4057417b892a098c298833b000a598462885e928e501960b3923700c600140b38fc700ca05ec3df86c70eda1c94a36873193da57c44fb417b9e5a04cc0a081191f8e4c8c1ac915d196a183435983fb09c205ec39886b71492))) (q (ReplayFast.packedGroup 6 0x2d641ac88431b7a3d541579520803b0fcc1a092410392056c06d833f059200143588f59065618ec00e80e50d6a04f40b08df30c4e366418981f7035e34a20b0c00507e6490406d815b0c760cac19f82c902121ac47ac8161023205146dd961107aa05ca0b0c6b10a2e36f402d415b87e60cfc08486af2df6117cb8980852606112400280db0cb218ec19586b11eb236ec0bf89d1080a271a084c0db07e60014084815b02c219940b3804182461efc020416786821ac400296a1253e0514a9041618212036c00283c5045a1c5c35a813d061e0e041218cd5147d056e0b0810901b6355c0bd410982c2036c00283f30d623d641a08659065618ec08496a1089202140ad8dbb06bd056e002863b06560cfc4ab8dbb219e0fec18b410982c20fcc32c80db000a18ec195833f0d5e1ac4480815b027a1ad40b3817104861c54084416181b60fcc0029241067a0f14116813d04520c3c121885f02c10cf61f983412482072406d833f0d5e0ccc35880050cb22404195863b027a059c38a87bf0c4e1bb418981710f4a34a41218717035e27320b3d669000d036e1f980db06820cfc35786b1000a18243068417081e328c4648ebb0c7e02046d785791bdd036e06d83f306821abc358800502ce0f8c306843b06790f8e357860d042e07e6422820082cf001432c81f881b70fcc1a0924103921abc002849b07c6080411686652b3e10dc306821702ce11dc06d43e387e6126c920800507f20f8a24dc6af175a571a1fcc00507f2080410b84658c7e183a1fcd697042e571a1f9c3f307f20d6a1c1c38114ba295c4f0838314b50fe600281190ee20fe41c080c914910fe606489c687e70d6c0a28008867b0cf411643e3845a04f407f86b702ce036a1b3c65906cd058653a898502c229821eac909136e27041548cda87070c4434387f90ff61fac3f18783292a28f2020c0410702278452b8a3d168e296a1b3c33d02450d7e4e389c513a627447d389ca867b1c5c3b880ff070258ec5288be5149d0c5e00289cf138a0fcc4b3422d845a26da15fc9d52ce6274215ec0f909ad0a668098b7284ef0e045284123824626da130c9cd139e27444b389cb0d6a092e1089340821327344e789cb0afe0422116c9cd13aa259c4e589bd138238944e242298702296a084c9cd138e259c4de8109138105fe4e689c712ce4ba44e041679f62567413b816681b726544c38993130a26844c089a329b6112c36080da82cf04f418780ff02ce0e0451f8a4f14b61004490416794ea28f45368a6114f2094c22580891b6e33dc60f413dab3e26da091c9d5138e26f44e082a90d6e316a07fca490702271a072c9cd149e2b0453689f11586094c1548db081b7177c6f540d38afe3a2202ecaaf157a139c5288acd14de2b2c3618339232100c6002863e80135484002c3a9000a00c4004833b04d60dcc02e80db01a6458c9ab40d38762034a06dc3b100120cec002826b06ee072c02e803106e612541d780d3010602f49ab886510ee229442788c10cd2088410581af22de236a069c005067609ac1bb816b092a50f41d780d312a209ac489893f0ce6197c06781871d3a03e44f595e30531034e0a58d6a80bb42fc004c3b1001200c491b83b1075e048c02e80db01a6051408c80e502ce1d7a06dc009000a0ebc07281230cbe036c069816702f5036e02e918500610176004803100ba0ec491b405d875e0ec409e80ff01b60d6402e413d81b604640048031000a318433480e50762338441b87bf02fe05ca06dc3b101b6048c07fc0e5000a03fc00441238012043401840db81ca0ebc0048031000a318432f80d3076205ec06d967307f62d9a069c0d30011017608c8031000a13b409c814b0292501467293588063001409180050cbe04f411483b100ba00c411690bf06760014135943d127e0ebc489835f103627aa116c00509de21147844229845a04f61d7813d01a603943df804102cf57c43be413d876200c40b38145075e2114072813d269601f20bdc99f15b627dc10a8acb14e2294c10883130e09059e1d883af006201746d4803109de04f4706884501ca017409c814b0e4e08a446490650acd04f6018805d000a197c3914031800a00c4091c009067603f61358b9a8063017400283b1287a00c43df80fd1016205c08c879f0f6221c444e86aa81fb42fc07e40318062352c07ec3b1075e03f402e80d301ca05ec3be40fd876200c40a283af000a017432f80fd010201fc05e80c52d662194613813c81fb00c402e814501a603941d780050cbe03f49968b0b078a397435a90df06260f746aa40fd88ca00c6002803101fa0022018c05d000a00c4a1e83b101ff03fc32f867d024500c60028031067609ac032d589027242fa018c3b100ba034c07283af01b6241c35a88170f621b1c3b686f100ca0aa4018922f02ce29447c38a4c81a719a4002405d800a0174135826101a6092c1d8895101bf317c43a86692ae9034e130800500ba09ac4a880050cbe01741d78005067609ac1bb837304c2092c7708669093a19cc49f85310762072ca1e80df01a602f44328877114a236c46088e3208206bc15483131a3d034e80b8c89043e175c06985d281bf1efc10080a72a7e13fc1f596f90dfe51b406f89f684c31ddc125c05d045b001407ec33b04d60ddc37190be80bb0ec40028009075e50f402e922b0f7e) (q (ReplayFast.packedGroup 6 0x1940558bb70452052c09c833b237e44b441a40ab8cb200861d780ab0452019401080e5000a00c41958f69172a08ba072c5a525da0aba010c0090452019419d80ab02e2008412788cd0bee14bc1bb4021815601940b8800504522edc2768f2d22be3da401080e482e302ac114806502e251142ad417180ca002419d8005237e318409c814b225a403c7b4863f22a25aa2055c005001208a4032833b17e202ac31d817102fe48dc002863b065636ecb48417f919a18ec19590230b4a19bc7698f6908660084972814f0096001c4db417186762fc400291bf18c204e40a585f511463aecb5e8f69086602f426d96a88157019405581f88197032c4f84161938205844b340cb93ca27b40b8890c80cb0ea406586670452001403288cd062e197c13a4171ab7625c2032c009019608a419d813900ca5624b5881ad0cbe0ebc004833b029621ac333800517ae09d432c850f09de1444012933b099219947aa960e80cb08a400480cb06761964454817118e601941378f21075e08020b8c2290196199c002806504ea00940168f070a1e14441d79669030e088c7b4817f0d1e05c20c3c667000a19947b48ff71836583a032c00906760192085c2e90d65032e1d780090452032c085825907060c5c19d83b9256a04640c380050aaa0cac03e825704d2090c3e08d92830f032c9b082290012096419d80cb02160ee41c1824f1d521acc0c38c908773093c2f68cc325e109661d78317019608a408c8005065659a474083b90aaa09621dcc0090676042c18b8e810cd208a4065824f000a55d40ab8ea922da03941c4887a870717941afcb7b0c190c5e0048229067606020fcc5e716f6571a085c0090452032c466833b000a042cac1816f8dc60dd2085c229000a002419d816f021604145eb416f907e0022065c3af00120cec114816f18e6032c0fc83831d060c5c1af85110d5a3d946148f20870719a40b7435f80120cec28a94052ced07e6004833b045205bc639835f0d5a19a40fc826f1d5907e60fc8f2086bf05bc0048229029604e419d86b3198e17b40fc416f82de032c1118317000a0cac114863b06be14548f7861d1c1e2ee452c88e886bf001427885111ed207da0b7c22900120cec18b820902de45b4288921482df08a40a5813900120cec0b78441115105be1148009067605bc359862b0c1905be004835f0451032e18b800500120cac114814b02720cec4438ff702de169c7b4838307720f14a86891f0c8219a491192211d0618ac63e85cb01950f161dc8009067608a41c18c73000a0c5c7b4813902de0cacb3483c50d5a0f543348e831eca3c8405e822101950f561dc805c878b052c94d40cb800e032c41c43b98452002419d8383062e221c8b6862b24290e0e0028229062e3da409c816f110e0ee431d83830c5613c40bf43b984520c5c09c816f110e0e0c315800508c90e0e004833b000a2f5a1b3c007172a3ba21afc00522490c5e004833b0452143c35980050656052c09c83170bda50148b693591d06190419ec07f000e21da18bc229000a04e4004816f0a1e0cec5eb42e9847a3002157c4850ba909feb4b805a84ef171c64483cb0da90996a0d85b1018e32a2130c0050dba5522117c22311d235da116cb8518323ba44d589ad183638d2114d0bf0011085e2a5851883ef18fc0bfd223206624f20bdc967138a02244db4173a41a2e0c13f8b8c80130ea40044021865600820b8c68d01f632a20b3c133028200ba09ed14b138d048e6bd8c7081ff271c4db8967138a5a3c4e880890816310203ec32b13aa26dc4e086fd0279016e338866f019d00761c08a5680130ec403e8005003a00247e38983075e03fc35b805b0246567c38b8211061e22da03ec65900f90586b4789cd13aa26dc0d78d2082b71adc406410d8f9e1fe472e868a81b706ac528407d875e0014385800500fa036c00e959f2a423f1c37080fe81b70cac4e789bd1382259c37e83b904224b7c582878f162902ae00285e72d2e30d4b4e407d821a00761d7801d0cbe01f400280db0156048c0ad838114b9056e00281232b3e0c443b8832b0aa22c6c70786c7103a1db43d182651d960fec90b413d8552374206dc005003a48ac3348e830656071c072813d0e2e567c188838114b628f406d8a4e827b27fc53d89a515ca2b1415481af061e347a03ec01d0cbe01f2084c243268d01f6055801d000a0424a908145219e04f4117807c827b21142f282171f9d042608480ab027a056c0bd86b5102e3d84392959f0d6a20343ec83110486437c638971482b7001409e832b225a2c2c18a84d505d104f6002822d225a0982084c01d01563a0c33980052456071c07281092a42153c0a28f430a3a269c10f8675019e238c46d887724d2233a084c01d245619cc05580050cea00242a7912d028a14747a189a7043e080406740e5865626dc4ea89c112ce1bf44e680db855206bc68f40ab8cd2007202ec0050c8101562ef8054803b0ebc00e405b84ee273a020c041149a1b0452b40418d861b14559401d81b60fcc35880050212056c00e90652a2a4c0c020401d87e600143588f5901b604240ad801d00ba0d9c055835900b5017619f82c90d62001402e90652a2a4c0c1c1812280bb05ec35a863b01ca04f40b8805d103a090c3dc89c1139657f44b3401d82b6042400283f30682490400e8665099a) (ReplayFast.packedGroup 6 0x2a0c04489ec81670e0452f4033878606bc01940ab9d36337202bc30f1b9900c630d9043117900863e086fc80130ec41d480310cbe00840048057006219940b484951f8e199c19d86c9000a32cc47f8bd7005242fc27a81c3075e196498480ab0166032e2688812816700143648009004200c402b8fc7092a19946598667067623fc0b48bd7217e00a40e183af0cb213d498480ab0232138400c80a7270e1efc07f85012b022034552883b13d902ae27a84e101a205a428f86831f6250fc9fb847109a20fec6e588431eaa3c54a0481710a5604f4055828b051e07c45c98b61098a2e3a055c0ab1b22363c21f8b7481570a441ee8b5e80af00c432f83af00120cec01886652902015c3338005025a032c47f80ab0c7a02ca065c00900420cec01890bf025a1994a408057000a0ddc0c580ca825b00240108031025a42fc0ab93b30cca168432c888717aa065c9de412d80ae0024018833b0042001485f812d06ee06340c586652902032e055863d244502ae004833b0042015c85f8145103501f6911868d04bd01769de8bd480af00c400480210cce001485f814500ae01748a28275004a3ec4a1f93f70cca13241fd8dcb0aa201f47aa8f2f2dfe30644fd89ef12e227d4214920a80fb008400490bf028a154400280310cce09d478384e100fa06b40c4868f1ab101f60108009217e05142a880310cce00140d28edd0aa2299409e405d801242fc09981450a620cec0028377031a062c03e8659093a017465a823d0e6501f6004833b000a211c65a8ed500bb01fcad98b8502c1015e0108009217e05140188667000a015c13a812d09063ec202bc00900420cec85f81450a6200c4333800506ee06340c4818b02fa55e40f385d101060214ad99035045900c6004833b0062008402b849500ba00140b4807d04de530c85f853102ce02f461393ed00120ceca61849504de42fc0b380bd026614c475d816900fa00140cc89410c82137445e852d08a1017600480310042017402b407d8b4a1534316405d8bca1254311860880af00c40048021000a42fc2988133075e0cac02b807d04de3a0402e833d1d8901f60048021075e42fc0998531067600141b983770316063403e80ab00fe2e1460c886681570cec6648757047a1cba03ec6691e39017603e86230061015e0048021075e01f4740833b006214c485f8145026602ac002832b00ba0cf40108031001242fc0a2833b0a6204cc1d780ab00fa017433982711d0200141958cc91216033c5f9891f00ae02ceb86883280af04640cc88bd00ae001c6bc407d80120cec01080310a6242fc0a28133075e02ac002832b06e60ddc1e5818d0cd20b1c02e8dbb00f902ae2f288470c1a19a481a80df093a45747b294dc8063002419d8021000a00c47e3849502d232cc8a28bd7217e13d41d78119015602cc06541719eaa3c54b0640cb8f7e18ec1958dab1c1e37c414582cf135a45344d740b380620024002833b00423f1c6598495075e08dc85f80ab0c760cac00c91450332278c40d88bd00ae001c39840ab8c7e4fda018c005015600c4004833b004242fc0a283af025a05c405990650196206c0fb8f550b6902ce0558021001242fc0a28031000a4514059417180120084018812d075e0cec85f8157028a14c400280ab031a2f5c27d81710aa102ce00283af0656046431d9669000e02ca0b8c7450dee107cb3481d0825b42fc0a280052a922ce478340ab801200840188005217e14c409980ab2d15032e062826d02cd02ae11b8cb5018a09d2018c009067600841bb82290312063400283af065600c470783dd1aed019665a873280430ea4010865f075e019491b802101563a04114812d000a0cac314862323ee012c00380ca825b0014004832b01563a04114802104de019419d94c3237e3184790861f0446020403f80071dd2214c43983150fd102ae1d780210cbe08a409680650012008419d837702d6053c025896d02e21ab44668005015619a4164832b0c3623e20b8c00500ca0084096822900120cecabb8b7b06ee485c29d412d875e00240328021067646fc2f884ed1d42530c0028e0d0452052c79080bd2b6601b430d812c82c33064774412d80fe0d9a055c06500120cec010947b0bca0d7c114402181560084002822901cb2334aa440ab80420194004833b237e13b411b826080430ebc11480e5049e02ac010800502c241d4023804f025a199431e8d08825b002401086670cca08a407280ab02c241d400a80cf009e011c466824f0bee0cec269812d02c2001431e416184520394055800900ca008433286670676058491b930906760ddc0b5814f002a013c5b1416181ca08a401080ab02c2002412780650cca199c19d800506ee05ac4b6814f002a013c067855b086605c407c825e82e3088c5c288e907a5058603281572b96199412784692cd2199c46682cb000a248c5978f690c1e1a3c0658b3319e60582072c3af01ca0024055802100ca13b48af8bb70cca0cec8df931d18c2199c1148119000a0ddc0b895b306525bfc7c580f9284e05fc28a83fb03aa0e2415f417f8a2614d431e88bc82e30024333833b000a05c4462863d004a423a0b8c00906760ddc03284ed237e0014b3481710a2a05fc7c880250bed05fe0a5833b1fda25fa0b8cc610a2614d47b4863d11e21bec00388fb13624b044b140e58012)))) (q (q (ReplayFast.packedGroup 6 0x20343ec8a1b048e43d407b890988062a42483c005027e1ad486783fb2602286c07b8a2c821b3b9c002810d0b661c0caf287c9120e28cc5139291141d241e2fc8a1b048e0fec6d6888f0c71043609f86b5219e0fec50d8a3306260432482d039217d24066df88f291f7286c51748f9848e23ca47bc2471d72532c479c6b527b123c61e48bea91db134caef47c1ad324904ab286f72c26533482b865f1e720dda3acc7d50eb24f7c90741bd89da426485e87c1037a07ba0c2c54d030a2d5a472cbc924ea09acb388ee10385237e0b4854d023e5c2c10d92b929f61dfc31c80cf04ce54b43c58f8505391c561a2871491933d3c03b48c5aa7e33240b048a992ca0a6a179c54f243613347bc90b92752087c03b84ad05e616e48cf83b50312503a453c29d054208f40358517208254a211ec29d05423b0c035904106f101be2a78f790c3a213c7b683091912098c1a28377003208f444e8e832ce2039c820829b00de175a41fc26b0a36147473c952903260c2414d832d01d6241230cc4ef107e18649b4900919e91866277883f0b360d0ca9f45f1827e4c1c13586350c322c4c77085f11a0d227e184901c816304fc983888f04d6105477080b11992320c1178773113a0eb4741489d845e0c041ea866907a103de1d6813f0c6a09ac665865f054203dc8f48193063e542a447c26b027e193428e86b11cf254a47c1819306122ec44a3829a885b320c1b9837504de3b020f9c1691e0a4a04aff965b2af610b40f9407b80f60f42442c2630539068e67d82a11f8a33fa0bfc17f0345220e8298cc504de07f243dc61d1eda2a2c1378f7890f3099c18d82a28b0b133c04b83210b0921ce2a785990b4e214c438c267271d21060178c01108120d641b883504ce3b82435c7bd2a9624fc067483b80d220ea420c347026a21022a0c33b00464d5cb58411f84d615340b4952d0f1639e42a085a5023e1c7a433c63910c719cc33a88539912033c69280970b0916be2a7861d1eda213c18483d1068616bc7b986b2834b09ac1bb81a500d2320a427c26b0ee654a41a290fc907f13bc832900919ea351a40dc323103520f61318297108a419498b96d319ea025c0b28225033920ee04d8143082a014241cc40d08ba597a41bc835068e05949d84835980200bc458840d08ba448cb17481b853601ac654481587a25762409c3c92511040e04181028fd300a41a28b4e85d70eb4450845f09de2444175942c83c3020401380c5018e078461447c195a65c4a0f0c1e108411efe2778d1108be426485e81bd114624423dec4ef0b5b16b497347bb88b212a424547a58c725a1a3c7c65d05e51df61db92068e0f1c1c8c847778a9e175a3afc28521e11c9632b87248dcb376437240b7a60e13bc867859b016d1d4e2ed93be8e7336bc266845f091e025c2de473193b62672393c4ef140a3b32392c45f0c7a0bea344c3490d111c8ead98c148e430cecad885ed0752205238ac2631e0902ae7c6854d0d621abc055965a8e1700441da45358b1614d2383c351268d1c167b686350c5e186417646ff84ce325a37ec54d25b512ae86384ab060a1252378c40b0a111bbe52190628ddb197c81781c48dc317b465c46dd877e27ca362c5db0fae1f8c98c90f48d5702242258c4a8d53176c12393468d27139c79846918bb625ca345c0f309b112ae00484aa8d1317d45f0467f89de5b3a0efc54903bd16be2f885ae8cfb00ac8c0464d9dce3cea316c005196508be2f8822e8c53147c88a46278be65b1230ec4f10e41186e35b921e8bff02047b145d59b5e334a2dac6bd1e7d11fe061847e8b631ad45d542078bce081a2d7c349210d0e961d288e511bd159e06686908acb1b7c44745478d7a3e5229dc5df0a6b139ca46452d99ee49f434a452ba0c618947824519a002419c8258b3a8a1f537c937450186860f241d68fcf1e65136e42284ef21ca402488844c5908a13bc65c43c5ab6213d41e24259a6ea18cc12c826b054203c468144a78c6e4722252cca3229d128e37391928937104420c88451906406465a8fce83c3005410c81e0890b41742e94483908a13bc07185a1090615cc1e584af0439120e0718f510796417223bcc5f0b422ed2232d5c70bce10642088c83107a13cc359437b86860f241bd964502ca0c0c24f44518852311a220ca0b0a2910ee5db85ab08990b3eb4b95c721ba0b3a1fcd0e5219e33d42ac43f38382557a15fc54b057d0f8e89f822c87ab098c5f043d3ab0e47421e2c36d0a8d0ee60b4854d03450e0e3c5854d052e59420b9d20d02e62de21b3c6eb15710d7e35691dc862f177c8b542e989da1044a2682cf88321044ae442c7acde435487283e91ff10afe27690a720c655ec15dc4110a29074627781d11f9d0abea8b859484d3069c97a819c84c315e4b0a857484bf0ae47d642598c6658fa12bc5d30a56175a117c3451ec908b6850905309da15241b2944d029908a615295310092183a100c1690346596c0248d4c83f324fcb2241f782d2153484241f1852e068a0f3c60d026f04dcac541d587f639820e8ca69285906b622f80b9185612d45d4418b88be02d415d802f0e5e15e408986b2830f0aec384866b08cd05d60ba81a282ff287c07781a082fb0d2c1da417188be30ac33f84a900ed05861378f65027b4274a94412daaa6287a07fc4cd14710296aa980a481a3) (q (ReplayFast.packedGroup 6 0x205c40e8e710f9a50d417f81db0be20e6484a848a87331054600826323ea0e64a9442ff8d6a20743e688171ce220343a787d9260e1c0c2a9883705fe445c1fd933b010e17041ee82dc913b244c080893d0686251c44e86ad07aa300244ec10101320ac444e494b8d6a091c4a54951800a22a24a5c9f513de27c44fd83510491251e20a85bd09a20244249493d81321d4241bc6b5102e0bfc73882470be90bae080891301320ac489f8005106e050caa5893d128e11341759479081a116c1cb8490928f04d40a1913f12835b4c131837302ae3bd4932493d89de125c48b48379226040404c82b10bf220da175c005089a51e417592a9174e01da48bd0ad016a51e424c483789de166c9838c8321aa44fc7e7891704c6099c01785f7266a20da48bc37306ee064c175941107360f42489c10101320ac489f8005122e1ad440b8e71122627d450089ef28ca27ea48bc2b1127a00142fc863911520fec8728917047a06641339709054924f6277889d800a17c617e851a85630ac41358ee10c321c7c00285f10232050c4988343270a54fc2788511180222740738397267522761a18cc9113924c635a88171ce20bfc47c85f48be309ac77086190e3e1c0c0028751270a4f142f8883e8ea300141da410181321d44080490f950a2a3453089872bfa2a1a3a8c00510f21d4409a8143199224dc32f8005121e24c249bc71520c610bc67a4931800a1ad449a8403125319a447dd6730bf223ec6a8490f8286243a3a8c00510f2197c13596711dc2070c49186b512521d4410b89348ea3001435a881d0f9a20343ec84030ea2483c4984935950a2a545468a871cba2d52498ca27141e34344be4929800a1ad440e87cd125124be0358ede92530fecb3987510cd223ea491d0cf0cd2557a490d6731d724c04517824713f1242635a880d0fb243d44798a2c8203001408082b110f322a443c8908856318d415842018e2a13b42a582170cfa080243cc6b5101a1f6445490f510f2100c4f440f781ee2b323a8c97113ea34344f442fd87f622a2158c26b1dc20a8414e806900d60bf4664862f0966033a080c0990bf2001408081190ea218e449088a9227e1ad440e87cd101a1b9c3ec84d50b661c0c1588e5710f239744798a329243135448bd13f0bf218e4002823d04ce22a41fd90e503320a9419680c3086e22f23a8c13502861c7c002826b1992243c3a88343270a0e64085490f89de13149b483b486cf0d9c4d481ab15a9040600286b50202203440e88a90dce1f341fd8217219e1c0c48982b091531ad4485930113f5040604c810090f3091c2fd91b5141d2176637967313451c7e2a5871e8ea31ad440b87b11ce21c0c2d984d505fe17d41238da71cba26945688ab714f657f456245f5946a289c50e8bbd140d04068c2826b000a0ed49c293c507320e6c11782eb0e0617c428e8013032604022f8c6b5101a1f641db83fb0bfa176434f8ffb1eba143451a88f714010bae277942c81330ecc04c413b8796099c2fa887881ef2b045488ab309762d52058ca91173a4fe204cc6b50bf203dc058809913ea04ec08b89f082773b9c4f784e70afe2d5440584c10f5627fc77c85f113f5026605880f7075a04fc9838099190604ec326851d0026098c8fa92811f063a0c0c98bb10cb222a209dc5f9022e04fc983809919060fec09d86ad1802098c8fa95291d062274002890a827704fc983809919063b9c0028ee50d6617642fe87d30fba1ec47b087510276341c45182632bd63e0c0c9885d0536021c18582d905ba091caab413b82ca04ec1ba81a9076e0bac3df8f87143a57ec53547bf94de57ec51342eb94da57ec5104117827e4c1c04c8c83127e433c27787bd0f7e3f3c08b8c7d019e17dc035826305360a841938638816303dc05882ea85ff27bc50089f120da2792175cee70d6a27d44f78a010b0e0bac4f8945126790bae77389ef13ea28042c3813f260e026464185f909de0eb408b82eb2a7e27fc48789fa816303dc17f80b081fb1ac407e40b1875a0264058813d1801026609f8069082a026209ec263027a47d2058cee7016217c4002813f0a360fec485410d821a1aca058cee7000a02c4489c5b30bf21c0c31c8dad048e28d45198a27145a243e26084de85ff04fc07b8ee7000a433c1fd82ff0be2242a2a9cae70aa629e2447d6d515cd0bae09f90cf082a4c1c6418ee70be20baa08bc165022d17d60c9837885d704fc867841509de43549838ee705d61acc2fb826306e60ddc1e8819328210bfe07b83ad027e433c20a84ef01620bfa2e1d0ad08be1d5217fc13f260e320c77386b30cee04362fa883481ef3b9c35a810d01ee27d44f789e9111e27c42bf84e7103a203474587cd0dce27f432c82b193ea27a417f89ff0562170a447c9e9000a277409f86b50bf2433c277966b0976241c947910d13fe1b9c15840f7821a243c4478659000a3b9c35a80f7144e283c50e8a21282a28ba447c0051dce223caf2890b0f520fec201864d150a2a1c5468a9109c236e2447c005111e19a41fd967311f5243e086813f000a433c1fd967311f619a4485c6b514364c0451649078cce197c33280cf0432333c035819d05360dbc7c886b30cb217da086c6b5021a3b9c4fa89ef140245044f4410d9dce001435a810d120e1c0caf2882901ee28d45138a1d23160f647ba40f78d6a) (ReplayFast.packedGroup 6 0x1e402880d5017203dc04c83ab10364ad419182e7012e32a204cc0790086014406a913f026a050c04c810d07561c0c35a832d102e39c4a1a92f905c10436aa583ab128103de03c804300a2035404c80050bf203dc31c80b1020218740cc82a5075617e417e83fb04aa1e92080c143000a33d4641826305423b0c1bb40f780f2010c02880d50cee02e689f8497017213c441c40d580a244fc03c809901ee010c02880d502020eac00286b5073203541d584ef0cca0b1c8af84370332144c0cb832305ce1cfc0314101a27e0eac35a881d0f9a04d408684ef2d4211244c6810081ef026403c804300a2035435a96a301ee59cc40684030dce1a1454a40d5817244fc1d5867f021902e60a18cf519060c32028c04300f209ac49b805101720c8c31a952710f502e6021805100f209ac06a80b903fe18740cc829b06423b7a085d3450a8902e604c8043026a014430c8079028633240e889370d6a205c3d88e7104d602e409d861c81ab19a417580b908ba189c171849080a301e40218143026a33240e8893704d60144191865f0c6a03f4589862f2a4e07ea028c09900f2010c0a181351992074449b826b0d6a014440686e701aa080410b8403125e042a100c13503860b1c932818d0da60de20e8c34305aa3f6a06ac6b5101a1f640e882ff29fa085a028c937028604d466486b50cd219ac06a870300a20eac49b866904d6035440b87b11ce203f428a813b8e0606341b394a706f1014635a88171ec220343ec826b000a0fec9c091e707560ccc32a82df054e0a6c2fe8ec30d3e0de47a083b7072229fa021c079013217e402180512d4a0eac09d93071076196440d8c8304c617dc7e78840827701e402896a50402026402183ab000a1ad432c813b219e0e6610b840305f9085e5428a8d130e2984543857f0d2504ee2fc83fb2c3a0bf427786651a79014604c8005008601e42fc8051260e20ec641813b03fe18e41d580b105fa21041fd8263110a146c99d86ad2c3502c641d80b083ff20ec64180050d6a09acb3887731dc20edc017822f054e205c7b090d1145e3fcc53c413b907619a431c83ab19060c3442080b1a41221aa028c0990d6a0144058820101ee59cc1fd8403219e24d207bcacf134606ac57240b180a2010c04c86b504d659c477081c3101a248c37381ff042e24d4201810b00d64184112885c80a3010c2fc80790d6a19a410086390756014486780f712de24d2028c3fb008601e43348099000a17e417e961d09de4354b50813b08c64824067404380f202c4983804300a2433c28d933b09e6026c01783ab0279014603c83ab07f6014402180b100f25a941008099073259cc17fcacf15ce268c55a8ac305fe29e21ccc0790646026486a8399064621c48474399882a20f414d819306f20f4477a83012126121c173404381624c1c03c80512d4a0804021841519060eac1868834865b26845718acd156629d456082ff8422139c0d7871085fb1ad440e87292602083c4d08acd14ea58e456042e1a7fe26a2058c07900a25a9410080990162433c1d5810d8d6a03dc35a88170f6225bc48740b187f602c2028c07900a24c1c05c810d0ced0ac613194330279043603c8051021a010e28d86b110760c34021410d80f201441d585f9260e461405c8639000a0fec20a8c83021a16cc3818caf041f1ad475c930106aa28b2086c4ef021902e61358ee1075620ec07e83ba80a30144100800509aa1ad42fc863901620fec86785b30e0603dc72b8caf0bb639749a38355146502c635a881d26021f340588acc80a301e435a826b101a1b9c05c81ff00a20b8428d405184d601a402882e5053507fe04c826b00f217e41fd966b021601a4830841f18024da41f391072cc628c4173410b85360c2cb398a93159e07fc57240b982160264135871f00f21ad42f6866b0172083c15882e1a86603f2158c8170f621c0c359834306ce3d0435e899327fe2aba107c01b00d20144233829b05c2195205cc26b0e3e01e433585ed0132001435a810b102e39c440687d90e0616cc77084d507f6479c05c81c90bea180c2fe83550d3e329c6358f411cba1baa085c0990e3e01e435a90cf07f6035440e87cd2ce60406549888f27f22b3a06ac5ed0756074203cc0990bf204041588079016f001432f83b506860f2432c928906ea14041318f790bee063498340798bf20ac40808099000a1ad405b8119041e01e489f890901aa22a203cc13502861ad41359671126e33243348e83101a1b9c17580790d62042a03cc26b0a2a06340cc819706f20a6c1e5830b28120cb407c848d1d6a01e4343928285d7050c206851119060baa107c135028623943de954b10d61864a40893f00d618e467c82a504c6150c67a840d117902de15885f90202026400286b5230a02dc107880d0fb20bf445496df01ab17ec4a58a27143a288406a8a3285fb026408082b1041e4c1c13596711d063b8417e8c831992042a17ec101082a20fa107c5f9016e46143a883c90daa506c02d40b7a60e001427790cf0b36552c4358fcf00d602dc1758639041e17da175cceb1ced02de05b83b48563040404c8005056244fc48982eb0b660bfc08c8143073224c40ed82fd015d0e6617f814302020264158913f092e24f41cc8cf5180220e21ccc34307a90bfe489810101320ac489f82eb0e0616cc00286b5113a))) (q (q (ReplayFast.packedGroup 6 0xefc19b9352865f010c002832f083e10be50a89dd080a242a20fc043000a0f2c1f6caa507ab1aa44f6432f865e01e40218005023e0f5450a8a1d080a138c74393dd141e21d451043d580f2047c197804307aa0fb4202841f143627ba20fc40509c63a1c9ee841f13e221d44f4441fa41e1f5446943ed880a2adc2718e8727ba2a5443a8ac487ab2aa44f68a67048e52843348aa6865f01e4002832f1466277451a8a07077e0e8c51686bb07150e8e002811f07322872197c043000a0e8c19783cb880a22a21ddc3bf07150cbe5558aa513da299c1df832e8747010c03c811f2be22aac5548a9913da55a41ccc6bd0717461ca2f432d89c640fa056c24701590b867d28a4080f30b84008807905c20dbc196840512a10dbe13586351e890cb617080790086001450a832d0cb2004455392b113d90d9e31a8c6c865b010c03c8a9f05c22aac008836f000a28540b489ed065a091c552836721ea1aec374436f876e2f2cab443678afa160c8dc8a9c865b09ac32b93c51cee2a9c53395692c160ccc9a942e186ce10140218079000a1ad454c8a15153e0cb41b78aab0cbe0ecc32c8aa513222a9c360947f0d8e1f3c17083550e561f2427090b52ab10dbe021807906de0cb21b3c04300f200141b3832307160e641d1805f032a28721d1cab31d961e7c97543998c6a31b403586610cc6033a1c5c36f155659cc32c8aa686df2a7c54c85870d7a0ecc4c8821121da0eacab4436780f20d9c1b7865f12a10dbe00286b5032a20745138a1d25e628d21b3c04300f20cb60028a9913da2854123832d0cbe02b4552432d953e2a6435a80b915550bfe36085db251e0b849a387df0dce13ac11f86171f561b6c39e927885fb1a443ef87e3105a1fec05142f18f9220a412a415f82be4c9a175d1b30f762fdc76642e18bb61c1a16ac4e3207e0ecc4d042a189c64f84064429d8d7620343fe916685270f743a4422b84562a7a12ec4e3103a205c81f87cd1ce209544d4407980f2010c12e84050d6a2a7c14989ed076608aa149ca9f09822184735425d880a2aa212dc4e30d82202212ac587205a3dd20d2cf4d2425014e2f9805281fb117c48840b98d7a161ca37936680f3010c00280b9034a01e402180fd0d6a20343ec95e881fb001450a8a9f098226644f6801101f908ae0d5899081fb2a7c35a8a9916aa2a74b398aa70bda0eac33480fd122d083e0ff83b7077e42dc1a18a7a83ff2b8435d825d0d9e2b142be91b8834b010c55480051466065635a936d06aa140a0c9c68502bf516c4bb40d9898238da051d52b224d01e62fc80432df2106c26a96a3014601e475c40a38c7238e203cc5f900865be420d84d52d461ad440b8f6100f20b340bb827d06ba184413580a31b8e1544115851f02d254b43c5825b19e20edc39e87410e6a3afc3b08f2902be0e2c9b695fb14cd02e635a880d10161f643cf9213154a4c8451640798bf2010c20d84d500f20362051c4d50836036203cc20f09aa17e4021841b00f25be4b518e3880f3001403c80430bf25be4494863880f317e402180790aa2135420d817704fa0d740b487152a5a3c143c58ed307465be4b518cf11b8e34c47eb8de280f3010c03c8069033201ac051819b03260de4820829d03da57ac2fc841b000a154438a8f051dc200bc17896f90c7210bc52588fa80f30a6c02185512a5a1e2c7c240438086153c0028079006a486c05c8f7921720064131871505e60c8c158829b032a4f4205cc04300f200d490d854f0bf21bbc05c83ab0bde08f40d2826703fd08f6265847e834b0c8c2fc8f9703f6069205cc04300f202e4107c26b021907fe2dc963d019d02e62fc80b9021907ee377921b006a153c002806b032a3b0c2e885d706f2132c0fd85b88173153c3824079808617e403c80b903fe219c43941ff9076153c30e8c831ef20c342d78676817302e4021854f0b32169c03c85f901aa050c0ff826304ce33d460080cf0a2a5c2c1f6836f270107fe021854f017216642d385f900f203541008d2503fe53ca100c1950d16175a0ffc04300f202e42a785990b4e0746692867513cd03562a785990b4e34949e886b1127e0694067826b0c72482205cc04300f202e42a786b50bf20ecc31c80d502860744600851507f61f3c98087f91522464c57041fb8bde34142cf8f8083a300b408040d58a9e001428e83fb041e32b205cc54f000a17e408f826b1eda0ecc06a81a50286074405c80fd0a2a146414d82e71d860c0ca8541a58a9e4f4428e84f10e3a107a06ac54f1eda1ad4185832101aa050c0e880fd101a14543ec86e707f646ec34387b715c903569e883ab01f901e602180790bf200d4037854f1ef2098c0028639114d01e60218079006a153c2fc80d518c216642d381a50c7207ec0ff826723fa033a0ffc005047907ee002863921fe08f42a182932441069600296710769035602180d5021b001443c40d580f2050c09a8cc9023e00d400285f90a9e02e406a810d00a23b0c73c851502770fec47d410d8bf2153c08f826b00f2050c09a8cc9006a02e406a800500a206547618e79278a069428a80f787d2244206ac50f1a0502e627784c526d217ba03cc54f006a00142fc80791ef201bc31c809984c6229a03cc54f0a3a0fec00285f911524f44278854f0a3a09ac427841f061201a423a81a680a309ac14d40438086) (ReplayFast.packedGroup 6 0xe6435a811101b245f44bb4111800a010c1d1813b01d207841e393ef07324b4402d80c102220ecc1ea8c891e0222a2088c0c3000a17e4a5581c7035e18e421b811087ab0ecc43c43c7800a010c2c0839909de168420f8be3212629dc22484bd2361078600283a303c2001421d41e1800a0e8c1cc83c727de00140f09328878f00141cc84ef078e25bc1ea8a76878f0e6435a8581078e07468bd84bd14ed03a6002804325a20e8c09d826b03a219a406c85dd08ba001402193ef09ce036409d86750ce6033c968847519121054a5581af0d6a205c79896730f6215f41fd85690ba6112407444158cea32243398415019d11d600293ef09ce036496886b514ee11d47e694aa88eb4fbc22592d107662e04054445d89de1684071857521260edc0d4961908920ddc322833322c21fca0e8c043000a0e8c0e8843b81b24ca435e86b5131a3d04224857d0b16424c9f741d180860742218c12f27dd10be27784770f8255d220fc4830e89105604a884285b7133416d43d5899a117c39c8f9307690f2e021800526520f2c9f781e18b1607821e5c043000a176c1e3919b14ed0f1e2779329215a15f40f0c429185907462f6826b07ca0de4aae8e32837b16049a4841e82770014021805f03c2010c00285f903a204ec1a181bd0792204c1d686590b2e23c421d86ec837b04ec0e88005008607841cc94f70d6a4ca435d83c723b2105453b83d5079606f47a043d5800a13b4994839929ee17e42f9873107a9107e00880a8882b001402181e107db25bc1cc41bda4624fba09dc1d1000a010c0f08399078e06f433380050cca033c4b78a770cb21324008870b02763c0a0dec005008607841cc93290d7653dc35a81bd01b20f2c7a0898d1e6a4fba0dec043000a07841cc896f14ee4ca41e394f7037a0f569f783cb8b061aec35a87cf1eba1f240f5c3d921ad06f62768011217a06f4b898a690386415c1ba801700f5004e0f58012878f001402181e10fd20e8c1cc94f7028e29dc2018fa90631051e1d1839908521564a7b81470c3a088ca55843524150e8e50e8387128906f600881bc8733256c1c38a2c828f18746458415028e14720f0c26b03a218d433081e1270a0f1c67c41e183a2197c02180050cae5a9406c85dd0d6a4ca40f0838707272774aab916883c324ac48d95731219074600280430b0253dc35a8195898245ea06cd325145d02a6486838713b901e6a72893a80bf017c030d5f11429017e1c395f11275010e021805f00f201846d788ab12de235a030c05f008601e446b80051116031c0628027004600540128061114a0cdc05480ad8a9a05a48f68a7d102a596a054c8d711761b0401380c70872238c2ed808501021ad42fc863905fa10a44738d371c82317c2b088c08127100cb394079823e22ec002888b012601e44524093800a17e41d596ad270a58d447383b7201a1af4b3d88da80f31ad42fc833700f222d4271903f1d0e21940f088aa80f3211401a88c110ca139c79892bf035e205c2be88e71ec20e4c36a405f8086017c03c804311ae031c0138005087222ec463888b018e17e4214809307565ab4b1a85b711ce161c6d040938d82176c35a88a5066e09244608845125a22d203cc0270046005401291ed20c657c445a4061810602042fc83ab06865ab41d396350efa239a02fc26b018a017c030878b2a5a197c1e84061917618d413580c7010a009c040865f08622a2c2db88e701521ab477f8b8880bf231c13580c5000a1ad42fc88e300be1e2ca9683d10cd2236c95b947f0616040cb1a405f9176238c46380c7017a009c00a86b50bf213742608b551182211445a84210aa2101406c404380f2010c00281d1068606545f483c92ce2204c49f837502ca017cab283430792127c9b785a7019e098c32c84f7058a165c04981c480bf0eac056840500be0e6490980610faa234c4f74399956653c4a3e40ad954a28544f680ad153106560e883ab03290b6e5a687e0832b0654021800503e70f2c55283d5142906560e883ab00f2047c02180050bf207cc32b84632df20b6c0ca8a1d20e2283a16dc6b5142a27b4553880d048e52e20f9c1d1270a0edc03c811f008607cc16d82ff880a065216dc005146627741d18a3483e72aac55489ed07322a620e8c079008617e416d81d103e60c8c17f86670cca13dc654885314fa03b4610806b0836448c03142ff808607441f686b515562a94ab08a6683e7074403c8043000a0d740f994fb07da0bfa02fc405156e017c57043ed880a00141b342ff954a2aa450a88af11662a64214891d07fe102417f41f385b60744af881f286cf1ad49808195145907ce03c85f90c72010c5558aa51552299c35d82fd2a262a64415854d0fc621c4904877b03e5074613582db06ce19cc0e84367808601e4af8811f0d6a2aac54c95690d7a459a197c8110d990b6e03c8043000a0cbc1f686670cca13dc66780cf010e03b4610806b0cb21bf41b382db142a28bc22e8a1c85b70f2c4f6960b05b62a9a1f6c32f00f2010c002841f085e010c03c832f083e0fb42fc8475030a5be44a8418591be061223ac005080a11d448589ee88eb1014271927114364b544fd89e50ea61e6a20fc0050bf2047c23196f9083e2854233d4291439118e31a93d70cc2333a22ec4e327a9107e32b841f080a195c00288fa883f2aac533960b154e)) (q (ReplayFast.packedGroup 6 0x383a182c00f217e0ea419d80090d6a0dcc1ba8e8104de041482b83050a623b141b385b30e06374c6fb838f1a4d0c1619d837523aa0dcc1378c731e4215546ac4157801e0ea4021800902ae0cac2fc863b0d6a205c1b38e71078e4514ac18305046e000a0abc0430bf218ec0078009075242fc19580210d6a205c738836702ae3a041e3cdbb139e27645de89ca82af37e46ea838f02ae34a21b3ca6f14d602e453f42ff84460f646a742fd93222124533428b8d6a4d1c40586a50bb61e7c2838aa4801f010c59b800e83e759a40d340618c763652007c00f00c20f1c02181f3051653ec50e83b31372277401a824328fa2852145c1f3076601841e381f3001e53ec021956f29de00d4a3e951e83e7010c1e3800f00c207cc4be828b0d6a0bf450a8405274a28bc334836685fb153c63088950b322874510857d09ce3cc4246428b8bf226e44ee8243061e10c490d86650cce2854067947d043e134c37e8a1c83e7010c9a681f300860bfc02183c7001e018435a854f18c222542cc956f27b615f427383851e620eac4e041f380860f1c007806129de143c21d921b2a3e04a42029389241d018617e83b303e601841458a15080a59cc517865706cd0a2e17e806100860f1c00781f3146a1ad42fc854f0756281c24183bf0dde17bc50e933d1441018602183c7001e07cc51a89b90d6a17e43208a332a0a0a2c5169511141e11fc03042fd808607cc4dc800f078e2774121845d006a0bf222ec04303e626e44ee82430bf2003c1e386b512fa0c3c66a8a0f0862117417e443186560f9217ed11d142907ce21883b3078e003c21882fd006a010c28792b103e6195c971443180860bfc21882fd001e010c9a6953b078e1ad42fc854f0756120c37785ef2ade4f6c95f92588907153c26690b91ef24ea45b9834502c6216431e42fd808654ec2fc932b0c820bf417fc2ff2a3d0bf61c2800f078e010c35a82fd06d63c4217ec04308fe44fc4e982fd2add11fe2a7888310f510c6021850f269a10c4021850f001e0f1c2a788f688bb153c26690b91ef24ea410f8b73003200a431e809f0c3216f422a443ba9de17e41f6443189e6547a1e5d6f908363672122c2a91cfa0f5c7ff400f848a010c21d800f079626e435a880b0cbe28b40088a1d0d821b121e5c00f0756010c9ad82452a760f2c008800e8797281c1df86b5293e2872122c00f07560ecc38580430876091432c92e326b64d3435a956f07964f6ca3f87cf0d8e11741aa87c90e56120a1e5c6b50afe139c1c28f311381091600783b3001e0eac021800f048a0f2ca9d4245a6b64d34a9d824506aa27048ff83bf035206bc4e684312a3e49ac385956e88631ad4932857d00224d3cab7400f808610ec00789b913ba090c281400f801e0eb421d84310086143ca77847f0a331964971447f808631c43e98f61070a270419b885f05520f5c1c84431801e0eb4021953b008653bc1e5d5e5268e20a41c2847e801f010c28794ef08760f1ca3f92e3001e1964a9d400fabca20a447c8a1b268e10c408c83fb0d3e0f2c867800e8a1f0e144db4503a8fe4d1c51785db0cae28b2280c6b512ce27044ec89cb257e2732279c12911f113164d18129154d12361d58a06887710ec51380432a0a28cc35a92b688ff1b744e0443b88760ecc23f845d80861ad4218880d101609143ec879f08b911fe021935b08760eac021934d078e0e1435a86c70e561f3c3e48043138211fc4e6848302320d546b390ce890713bc85a447f8d6a20743dc86c70e5606bcb1c8f8706aa55bc1e5c54b079511d64b389c7065a272a22ecbc3138d10ee21d80431372277451983112bca1fe4343443b8bf2010ca7783ec886323cca8f83850252259a217c9ed025225c21f6c32b00420f963208d9487ab26947988ac48797240475c43c780864742186d0e907b23bc2145c6bb0d8a1fec343828b0ebd08b635d86bd139105be466816f2b0606020f7cd8d05222dda02fc05f03bf33cc4a68b7080bf0a2c140828f16fd010e00280432b9e017a0e8cbfd11e1071e0d795fa837b27c44b88a0113ca4afc4f741b793ea2434106897083470d14186413b8b3e115c5d44111868a098c11d81b6821b1f8c4bb40e9a4861bc202fc0050086017c09d8043000a17e407490a1021a03640ef93ef034604440de92d123b20eb45b641bd8086001473a83fb045a2d0c99991a914ee0aa422484cd239602a2088c4ed04d604420d1c005008603a408681bd01b1043609d80e920a642842a48043000a043432b8011045a19f41d681ef0cf21182086c13b01d239d41fd8043000a31849948549021a0e642ed86bb24261f4c73887c3224e4be47df876f076e15f47cf410d800a010c2c080e90276414c27685490d6a1b8430e81d081d3010c0748343021a0f241d583752c320f9476a83a6821b03a40028043074604ec35a93290d7a068c1cc81c7021a0364218800526521af4002844d0afa0786365882b0fc625e2086c00507560e6499483a30d6a17e408684cd0e4e4fbca419536838f03a402180052652068c1d18677000a010c2c083cb0731068e002804307461af41a1826b270a4f14b3a83b70dc61ab42f6851b01b20fec19741118c6a068a074c13b008600142fc80e903c204443338665019e134c32c842f038e210c04b80950769071e1f68a768223010c07480050746) (ReplayFast.packedGroup 6 0xb3c5174237846227742608e6b0ff61f8c5168195143a1a5c34c92dc84631ae40ca41f986860f240fc4213801e084a116c00f045a096426081950d2e1a6435c8a35145a277473596c90ff60edc1df87e3140e18541a195f4845b1304109d32f285627da0facd8f051e0a045c68db51f96451461782d31b9d07be14282911afa2de48a28fcb1b0a0b4460b41eb83d63b6a09bc587026d053e2c3814e83d71eac1fd87b30f963ef20efc6b7053906f635c829c831b3f9ca76860682db177c150414f8b7e43ac97c413983d6394201fc4e3207e1af4189914b101a0a84064840707fa1d3c09083551cbe0b7411886d70dea00fc86f4137a5e63a8c092c82f0f561f2c12a410ba14604da03dc017005605ac03d8cba82130cdc1df876281d309d459c81ba80c31ae4822404b881e105c6414043883214342088cb8806f1adc35c8a12801f010c00780370752229400488e726ae0ebc1df872310ed00de007804b0956003c1d7800f00960ec42fc8043021200dc19d80090d6a0ea485f8d4b0a62046409988c52a7e33240178ec507d60fd45cd8e810caa1404030964b2df203a46c183692c1503a62fc82431aa1018600483a90a0217e435a8021065606f412183e4806f012c084800f0012010c2fc83a9217e14c41d7806101d2030408580370c7a01c437d4037806e26da085c26d2a9103a634084b5095228e2030c04b001e042402185f9217e04cc1d785311a960ec419d8009116201841b9837708a647540c690050bad018645181770b764514aa48655005a2ce4136800308be15ac2b8842302a6174cb3496f90c7a0f2c9d58e3f1a6631146b2800703ea480a025c00f0762003c1d78043001e0cec084806101d204e40ab94c307521ad485f81df029e012c027816d024a4cec0858243046e08b20b6c3a902d9053e030800f0676042407481390752077c24e90bf119a32840a7821302d657aa0efc5f90086003c084806101d204e485f88cd0676055ca6183a900121ad42f68c772b6255dc1de8b7b009604941058243045a0dd412795a5036e102c0f7413986764de2074c00f0762003c1d7813900c204240ef80e8846f4e7c0db40e98086003c00485f9046e08b40ab824302160cec1d4849d217e04640c082710426005c025804f131e1acc27080e9049f4ebc1f640e981d206da11bc8fd0516259a109c00f217e010c1d48157001224148fb81050c3e56d422995a5072e001a0efc13900c2003c19d83a9093a0cec85f822f18e63c8209cc00f075e010c03086b50cae084c036c02122e9018600783b1001e0424030813903be0ebc036420b8d5a0cec2978538824b23f44b389cd1382271c10581250e9101b62fc8043001e0cec81783a902ae42fc482824f119a013c0258b21267601b44ea89c7138a588495741df801e0ebc021800f021201840ab8549214204e419d8009075246fc4bf849d046e0dcc22995a5072e306209cc00f067604240308139075e0ea417e806d8086055c121800f0676002485f88cd2a9201b41b980472b4a077a09cd0a1027213b482988b085fb010c4b3800f0212018439083a9139a2704021800f11fa082c35a8b5d0e91018600783b100c108b61c4893a80c3018400783af0086003c0048157075200dc1218304806f276411689d5006e2702030c00f075e0182036c04302ae090c0078009120a04141bc955d2b4a01b40ef40618bf21ad4021800f0012042417e811902ae0ea4030830d1ed20dc41b38043001e00241d480611ed2055c2fc86b502320c34121826d0c7a2df41488d951dba56946a183d91b350dc6aa483678c7a1bea186c8fd13b2259c4e589c104164afc4e6872527362712030c1570bf2084c010832b00c2090c4ec822d07762702182d47f02150a2e4e58f19138d042600783af021106de1c4893282af06dc4db4109801e042400483a902ae431c7bf8494842f18f40034157801e04246a590bf023200241d4815700860c1417f82432bca0a2ca3f88290cae085a17fc9f5140227bc18689ec8213003c1d8810882170e244ae410982ae0bfc007833b00861ad41d490bf023204246b78367036e090c9a3947f0bb256c432b810a86cf57c44e34109801e42fc08c80090752010c0848367036e090c14543678d6a0d9a084c00f00120ea417f833b00861ad48df85d906ce04240db436793b2274cab089c085ff003c1d882fe860b273c4ec89c7061a272a17fc00f0012010c17f83052bca20a41c4896112a625145de892a860b0ea400742ff91d21ad44e789d926ce272a0dbc3891219055e007815709560ec40db421393ae0e244af41b7801e0ebc021800f0012084c0ab82fd06560084111833b1ade0bfc3118d4f036e365217fc6b5001e1b1c3bc804306560cec1bb837312da0edc02f88e913ae4d7c4db42138656008411185f90c76084c6a781b791d2090c0db42fda17e003a109c32b004218ec1094157801e0ec400783af02ad084e11182ff1a9e084c58342178aa62b3a0abc04306560084007800906761ad41d490bf0232055c18284531dea0e5c1b38145026614c44628cc90eae3b1440b880b1da600bc31583f50e061ec43cf86550922382417e88510216112c10b4367a17e00242298397076e04641d4833b044631cc0c08e8106e209bc1b38f21008e15546858c1912050d9e19d8c7304de3c842aa91f70c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x13d42d5865f15124df207bc1110cce02dc07b8637049903de32f86b9001e2ac456b8aa10d8219640b68ad8816f003c05b85ab0cbe196482c86d5214e11348db8bb721c20f1499b816b021502de05b86372ba2086407b956d27ee045ea5283f9005e126c44840b789de1ae40079337016e04fc32681172cd6241a088c213001e2b6c088858104b22f22088c2130d7227fc0888aa9156e138c1078ae5060a032453d83ad258d083e55b85511552003c56d85e70cd22b848918429041e0854b5184d51c850856271945d05d5083e96382af1939044610981110b56429c2c0411189de084c0078adb04321604b5180f7221a4a0c24d864c81ef13bc2f3866902223f3c8e79123068e0d0c64180f7053d04e635c81250426003c09c89d713a2007c4b3820f138e11d427a94e3138a08541a193c122da0f4a10ac9b70d72270407e89d50552205c81f90770f8a1a940d48d7f0c9503f62f380fc841f003c4e8821313ae049410782850a964742107c4ef001e274400f89d91396161c8a089c5082659949f990cf0ab2274c0a195c7015e22b49714139824a04e410a824f041e007c148836f00f741ec00f863727ee13d403d83430c1242dc2f4825d215e15e40e0806500d24fec114811b064e0894134425da0b655fa03dc01f00f6097416742918ab60a42167c18302d218dc034895507a2573212ec63727ee3344b69420f8272093c35c821315d2160412c88171ce2083a127c1390426093c31b825d27e609ac8f2425d8272084c127801f059e1ae41688367103a09743948a9913262a141088bee84bb1ae43e7825d05e22aaa1b3c63727ee334484b872f005e0704a1642d18c6e06349fb855120f60b2417f82d105fe15442c390a9096e3964a3c8c0485ff2aec559956114d50b46725957d15c50b3e21782fe84ab553c741424f8d722ba405c8ab6842b049409c84ef042a0a142a582cf049e18dcae8956d27ee320c0178c9922da14dc0b592e52b6a16a4abf424f8426160210ac1250272086427786b90426085431b801f2ba255b49fb8c83005e0fe48b683fb049e4cd4168857d2126112412a89ef150a1cdc4c94255a4e209542c389a927322a5a168c01f05a212ec78f4255940227944f48587077e2152127c0a914ee1cdca5542158d722ba410a8ab6843313bc10484130ab250fc867864d07f2050c1274215ad4642a209cc00f04262b6c56e86b902722a8499b821915620dbc56b8255042a099689d8343284509560078add06de4d4427a8255068642dc1db83a5151e538c7ae9497133d09560078add06de4d440228533295a432210cc6b90171085610a8ad903af177c8b44147a5e6207209cc00f0d724cdc102800f15ba02e45584125842604e44dc8a33024a003c51486671442051c50a8665199e4f2c32c84c9145e513c5074147801e28a432f8a2d0c6e4fdc51095d12ada30040178c830d6609542f38a1d145e15fc36084292212283c1698146824b28840078a29003e25f41088a3521ae1f2409292c50f9d04960078a29003e25f41088a3521ae1f1c73885830c6e4fdcae8956d180200bc641812502d639dc97c8a2c824b28d40078a29143a04948b68a2c8273075c09c821313ae26dc4e6800f13a2197c8e886b90432271c272826517d20c364e08519060b0cdc35c958106aa0912132c9d3139a272c2a8857f0852099433284371c8d08664e98219057e272a10cc57f09ce520c77c41d78272084c0eb84a704310a4603c82232956054495942558cca05ac219837524ee4b9210cc21303ae2b142c086b904322aa412a8be905210b76a318a94852329ec4ff833709ca1ae49ee958107f60d5412295c715c9095655b857f1dda2a540f5825515c107ae2bf84e50d823be421481eb0f51086610c813f1dce56fc55b857f09ce520c77c8ae10c66575210cd283134a360454a908b04962ada0ebc00f157e2b6c00793370cce075c55084e5060a267c33280cf043201ac9b5826883af003c99b86b9016e0eb47738a710cbe2ac419b8ad70492177c32c8ad8816f003c4cf80b70422360454741398426003c09c89d713a227344ec801f12ce474410885830d7225ec6c087c9138a1e7414881d7138d0a46209908b27e6272c09289d283ff4dd415f41398d72084c14881390d7207fc00f863727ee0b7456489a90422360454b82d315560c16272903e85fb1aec87642dd8c6e007c35c87cf0f920b744ca80b91a1a2ab4543816904b2334484b8ac119760edc89d42dd8d721f3c41487c90c6e4fdc00f858327f20b446689097005e0594a538cba85a7425c67a88d885a34ffc4c341ff8d722ba456285830f9e462c05c882907b22adc12c81fe8273003c55f800f15ba084c09c8ada824b54dc3d781248273003c3e780b90f922ac409c836f26a10a461098581001e4cdc00f94ab26524fbc2c194d0850b439426d82e88427084c13e935b09820a14962821304fa1a0c01090de850b084c13e935b042609f4341800f09820a148e8832b0042543ca8184d485172c7486f4285a65e50dc4fb4205840a44fa109c213144e27d4138c6b928d9084e10982311371095631985e5212e2c4a127c45b015d08de54c8aa702be2a92116c2510519084e260822d042609642608213046228b44ee8e6b0ff21fec3f587e3046e1f3c34b8699049e204c1288614849f4b144ee8a070f06) (q (ReplayFast.packedGroup 6 0x4b1409e89fb15662a9446a88d1007e2b8a0c2d0ff2c2e10d41f8857282db10a40de8aab2bce2a5a0a3c4bd055904f602981bd140102d62f3845f016a170c3aa8567252e04f4161406f802602a40298580800329dc05494ab02a248140004053a58a51b2009c03700f6004c9ba86372ba2496c9fb818d2ada451c01783a301520e6453b842900a6007c99494ab0a5a02241da8af310161eac623911f27de4dcc2cf85c72ba5014e05486370cb2074474180d925a20aa46f44013806e096403d805313ba28cc1898a1d006e28b4009854f0412283c01a84bd12fa39ac04487f90ff61d2c3c987e305b211f44bb82a708921c24517401380f6014c50e8a2d006e28cc4ee8147146a004c50784bd1cd61fec3c387e31cb625dc1fd95c701b1004e3f4801300dd051e360838b28be0edc1df87fb25a21f8c1a195f50519014e01b82590d7201ec01b8053028e153c01a8895041216642be816d156e2b8456286c10852139c40583d50f5629ec2948343079205641ba416d86d651b44f4414780a61ae41cc80a9006e11940a340138412104c13b84932802004a055c813076901be1da846511e1014e03d803700a6153c10480350d7201bc5748a0101322a5a037c6b9015601bc0de8ab6815727ec5708a9101330c4ca88406f8d7207cc0b681bd13fe2a5404484292246311a029d3290b0206f41cc403780f6003c01b932f1452003c99b8f8d157e1c540fe8aa109ca15340b4970b023e2b5c0378185151e5be440e90450f462b642848053023202ac1dc80690f6901be0079337023e2b5c56d829d29f62b7201bc00f00f601bc04c80371452003c5588aa109c64cdc106821315ae118cb7c914a8427086c55084e3102e452c3d396f91ce63a8a107c4e30b16447c76d87a907f65be43d994c92c950836007820d13ed03f600780fc841b003ca368ada840b221c13b8f50813301ec037800f145200d499b406f801e01bc5148ab1133e02640078a29266e267c55889f7265e01ec2a7921b05e62b7454786bd01121b1c395820503ba04641aa90d519aa2afc1eb933c840b080c1ec94ad0ba101be007806f03ff28a4558899f01330cb4550406f801e01ec9978a2913ee2b6c1899337013201bc0ff409980f6003c51493370a9e2b6c4fb8313265e18e404c81ffaa222a3a04cc0991ef107ce4d2836b130d0006044800103df3d5467b82a483c32acc5529455152106ce3d3852682f315fc8c6416d9eaa20640f9416b8552191a0a3c0d911e2177c8b592d081fb0edc9c28044816f18dc9fb8cd12135029e22f96a080f7084c00780b715a22b2c03d84a726b501ee05b821315a2029c9ad814701fa003c56594f7040a01ea0a3c00f26ea2b2a07ecacd001e2b2c00f8ad5144e1ae4a7b81ff04ca266c5138a9f02522af456a8a6f077e06bc3df81790ed5029e05b821315a2003c5659375014e03f49ad413997fe191a07ecad5155e1af451386b9001e2b2c31b94f701fa0d4c54f40fd8c6e4fdc56a86b909de5744ab68cf5005e06cc99a81a914de03de91f8816814f02dc557821315a22b34214935b0b661c0c0078acb003e18dc0c694f7014e154472340a78c6e4fdc4cd89f52ba20b4c0538a8d0112312205bc213016e09f407b80fd02722774519865f145a051c2d5865923a2429c9b792e32aae4b140eb4147816e04e407e82131466197c51680f70cca199c4ee8a1d086e10a418781470aa239243478e02828f09f42778147037607d41478281065203c45c1414784fa13bc0dd81ef1afa363c14480cf01e22de207ec213001e04e45148a3326ea03dc05b8139042628cc0a384f513ba003c514801f12fa28d413e91d102d208141088bd7258a36041998343141e281c07e83bf1ffe4b8a0a3c00f1452007c4be8a3504fa287435e858726ea28b4088821112f64b8c87687cb0bce0edc3d58f671df2245c34d91411e21044635e81e081ef02dc13e821301ee044409c89dd14662884333865f145a47441878117143a19945f482bf019e4b1450a814712fa196497195570bbe513c8628a0f089213448d14147842222da08bc57f09ce3be43d487ab0f661f2c73185bf27f2112425b8a0f03d63b3ca8f4111801e521a07bc0b704fa03dc088801f027228844be8a350b06045c96293fe822f045c51a8a21003e25f450e86bd04221c6209cc385016d049633e860d0b2a05fa08bc1ff23a104460079487016d03de10980b704fa52ba05bc213001e049405b8a291372277451980f70cbe19645168a2f0bbe04442d586d526de0edc503955722d21a743b141118c6e196432f8a2d143a0634088855128ed044631b93f72ba255b410c811681ef18dc9fb8a35003e25f407b84f502224b1450a94e3141e4ffc66890972a9615f4017916d02d646da088c63727ee5744ab681fd2b923264641891b02d6179429b820d1ffa0dd4516857d076e0bf207bca35143a161c07b92c5028e285207bd3f713ba55b410c83f9141e0fec25d93f9219a319205bc12504261ae409c80b713ae26dc32f89d301ee16ac32c936f13aa0c5c4e040f7824a04e405b80f7138e084c4eb89b71396138c08883ad0619044681f896681ef084c4eb865f0cce199427781bb102658b407b913f23a103de4db89c10426275c32c89d50552197c4e989cb086e10a46c28de706aa1564642813f076902de08880b701ee) (ReplayFast.packedGroup 6 0xac408093d0811b0ecc000407b80020ecc007932f15962b6c2608079a582267a037c06f00f650f41cc858114ee0e8c25e8429011a571c23283fb055a01e2046c58114ee12f40c980d880f700041d9807b00de00040468557012a0eac2cc87e90b4e34940548a3105ce025c7e886ff019d02a6443805b040e133c1f04095a87a19dca1e93290bce06b41d594ab07464b4462a93ee811b01ec000943d073239ec209820916d242ecae3860f0d5e02341db809526520eac13b841f0926122c40f846f095a174a046cbeb01190256893882b0746043406c408d86e60dd414a81052726053203dc001076601ec11184d50ab229dc2c096a3165235c41ee951080f701bc2ac820902a2088ca7b9205052223ac63f406f801e47aa01bc66709ed00362a7914718020aea000c00100f601bc006808d006a547c01b94fb2ae204f47884037800201ec006808d00de53ecab880352a3e138c10d8037040a025420a80a9176a23b465440a98c7e452c1fd860e811b003401b800100f602348e8854d1f1a05a410d8ee72c1a469c0d092c52a3e011c2728119026232d440e87a326161422046c00d000201ec0379571015200d404640a9800201ec0378037001a007c0548021295e02ac96292f6815301ec03780012ae200dc00680ab2a3e007c05485e5258a54ec96180e9234e522c641873304de227c1b940e989c6162c9ee90831d1102ae09f84132cb102a631f90790ced01be00091d0801b000403d800d00de169481191d11d2212cc792854d02d23fc437e406f80f60034000806f0cbe199c33291d1019e486c269821f1ea203a4055400d806e000403d91d12b1a4e2c00681150a9a4dd41958021295e02a4090d37502d251ac90e841700963c1413786250fa10456006803726ea01be000938b2b1a0cac01094af00de02a67888089097a543c93e8af12a2101be00080372ae251ac1fd84132852547a006c07b000200dc8e8800d007f15340b482bf06be0492006c00100f600dc8e8957127165634006803f00de12dc2668f110152547c200945528963192054c4cb09a6133425b854f0ba216e48cf90e502320fec208906f0b7a06a4a52406faae201bc3bb808d9e2204f4a8f406faae254ec39d938b21724ef42a7857d2a3e1b2c271882910561e743d585071d465a0201fc03f096e52bc010832b0c7e0a2a01fd5712a761cec2eb863f0a9e4b14a8f835300dd0036000807b006e47449c5958d007e003425b84cd1e22023496296012a3d023610f84cb0b9617341da83431f0216f478d80690b2e0de4a94818927a101a648c874727a1003601b807b0002474401f821f2716563403488191e220224054808d2b463e8c1bc81911d5e10dc00640a9a716022410195712a76448c0a9811525c6547c05484010242138c8e0412182520c3c50e8a2d085230ba08ac21f0a9e173c2b2823d00fa16e424c80cf0832104411a83072832451a054c73b139626e44e9897901334f943f04069843e01dc257800b05ea054c1bc870102ca06441da85cf24924f9a01fc32b004252bc31f803f096e0a2a01fd58d00420cac10f938b0c7e00fc40c8f11011230ca01fd38b211a00fc962951f09260fec40e87a31d9657bc50e402b8bce3ec49c8860d00565baa01fc09f002e320201bc001001e5272009d4df1191000601b8259002601ec01b800118c2026496294fb0b0251b40544001806e00fc31b93f7002641ec03d801f07c62864000854d03ee19f4034403f80f600dc009803f0e2a15340b481f70cfa0454034821b2c1a06843bf820080d307f40b4854d0b2a0ee4034802f0fa20f9c30641158e2a07f42a680532ca2583410d859480a701a4017840f0c1900fe03d80370026160401f8a77097a014c05ad2c522f5014e2a482e91ce900fe2c080a900a6152406e4013806e01ec01f809926ea004a04cc6650cce033c66784d32795004e01b803f002601ec962801f296e026405a8a1d027a283a05ad2c50132007c31b90c3016a27bc542899308020224094881d27324ab43d18449035215e423640b58c6e4b1404c92c524e20d4a04cc01f0c6e14b4861818d1532110c55289911556034436086c70e56026460583d922cd02664c882030532076462481a90b1615d454e403f806e096400992c5007e2774a368a3280df28d451981df145900fe037801300f600dc962803f01322adc55484e3016a0b7410d8ae1156e2aa427188e111ba05dc1ae820502422b1204cc03f00de004c03d8037258a074408a81f301322acc548813d89c6518a04cc13d13de0264542413da8da04f208ac21b075a0814aac81f9012a045456f89fb060a29d208ac15d28da27ba04ac21b040a0eb402d85e72e26025426792c31e06320c5f986b3022a0d820aec4290d82057402d946d0542177c4fe415d8182030c2678ccd1e0615f4095c3fb1db5048621486c12b020a84405812b0242178c2f087ab0db63a8c293870d0b1a05720fcc21b040a0eb42218aa514ce0cdc54c86c113da5564a2f90690ff617642ef87e3154e0a3402d8251099e3c0c770804b17e507cea3689ec83a300fc037801300f602d401b413dabb627a205ac3b506860f24ab281f906ea179c0b28846807f004c01b92c5007e04f455b8aa909c62b84214927103a20b7405a867683a32adc55484e32c66594a09ecab71552138c81f89a4807f))) (q (q (ReplayFast.packedGroup 6 0xdc03c80b101764d6c31f8551031a0304a5784c101ae49b4a358a1f1e1e03bc40340d7a442488c06a84d48183030406684dd1066287c91040a39906028a06ac40f0096105c05140bb80f618fc045956d005e320c0b28bd6816300dc8e840a18d5a17a405040ab80f20abc26a8037015651ac02496a3194a36945d98355051e26e2055c41d28d5028e01781652b0a3b82050cc8321b600ba045c41928d501ee35691cf180101e6007949d006f00040088036808b011486b406fa58a2dba031d36d04562aa2028c0a110290116775885a806f0144000808f00a20004022800f064647ac03786670cca486c01b865f195210dc4298c2109a601ac20d806280df01440078a2923d600040228ab115ba01ec56c806f1542138c03c84e30d7a003c1d98463133e2b5c09489792c3e141a037c323001e153c037801904c60ac414d93d103f61b7c85c407b801e014455886bd145247ac000804511960c8c341827d0346195c56b842900de2a8410784e3157e1ce40c28a8f2df2106ca2a8edb1bf61e6c1d585930b220f5c1ee8f61007229c47f9812901ae4682037c54f006a0eac7bc899f25ae29c42f787f5157d01160008051011e003c565932f00020114547881d0f9a34341d9899e808b003c0288ab100022b2c0228add0cbe2b5c36091eb14524cbc1d98659133e2b6421485df00de2a8409490f3279e1e82037c00f0cbe2b5c32c8ad90bbe20ec40d83ab14e20cdc1248abf10d602c404b9316808b003c0008ab1001e2b2c2c386bd0d92003c56583b3133e084487683ab00890146037800100f60144a1e808b156e28cc57086c101462aa427180ab15ca177c0748ae9020229ec9df879b0a0e0ecc96340abab8e0fec55b94291551028ea1e8ae10a9e03542208ae5083210442ef800d1906098cacd82b5054e02ec15c8ae9021229ea045c08b00de01ec07e92c500a250f405580a3022a04341b58a84822b4b1485881e0821b043408092c510161f8c360811507f618342ec91892ab225dc7428a2f066e29e2080d56506f502ae045807b01fa4b140008051287a0b3405180ab1532287455d83b3101a0eac01c8ea50e8a1b9c0948aad05261a1a055c051287a01ec07e808b014602ac1fd8101024902ae000943d0c1a176435780ab076624fc64483ab09161d14a48410180de01ec00080fd07f6014402586c1287a028c2c28101127e033c64485a70b32174c083822d1f05041e962917c820350a455540a3820e1cec080860d0bb24b140518aa5054228b2080c3fb024a028e962829c81170004037807b00a2571c1fd80fd258a05dc13e82cd0146040454c8a1d1576016c2c28a85097a1f3c9b691ab0f0a04a404584468203028c000806f00f60144ae383fb01fa50f40808115024b50a45524115a58a50a454187991cb504360b68a348203571c1fd85e7287a161402d8aab0202452a051c051287a028c083ca1d037a2aca051c0512b8e0fec07e92c5287a028a080c4e10b865562051c80b102e20343cf8e710dce3b2c0518aa481fb01bc000807b00a250f42a780d508821064208800d1906098cacd82b5054e02ec07e81008177153c2cc837705be169c05d901682032b8c51a8ae70d72075a07ec00100a250f403d806f01aa03a6364867681ab068c2f391cf001902ae9628aab146a49c4150407b81562adc055807b258a065455740ab80f61544028943d01561354b5180d5152a2aa45688ae12a0e10a4a768e4281ab50f406a80a9152204f455240d58aa25a8c26a92c5287a448cae38e4307f6110c8588eca815702ac03d8551258a0004028943d155228cc5688ae109c61b0421480e915ca177c07e860d1fce03546cf40fd88520feca76825b06a2367a074d43d15c22aa42f395c72592103c0c581eb1589038621489771b3e0d5451740d98bce4b240c540ab80f60004028943d00de02ac0548aa505aa28b2054c551258a1b04054860d0bb23f9c06c8a9f0542289a06cc6c1258a10a411b815f1b3e138c51780d586aa0d4462940a987f602a4a148a9e815310a40548236815715440d185e72b8e41e4964840f005e0594a8b81f11dc102a626082ac80f7014403795032d4601ec55b808d143901ee03780512a065a8c26a943d00f628cc5688ae10d7210a40548b5525822b144d2849b03cd02a6a1e91230152390a03dc051287a01ec5668231145902a6ae3804320f101ee03d806f0002014405480ab01aa540c9fb86092ada183c67a8419196a059477095b5079256541d99209044a5a4c07040d580a201bca8196a309aa50f406a94ed008610a472140d5a87e18342f48cf52b15010e302804281572b540af8ae68153068c2f395c7239e02562088fac80f701ec55b8a1d04622aba03dc06f00020144a8196a3059a01ec5688547077e3ac203dc6c900de0144a8196a3287a02545668a2d15222e7403d4095829e06f4513408d8d7245ea03dc6b923190146028807b001e2ac455084e300f3518c5474051801e01bc03c800100f6153c0468add01aa16642d382011a4a01442d38d251285023603c806f00f6153c0078ab1011a1af400786c9265e03f499e8abf248e3d72046cab10c722b5c21491231c9101e600083b3001e01ec9978adb1596041c03c407b811a01ec00781fe80f701bc000807b012a218c2d74095800201bc03d854f1ef2187441d863910e6) (ReplayFast.packedGroup 6 0xcec0028001018e031405e88ff06e600249ab403bab9e000201bc001001e212c1c38389110200144344001807e00ec000833b298600dc9ba85e522da54e485f80b10012013c055802e806f00ec000833b007e530c01b849504de012e0b3835a807f00ec000803f0c5a12540b483a91e0e0024028403f800200241d4833b1736000401d803f217e00141d880e5217e0cec00284ed237e052c78380a0807f00ec0008005001e00dc1d8862d218e125411983a9217e0ebc4fb800908a656941cb82168077012c01d93750002002402580010676026c8b6803f0157179419d83a902c100fe000809b007e02ac19d81671f2202c2055c0010676012c01f8181013609bc2f2916d25de02ac058c00528d502ae1d88b7a813700040048001075e003c0008005006e00fc4e889f70656012c19d86410156026c1bb40ab8266050466483b104de059c1d487131d02195400380e7072d028e25885d2806f003c0008005006d012e00083b10095026e37c8b94812b2aac54c8a9d0b162eea045c9c713b2270477989d2809700fc000803b075e012cb3483a9023200140458095028204cca988cb50c7e183401591231f62308c9c883fb07d60b24b36870f1322110cb0580d11849025672a95d70c19022e1d79669075200240028d4b1caa055c306851329da01e40db8389061e25844a2895b11ea24ac21483bf011207d4ad28c3680f3274c4e5817b08a1012e000803b075200fc08c8009075e0014896804b028204cc65a8c810c1a0feca7680790c7e03fc2be81190116025404d879b0a15026e73887a72a8a2aec7518ae2812b18fc22189ed061e1a3c0fa408b938e27644e989cb08521cec76d407987f64db45528aab153e2a644c8956900df1aec813404ba25a0cec002816e808727144e3813d139500ee007803b15422ac401f8119019100fe85f8000807700046a58005001e00de4e8838912b1000600083b3008600fc007803b016200dca4e804b00f218c401b80b10076010c007949d007e012c03c8f1100de52ba03cc1690a9a179444180ab0c0d01be25e80b1016a07f41a2852a809715340904043801e00dca4e803f26ea00dc01d80b12ae200fc00094af0086547c271804b0cea037c33991a7019e087c0378c89012e174c24784930afa11241fd8562809700fc025800f006e4874a4e406fa8c63c42025c001075600dc05894af007e55c4021951f09c6518c788806f001e52742f292c9009600dc90b404b8bca103c025842d197255740b0872f1d5201c47d9802e80df00dc058803b043e003ca4e803f0bca4b24038806f01fa485c2f2804b118a0402037c19100a245b402592168087003c01d80b1006e52742f280010a9e136c8e794d3234e0034788802d068a50fc137822f030e12f412f837307f64b8c84e8d61037100fe007803b016200dca4e803f00de00dc01d80b10086547cac795710d8210a400080790cca196433380cf25c6087c2ef95b71e22184cb0f945480f301bc01d80372ae2010ca8f958f0d8210a4007949d00020eac03c808b1e22100476d88230559022e21486c12a3e4ef42be8ea30f5a1f7c4bc92e3040e04ac9d74079816200ec10f80372b1e1b0403c8f1128aa022c3d04079816200ec10f80372b1e1b0403c93a90afa3a8c3d6808b8fbe25e42de92e280f300ec058803702c6087ca9d958f0d8206442e483790b7a4b8c4bc87e70f5e54dc8d382f5175101be01b80b10086547cac795710852003ca4e94af0c7e183c9fb83fb01aa051c7884043801e00ec0588037293a0004021921b00f20eac037868d0eed01be021854f2b1e0fbc03740798c1e4fdc20c800c80df153ca699571085201e40b1806e80f3153c91e821f21ca59bc805878f2abd01bea9d9571234e162c11e8c310b7238141eb8e20808718fc04593f7298d00ee00083b30002004403c806f26ea01e403780430aa200dcab891d102ee4d6c00082cd2b1e10a404a86670756026c00c8029005a17ac1a2943f2886055421a88470992390c6cf8c9d0386524c26183551a6a02ec01d8c46813701bc01b80792ae2010cac780950d8210a4a8f855123a24d6c00080a301363c4425d95e08137199c13a8ee10c1a32d404d90908147138c1fd80d51d9602ac3cd815903650256a8f935b026e54ea021c07900de4dd401b80792ae24d6cac78429012a00b42f593f7068a50fcb4a843500864e047e78c9d1b3e469c1aa8116812b00dc0378001012a0eac33380792b1e47449ad82751dc2070ca8180c10822106405140c19e221834ae395710bd24b8ca5284290d8234048d3409580f200dc9ad958f2a76025478895710b0e4fe408887cb25c61e1c0ea95c6812b540c8e8406f8002004404a8345005200dc06b826f045e0dcc894935b295e130403780c126b5010e021855081af025403c93f7006e18fa05dc345012e0b8c067826d283102ae08d817e812b00040088079017617940588037012a03a49ad80d702123c4426a80ab021a541ca8f410d80361354788935b295e130481a83e90cd23934971844b046a469a084c5e5259251ac080c40f005e0594a8b817e81fb059485940e98aa2025601b8079017617948e7809528d50306ab880c10afa15fc93291a6818352bc260880101823c7a06bc03726b654eca5784c12ae2161c854880101831ae4a8240958bca025205dc0010022)) (q (ReplayFast.packedGroup 6 0x1bc4f0808d14ba195c52b85db01aa10141b140ab814601bc4f0808d14ba195c52b8b4507f6104c52985db01aa0d8a037c08d14ba028c32c8a5f13020274528865714ae0eac008871b00de2932051c08d14ba19640e683b1140600e44f0809d14a20eb451e8337011a297432b8a57003e294c2ed8a5f0d760354af2919106c61f2427083fb089d027622f808d14ba195c52b90d30e72592c05a8a4d00820ec44f083fb01460eb45018a49147a1964271801f14a603442ed93bf0fa5023604e808d0d060304055409d811a02741fd8a530d6a19a49808a56813b1a0c04680c113020bac0468a5308be1a0c0608981013a278406a8ecd096e028c524840525f6180a046d5c701b20234055c981075a02aa046c41314921adc04680da81b3571c0048a030d72226420780d901af51b44f040c194ba030452f800901ae280c27084ef207e2922060ca53011a294422f81cd0176226c85e90ad018215f41fd80e724260a9c52b85ed074242f40d48899147a41940539077002e230c50140e78e12195452985ed14ae069497c40d7839a297406083fb08be19a452b80d70e12247452940d7a17a193c5049234818342b42be8899285e3b348d984b701da033c3368a5709be19c452f40bb89de13d45248a4d0b0e2904170882f07f61f3484a8ecc811b02ec32b808d14b902ee0e686f714ae02d406086ad0bce42b405d8a52818306b40b840bb839a1ad437b8a5f21a6538463140b5a1a6293437b8a5f08be133439c964b091e27840268a250ba615f42148dc115da29243e98ecf14a6035487a408d811a02d452986b50cd2297c1d5871b0d8e28f43b680bb140647cc7f981a9035e0a9c5e08a4e81770ebc046c9e1011a294c35a946c811b02d405d83a90012297c4f0808d147902ee5019355129e18cc524901f02520fec9b640b5a87a035a056c6b9104a1f3c40b88291ec21b442af91f281571c6c52f8a3d039a0ec450180ab017615f405a8a510b0e293427a90ad015902ee1d88a03066e0734a8c86d1054e20a43b291f303522f04056c02100722782055ca3d0762280c35c8a5f147e02b42be80ab231a2942056ca3f0762280c35c80ad1492205c7b091f30352439c09e8a4c815b280c35c9265035203da055c57d0b3a16845268a5f0c521c6ca588a492b8602aca90402194b60aa40568a3f01ce008452486b7050e432a010ca5b0552030452980210175039e15480c114a602b451f83fb0826186c52440c181aa048a05dc2a914a2130434287f90fee1d943f58e710c8e0cc452086a70afa160c526839526ee293a046c08d147e179c85d8a490d6e02ec0ca8a508177023451f85e721762924ae383fb0d6e20743d18ecb149a434c9268a4e811b02340108a490946056a010c38d059a008450186b9018228fc05d8981006a505a060c6830d923c9c20995c70ced02ee05684bd235a063c52d40218d061b24002912d00420cac51f83cf0e362c54a88408d815a296c83c8a51097e1a0c23884d50176001404640bb871a1b244de8b2d2872030458640ad815a02ec528408d811a280a060c9bd06221a0c16683cf0e360cac1408db281770aa405d82a90892112c527904d29c2030452486b722d21b1c7a086a70eda15f45e88394818313bc8498579018206a441487650fd6203c1ca40bb8c921fac3fc9192815b02ec4f084bf062602b40028a030d72437a056c0bb015a260410889e10626022425f868308e20cac86f80e5960a206457840bb81760ebc50140ad815a12fc35c942b13c1037e1d789e081af0ebc9aa40bb8d0602ea06ac2470486280c00289bc81a3091c80a40c18afa1674a7086ca8177297435c880d0fca1f3c3fc880b0fae02ec52985dd236a37fc51f83fb0d0a3c3432240bb94ba1ae43e787f90176464c51f40bb8d72202c3f180c10bca295c4bb80ba8183183485d83b307f629244c0812926d902ee0088a4c816b28f405d8829016a546c52d90d329c102ee19b87650fd647cc4a481a9054e2f0452d91650766278205ac3ad147a5474a8d86d129c215f48e340b185ae0e42056c3b11405028e01a80a281570014a0b40a38762505a04dc09b000a289c860811901ba2b2c05187dd0eba02ac00889f48157091c0008357066a2942051c4ed01360014513851507f603745658011241e27d204dc9cf01360e244a9409b9f8e289c1bf800114a1015e4dd89be80a3247cb7a80a2807f03347ce4037a3ae4dc2007c6b5124100060008037000a0ea40049357001e233cb4b83af007756cc041886f11ce229443b809b077e015a01bc037007600fc0008b37023e003c46780c7018a009c0118015004a02b48f681f7075a418c0aa83830c1100fe000800f119e02ac9ba80ab000200fc9628001001e233cb4b8b37011e236c46b88770bbe20343f280512d5a05ac45240ab8002003c4678b37287a000401f92c511c60654463403f804e429cabd90628077000400788cf00764dd4000800f119e2cdc01d808f0c6e5a5c01f96ad0143031c01384390106235c45d941d0137591c46d4051ad2e551a01fc001018e003c4679697018a1a0201dc001166e0004013800f007609ac46785e50c662a2a01dc001018e031401d96970cf500ee000800f119d00de01d83b1000202f401b803b075e0014ad9803f00124d5c19d85410bca45b41d480510a5e082c1138d58807f) (ReplayFast.packedGroup 6 0x478207bc0c30d1a123c245804d07f6454c1d5863500fa41640d8815908423eec01684fb094a15e4a7c85ad0b42476c7aa8ccf0aa2354407b8b910da60f6cab5415981861a34245848f009a454c1d58cb109de1ef42068f550af2333c0e0802f1e0e0a6a06ac0d514a5037e30e8fc8818701f41d4808508b6076c2b780df00320d2494e80c30181037e22b808502b2037a0adc19d0119056631a8663206d037e9c183a903b659e42b78449075a1acc1a1857d265e00740ac859d24ea205c738943502b625a406f918a82b74ffc4d1415980820074997857d02b216840ad85df27d61fb43f287e3105a184c36595c082b73d045734159a65e203440e87e50f9a4fac4d1897b159d053e2a7808c82930ea4068407d875601f422f81492cf208ec06541498752076a065c303058901f61d0857700fa123c268849880fb0eac1d683a10aee3f0c2bc84fb1fea13bc7aa80cb013e01dc02684cd0aa201f2065c3a10af213bc1ce80ca826748b473d40df95aa08444d44021829200044928a03137a002452f80df14a60ebc4f083a917ba0f3c51e830f0266296c01082a914ba053c0abd13b26ea00720a7cb1505ee2c3a099c3a9076204cc0008a3d130200241e78bdd137a00a419f907906b62cb40a28fb100de293c0e481af1a360a0468b413380020ebc1d48a3d00122f7444c95c70266106420b804f1492053c1ad4133ab8e055c1ad813302ce328cb3084610ace0b0a0abc5e70d620d0461e414f80020ebc4f0800914be0ccc35886b702b63ffc40b86e714b639c48b391270da2538400e857d20f218c4310931114ba5a8c73540df8002280c0a480df0002035435a8009137a24941d88981029e29240a283a917ba0c3c96f8eb904220fecb2c8a50829f000406a911c829305dc046414780de293a055cfb50ba50236055808c82834114517413780021282092c3c90686127a087c429132500ee00480052d2e4d5c01d41078896390206dc5df01b5040e10e80e18b420c2436a40db85520ce406d40c3896a1b4cabf40ad8aba11ba054c6b5102d000e002808d015a000c307943d24b641e41d9800501520044a76801d01fe0fec08a84290d82138c76d8505055a15f43d084b70f121f7c2e9844512ee065c0a08c9e815350f4307801129da02a2056c0030c1e50f400894ed24b61544054c011000a02a4724409d80020be2001c003013a540c2ec943d000a004400e80a901fe1b0408386128153033400e406380022f72029c3bf0159000e30680c3012e049485d8207010e000ca1e801129da040c1fd805300c6155c0cd829b060e033a031c20300720eac0088005003a4b14000935d01fe010427191a1028e1f8407040538c1a0494a1e801d0186122404b90bb040e000c00881030766049c00280631fa204dc2eb8d5900a6068480b810f0cee24fc05484a0826f00441fd85510ba615f400e800126ba03fc0208f5e80c7183485d83b3000a018ca8b8b8680c71834092943d003a030c2448097090e42ec10380030756004408183fb000a4b141d9813700c6174c2eb857d0aae04ec14d819d02b2033c1338041028e1ea429280fe828f1e742828aa714922014533413b89c215e4aac4063a9da00142a881a700c504dea76800520ae04dc2a8819f00c504de82b89c30bad030ea1e812505ce000473380c30c1a004485d829b026e493c7da8557166104dea1e812505ce030c00181030766049c09b813b056e214a09dc13b060219ea09dc6d50ced04de17385850931033621480fe8187000485d860d024a00442a882e7000650f4a7683b3024e399c14d80c301e61372061c00509423fac07f94c10852130472140038c1a04941d580110206103c85d92c90766001406680c300060b9c06c82cb0052070c2ca8137007204ec1128551181904ee1d580cd05ce0b2c014801102762fca06cc4590e85018e90280d91691014e1fd92c50232018a001c1470c1a122409282e32176030c066943d0756040c20792c90766049c0a4924f052e014c1e68d59044a173c2d3800280a7320cacd902100a50526a1e8011000a0a6c00080cd04f600a42ca81750119051e3068489024a42eca1e801107560fec1d980050aa2155c09d84b50ba6066c14d825100023fac9ae80ff297a0104146961f249905062628a2e827f4b1c51941378696477a092c2e5024a1d0c185800521764b141d981271a4a454c25b90df11c502a605480fe82630004812412b87564092092c32106360ecc093943d010a0b7c092805b000504961d98127287a12bcb02401d80023fac00e800513a5048e0e08a3682431afc1e18e50803b000400e411f80021cb208dc3071cce000a08bc6c30d76297a055c00501550456000935c821b26040948a488213005401188651156222c45a8155025231e2080c587104e290207fc001143a0df452640fd8a264b4a07bcd6916d610fc6b840e98aba16ca03ccb8500f1039eb1b80e7048253bc4ee40e793a209044fb40b98d6e02e206dc3c30ec503669128c9c81a300049aa40c186960e9a05dc637016b0004004935481570004a9040a7829204fc04640a393aa274cb108968813b0014046c001282d01be44c808d14ba195c52b806f13c2027445f8a530bb603541b183fb13390276037809d14a2023452e80a30cb2297c22f80ab149202d4529870904aa00a405d80a6816b)))) (q (q (ReplayFast.packedGroup 6 0x271435d8a0f000228fc129833520d5017e00a863700be01be4ec80010165017e05d801480af1aec02f400d801a004c0a785d08093268c4ca844b130d005600a808c802f52f4a5f844b2599005630480490a9e000ca98860f002a003400b8bb5003d005e02485e50006007402685e90a9e565c2a68fe700560fdc2f5801700260674987809d2a9201c44d18995130e043c0834049801a004c2e84017801a000c009801700ae182430786af009240d42a785d080af1a3400680130ba5005e0068013002e18dc03a85d2802f003400980ab0c1d003602b86370056000ca3a806f001a025404f808f0cce07bc05093cb002e306a050c057000600aca3a806f001a025404f808f0c6e07bc2d38017199d027e31b86670cbe004c01583ad0766175c0508c1a812b003402b8637012a031c2dc400d80de015c31b93f7000a00ac2d185a5003e023c065809f2796134c05180cf0cc6003433e81c501861c2a006c057013e4f2c00185a309a618dc05180cf0cc600ac2d293f7000a15f400e8117011a003496280c5298a0302006d053001903169628f408147000c2d2801f0056015c047809f279649f431b9475002d027e02b86370056000c2d2801f011e168ca3a8ccf19ee005a037c0570c6e000c01594750b8e1a5425a832300de1694667801f00fe005a037c0570c6e171c34a83270afa00ac0628637096a01869ba8f8e80af0184037857d01a2002404a80d100120004a098003005618c402b4095a9be3e846024061800600ac9ba85a50afa0184068406f82de00ac0019475012a169400f8081013e00ec46b88e71156236c44586b900dd00ee1d4803a813f01fc3188016812b031c05a85b880c30d3c02bc0610041000e00180bb002613340018f51277a36bc0158d888007007c00990b9277a4dd488084cd0056015caa98003013e3d540ac83970036105c2568b6908de059c03e8557012a14c40b18bdd173102560158013277a4dd4266800302b2015caa984ad013e006c07d846e811704345014003800605ba02bd37500264ef42668daf0056123c256805718624c6a02bd3af002613349de802b08aa4dd424784ad1f1e181403e841707d259e46d788c30769012e0008056802f21dc43288db11561aac4604013a6ea023400b834f000a002401083a90096004c2a7808a8097005c04683a9075e00ec34686090d5e17a42f5804a8027005c002808d00120ea410d834f00424dd42e783af00263914045c3810115004e2be802b00c22d5c00940618702028c4ec405f8bbe04e430940178212018400b808d043e086c9ba802b0b9e551c0cd854d0322153c02f8095296e034204ac05f0006034202fc05f024e034202fc02b1f624dd4891805f20361a3c82893fb05f2573486182f507f63f8c130813b2296025202fcfb126ea4f2caa4805f008504269ba801700c200acaa3816916e503ee03e83b481df1aec3608aba80c3023410f80610afa16942d080c5a6ea00ac6548daf003a236c45588c10a7622ea030c017011a086c2ea86d50cca3c942e78015004e01fc042854f083a042200bc08d043e086c2e685cb002e132c9ba802b0daa166462c905f0d1a047419e4017805613340469375003a172c2e684cb043e018400b8f1b01a218dc18f822880ef036451a40698002297a00bc08d043601dc2668069038a005c0c180d08183283c0a08a2080ef00ac046821f099a132c2e59375003a086c03080c50b9a03bc03b8a0f146a288451790450bbe4b1429a8441083210446558cd9143a030438540ef8b96132c2668a5509fa15d203bc4cd00ee036600094c480ef01dc1be80798002296a03bc6b9003a01bc039c001297d01be2ef86bb208a459c8b483b7077e502c15393e714d90186660887f019e15dc44588db11560184460402bad2e0524b4b806f00560c9c2de402b80de197491d802b0cba5a5c06c80cf00561334247845f277a4ebc03980b529bd01ce03783250056103c20b85e7099a5a5c32c8161003e1e040be406f805613342eb865d2d2e196c9e5806f00e61534a34853c80e700ac266806f091e117c32c93bd0cb616e2037c02b0bce183485d84cd0cb2007c9de86572796197424382070caa01dc8a2807329be01f436c8239213a0dcc037838113821b944ec407382c2095c1ce962c805705cc01580192b56195c0af85e70cb610dcb4b955b0c1a5524024804d0832196400f807302a6155c03c4073ab56179c015860d00920594026969701f501c61419649166900ae83c863702de41e431b80d102ba41e431b807300e203bc74a8777075200aa0b5c38100410576ad5815d02d6171c32c801f0b925a5c0b9896b01f703ec2de4173a0f205c631b816f875e03420b6c967021e05ca0b5d0792d2e1a340a485d282d318dc06841678b3a174a0b2c68d20f1058612b86b282bf03dc0aec5e70c121a34b4b85d7029316f4091c21f011903de2a6808c81873e049f3407d80fa22fc0a4955b27f6334435686af0bd6545403281c10af2115c9e395d280fb01f407b80c3029103de22f88a11782194c091865d0b7a13244c440c38756030c1d680f702ba199c0af84c9002a211451d415f96ca1a520aec0c307560eb407b82fb17ce0574193831f099201da0aec3ab075a030c07b82fb17ce1a5495584c882b3554c03b40f78c6a030c1d5868d091e122c02680f72aa6) (q (ReplayFast.packedGroup 6 0x50340788ccf143d02ae2778579219e43540f296ff0936507c2ac4065801203ec033956d0cca11a404a8043002e13bc2bc90cf00d20ed41cf84192782019200bc0670006197c07d801d0012000400b4043810201fc42281ed0086215a04ac0030cca02544228c271a3a0eb409840678156372420980fb000219945b380dd00ce56bc245849109a23f92055c413000602ac245849109a203f428d940d072d03f6356868d232d02ae004841301f6000c00a83b5281a13bc33295ae802f00dc07f80170156011a034c3f300d103ee83d80b481ef002408a40e39d92510c1a640e181c2492a02cc0591e6d038602c86da81ab2a4c4f482a914c1032e2608a0c818b0e041c2827d0041030e25f917a8183283c4be808913b902ce01a808c802b4e5400a40ab8afe399427386c10852109202cc0ab06fa2224002805910d902ae0008896814b001409b40a3801200da024c0491451019e2a58067230502864b38211139d027ea7086291575027682a8f5b2662145a011c0232c390256627831c80f3087c267877680eb130408040718982151a011c02900463de47dd4069a0320ed2030c3c32875017e004801e80bb00044c04059870a05aa00ac015215d015e0008770809f000438b404d80024e32024c001259d011e00094bc80870004aee403fa1f621f201bc001298100c635c881c805f04dc1a7800502d6275a00cc03f2c4d002e00c800b0cea168436a867318be32240174019801619cc2d0866917aa1b5400c9575008500be0178f50803300c400586750b4219a436a88870ce6317ca8492d902060eb400c86b10ae6584c9e38f0b019e3224867836d01e64d9491489c28033002c62f83ad25b2221c2d0801904ee1ffa00cc01900164b64334803680330eb42d09509003215da018c5a12c9a002400588870002013407e804f00ae49040a68151008e13bc024803080af013c02680010016221c88c92d9009213bc2ab404f809a00042d0964d0012424c2bb8151037e3c2a026c0010b421b5402680430aed013644381971ea2153c00080090092138408c958102290126004800b0cea1684334888718be1ffc64490a500b100660008f0a8017317c0058f51011a53ec00c84a90b421b5407080cf01e600041e693732de500660058f5109521684b26804f009a012400c800902a101260e1926480330024026804f00163d4402b86f70e7e168432c964d109a153c87c815501f200645d481b50091013602b8671009e002c7a886f70cb222e4920884d0ca2317cab282b327020024ae3804c80af002c7a885a100ae4ef426380e10cf5015e0058f510952015c5ea405980a24dc202bc00b0b4203842ff867a80a30d942a78058809f168402781bf00021ffa027c5a10daa0eb402780010f19013e2d08577001603847a884a9009e121422f90f8809f168432c805c80930b9c1da400b8002038c0058c5f0cca00be792808c8017038c091802f0092317c2d0800b0612336425783cd0b9e4a5c11080090336013631c892701a1012607a8d030256038a017c5a1005e15dc36a804387361ffa017c003095e038433d808d043e09fa015c0011479006e06a89e0802b01f4a23401389ce16c2006c4bb090246bc18c40038026003400a80030d1a3d42001c0150c6218dc001801b1799000e00680130006167407b85d0800700543188637009a000c22186b701a20054318801d075210a417f4003802a000c024802b001a18c400e802f030a18dc02783af07520294021805100be015c553813d1569017e5008e4b0112309418782f7185d015e2ef80ef00ae184cb05963b0fc101465418a971de62982027c1690029013600680150c62007431b804d085259240278e4507122512027c3851439013600a8637009a013c1d7953a809f00ac00a804d00062a5c31b89d9001a0124318801d005e06140528a01011230741298068809b00ac001800d00920054318801d005e061431b804d1526275402780a513fa022460e825300f1013e024800d000600ac1d783ab145e0b1c2a79324809b0054318801d01de177c30987df105a1f843f5800d003644e2017c0ef130e268c4d4899312f21f843ce87eb28aa46944c884490de6044200dc0150c62007431b8049001a004c01586ad0d6213d4028801b0c1a04b4017868f02d900be00d80150c62003427a802b0c6e1ab4306812d09f613bc0019391009a013c358801300a2012403890550d1a174a00dc00d0006005431b863109de3ec4aa44015802a003486185730b42000c017801b2ada54c2017c00d218600542b9859f0af25454024805f000a023c66793cb18360c1c44893f70c1e5104017405f8026003400a904d218615cc000805f0b8e4a5493f808c80bf003486180150ae6167c0158060802b4c5400a4049803e11dc00640158006004c015945726e2174a006c00d002a18c4001802b003a017c364801f00ea268c4c38991132a012420091a528ce1fb203ac01500be00340018631003a00ac31b8075000202545619449154d025604a8a9d138e09cc52440958802027c04e8095149d02762ef844b0139027e2ef968f139a02768d2948f013a1fc40e99396813b112caa89113234901d602f80150c62007431b8003005627145498075069e008404ad4952be64c7a03ac00d0006005454186b7150e1394318801d00be00ac54985df0c6e) (ReplayFast.packedGroup 6 0x11c083969516d2005c67a808c820f285451a80372c7620a452080f380222872073c0e70826571a073c137006e1304997917a81bb035499780f12589035609b9535006d03360958a07146a463c058401f8016007a05dc0b1076625f41d58a11140d02d6503806101630004501409d801600244be80c1042233dc06e9133181d026635c80c115e9025e0d493fc8127153c7bc404f800a013a03ec97d00b30df402e403982560074001804905b635ca012c2ef0119005e22d969b081a424c04b8e9f1c01003e1088970801b03144e0400b8002002c1d68038801703140008039001e01f4049800d0016009400489b90c6e041a006c009141d002e004800b012600dc0008039001e01f400b805901820032049c001004a197c049863700bd024e00580010072003c03e801700b20024024937f06321f6c3cb803706fa044448a805c802f197c00e400f801e1b4c01280bb002e0fec0248659011f59cc09540178012000401c865903b61964012868d002e02ec0244017802e011c0048138802f04ac02380590012005c245804900e601ae2018b42801f1964047805900020094347868d0012197c04986b108f2003c00b812b00924554654947f01ce0a6c035808c801f009405d812b00b2002432f8049001e26341fd844909165be2049c00100720e9c153812b01264344024409381760092047c0250cbe196405d808e80b300041d58038804b00940008038804b0eac05a802500b20024332869522aa333a02cc0250cb2197c33396ad07920d0c9b796430d2a333c02c802910263b442cb81bb0ada049202cc3c92c860094b568695199e199c32f82751025009600080590cce197caa18025239209e2047c1c51cde044c76c40598126023c07c8058811f023c6544093811e03cc654408fad5a00248aa4059854602d201cc039028100f608889dc807300e4004803d00b24cbc04783370126278400d824481270df4047c00900b24cbc01e80390126280a02cc03d0072197c00e85df0c86002400b92c50726005c088865f003a00249628316807b002447740398022197c02080b5011e012400e8009265e177c01e800b007203fc477809914062944449833725824ffc7428817123a4d1c26184b90b1213a42758f61081208fc15580588133012432f801d00124cbc19185df067224b41be8a15123a466404683fb09c2145428d8199053500f605a80090cbe0074128803d00924cbc0588011008200242ed809d019a176c04c8616813b28743e78429013902c632c812b016a197c00e803d0092176c004932f0162280c50389dd0d860ce4aa18f0709c204ea058c0b5007a012432f801d0d520442049cc6713b900f632f863727ee494a005c00b0cb2024c09e803d0256000c0248009011a153caac93d50229024e09980030092196409580930016011c0048a0f13d205246308a85029a03540008a61066e139c12385dd147e40443a6876701610536049814918c2002450788ab0cb20df451f921b11e105260498a830006012432c812b0012283c09989e9048e052451589868293024c0048a0f028f000c0844133812600240398b5b02661b52049c0930283196409540938006024c024413da75242e4ab18b5b03d22d6201ec6670cca00f209dc8030fca368a09cc5f9258a202c3cf804929360452099c3ab0002163c1e74131818a271a016c02d026504ae000812b14b504b641486ce825703141be89d5000a28ba006c4030019049ea848046824713bc02340438086007a08fd0cf008d047632b8434818f36bc26680c6822f15cc023410fa4ca011a052c0a513ad04261d9808d04360eb401a810f00920444123800117ba0d3c03b8115021217442be840529621a7c1b1411180024eda084c08d02120122087c34f011a00d408a804900165264023410980022f741a780770a9e153408a80ff013e04f42028073065e4f741be80a6820f28a4002811e82071ae440b4101a4ea011a024c11f000a0122037c00500dd03f628889b481f7002c02340f595b6539c63840f1aa060232075c4110832320a023c047000a03144e640e180f2016a06ec0f50449036e7d580e08197032c01b40c782a61dda05ec3af00cd00f62668daf00161964af18c2119d200f2055c009026d029e0a38a5a813b1f8430b409594e2091c503405f81a2000c00e8005001227644de83c100be007c0b880a1136e02544e683a9079e270406d89d50dca3e640bd896b18723bec6034095800a259c00489d9139e28441d489c080bf0014004806f00be000c00080c5137a273c05083c1263e20c441787790f9a0f7c1858695096e1712034c0c70b6d019e04780d080cb1544a81855880870ecc00bc0fb00ce005c33295ad20b203ec001800100ce002433295ad008602f4460889911b6231c44588ab09ae0dfc22584bb10de18dc7274043800202d431b93f70cce010c193869501e62912021c665019d005e021806701f6000c00480bb2ada47a49bd80bd002e13bc2bc80650ab20254867841900d232d4304406589de00248728f5b0a2e01a40f180950299010e347806701f655b43328469000600240218065002e21142778579212602542ac809c812b55b49fb8cf48087029c04a80670156010c0f640ab81d6450c3074043800603ec03386652ada11a415e93cd012a0024021806501560eb40e5853f02b6))) (q (q (ReplayFast.packedGroup 6 0x32e005800902e10276004805b265e012405180fb0002019c1d9813d066e19a4008801d0082288c07f405b8146002406885e72d2e03ec046800100ce0e34a7d95c7013a153c7a1970b00b5027600494b51d92038c09d40678012032c07d8037015604c406f83ad013a20343a7881d0e52019c082811100b2022408d409d82620eb406f80090d7202744be40cb8196002409f80f912f904fe065805901f30eb409840e59e2e0232065c00101f1019e0058009026e019c507409d8b76073400580090d72277409b80c101960c4c108809d01c903e600480df039a04c400a800b027e277409b8a0f143a030418984e7028a054c07c8cf724fa2c6207cc00b00122bc404c80f9095213620a2c009001604dc18981cd010e20340e7857d0dce0a9c7448e8b089204ac38486690092007448e84731cd504fe06f800b0d720df451f89e102b229741898031039e33543cb82a7003641fc224844b0e1204aa098c009017d046e18993f1260902ae00580aa820b002403940df80120eac05fca0701770004a9740b78d6a459c35093ba805b00b40234015875a005204aca150053001409840158052000404a801506fa000c024834f0046022c00d88f281371a9c1b140458112266a00ac00100520d3c35c802301360054855816a802b008c014834f0002025404d808b13022944108800b14be034405f8a49113202dc27c8045014e02ec3218015024902fe52486b90036207440587a30eb64c3204dc37d0051025604a817300510256014811104e200a2040c37d113253ec046405f8afa04ca014c3a9004625f496280870afa00a42d293ff006d00a601192c5010e15f450a8027946a58ec41480b08047052402f80490002046c0468ee72ce604ac008802318c2012435a8eb91bfe006c34f837d02c1008e02f81050a963b9c05f84b7000213b4b519031004e0254860809b1eb6008c8a9849701be0204014411b87f640c404640bf817e0416046903107f6017c02496730256247432b801c817f017c0a480490d6a45ec09b408180020d2c3448d6b023500a6024967302561ad401486c70f9e3ae43b688290036020477789a914fe071c51a409580be40c41fd80492ce604ac334813e8103006c02489df048e02541e18a3480bf017c2a5808c80bf430402f8081011a152c0a290312bfe02fc0688411287a55ea040c05f011a152c84291be80bf017c1d6805f00023f7c0a1903108220204b4b85e7069646fa040c00100be3f7c0a1814b020a04ac0b285eb196a02040a641658002017c7ef90310822050c2768165010222320b2c12b0002017c7ef81430296041427693c1029b40c420884ed2526328c4558865024a112c0a6801110ed05360b286b92a45052e00095031fbd017e008805f000a023477383b480bf05340a5805f28f60d64385414b8296050c8e8405f8002455c0828cb50c1218fc9ba805e82c328d40b094ad010d034e27080d3024505ce1a7813682e3277435a946d026d05be09b816f258a51b44ee416f93ba009406e4107946a20343ec88171ce211c408380030092021c1d68a070dba17f20b6cbc5009102d60d480b52a02281a033c97d010e15f4033416b930229440458159260905a609b8037018601ca0b3c0370afe03fa006c0050019053e0a78a4c82cb0ea444541618782280a09dc13b0d65057e4fa84c113fd03de27280f682bb138c284415b818a2764002807682b327840448a3e82ab26040e38a3c819b03344ee4153826e12f4507415195a2399455b414fa8062aea0a6cee7011905267e3808c82831ae44be80c104222bba089d4072d7e2b52014c0f32df6049401481c280bf031402f4107941e000c201804881fb048c08b4087810e03f409b800b000628d402495e5022503f6043813d13ba03f43e78775285612dc2e9820326be0edc36a40fd902e39c408340d5a63e28d2052c5d3096e50aa043c97d006e08440a48a0701aa03f43e786c70f921cac0628ce3010e0504052800b146a435c01b814d257a123a0a6c0f303b503f64be8037027a27749f48a0e81ab06a40a48a0712fa00dc108813d13ba1f3c40687750e9e03f406a810f142a04cc02380f309c21ac40ed9581026e074c9af9089076e0a9c1d340d5827a277401b80d50f9e20a40058a350b0602c695180b0827f247400e40fd827a25f401b82110d8e1cac40687950352283c06081dd029e00dc087813f005a03f4224814c827f00dc50e94a926ce04fa0a7c037027a030450787cf101a1e543e4814e827f28d4005813e829f25f40a6855f12f5053625d847c829325f409e89dd0f9e1b1c3ba88290e560524083c1071469052601b82110016037409b8a0f26be0c4c0e7838f127104f600b813d001604dc0a0c97d0f9e00dc10887c91ef904f600b83ab140e25f407d81af0d8e1db4a8080b08277157427f41398aba11aa023c575008d04ce2bb8046824b15e402340fd8af6011a079c45f008d02ee0e08046816b06fc023402d89ea011a013c027005901d61f580fc80770ebc01d406784221da200bca35002e4cbc3e783ab016900fe225858b007d005e1d5801700ce00dc51a813700ea03ca00bca350022287435e8a07077e005c5078003026e12f45ef40b5905202d200bca35002e02ec96287cf022720a4083d31f016102ee4458093ad2a024c046401780ce28d444580370176) (ReplayFast.packedGroup 6 0x1f8c1ff840911261b9c11f84eb01b6185a003c0070261009e009800f003a012400486a90079003e00783b300120124334801302564ac401e400f801a0064024808d004e19a4009812b001e01e476f92b110ed003e00480370026012435a804709824ac4007910c808f012435a8009001620343ec80f4804f0124004808d008e1ad409e8001009a0df401340478032003403c804702563b7ca518c28808f403407040138032002c0094007811a0eac0034027801629740d58980800f01240068007024613c4013854f0a1a013c023800b0032122c24880ed1b15013e00c800b009e014c22484910916024433784dc80a7003409186b50012138401181671d11013e0048019075a003401180ff0d6a02bc22480d3006d009e006800702461ab4005801900921ad4011804f2d5603847bc82c1102e19543d8844902a251b4013404f801a0124095804f29461472027c00d000e00641d6814300ea13c409180af008f12bc05640078032003402480470a2e187428a8f5b026a0fec047800b009e020c03f94d9201a21dc31c8006809f0d2c4584047801a153c0058009075a012435a87cf0f921fe401b813709821714735800e8067139c51a8a0712fa280c2c58032805b008c07e84b50b6d00ae006802315d22adc8548ad0803f0034011801f143900a60068023152e2a148548a8c804f057c8bd402195a229ec2da8054803f28d401b8a030b6a281a00dc0230b6e005607980fc8023449c00e400d802200bc00f800d0d720d3c3e787f928be00f2006c01f001a016400f86b9002a0eac40e87a30f9e20a400d834f0252036400080d117ba449c00e943d0051005600a86430002006400f837d014e00340868f4b0035007e04a801f0012001435b8027018a00844ec967d1381009e1d4801f8d6e0034043857d004e1adc006802a802b00540068009003e4b14015c13d0022004c00c401f802a002408a8015001a0024962801f09c6139407d802b00b203fc0268097020100ae006806a803f00340359580802b006c0068015003e00ac027897c8057003400d8015003e04ac35b802b00de28d2015c7cf10524c7c01586c70eda1f3c41483bf104a459c36884490d4615f4adc81a9035e04ca00fc6b70d8e1db43e78829003e036435b87cf1052018c094834f0d6e20743d19167224e1a8400e850907f603443058029816e012200fc12b135226141df91f300a6209436881a90892017a00ac00d003e001403e801f000a006c00686b707561f3c414801500524c7c0168087143a15f435e8f40805b0eac00a812901920004526402995760cb451a401f8022006c35b83ab00d9006e0148114801b000400640138012032c0b78048801b0034008842b001a0df435c83b301ad003600983ad001a281a009c3b10766280c00892c5102e3d8473487cf10520e344ee95930036004c030815a802700640b780128037004400d807701ba006200dc6c901a900460058067258a011c0088a35006e1f3c40b88291ec2006c1d68a07177a28740008a0302424a8c05a802c803728d496280870afa02c2008c0010022019c962805d0d8e1d7400d837d01162f62008c06700ba4a3c3ec93e510520044052800b00ee00f402d801e803701741c6800b17ba004403392c500ee0df40ab801a80bb00440238067001602ec00a8077022a013405c80fe80230ecc0088080808f019c08a80a500ce4b140058047146a017450383bf0156283c266800b146a281c1df800302da15f407280868157002c51a8003020e15f40b6405d8016005c00a846680b7091c36e8600808f019c005807700b6029403392c5077e051c081881d1ec21e8c8f981a900d61424aa884e10d4252b4023405b800604240528067258a20741be87a30002017451e805b07560054526401f803e0122052c06701a202041fd840527f60122040c0670229004603392c510161e7c04090f3002203fa040c067258a04f4035c12900b100b62be802c80cf00141a7800b018a00844e389d90d7e0f0435b916680b704a40ae40558002297200cc0190156041425f8055004616ec004800b09aa016c4458a1d00d6048c03384491d6a02043e48bf9252208442be897d021e049ca0683fb10422c8c29083e9265e2bf420c9103021632e2040c4bf004616ec3c987cf0fde2ca459183fb087a156408f819915d5019e02a80190012019c1c685bb01560414011805b143a01ac091888b0016135425f8117024a15f40d49291231a1f243e586970d364cbc59487650f561564a8085232d82280c214811f01d60074a02911080d712fc0bc910f0afe139c34b812b25221f2c33487ab1dee007202dc0190156041435c91050032041435c80ab07ba52a202ac00900e600249628019018602aa00cc00b001204dc040805b014604ac00c8049020a01ac07d4019801201cc1d980fb0256112c02a801d0ce604e400c85e5101a1e5430683fb097a521200cd43d0016002435c9505162e054c00c8b2680ab03ec225800900ce46943f2928f101a25f434d8054813b0c54b33408180b6002401b8009007a020409580fb00ce0aa4004928f0fca39fc039408181f6019c1c6800902562774507959308964a640d7897d011a03ec004821b006a4b1407b8e8b0afa029202dc0a300b602740338013809203ec0008009007a19a400e80cb066e0204123801301fd)) (q (ReplayFast.packedGroup 6 0x1b240038009002e1ae440b8f610f9e20a43fc80010006003401183bf23e600440d4943d00822a1455b809d1395002600380050d920eac000800d00460024042803b111622ec03488a50d7241b407e4009800e0ebc0038001017a002400286c9000e005c35c816880130004006802300150016002800f0012028c56a400f80020034b5a801911cd0026000800d02b6024c00c4005800e0ecc2dd8001001a008c00280092d6a002eb4a807b00ca5992004c019152d001623880190009001e00380090065001e00080130006001c00584bd005d002e0058072800f002c039800f00a2001a007c00f00f9001e01e80010026000c0038313005d001e00580010026000c00680070246003c4ba8015285600ba00acaf515e234e4b8440138016006403b80070016003c006812312ea008c0098a1d141e00dc06084bb2282050477d8af480271ae4005800d004603fc0399141006d003e006800b0032000402183ad00365a8c00986b9001e007400f80630029007e00c800d00462ba40108ab6802b0064b648a9701862b52007c001001e41e431980d080270064006802300c6287409b803700e228d2007c00b075a003400080430032033405980192d461ae48bd802a800f002c00c800f001a008c009801d01de001c00a86b9101a1b9ca2f8ab7025e2ba200ac00d0046287451a81370b162b1a003c00d004603fc00383ad0016003c009801500e6003401180190002000c08980e9003a007c946812a803f0004001801d001a008c891896b08522c9462491410089005600c8001000628d456a89a90d72092a009c00b001e00640038001001a008c0098a1d141e28d42c58015026e0c4c01f812b075a054c060896b21be2bc457b8997013100560068023143a28d42c58001000618c402180e91656021a009c00b001e003401180ff0d72203437380190002003401180130b16044c54b8003275a2ba2009c4e70d72203437381031ce20064a2f8fb915d22a5c32b804c801f0064006802313de277400a8a00801700340788000800f00f40078001001a008c05f80070016000c55d8a350226010c27386b91e6226a2003c00f00ee0064009800708924a3c373801f026d001e00980bf001a008c07f80310f72139c7328569035e001c02c401f800200345d78ece801f0034011800f14d6281c00ac6bd0b161ae47a0400f801a008c07f83bf0002003435e87f520da1ae44be8043000e04dc2608f6a800f00340468035006d00160078076800300340118027000e0014089801f00921ad4000809f1016053c3d58f7a800b001400a803901a100561d88014800b001400ac015009200a40238657003a25bc0394029804e005400380490d6a0034b51881d00521e5c201847b089200b2023c015009204acb39840300e5009e01383ab075a012c000804f008d0146044803c809f012400a937f08064bac3eb837d241e2782025c3a9004f001c01380338762003a013c00d000202cc0238015000e012435a800d00460234084807701fe016401980bf0a9e4afc09182ec802b012c0038077001a009c02486b5004600dc00a936701fd005600a8027009e00dc1088058809f009c00a800d000e012435a8023006e25f451a8a1d04224d9a025c0150073001c0074027802a00340118027075600e4027834f009603f475a8032809f009c0038015001e005a025c007002a009c1d5804901523d84000837d17ba055201cc007004e0eac0b18015004e0eac006802300963fd401c8033003e001c00280630c82388a019c033017d012e006861d260e0ebc0284039801a023403c80c71b5e005400f8007004608f40678663003a03bc01c4027802a001c0078049007a00340468015000e008c0008077013e011c123800d0d6a012c006802301fe04bc0914015802a006e059800c802b001c1d6801b009e00541d8801f000e00340118a35143a281c01b9593177a161c414882b0eca1eac8988948802b001c00d804f001a009c00a404f875e005a013c00d0046001c08980e9004e0eb4031801f2e2604740b18e20804f00341d880e680370eb408480270766013a00ac015096a006a027c34f000e0034011800101fe00f401b8bdd009d009e1a78026809f012435e800d0d6a3dd4728882902461d62026ce8b0255010635e86cf0afa162c087401f80820eb400380490d6a0034000808d009a0ec401a801e809b003402083ad000e00045ee802300920d3c084807701fe00dc7ba95e51051010602486b5000e003c03b800d084e00cc05f83ab007a1f3c414802301fe02340008047048e0104091804b148200da025c6b510161d6c2a793d10a2a04641fd809b06ad011e003800d0046027c02486b502c101060068023000e003c07f80770b16000404f80490d6a3d02019c00d0046001c00780ff00ee00041c68bdd008200cc3fa805880830004003838d079e2f740068023001e03fc03b809f011a0124020854f008e15f408790570f21011e0068001000e2f7400780770046027c09695e500910106006802301fe1ad49e18036801f00340118001013e023406280050752015c4ec89c10096003c09195a701423aac4e74027800e01da007c00d0046272c3fa8966800f01240078027000e0034011801d0012002c35a8001005e03fc02083b3027a0cdc21480c50002176c35a92eb123a0df440693471d0a) (ReplayFast.packedGroup 1 0x383af0002002400680250012000400380050d92005c35c83ab00061f3c3fc800b14f6464c530400b800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok46689 : (runProg 6 (evenMask 217) (s46689,get4 s46689 0) p46689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 20] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 39] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 46] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h54 h60 h61 h64 h79 h82 h94 h96 h100 h119 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s46689 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3831,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z725 7),(R (R Z5312 u60 60) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1723 36),Z6933,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2585 u54 54),Z7713,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4292,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z972 28),Z5713,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z7091 u44 44) u82 82),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u119 Z2877 119)⟩,⟨⟨(R u1 Z392 1),Z4773,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),Z6257,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,Z7294,Z2136,Z2136⟩,Z3386⟩,⟨⟨(R u28 Z554 28),(R (R Z4964 u60 60) u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6809,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2403,(R Z7503 u82 82),Z2403,Z2403⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z805 u79 79) u96 96),(R (R Z5395 u60 60) u124 124),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R Z1762 u100 100),(R Z6967 u44 44),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u119 Z2645 119),Z7779,(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨Z295,Z4408,Z295,Z295⟩,⟨(R (R Z1020 u82 82) u92 92),(R (R Z5777 u60 60) u124 124),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R u7 Z1995 7),Z7158,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z450,Z4802,Z450,Z450⟩,⟨Z1220,Z6589,Z1220,Z1220⟩,⟨Z2207,Z7337,Z2207,Z2207⟩,Z3451⟩,⟨⟨(R Z595 u92 92),(R (R Z5049 u60 60) u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u94 Z1481 94),(R Z6854 u52 52),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2430,(R Z7549 u82 82),Z2430,Z2430⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3996,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z875,Z5464,Z875,Z875⟩,⟨(R u36 Z1831 36),Z7010,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2718 u100 100) u124 124),(R Z7821 u52 52),(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4644 u60 60) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1067,(R (R Z5830 u60 60) u124 124),Z1067,Z1067⟩,⟨(R u36 Z2047 36),(R Z7198 u44 44),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u57 Z3032 57)⟩,⟨⟨Z480,Z4869,Z480,Z480⟩,⟨(R u121 Z1271 121),Z6731,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2238 u123 123),(R (R Z7407 u44 44) u82 82),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3503⟩,⟨⟨Z644,(R (R Z5113 u60 60) u124 124),Z644,Z644⟩,⟨(R u32 Z1560 32),Z6886,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7599,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4114 u60 60) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z944,(R (R Z5540 u60 60) u124 124),Z944,Z944⟩,⟨Z1908,Z7059,Z1908,Z1908⟩,(R u119 Z2857 119)⟩,⟨⟨(R u7 Z342 7),(R (R Z4723 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1105,(R (R Z5866 u60 60) u124 124),Z1105,Z1105⟩,⟨Z2083,Z7258,Z2083,Z2083⟩,Z3323⟩,⟨⟨Z518,(R (R Z4903 u60 60) u124 124),Z518,Z518⟩,⟨(R u28 Z1347 28),Z6782,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2313,Z7463,Z2313,Z2313⟩,Z3585⟩,⟨⟨Z680,(R (R Z5220 u60 60) u124 124),Z680,Z680⟩,⟨(R u1 Z1663 1),Z6906,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2521 57),Z7660,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3839,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z768 32),Z5339,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u36 Z1728 36),Z6938,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),Z7720,(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z267,(R (R Z4307 u60 60) u124 124),Z267,Z267⟩,⟨(R u28 Z978 28),Z5732,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1963,(R Z7114 u44 44),Z1963,Z1963⟩,(R (R (R Z2903 u52 52) u55 55) u64 64)⟩,⟨⟨(R u65 Z421 65),Z4778,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z6333 u44 44),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R Z2161 u46 46),Z7299,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3415⟩,⟨⟨Z573,Z5013,Z573,Z573⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6818,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2408,(R (R Z7510 u52 52) u82 82),Z2408,Z2408⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,(R (R Z5406 u60 60) u124 124),Z811,Z811⟩,⟨(R u36 Z1773 36),(R Z6978 u44 44),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u119 Z2652 119),Z7788,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4546 u60 60) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1032,(R (R Z5786 u60 60) u124 124),Z1032,Z1032⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z7165 u52 52),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,(R u57 Z2947 57)⟩,⟨⟨Z459,Z4816,Z459,Z459⟩,⟨(R Z1229 u96 96),(R Z6673 u44 44),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2215,(R Z7351 u52 52),Z2215,Z2215⟩,Z3456⟩,⟨⟨Z599,(R (R Z5056 u60 60) u124 124),Z599,Z599⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6860,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2438,(R (R Z7561 u44 44) u82 82),Z2438,Z2438⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4024,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z884,(R (R Z5471 u60 60) u124 124),Z884,Z884⟩,⟨Z1871,Z7019,Z1871,Z1871⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R Z7828 u44 44) u52 52),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4670,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1074,(R (R Z5837 u60 60) u124 124),Z1074,Z1074⟩,⟨Z2059,(R Z7203 u82 82),Z2059,Z2059⟩,Z3211⟩,⟨⟨Z485,Z4876,Z485,Z485⟩,⟨(R u121 Z1279 121),(R Z6744 u44 44),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2269,(R Z7430 u44 44),Z2269,Z2269⟩,Z3524⟩,⟨⟨Z650,Z5160,Z650,Z650⟩,⟨Z1592,Z6890,Z1592,Z1592⟩,⟨Z2487,Z7615,Z2487,Z2487⟩,Z3759⟩⟩,⟨⟨⟨Z181,Z4168,Z181,Z181⟩,⟨Z950,Z5550,Z950,Z950⟩,⟨Z1920,(R Z7064 u44 44),Z1920,Z1920⟩,(R u119 Z2862 119)⟩,⟨⟨(R u71 Z362 71),Z4733,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,(R (R Z5872 u60 60) u124 124),Z1129,Z1129⟩,⟨(R u57 Z2097 57),Z7262,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3341⟩,⟨⟨Z529,Z4921,Z529,Z529⟩,⟨Z1359,Z6788,Z1359,Z1359⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7470 u44 44),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3594⟩,⟨⟨(R u94 Z692 94),(R (R Z5266 u60 60) u124 124),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u65 Z1692 65),(R Z6913 u44 44),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),(R Z7671 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u32 Z774 32),Z5374,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1746,(R Z6942 u44 44),Z1746,Z1746⟩,⟨Z2613,Z7769,Z2613,Z2613⟩⟩,⟨⟨Z286,Z4312,Z286,Z286⟩,⟨(R u28 Z987 28),(R (R Z5745 u60 60) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7141 u44 44),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u119 Z2914 119)⟩,⟨⟨(R u65 Z428 65),Z4785,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1195,(R Z6477 u44 44),Z1195,Z1195⟩,⟨Z2171,(R Z7303 u44 44),Z2171,Z2171⟩,Z3427⟩,⟨⟨Z579,(R (R Z5019 u60 60) u124 124),Z579,Z579⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6835 u44 44),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2418,(R Z7517 u82 82),Z2418,Z2418⟩,Z3671⟩⟩,⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨(R u1 Z830 1),Z5414,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1813 u100 100),(R Z6988 u44 44),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2693,(R Z7799 u44 44),Z2693,Z2693⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4582 u60 60) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1047,(R (R Z5805 u60 60) u124 124),Z1047,Z1047⟩,⟨(R u71 Z2021 71),Z7173,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2963 121)⟩,⟨⟨Z467,Z4856,Z467,Z467⟩,⟨(R Z1234 u96 96),Z6716,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2220,Z7372,Z2220,Z2220⟩,Z3472⟩,⟨⟨Z615,Z5066,Z615,Z615⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6869,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R Z2449 u79 79),(R Z7576 u52 52),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3733⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4048,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z917,(R (R Z5492 u60 60) u124 124),Z917,Z917⟩,⟨Z1894,(R (R Z7032 u44 44) u52 52),Z1894,Z1894⟩,⟨(R u119 Z2761 119),(R (R Z7838 u44 44) u52 52),(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨Z334,(R (R Z4701 u60 60) u124 124),Z334,Z334⟩,⟨Z1079,(R (R Z5850 u60 60) u124 124),Z1079,Z1079⟩,⟨Z2072,Z7221,Z2072,Z2072⟩,(R (R (R Z3235 u55 55) u61 61) u64 64)⟩,⟨⟨Z489,Z4886,Z489,Z489⟩,⟨(R u28 Z1290 28),Z6756,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7453,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3534⟩,⟨⟨Z654,(R (R Z5181 u60 60) u124 124),Z654,Z654⟩,⟨(R (R Z1603 u79 79) u96 96),Z6895,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7639 u44 44),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3764⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4220,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z961,(R (R Z5575 u60 60) u124 124),Z961,Z961⟩,⟨Z1924,Z7070,Z1924,Z1924⟩,(R u119 Z2866 119)⟩,⟨⟨(R u71 Z366 71),Z4745,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),Z6057,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z7267,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3355⟩,⟨⟨Z543,(R (R Z4935 u60 60) u124 124),Z543,Z543⟩,⟨Z1384,(R Z6793 u82 82),Z1384,Z1384⟩,⟨Z2339,(R Z7479 u44 44),Z2339,Z2339⟩,Z3613⟩,⟨⟨(R u7 Z710 7),(R (R Z5290 u60 60) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z6921,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),(R (R Z7683 u44 44) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z795,Z5384,Z795,Z795⟩,⟨Z1758,(R (R Z6955 u44 44) u82 82),Z1758,Z1758⟩,⟨(R (R Z2638 u52 52) u55 55),Z7773,(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩⟩,⟨⟨Z291,(R (R Z4364 u60 60) u124 124),Z291,Z291⟩,⟨Z1015,(R (R Z5759 u60 60) u124 124),Z1015,Z1015⟩,⟨(R u7 Z1984 7),(R Z7148 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2935 57)⟩,⟨⟨Z440,Z4793,Z440,Z440⟩,⟨Z1205,Z6513,Z1205,Z1205⟩,⟨(R Z2186 u122 122),(R (R Z7316 u44 44) u82 82),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3445⟩,⟨⟨Z587,Z5038,Z587,Z587⟩,⟨(R u94 Z1475 94),Z6849,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2426,(R (R Z7535 u44 44) u82 82),Z2426,Z2426⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3984,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),Z5425,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1817,Z7004,Z1817,Z1817⟩,⟨(R (R Z2713 u100 100) u124 124),(R Z7810 u52 52),(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4614 u60 60) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1054,Z5815,Z1054,Z1054⟩,⟨(R u36 Z2035 36),(R Z7184 u44 44),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z476,Z4862,Z476,Z476⟩,⟨(R u57 Z1248 57),Z6723,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2228,(R Z7384 u44 44),Z2228,Z2228⟩,Z3495⟩,⟨⟨Z625,(R (R Z5086 u60 60) u124 124),Z625,Z625⟩,⟨(R u32 Z1554 32),(R (R Z6879 u44 44) u52 52),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2453 u79 79),(R Z7584 u44 44),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4082,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,Z5502,Z940,Z940⟩,⟨Z1900,(R Z7049 u44 44),Z1900,Z1900⟩,⟨(R u119 Z2853 119),(R (R Z7849 u44 44) u52 52),(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4714 u60 60) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5858 u60 60) u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2079 u100 100),(R Z7234 u44 44),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3318⟩,⟨⟨Z493,(R (R Z4892 u60 60) u124 124),Z493,Z493⟩,⟨(R u94 Z1320 94),Z6764,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7458,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3564⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5192 u60 60) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z6899 u52 52),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2507,Z7654,Z2507,Z2507⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4272,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z968,(R (R Z5582 u60 60) u124 124),Z968,Z968⟩,⟨Z1937,Z7075,Z1937,Z1937⟩,(R u119 Z2873 119)⟩,⟨⟨(R u71 Z370 71),Z4751,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),Z6185,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),(R Z7279 u44 44),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3375⟩,⟨⟨Z547,Z4946,Z547,Z547⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z6799 u82 82),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7490 u82 82),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3619⟩,⟨⟨(R u7 Z719 7),Z5303,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,Z6926,Z1706,Z1706⟩,⟨Z2560,(R Z7703 u52 52),Z2560,Z2560⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z758,(R (R Z5325 u60 60) u124 124),Z758,Z758⟩,⟨(R u36 Z1724 36),Z6934,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z7714 u44 44),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4300,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z973,(R (R Z5715 u60 60) u124 124),Z973,Z973⟩,⟨Z1951,(R Z7103 u44 44),Z1951,Z1951⟩,Z2878⟩,⟨⟨(R u1 Z398 1),Z4774,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z6265,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2145,Z7295,Z2145,Z2145⟩,Z3388⟩,⟨⟨(R u28 Z558 28),Z4969,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6811,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2404,(R Z7504 u82 82),Z2404,Z2404⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z807 u79 79) u96 96),Z5396,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1763,Z6973,Z1763,Z1763⟩,⟨(R u119 Z2646 119),(R Z7780 u52 52),(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨Z296,(R (R Z4414 u60 60) u124 124),Z296,Z296⟩,⟨(R Z1021 u92 92),Z5779,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2007 71),(R Z7159 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2941 57)⟩,⟨⟨Z452,Z4803,Z452,Z452⟩,⟨Z1221,Z6633,Z1221,Z1221⟩,⟨(R Z2210 u44 44),(R Z7339 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3452⟩,⟨⟨(R Z596 u92 92),(R (R Z5052 u60 60) u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1485,Z6857,Z1485,Z1485⟩,⟨Z2432,(R (R Z7553 u44 44) u82 82),Z2432,Z2432⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4010,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z877,Z5466,Z877,Z877⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z7012 u44 44),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨Z2719,(R Z7823 u44 44),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z322 71),Z4646,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1070,(R (R Z5833 u60 60) u124 124),Z1070,Z1070⟩,⟨(R u36 Z2048 36),Z7199,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u57 Z3033 57)⟩,⟨⟨Z481,Z4870,Z481,Z481⟩,⟨(R u121 Z1274 121),Z6732,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2239 u123 123),(R (R Z7409 u52 52) u82 82),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3505⟩,⟨⟨(R Z646 u79 79),Z5114,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1566,(R Z6887 u82 82),Z1566,Z1566⟩,⟨(R (R Z2478 u46 46) u64 64),Z7600,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3756⟩⟩,⟨⟨⟨Z141,(R (R Z4115 u60 60) u124 124),Z141,Z141⟩,⟨Z945,Z5544,Z945,Z945⟩,⟨Z1911,Z7060,Z1911,Z1911⟩,(R u119 Z2858 119)⟩,⟨⟨(R u7 Z343 7),(R (R Z4724 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u94 Z1110 94),(R (R Z5868 u60 60) u124 124),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u57 Z2086 57),Z7259,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3325⟩,⟨⟨Z519,Z4904,Z519,Z519⟩,⟨(R u28 Z1349 28),Z6784,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7464 u44 44),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3589⟩,⟨⟨(R u94 Z684 94),Z5221,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u1 Z1666 1),Z6909,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2522 57),Z7662,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u32 Z770 32),Z5367,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1729,Z6939,Z1729,Z1729⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z7723 u44 44),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩⟩,⟨⟨Z268,(R (R Z4308 u60 60) u124 124),Z268,Z268⟩,⟨(R u28 Z981 28),Z5734,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7124 u44 44),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4781,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,(R Z6341 u52 52),Z1182,Z1182⟩,⟨(R (R Z2162 u44 44) u46 46),Z7300,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3422⟩,⟨⟨Z574,Z5014,Z574,Z574⟩,⟨(R (R u28 Z1418 28) u60 60),Z6831,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨Z2413,(R Z7513 u82 82),Z2413,Z2413⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z5407,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,(R Z6980 u52 52),Z1791,Z1791⟩,⟨Z2655,(R Z7789 u52 52),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4548 u60 60) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1038,(R (R Z5788 u60 60) u124 124),Z1038,Z1038⟩,⟨(R u71 Z2016 71),(R Z7167 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z460,(R (R Z4824 u60 60) u124 124),Z460,Z460⟩,⟨(R Z1230 u96 96),(R Z6701 u52 52),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2216,Z7362,Z2216,Z2216⟩,Z3458⟩,⟨⟨Z602,Z5062,Z602,Z602⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z6861 u52 52),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2439,(R (R (R Z7562 u44 44) u52 52) u82 82),Z2439,Z2439⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4028,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z885,Z5472,Z885,Z885⟩,⟨Z1879,(R Z7025 u52 52),Z1879,Z1879⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7830 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4685 u60 60) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1075,(R (R Z5841 u60 60) u124 124),Z1075,Z1075⟩,⟨Z2064,(R Z7204 u82 82),Z2064,Z2064⟩,(R (R (R Z3232 u55 55) u61 61) u64 64)⟩,⟨⟨Z486,(R (R Z4881 u60 60) u124 124),Z486,Z486⟩,⟨(R u121 Z1280 121),Z6748,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2272,(R Z7440 u44 44),Z2272,Z2272⟩,Z3528⟩,⟨⟨(R Z651 u79 79),(R (R Z5163 u60 60) u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1597,Z6892,Z1597,Z1597⟩,⟨Z2489,(R Z7627 u44 44),Z2489,Z2489⟩,Z3760⟩⟩,⟨⟨⟨Z184,(R (R Z4182 u60 60) u124 124),Z184,Z184⟩,⟨Z952,(R (R Z5557 u60 60) u124 124),Z952,Z952⟩,⟨Z1921,Z7065,Z1921,Z1921⟩,(R u119 Z2863 119)⟩,⟨⟨(R u71 Z363 71),Z4735,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),Z6009,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2099 57),(R Z7263 u52 52),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3351⟩,⟨⟨Z535,Z4926,Z535,Z535⟩,⟨Z1378,(R Z6789 u44 44),Z1378,Z1378⟩,⟨Z2332,Z7471,Z2332,Z2332⟩,Z3595⟩,⟨⟨(R u94 Z695 94),Z5271,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u65 Z1694 65),(R Z6918 u82 82),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),(R Z7674 u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z777 32),Z5376,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1755,(R Z6944 u52 52),Z1755,Z1755⟩,⟨(R (R Z2634 u52 52) u55 55),Z7770,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩⟩,⟨⟨Z287,(R (R Z4361 u60 60) u124 124),Z287,Z287⟩,⟨Z1002,(R (R Z5748 u60 60) u124 124),Z1002,Z1002⟩,⟨(R (R Z1976 u110 110) u118 118),Z7142,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2923⟩,⟨⟨(R u65 Z430 65),Z4789,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1197 32),Z6481,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2177,(R Z7308 u82 82),Z2177,Z2177⟩,Z3428⟩,⟨⟨Z581,(R (R Z5027 u60 60) u124 124),Z581,Z581⟩,⟨(R (R Z1470 u30 30) u61 61),Z6836,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2420,(R (R Z7518 u44 44) u82 82),Z2420,Z2420⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3974,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),(R (R Z5415 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1814 u100 100),(R Z6990 u52 52),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2696,(R Z7801 u52 52),Z2696,Z2696⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4583 u60 60) u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1049,(R (R Z5809 u60 60) u124 124),Z1049,Z1049⟩,⟨(R u119 (R u71 Z2022 71) 119),Z7177,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z469,(R (R Z4857 u60 60) u124 124),Z469,Z469⟩,⟨Z1235,(R Z6717 u82 82),Z1235,Z1235⟩,⟨Z2222,(R Z7375 u52 52),Z2222,Z2222⟩,Z3488⟩,⟨⟨Z618,Z5067,Z618,Z618⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z6874 u44 44),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R Z2450 u79 79),Z7579,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4056,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,(R (R Z5497 u60 60) u124 124),Z926,Z926⟩,⟨Z1897,Z7037,Z1897,Z1897⟩,⟨Z2764,(R Z7843 u44 44),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4702 u60 60) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1082,Z5851,Z1082,Z1082⟩,⟨Z2076,Z7224,Z2076,Z2076⟩,(R u119 Z3257 119)⟩,⟨⟨Z490,(R (R Z4887 u60 60) u124 124),Z490,Z490⟩,⟨(R u28 Z1291 28),(R Z6760 u44 44),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2290 u100 100),Z7454,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3545⟩,⟨⟨Z657,(R (R Z5185 u60 60) u124 124),Z657,Z657⟩,⟨(R (R Z1604 u79 79) u96 96),Z6896,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7640,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3775⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4244,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z964,Z5576,Z964,Z964⟩,⟨Z1925,Z7071,Z1925,Z1925⟩,(R u119 Z2868 119)⟩,⟨⟨(R u71 Z367 71),Z4748,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1143 7),Z6073,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z7273,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3357⟩,⟨⟨(R Z544 u79 79),Z4941,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z6794 u82 82),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7480,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3614⟩,⟨⟨(R u7 Z713 7),Z5294,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),Z6923,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2550 121),Z7697,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z797,Z5386,Z797,Z797⟩,⟨(R Z1759 u100 100),(R (R Z6957 u52 52) u82 82),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u119 Z2640 119),(R Z7774 u52 52),(R u119 Z2640 119),(R u119 Z2640 119)⟩⟩,⟨⟨Z292,Z4368,Z292,Z292⟩,⟨(R (R Z1017 u82 82) u92 92),Z5761,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R u7 Z1986 7),(R Z7150 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2936 57)⟩,⟨⟨Z441,(R (R Z4797 u60 60) u124 124),Z441,Z441⟩,⟨Z1209,(R Z6517 u44 44),Z1209,Z1209⟩,⟨(R (R Z2187 u110 110) u122 122),Z7323,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3446⟩,⟨⟨Z590,(R (R Z5040 u60 60) u124 124),Z590,Z590⟩,⟨(R u94 Z1476 94),Z6851,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2427,(R (R Z7537 u52 52) u82 82),Z2427,Z2427⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3986,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z5426,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1819 36),(R Z7005 u44 44),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2714 u124 124),(R Z7812 u44 44),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4616 u60 60) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1056,(R (R Z5816 u60 60) u124 124),Z1056,Z1056⟩,⟨(R u36 Z2041 36),Z7185,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u57 Z3029 57)⟩,⟨⟨Z477,(R (R Z4866 u60 60) u124 124),Z477,Z477⟩,⟨(R u121 Z1265 121),Z6725,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2230,(R Z7388 u44 44),Z2230,Z2230⟩,Z3498⟩,⟨⟨Z631,Z5088,Z631,Z631⟩,⟨(R u32 Z1555 32),(R Z6881 u52 52),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2454,(R Z7586 u52 52),Z2454,Z2454⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4084,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z941,(R (R Z5504 u60 60) u124 124),Z941,Z941⟩,⟨Z1902,(R Z7054 u82 82),Z1902,Z1902⟩,(R u119 Z2854 119)⟩,⟨⟨(R u7 Z339 7),(R (R Z4716 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5860 u60 60) u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2080,(R Z7236 u52 52),Z2080,Z2080⟩,Z3319⟩,⟨⟨Z503,(R (R Z4896 u60 60) u124 124),Z503,Z503⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),Z6768,(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z7459 u52 52),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3566⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5202,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 Z1614 32),Z6901,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 Z2509 57),Z7655,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4274,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z969,(R (R Z5584 u60 60) u124 124),Z969,Z969⟩,⟨(R (R Z1945 u46 46) u54 54),Z7076,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u119 Z2874 119)⟩,⟨⟨Z386,Z4761,Z386,Z386⟩,⟨(R u71 Z1163 71),Z6209,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),(R Z7287 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3382⟩,⟨⟨(R u28 Z549 28),Z4948,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1393 u123 123),(R (R Z6802 u44 44) u82 82),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2347 u125 125),(R Z7492 u82 82),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3620⟩,⟨⟨(R u7 Z720 7),(R (R Z5305 u60 60) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z6927,Z1712,Z1712⟩,⟨Z2570,Z7705,Z2570,Z2570⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3835,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z759,Z5330,Z759,Z759⟩,⟨(R u36 Z1726 36),Z6935,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2589,Z7715,Z2589,Z2589⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4305 u60 60) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z975 28),(R (R Z5723 u60 60) u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1954,Z7111,Z1954,Z1954⟩,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4775,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),Z6305,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2157 u44 44) u46 46),Z7296,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3390⟩,⟨⟨(R u28 Z560 28),(R (R Z4977 u60 60) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z6814 u44 44),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2405,(R Z7505 u82 82),Z2405,Z2405⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z808 u79 79) u96 96),Z5397,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R Z1764 u100 100),Z6975,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2649,(R Z7783 u44 44),Z2649,Z2649⟩⟩,⟨⟨Z297,(R (R Z4416 u60 60) u124 124),Z297,Z297⟩,⟨(R (R Z1022 u82 82) u92 92),(R (R Z5781 u60 60) u124 124),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R u71 Z2010 71),(R Z7163 u44 44),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2945 57)⟩,⟨⟨Z453,(R (R Z4811 u60 60) u124 124),Z453,Z453⟩,⟨Z1224,Z6641,Z1224,Z1224⟩,⟨(R Z2212 u44 44),(R Z7349 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3454⟩,⟨⟨(R Z597 u92 92),(R (R Z5054 u60 60) u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1487,Z6858,Z1487,Z1487⟩,⟨Z2433,(R (R Z7557 u44 44) u82 82),Z2433,Z2433⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4012,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z879,Z5468,Z879,Z879⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z7014 u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z7825 u52 52),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4666 u60 60) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1072,(R (R Z5835 u60 60) u124 124),Z1072,Z1072⟩,⟨Z2054,(R Z7200 u52 52),Z2054,Z2054⟩,(R u57 Z3034 57)⟩,⟨⟨Z482,(R (R Z4874 u60 60) u124 124),Z482,Z482⟩,⟨(R u121 Z1276 121),Z6733,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2240 u123 123),Z7414,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3517⟩,⟨⟨(R Z647 u79 79),(R (R Z5146 u60 60) u124 124),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1579,Z6888,Z1579,Z1579⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7603 u52 52),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3757⟩⟩,⟨⟨⟨Z162,(R (R Z4116 u60 60) u124 124),Z162,Z162⟩,⟨Z947,Z5545,Z947,Z947⟩,⟨Z1914,Z7061,Z1914,Z1914⟩,(R u119 Z2859 119)⟩,⟨⟨(R u7 Z344 7),(R (R Z4730 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 Z1116 94),(R (R Z5869 u60 60) u124 124),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u57 Z2089 57),Z7260,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3326⟩,⟨⟨Z522,Z4914,Z522,Z522⟩,⟨Z1352,Z6785,Z1352,Z1352⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7466 u52 52),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3591⟩,⟨⟨(R u94 Z686 94),(R (R Z5233 u60 60) u124 124),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u1 Z1672 1),Z6911,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z7663 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z771,Z5370,Z771,Z771⟩,⟨Z1743,Z6940,Z1743,Z1743⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),(R Z7727 u44 44),(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z269,Z4310,Z269,Z269⟩,⟨Z982,(R (R Z5736 u60 60) u124 124),Z982,Z982⟩,⟨(R Z1973 u118 118),Z7137,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u119 Z2910 119)⟩,⟨⟨(R u65 Z424 65),(R (R Z4782 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1191 32),(R Z6381 u82 82),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2164,Z7301,Z2164,Z2164⟩,Z3424⟩,⟨⟨Z576,Z5015,Z576,Z576⟩,⟨Z1447,Z6832,Z1447,Z1447⟩,⟨Z2414,(R Z7514 u82 82),Z2414,Z2414⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),(R (R Z5410 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1802,Z6983,Z1802,Z1802⟩,⟨(R u119 Z2658 119),(R Z7791 u44 44),(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u7 Z306 7),Z4560,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1044,(R (R Z5794 u60 60) u124 124),Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R (R Z7168 u44 44) u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z461,Z4825,Z461,Z461⟩,⟨(R Z1232 u96 96),Z6713,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2217,(R Z7366 u44 44),Z2217,Z2217⟩,Z3470⟩,⟨⟨Z605,Z5063,Z605,Z605⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z6865 u44 44),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2441,(R (R Z7564 u52 52) u82 82),Z2441,Z2441⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4042 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z887,(R (R Z5479 u60 60) u124 124),Z887,Z887⟩,⟨Z1885,(R Z7027 u44 44),Z1885,Z1885⟩,⟨(R u119 Z2757 119),(R Z7833 u44 44),(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4686 u60 60) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1076,(R (R Z5845 u60 60) u124 124),Z1076,Z1076⟩,⟨Z2070,(R Z7206 u82 82),Z2070,Z2070⟩,(R (R (R Z3233 u55 55) u61 61) u64 64)⟩,⟨⟨Z487,Z4882,Z487,Z487⟩,⟨Z1282,Z6749,Z1282,Z1282⟩,⟨Z2275,Z7441,Z2275,Z2275⟩,Z3530⟩,⟨⟨Z652,(R (R Z5170 u60 60) u124 124),Z652,Z652⟩,⟨(R (R Z1600 u79 79) u96 96),Z6893,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2498,Z7634,Z2498,Z2498⟩,Z3762⟩⟩,⟨⟨⟨Z188,(R (R Z4183 u60 60) u124 124),Z188,Z188⟩,⟨Z954,(R (R Z5564 u60 60) u124 124),Z954,Z954⟩,⟨Z1922,(R Z7068 u82 82),Z1922,Z1922⟩,(R u119 Z2864 119)⟩,⟨⟨(R u71 Z364 71),Z4736,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),Z6029,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),Z7265,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3352⟩,⟨⟨(R Z540 u79 79),Z4927,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1379,Z6790,Z1379,Z1379⟩,⟨Z2334,(R Z7475 u44 44),Z2334,Z2334⟩,Z3596⟩,⟨⟨(R Z700 u110 110),(R (R Z5275 u60 60) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1695 65),Z6919,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),(R Z7678 u44 44),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z778 32),(R (R Z5380 u60 60) u124 124),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1756,(R Z6950 u82 82),Z1756,Z1756⟩,⟨(R (R Z2635 u52 52) u55 55),Z7771,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩⟩,⟨⟨Z288,(R (R Z4362 u60 60) u124 124),Z288,Z288⟩,⟨Z1003,(R (R Z5750 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1977,Z7146,Z1977,Z1977⟩,(R (R Z2930 u118 118) u128 128)⟩,⟨⟨(R u65 Z431 65),Z4791,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1200 32),Z6497,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7309 u82 82),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3430⟩,⟨⟨Z583,(R (R Z5034 u60 60) u124 124),Z583,Z583⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6837 u52 52),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2423,(R (R Z7520 u52 52) u82 82),Z2423,Z2423⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3976,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),(R (R Z5417 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1815 u100 100),Z7001,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2699,(R Z7804 u44 44),Z2699,Z2699⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4584 u60 60) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1050,(R (R Z5812 u60 60) u124 124),Z1050,Z1050⟩,⟨(R u119 (R u71 Z2023 71) 119),Z7179,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z470,Z4860,Z470,Z470⟩,⟨(R u57 Z1239 57),Z6719,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,(R Z7379 u44 44),Z2224,Z2224⟩,Z3489⟩,⟨⟨Z620,Z5069,Z620,Z620⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z6876 u52 52),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R Z2451 u79 79),Z7581,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4058,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z5498,Z935,Z935⟩,⟨Z1898,Z7038,Z1898,Z1898⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7844 u44 44) u52 52),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4703 u60 60) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1088,(R (R Z5852 u60 60) u124 124),Z1088,Z1088⟩,⟨(R Z2077 u100 100),Z7227,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z491,Z4888,Z491,Z491⟩,⟨(R u28 Z1302 28),Z6761,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2291 u124 124),Z7456,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3546⟩,⟨⟨Z663,(R (R Z5188 u60 60) u124 124),Z663,Z663⟩,⟨(R Z1605 u79 79),(R Z6897 u44 44),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R Z2505 u128 128),(R Z7641 u52 52),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3776⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z4246 u60 60) u124 124),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z966,(R (R Z5579 u60 60) u124 124),Z966,Z966⟩,⟨Z1928,Z7073,Z1928,Z1928⟩,(R u119 Z2869 119)⟩,⟨⟨(R u71 Z368 71),(R (R Z4749 u60 60) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),Z6081,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2121 121),Z7275,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3372⟩,⟨⟨(R Z545 u79 79),Z4944,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z6795 u82 82),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7483 u44 44),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3615⟩,⟨⟨(R u7 Z714 7),(R (R Z5296 u60 60) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),Z6924,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),(R Z7701 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z799,(R (R Z5388 u60 60) u124 124),Z799,Z799⟩,⟨(R Z1760 u100 100),Z6964,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2642,Z7777,Z2642,Z2642⟩⟩,⟨⟨Z293,Z4392,Z293,Z293⟩,⟨(R (R Z1018 u82 82) u92 92),(R (R Z5766 u60 60) u124 124),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨(R u7 Z1990 7),(R Z7154 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2937 57)⟩,⟨⟨Z446,Z4798,Z446,Z446⟩,⟨Z1212,(R Z6525 u52 52),Z1212,Z1212⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7328 u44 44),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3447⟩,⟨⟨(R Z593 u92 92),Z5041,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u94 Z1478 94),(R Z6852 u44 44),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2428,(R (R Z7544 u52 52) u82 82),Z2428,Z2428⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3988,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z859 u82 82),(R (R Z5429 u60 60) u124 124),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u36 Z1822 36),Z7006,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2716 u100 100) u124 124),(R (R Z7813 u44 44) u52 52),(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨(R u71 Z318 71),Z4618,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1058,(R (R Z5821 u60 60) u124 124),Z1058,Z1058⟩,⟨(R u36 Z2042 36),Z7193,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u57 Z3030 57)⟩,⟨⟨Z478,Z4867,Z478,Z478⟩,⟨(R u121 Z1268 121),Z6726,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2233,(R Z7392 u44 44),Z2233,Z2233⟩,Z3500⟩,⟨⟨Z632,(R (R Z5100 u60 60) u124 124),Z632,Z632⟩,⟨(R u32 Z1556 32),Z6884,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2463,Z7597,Z2463,Z2463⟩,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4108,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,(R (R Z5506 u60 60) u124 124),Z942,Z942⟩,⟨Z1903,Z7055,Z1903,Z1903⟩,(R u119 Z2855 119)⟩,⟨⟨(R u7 Z340 7),(R (R Z4721 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5862 u60 60) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2081 u100 100),(R Z7244 u44 44),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3321⟩,⟨⟨Z514,(R (R Z4899 u60 60) u124 124),Z514,Z514⟩,⟨Z1341,(R Z6775 u44 44),Z1341,Z1341⟩,⟨Z2295,Z7461,Z2295,Z2295⟩,Z3570⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5206 u60 60) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z6903 u82 82),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u57 Z2512 57),(R Z7656 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4276,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z970,Z5585,Z970,Z970⟩,⟨(R (R Z1948 u46 46) u54 54),Z7077,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u119 Z2875 119)⟩,⟨⟨Z387,(R (R Z4766 u60 60) u124 124),Z387,Z387⟩,⟨(R u119 (R u71 Z1165 71) 119),Z6213,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u121 Z2128 121),(R (R Z7288 u44 44) u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3384⟩,⟨⟨Z551,(R (R Z4950 u60 60) u124 124),Z551,Z551⟩,⟨(R u32 (R u28 Z1395 28) 32),(R (R Z6804 u52 52) u82 82),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2401,(R Z7494 u82 82),Z2401,Z2401⟩,Z3642⟩,⟨⟨(R u7 Z722 7),(R (R Z5308 u60 60) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1714 36),(R Z6928 u44 44),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7707,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3837,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z761 32),(R (R Z5338 u60 60) u124 124),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u36 Z1727 36),Z6937,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7719 u44 44),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨Z247,(R (R Z4306 u60 60) u124 124),Z247,Z247⟩,⟨Z976,(R (R Z5730 u60 60) u124 124),Z976,Z976⟩,⟨Z1957,Z7113,Z1957,Z1957⟩,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩,⟨⟨(R u65 Z418 65),Z4777,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z6313,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R (R Z2159 u44 44) u46 46),Z7298,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3413⟩,⟨⟨(R u28 Z563 28),(R (R Z5010 u60 60) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z6816 u52 52),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2407,(R (R Z7508 u44 44) u82 82),Z2407,Z2407⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z809 u79 79) u96 96),(R (R Z5401 u60 60) u124 124),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1765,Z6976,Z1765,Z1765⟩,⟨(R u119 Z2651 119),(R Z7787 u44 44),(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨Z298,Z4420,Z298,Z298⟩,⟨Z1023,(R (R Z5784 u60 60) u124 124),Z1023,Z1023⟩,⟨(R u71 Z2012 71),Z7164,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2946 57)⟩,⟨⟨Z456,Z4812,Z456,Z456⟩,⟨Z1227,Z6653,Z1227,Z1227⟩,⟨(R Z2213 u44 44),Z7350,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3455⟩,⟨⟨(R Z598 u92 92),Z5055,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1499 u125 125),(R Z6859 u44 44),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2435,(R Z7558 u82 82),Z2435,Z2435⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4020,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z882,Z5469,Z882,Z882⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z7018 u44 44),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z7827 u44 44),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4668 u60 60) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1073,Z5836,Z1073,Z1073⟩,⟨Z2058,(R Z7202 u82 82),Z2058,Z2058⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z484,Z4875,Z484,Z484⟩,⟨(R u121 Z1277 121),Z6739,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2241 u123 123),(R Z7419 u44 44),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3519⟩,⟨⟨(R Z649 u79 79),(R (R Z5155 u60 60) u124 124),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1590,Z6889,Z1590,Z1590⟩,⟨Z2485,Z7607,Z2485,Z2485⟩,Z3758⟩⟩,⟨⟨⟨Z179,Z4124,Z179,Z179⟩,⟨Z948,(R (R Z5549 u60 60) u124 124),Z948,Z948⟩,⟨Z1919,Z7062,Z1919,Z1919⟩,(R u119 Z2860 119)⟩,⟨⟨(R u71 Z361 71),(R (R Z4732 u60 60) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1125 u82 82) u118 118),(R (R Z5871 u60 60) u124 124),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R u57 Z2095 57),(R Z7261 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3335⟩,⟨⟨Z523,(R (R Z4919 u60 60) u124 124),Z523,Z523⟩,⟨Z1358,Z6786,Z1358,Z1358⟩,⟨(R (R Z2319 u46 46) u61 61),Z7469,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3593⟩,⟨⟨Z689,Z5234,Z689,Z689⟩,⟨(R u65 Z1689 65),Z6912,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2538 121),(R Z7669 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u32 Z772 32),(R (R Z5371 u60 60) u124 124),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1744,Z6941,Z1744,Z1744⟩,⟨(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R Z7728 u44 44) u52 52),(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R (R Z2612 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z270,Z4311,Z270,Z270⟩,⟨(R u28 Z984 28),(R (R Z5741 u60 60) u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7140,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u119 Z2911 119)⟩,⟨⟨(R u65 Z427 65),Z4783,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1193 32),Z6457,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2166,Z7302,Z2166,Z2166⟩,Z3425⟩,⟨⟨Z577,Z5018,Z577,Z577⟩,⟨Z1461,Z6834,Z1461,Z1461⟩,⟨Z2415,(R Z7515 u82 82),Z2415,Z2415⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),(R (R Z5413 u60 60) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,Z6985,Z1805,Z1805⟩,⟨(R Z2663 u123 123),(R (R Z7792 u44 44) u52 52),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4581 u60 60) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1046,(R (R Z5800 u60 60) u124 124),Z1046,Z1046⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z7170 u52 52),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,(R u121 Z2962 121)⟩,⟨⟨Z466,Z4852,Z466,Z466⟩,⟨(R Z1233 u96 96),Z6715,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2219,Z7367,Z2219,Z2219⟩,Z3471⟩,⟨⟨Z609,Z5065,Z609,Z609⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z6867 u52 52),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2444,Z7572,Z2444,Z2444⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4044 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z888,(R (R Z5486 u60 60) u124 124),Z888,Z888⟩,⟨Z1888,(R Z7031 u44 44),Z1888,Z1888⟩,⟨(R u119 Z2758 119),(R Z7835 u52 52),(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4688 u60 60) u124 124),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1077,(R (R Z5848 u60 60) u124 124),Z1077,Z1077⟩,⟨Z2071,(R (R Z7211 u44 44) u82 82),Z2071,Z2071⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z488,Z4883,Z488,Z488⟩,⟨Z1288,Z6755,Z1288,Z1288⟩,⟨Z2281,(R Z7442 u52 52),Z2281,Z2281⟩,Z3531⟩,⟨⟨Z653,(R (R Z5176 u60 60) u124 124),Z653,Z653⟩,⟨(R (R Z1602 u79 79) u96 96),Z6894,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7636,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3763⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4184 u60 60) u124 124),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z958,(R (R Z5570 u60 60) u124 124),Z958,Z958⟩,⟨Z1923,Z7069,Z1923,Z1923⟩,(R u119 Z2865 119)⟩,⟨⟨(R u71 Z365 71),Z4737,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),Z6041,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z7266,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3353⟩,⟨⟨(R Z541 u79 79),Z4931,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1381,(R Z6791 u52 52),Z1381,Z1381⟩,⟨Z2336,(R Z7477 u52 52),Z2336,Z2336⟩,Z3610⟩,⟨⟨(R u7 Z707 7),(R (R Z5283 u60 60) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),Z6920,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R Z7682 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z780,Z5381,Z780,Z780⟩,⟨Z1757,(R Z6952 u82 82),Z1757,Z1757⟩,⟨(R Z2637 u52 52),(R Z7772 u44 44),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z289,(R (R Z4363 u60 60) u124 124),Z289,Z289⟩,⟨Z1006,(R (R Z5752 u60 60) u124 124),Z1006,Z1006⟩,⟨(R u7 Z1981 7),Z7147,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2933 57)⟩,⟨⟨Z436,Z4792,Z436,Z436⟩,⟨(R u32 Z1202 32),Z6509,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7311 u82 82),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3443⟩,⟨⟨Z585,Z5036,Z585,Z585⟩,⟨(R u94 Z1474 94),Z6848,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2425,(R Z7531 u82 82),Z2425,Z2425⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3979,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),Z5421,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1816 u100 100),Z7002,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2705,(R Z7808 u44 44),Z2705,Z2705⟩⟩,⟨⟨(R u7 Z315 7),Z4590,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1053,(R (R Z5814 u60 60) u124 124),Z1053,Z1053⟩,⟨Z2030,Z7183,Z2030,Z2030⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z473,Z4861,Z473,Z473⟩,⟨(R u57 Z1242 57),Z6720,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2226,(R Z7381 u52 52),Z2226,Z2226⟩,Z3491⟩,⟨⟨Z621,(R (R Z5071 u60 60) u124 124),Z621,Z621⟩,⟨Z1553,(R Z6878 u44 44),Z1553,Z1553⟩,⟨(R Z2452 u79 79),Z7582,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4060,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,(R (R Z5501 u60 60) u124 124),Z938,Z938⟩,⟨Z1899,Z7044,Z1899,Z1899⟩,⟨(R u119 Z2852 119),(R Z7846 u52 52),(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4704 u60 60) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5855 u60 60) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2078 u100 100),Z7232,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3317⟩,⟨⟨Z492,Z4889,Z492,Z492⟩,⟨(R Z1313 u30 30),(R Z6762 u52 52),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z7457 u44 44),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3550⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5190 u60 60) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6898,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7652,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4248 u60 60) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z967,Z5580,Z967,Z967⟩,⟨Z1931,Z7074,Z1931,Z1931⟩,(R u119 Z2872 119)⟩,⟨⟨(R u71 Z369 71),Z4750,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1158 71),Z6089,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),Z7278,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3373⟩,⟨⟨Z546,Z4945,Z546,Z546⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z6798 u82 82),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7484 u44 44) u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3617⟩,⟨⟨(R u7 Z716 7),(R (R Z5301 u60 60) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z6925,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2556,Z7702,Z2556,Z2556⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z802,Z5391,Z802,Z802⟩,⟨(R Z1761 u100 100),Z6965,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2643,(R Z7778 u44 44),Z2643,Z2643⟩⟩,⟨⟨Z294,Z4396,Z294,Z294⟩,⟨(R Z1019 u82 82),(R (R Z5772 u60 60) u124 124),(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨(R u7 Z1992 7),(R Z7156 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z447,Z4799,Z447,Z447⟩,⟨Z1215,(R Z6585 u44 44),Z1215,Z1215⟩,⟨Z2189,Z7332,Z2189,Z2189⟩,Z3449⟩,⟨⟨Z594,(R (R Z5045 u60 60) u124 124),Z594,Z594⟩,⟨(R u94 Z1479 94),Z6853,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2429,(R (R Z7548 u44 44) u82 82),Z2429,Z2429⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3992,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z873,(R (R Z5462 u60 60) u124 124),Z873,Z873⟩,⟨(R u36 Z1825 36),(R Z7007 u52 52),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2717 u100 100) u124 124),(R Z7815 u52 52),(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4642 u60 60) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1062,(R (R Z5826 u60 60) u124 124),Z1062,Z1062⟩,⟨Z2044,Z7194,Z2044,Z2044⟩,(R u57 Z3031 57)⟩,⟨⟨Z479,Z4868,Z479,Z479⟩,⟨(R u121 Z1270 121),(R Z6727 u44 44),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2236 u123 123),(R (R Z7393 u44 44) u52 52),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3501⟩,⟨⟨Z635,Z5101,Z635,Z635⟩,⟨(R u32 Z1557 32),Z6885,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7598,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4113 u60 60) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R (R Z5508 u60 60) u124 124),Z943,Z943⟩,⟨Z1905,Z7056,Z1905,Z1905⟩,(R u119 Z2856 119)⟩,⟨⟨(R u7 Z341 7),(R (R Z4722 u60 60) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u94 Z1104 94),(R (R Z5864 u60 60) u124 124),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R Z2082 u100 100),Z7257,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3322⟩,⟨⟨Z515,(R (R Z4901 u60 60) u124 124),Z515,Z515⟩,⟨(R u28 Z1346 28),(R Z6779 u82 82),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2310,Z7462,Z2310,Z2310⟩,Z3582⟩,⟨⟨Z679,Z5208,Z679,Z679⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6905,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u57 Z2518 57),(R Z7658 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4284,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z971,(R (R Z5586 u60 60) u124 124),Z971,Z971⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7078 u44 44),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u119 Z2876 119)⟩,⟨⟨(R u1 Z389 1),Z4769,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),Z6233,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2131,(R Z7293 u82 82),Z2131,Z2131⟩,Z3385⟩,⟨⟨(R u28 Z552 28),Z4951,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1396 28),Z6807,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2402,(R (R Z7499 u52 52) u82 82),Z2402,Z2402⟩,Z3644⟩,⟨⟨(R u7 Z723 7),(R (R Z5310 u60 60) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1715 36),(R Z6932 u82 82),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7708 u44 44),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p46689 ok46689)
