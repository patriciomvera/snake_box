import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s17395 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8634031089679745056822) (lf 155653) (lf 155653)) (node (lf 6936768500368374268044) (lf 720660607472500762) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16376414386) (lf 126452897726560)) (node (node (lf 352267) (lf 1026932871938179148) (lf 352267) (lf 352267)) (lf 12685107357) (lf 3490077) (lf 125351037190168)) (node (node (lf 954848892909928580) (lf 5682263782215928414216) (lf 954848892909928580) (lf 954848892909928580)) (lf 5167996997) (lf 3391851) (lf 1053942375476805672)) (node (node (lf 15235080355) (lf 909804095509020684) (lf 15235080355) (lf 15235080355)) (lf 13134604253569890156580) (lf 116557292929064) (lf 9150611975841031946284))) (node (node (node (lf 1597575) (lf 1053944574500208698) (lf 1597575) (lf 1597575)) (node (lf 11745452199) (lf 87965628350496) (lf 11745452199) (lf 11745452199)) (lf 16712016057) (lf 1116978477548142616)) (node (node (lf 112711552966797) (lf 136347495694426) (lf 112711552966797) (lf 112711552966797)) (lf 5033746499) (lf 3244337) (lf 774704904257503260)) (node (node (lf 1269787) (lf 7231844327605877866504) (lf 1269787) (lf 1269787)) (lf 5302214727) (lf 3449251) (lf 1117004865827602472)) (node (node (lf 125355869642884) (lf 909828289194442764) (lf 125355869642884) (lf 125355869642884)) (lf 128108608643239) (lf 9060286516) (lf 116553870278708))) (node (node (node (lf 2483200005) (lf 8634103149472806371386) (lf 2483200005) (lf 2483200005)) (node (lf 12282388627) (lf 127555698196516) (lf 12282388627) (lf 12282388627)) (lf 3350935) (lf 4832264216)) (node (node (lf 3288473613) (lf 1103472078054785036) (lf 3288473613) (lf 3288473613)) (lf 117111747289283) (lf 3162439) (lf 837755299040804892)) (node (node (lf 88521223397525) (lf 1044928581165465608) (lf 88521223397525) (lf 88521223397525)) (lf 14832804037) (lf 102263909990407) (lf 954857684640104492)) (node (node (lf 26940786663433) (lf 6493992585651732906004) (lf 26940786663433) (lf 26940786663433)) (lf 15772442827) (lf 1035927979182309430) (lf 1053958868151468084))) (node (node (node (lf 581639) (lf 126450683035720) (lf 581639) (lf 581639)) (node (lf 12349530278) (lf 127555698245674) (lf 12349530278) (lf 12349530278)) (lf 3211535) (lf 6040387608)) (node (node (lf 1543675923) (lf 16443572408) (lf 1543675923) (lf 1543675923)) (lf 98531217785703672605851654) (lf 3490139) (lf 1053928081825988636)) (node (node (lf 1318945) (lf 6051198665889813790732) (lf 1318945) (lf 1318945)) (lf 6913040483) (lf 9060483096) (lf 94564040376364)) (node (node (lf 8633913991695816810634) (lf 127554354970646) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 958563) (lf 9060483144) (lf 9150422830154240180278)))) (node (node (node (node (lf 286731) (lf 1053942375477100598) (lf 286731) (lf 286731)) (node (lf 8707709974640019669132) (lf 828753601236353050) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 958517) (lf 1035953267949748324)) (node (node (lf 1400971) (lf 1026937269984641108) (lf 1400971) (lf 1400971)) (lf 1432179320012849198) (lf 3227941) (lf 1053967664244621336)) (node (node (lf 116558702747780) (lf 828743704423596040) (lf 116558702747780) (lf 116558702747780)) (lf 130305886871749) (lf 3375473) (lf 1026922976333217832)) (node (node (lf 29140078370853) (lf 7453178237092054122508) (lf 29140078370853) (lf 29140078370853)) (lf 125909316706469) (lf 125353386082344) (lf 954863182198259764))) (node (node (node (lf 1335443) (lf 9150503897146556252218) (lf 1335443) (lf 1335443)) (node (lf 3288719401) (lf 828753601907441700) (lf 3288719401) (lf 3288719401)) (lf 1007675) (lf 6442778648)) (node (node (lf 7527046286980976582794) (lf 1053967664244621408) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 15235326147) (lf 3473717) (lf 85766739230748)) (node (node (lf 85772310036618) (lf 6272631650169745866760) (lf 85772310036618) (lf 85772310036618)) (lf 794703) (lf 3187075) (lf 1117009263874179112)) (node (node (lf 56628540153895) (lf 738671705165316116) (lf 56628540153895) (lf 56628540153895)) (lf 136904835916005) (lf 9328918580) (lf 126450682888244))) (node (node (node (lf 13221568645) (lf 1026932871938015304) (lf 13221568645) (lf 13221568645)) (node (lf 1387137825643986964) (lf 1044931881713664038) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 3178761) (lf 136347495333912)) (node (node (lf 139273) (lf 1103472078994309146) (lf 139273) (lf 139273)) (lf 117111747289221) (lf 3342663) (lf 85767947354140)) (node (node (lf 121506840682637) (lf 101164197068808) (lf 121506840682637) (lf 121506840682637)) (lf 2040021) (lf 85771235328024) (lf 1116987273641361452)) (node (node (lf 1333091880732508168) (lf 1044926382947483668) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 15906726117) (lf 918836587893719098) (lf 126450683035700))) (node (node (node (lf 22541666164741) (lf 136347495694408) (lf 22541666164741) (lf 22541666164741)) (node (lf 1531963) (lf 127555698294832) (lf 1531963) (lf 1531963)) (lf 3195157) (lf 128649974579224)) (node (node (lf 12013707411) (lf 5682227753418909384712) (lf 12013707411) (lf 12013707411)) (lf 40136939708425) (lf 3490145) (lf 837764092583575592)) (node (node (lf 87046200935750735069642768) (lf 828743704692031500) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 15772459235) (lf 954848892238331932) (lf 7822338316140471222316)) (node (node (lf 26941055131661) (lf 792726996127137814) (lf 26941055131661) (lf 26941055131661)) (lf 974931) (lf 136348502523976) (lf 100062001168438)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486529194683838267446) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719399) (lf 1044925284241145888) (lf 3288719399) (lf 3288719399)) (lf 8121147495) (lf 774704900767711256)) (node (node (lf 80999653353768227677749252) (lf 1035944469373648980) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12685090977) (lf 3408169) (lf 85765396955164)) (node (node (lf 10256524826167014998022) (lf 101164196741128) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1062970472097464516) (lf 3482023) (lf 6040387624)) (node (node (lf 88255274378863047984037892) (lf 828752500785184780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9003074085041039229124) (lf 837764098019508268) (lf 1053942375476805684))) (node (node (node (lf 1089541) (lf 102261024571450) (lf 1089541) (lf 1089541)) (node (lf 11879686289) (lf 765702100767555620) (lf 11879686289) (lf 11879686289)) (lf 2007229) (lf 94562832187416)) (node (node (lf 1187979) (lf 9150639028225121796196) (lf 1187979) (lf 1187979)) (lf 55531042021443) (lf 3391803) (lf 1116978477548339228)) (node (node (lf 1286173) (lf 1044925282630533128) (lf 1286173) (lf 1286173)) (lf 794697) (lf 3416479) (lf 126450683084840)) (node (node (lf 88859811120685952352403462) (lf 7453178241490100633620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 136355080093924) (lf 100064618414134) (lf 112156226453556))) (node (node (node (lf 11074183301) (lf 116554273030216) (lf 11074183301) (lf 11074183301)) (node (lf 1387172460461588500) (lf 909828290939273254) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 3293449) (lf 100062001020952)) (node (node (lf 9731940489) (lf 134702523777060) (lf 9731940489) (lf 9731940489)) (lf 954875284410613892) (lf 3391829) (lf 9150503880653881835548)) (node (node (lf 8117414157133615939724) (lf 74771488817160) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1558312547386998810) (lf 9328558104) (lf 837764093523214380)) (node (node (lf 90067113590792198824411146) (lf 127553281441812) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 15906676909) (lf 1026922978950807610) (lf 126450683084852))) (node (node (node (lf 79791760533807327459983364) (lf 1117019159478976584) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816351084699) (lf 15570763838) (lf 102816351084699) (lf 102816351084699)) (lf 3277079) (lf 1053954470104891416)) (node (node (lf 29139004497941) (lf 6272523563778688778248) (lf 29139004497941) (lf 29139004497941)) (lf 58829174317131) (lf 3457381) (lf 1116987273641295912)) (node (node (lf 2885984291) (lf 7453151215494289850380) (lf 2885984291) (lf 2885984291)) (lf 15504007363) (lf 9060122664) (lf 954857685445673004)) (node (node (lf 1351106279510409228) (lf 96761721258006) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1007667) (lf 112159246516300) (lf 1116992771199664182)))) (node (node (node (node (lf 1335429) (lf 102260621770810) (lf 1335429) (lf 1335429)) (node (lf 4228243495) (lf 1044928582776078368) (lf 4228243495) (lf 4228243495)) (lf 206716307161204) (lf 85767946993688)) (node (node (lf 95118293082253) (lf 9150639019429028773972) (lf 95118293082253) (lf 95118293082253)) (lf 12617908384) (lf 3457325) (lf 1116978477548240924)) (node (node (lf 13745439023113) (lf 693629114103578632) (lf 13745439023113) (lf 13745439023113)) (lf 8707854107422429315212) (lf 3252619) (lf 112156629106728)) (node (node (lf 125355869642914) (lf 7453250294686092181516) (lf 125355869642914) (lf 125355869642914)) (lf 9003074085041038983332) (lf 94567328858156) (lf 1026922976333217844))) (node (node (node (lf 4630585349) (lf 1026922976333529146) (lf 4630585349) (lf 4630585349)) (node (lf 3959857203) (lf 792723699068698660) (lf 3959857203) (lf 3959857203)) (lf 134156258083004) (lf 94564442800152)) (node (node (lf 1433735) (lf 74774642606088) (lf 1433735) (lf 1433735)) (lf 55531042086981) (lf 3350935) (lf 819740900531290140)) (node (node (lf 18143888187405) (lf 747672309632122888) (lf 18143888187405) (lf 18143888187405)) (lf 1531287650685304900) (lf 3539325) (lf 1117021358502264872)) (node (node (lf 1035927981531652230) (lf 720657308937617428) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1630370142498865226) (lf 100064886997046) (lf 1117004865827602484))) (node (node (node (lf 1105927) (lf 1053958868151468104) (lf 1105927) (lf 1105927)) (node (lf 101717107957927) (lf 909818389160575014) (lf 101717107957927) (lf 101717107957927)) (lf 3244301) (lf 102261024309272)) (node (node (lf 11879456905) (lf 101166210834470) (lf 11879456905) (lf 11879456905)) (lf 1026937276964839556) (lf 3539285) (lf 8634031075386093895708)) (node (node (lf 4228128799) (lf 1044946173351772168) (lf 4228128799) (lf 4228128799)) (lf 14832738461) (lf 9328721944) (lf 8633913990591875072044)) (node (node (lf 129205167038635) (lf 765702099425329174) (lf 129205167038635) (lf 129205167038635)) (lf 1925295) (lf 112159514787912) (lf 1117018059967332404))) (node (node (node (lf 9664798854) (lf 9150539935839179931724) (lf 9664798854) (lf 9664798854)) (node (lf 846779546229620890) (lf 15570763846) (lf 846779546229620890) (lf 846779546229620890)) (lf 3490073) (lf 1026937269984591896)) (node (node (lf 83418980732527781374738436) (lf 630578719320277000) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 112163810721930) (lf 3408231) (lf 6442876968)) (node (node (lf 12013838499) (lf 792710503452557324) (lf 12013838499) (lf 12013838499)) (lf 8634112179769926238370) (lf 102263909990440) (lf 1116987273641672748)) (node (node (lf 97318390243469) (lf 909834881834975254) (lf 97318390243469) (lf 97318390243469)) (lf 111830139851395718072385586) (lf 116557561462868) (lf 8412634131997808754742))))) (node (node (node (node (node (lf 286725) (lf 9150539923744552026166) (lf 286725) (lf 286725)) (node (lf 8707709976289488486564) (lf 7453205266386399789082) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 991349) (lf 136348502524000)) (node (node (lf 614411) (lf 1053954470105055308) (lf 614411) (lf 614411)) (lf 1548461) (lf 3522845) (lf 136347495645208)) (node (node (lf 116558702747794) (lf 5903624711100845686792) (lf 116558702747794) (lf 116558702747794)) (lf 5167996941) (lf 3441003) (lf 102259413696552)) (node (node (lf 12013887651) (lf 6051225687487578062860) (lf 12013887651) (lf 12013887651)) (lf 1603345245796859940) (lf 116557561364520) (lf 9150638997438796218412))) (node (node (node (lf 1204363) (lf 1116994970222919738) (lf 1204363) (lf 1204363)) (node (lf 1433771) (lf 882793492593016864) (lf 1433771) (lf 1433771)) (lf 136905574121656) (lf 94560953106456)) (node (node (lf 6346382602072256233604) (lf 1053967664244621402) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 5570617411) (lf 3375413) (lf 8412490002516081475612)) (node (node (lf 50031738724379) (lf 720650711867850760) (lf 50031738724379) (lf 50031738724379)) (lf 5302231113) (lf 3473785) (lf 116554273030184)) (node (node (lf 1368103) (lf 127555697999884) (lf 1368103) (lf 1368103)) (lf 15638257831) (lf 112159514787892) (lf 6040387636))) (node (node (node (lf 9463472261) (lf 9150611983537613340730) (lf 9463472261) (lf 9463472261)) (node (lf 12550824099) (lf 828755801064947750) (lf 12550824099) (lf 12550824099)) (lf 3416479) (lf 6442876952)) (node (node (lf 139277) (lf 1103472078591655956) (lf 139277) (lf 139277)) (lf 125907840311491) (lf 3211591) (lf 9150422815860589019164)) (node (node (lf 88521223397517) (lf 828759097586614280) (lf 88521223397517) (lf 88521223397517)) (lf 14832803989) (lf 9060286475) (lf 94564040212524)) (node (node (lf 26940786647049) (lf 738671706910261268) (lf 26940786647049) (lf 26940786647049)) (lf 15772442795) (lf 1116992772475125814) (lf 1117009263874179124))) (node (node (node (lf 1122439) (lf 128649974726728) (lf 1122439) (lf 1122439)) (node (lf 12282380454) (lf 101166881423408) (lf 12282380454) (lf 12282380454)) (lf 3244303) (lf 6443040792)) (node (node (lf 1812111379) (lf 16443572286) (lf 1812111379) (lf 1812111379)) (lf 12027736546106405347334) (lf 3318163) (lf 1116978477548699676)) (node (node (lf 53328528793625) (lf 6124985642184786214924) (lf 53328528793625) (lf 53328528793625)) (lf 7181475939) (lf 85771235524636) (lf 94564443029548)) (node (node (lf 8633913991695749628042) (lf 101166210138134) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 958547) (lf 9328918600) (lf 918834384642572342)))) (node (node (node (node (lf 548875) (lf 1026920777310273590) (lf 548875) (lf 548875)) (node (lf 8707709976289488437388) (lf 127555698114586) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 2040053) (lf 1117018060974129252)) (node (node (lf 1663115) (lf 1053958868151517268) (lf 1663115) (lf 1663115)) (lf 1432179319744348190) (lf 3162407) (lf 1117018059967332376)) (node (node (lf 30238247673875) (lf 666607515802435592) (lf 30238247673875) (lf 30238247673875)) (lf 112713566560397) (lf 3408241) (lf 1116994970222805032)) (node (node (lf 55528357437477) (lf 828750301761896460) (lf 55528357437477) (lf 55528357437477)) (lf 130307766132933) (lf 125353654517800) (lf 100062001020980))) (node (node (node (lf 1597587) (lf 954865381624414266) (lf 1597587) (lf 1597587)) (node (lf 3288703017) (lf 747687702258040868) (lf 3288703017) (lf 3288703017)) (lf 25502367860) (lf 125351036780568)) (node (node (lf 7527046286980775231620) (lf 1117018059967332448) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 15235375299) (lf 3506485) (lf 85768349843484)) (node (node (lf 102265051635850) (lf 6493992579054663139336) (lf 102265051635850) (lf 102265051635850)) (lf 6510190665) (lf 3219847) (lf 6443188264)) (node (node (lf 88858040197222780681601030) (lf 5903651739295679725588) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 136355080093924) (lf 125353654517812) (lf 128649974579252))) (node (node (node (lf 10000375941) (lf 1035940071326974024) (lf 10000375941) (lf 10000375941)) (node (lf 1387172460461703204) (lf 101166210334758) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 3211529) (lf 100060390408216)) (node (node (lf 3288604689) (lf 1103472079396962336) (lf 3288604689) (lf 3288604689)) (lf 125907840311429) (lf 3244363) (lf 1026906483658915868)) (node (node (lf 6936696433977169445004) (lf 882806691161735176) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 2031828) (lf 9060024344) (lf 819749696624312364)) (node (node (lf 1333091880732491784) (lf 6494019607249497178132) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 15906726093) (lf 954865384912748602) (lf 128649974726708))) (node (node (node (lf 40133852274697) (lf 1035953265466703944) (lf 40133852274697) (lf 40133852274697)) (node (lf 34638576050203) (lf 96761721372720) (lf 34638576050203) (lf 34638576050203)) (lf 3162391) (lf 136347495497752)) (node (node (lf 12013756563) (lf 5903588682303826657288) (lf 12013756563) (lf 12013756563)) (lf 4899528713) (lf 3514795) (lf 918828887084204072)) (node (node (lf 10805813393) (lf 666609714825691148) (lf 10805813393) (lf 10805813393)) (lf 15369789635) (lf 85771235835932) (lf 918828888023990316)) (node (node (lf 24741897609229) (lf 93463186325526) (lf 24741897609229) (lf 24741897609229)) (lf 974899) (lf 136348770959432) (lf 1026920777310076982)))) (node (node (node (node (lf 1106053) (lf 8634103147273783115830) (lf 1106053) (lf 1106053)) (node (lf 4228259887) (lf 828753601639006240) (lf 4228259887) (lf 4228259887)) (lf 8121147447) (lf 819740897712504856)) (node (node (lf 81000833945388945089052676) (lf 1053958868151566420) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 12416589985) (lf 3457321) (lf 85768349745180)) (node (node (lf 10256632915856673923078) (lf 74771488489480) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 990904631520952460) (lf 3359091) (lf 6443040808)) (node (node (lf 125905692565667) (lf 1044925282898968588) (lf 125905692565667) (lf 125905692565667)) (lf 9003074085041039229092) (lf 94567060275244) (lf 102259413696564))) (node (node (node (lf 872488965) (lf 1026922976333479994) (lf 872488965) (lf 872488965)) (node (lf 97318457409680) (lf 1044928583044513828) (lf 97318457409680) (lf 97318457409680)) (lf 1941725) (lf 918828887084204056)) (node (node (lf 1187975) (lf 666607519493423112) (lf 1187975) (lf 1187975)) (lf 46734412161093) (lf 3244351) (lf 819740898920677404)) (node (node (lf 18143888236565) (lf 6494001586253917896712) (lf 18143888236565) (lf 18143888236565)) (lf 12396644405983100600336) (lf 3441021) (lf 128649974775848)) (node (node (lf 819750800901554310) (lf 6125039689778361270292) (lf 819750800901554310) (lf 819750800901554310)) (lf 16644907238) (lf 918834388870463542) (lf 112156629106740))) (node (node (node (lf 13221666949) (lf 116554675683400) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 127555698212902) (lf 1499191) (lf 1499191)) (lf 3326217) (lf 1116992771199516696)) (node (node (lf 10805715085) (lf 134705745002532) (lf 10805715085) (lf 10805715085)) (lf 1026932878448541828) (lf 3424597) (lf 954848888949997596)) (node (node (lf 8117414155484147122316) (lf 7453367386077380771848) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12765696388194831515674) (lf 100064886702104) (lf 837764094731173932)) (node (node (lf 102816082665643) (lf 7453367392674450538516) (lf 102816082665643) (lf 102816082665643)) (lf 15906480301) (lf 1035930178205564986) (lf 128649974775860))) (node (node (node (lf 79791760605864921497911300) (lf 1117021358502264904) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103366643826858) (lf 107764488126532) (lf 103366643826858) (lf 103366643826858)) (lf 3293463) (lf 1117004865827602456)) (node (node (lf 46731190542357) (lf 6493884492663606050824) (lf 46731190542357) (lf 46731190542357)) (lf 58829040083011) (lf 3506533) (lf 4832264232)) (node (node (lf 2886000675) (lf 1044916486805815308) (lf 2886000675) (lf 2886000675)) (lf 15504007331) (lf 9328558120) (lf 9150539918246993887276)) (node (node (lf 97318390292645) (lf 107764488110102) (lf 97318390292645) (lf 97318390292645)) (lf 811091) (lf 112159514951756) (lf 7822338321638029361206)))) (node (node (node (node (lf 1597573) (lf 102261024423994) (lf 1597573) (lf 1597573)) (node (lf 11879702699) (lf 792721500045443104) (lf 11879702699) (lf 11879702699)) (lf 206716307161204) (lf 85768349646872)) (node (node (lf 112710479126669) (lf 125351037239386) (lf 112710479126669) (lf 112710479126669)) (lf 12349472928) (lf 3522861) (lf 774704901304713244)) (node (node (lf 18143619768329) (lf 6051252706886319079432) (lf 18143619768329) (lf 18143619768329)) (lf 1062970472097415308) (lf 3375481) (lf 1026932871938015272)) (node (node (lf 1026915284114751620) (lf 1044928581433901068) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1892455) (lf 94567060471852) (lf 1053944574500094004))) (node (node (node (lf 1409392645) (lf 1035930175722487866) (lf 1409392645) (lf 1409392645)) (node (lf 3959873587) (lf 1044931881579446308) (lf 3959873587) (lf 3959873587)) (lf 3162371) (lf 1026915279751708696)) (node (node (lf 95667176423558) (lf 74775045259272) (lf 95667176423558) (lf 95667176423558)) (lf 55531042021381) (lf 3547567) (lf 8412535038512355262492)) (node (node (lf 1279039888305635348) (lf 1044926382142177288) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 1531287650685304852) (lf 3383707) (lf 819749693805723692)) (node (node (lf 8486322024707295297670) (lf 7453205263087864905748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1630370142498865194) (lf 100064618610742) (lf 116554675683380))) (node (node (node (lf 73735) (lf 1117009263874179144) (lf 73735) (lf 73735)) (node (lf 101167352135846) (lf 127554489466918) (lf 101167352135846) (lf 101167352135846)) (lf 3293453) (lf 1116994970222805016)) (node (node (lf 11879587985) (lf 134705745018918) (lf 11879587985) (lf 11879587985)) (lf 56629748359235) (lf 3359067) (lf 9150539909450900865052)) (node (node (lf 2080595991) (lf 666609712141336588) (lf 2080595991) (lf 2080595991)) (lf 121510263619740) (lf 112159246352408) (lf 9150422824656682041388)) (node (node (lf 129205167055019) (lf 792723697592205334) (lf 129205167055019) (lf 129205167055019)) (lf 1892527) (lf 116557292929096) (lf 1117021358502264884))) (node (node (node (lf 1138699) (lf 112156629221452) (lf 1138699) (lf 1138699)) (node (lf 102816283967642) (lf 127556906319946) (lf 102816283967642) (lf 102816283967642)) (lf 3195163) (lf 1053958868151468056)) (node (node (lf 117108525670547) (lf 7453115184498247565320) (lf 117108525670547) (lf 117108525670547)) (lf 1053954476615417994) (lf 3424615) (lf 136347495333928)) (node (node (lf 15235063971) (lf 101164465176588) (lf 15235063971) (lf 15235063971)) (lf 1876069) (lf 9060286504) (lf 1026915279752134700)) (node (node (lf 130304007577741) (lf 111055641034774) (lf 130304007577741) (lf 130304007577741)) (lf 2007267) (lf 1035944471588290644) (lf 8633995060882726027318))))) (node (node (node (node (node (lf 548869) (lf 100062001315894) (lf 548869) (lf 548869)) (node (lf 8707655931444491223180) (lf 6272631660065350516762) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 958565) (lf 136348770959456)) (node (node (lf 1155211) (lf 1117004865827766348) (lf 1155211) (lf 1155211)) (lf 1548445) (lf 3244321) (lf 125351037239320)) (node (node (lf 116558232961156) (lf 6124985639985762959368) (lf 116558232961156) (lf 116558232961156)) (lf 5167947789) (lf 3457387) (lf 102260621656104)) (node (node (lf 15235113123) (lf 828747003226963980) (lf 15235113123) (lf 15235113123)) (lf 128108474425541) (lf 9328869416) (lf 100060390408244))) (node (node (node (lf 1335435) (lf 918836585008037946) (lf 1335435) (lf 1335435)) (node (lf 1433767) (lf 6272640672762163413028) (lf 1433767) (lf 1433767)) (lf 1007723) (lf 3489988632)) (node (node (lf 7526974222789667537028) (lf 1117018059967332442) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 6644359235) (lf 3391797) (lf 9150359765465805717532)) (node (node (lf 85231410240267290920763402) (lf 1044923083607244808) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 6510207049) (lf 3506553) (lf 116554675683368)) (node (node (lf 30239321546787) (lf 693635708220522516) (lf 30239321546787) (lf 30239321546787)) (lf 15504007335) (lf 116557561364532) (lf 6443040820))) (node (node (node (lf 10000343173) (lf 954875276826345544) (lf 10000343173) (lf 10000343173)) (node (lf 12550824083) (lf 828759099599880230) (lf 12550824083) (lf 12550824083)) (lf 3482023) (lf 125351036878872)) (node (node (lf 2214731785) (lf 134705744871444) (lf 2214731785) (lf 2214731785)) (lf 125908377182403) (lf 3227975) (lf 918820090991411228)) (node (node (lf 88521223348365) (lf 792708305905909768) (lf 88521223348365) (lf 88521223348365)) (lf 14295802005) (lf 9060483083) (lf 94564442865708)) (node (node (lf 1333091880732508196) (lf 1044925283435839508) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 15772246187) (lf 102263641669690) (lf 6443188276))) (node (node (node (lf 1368199) (lf 136347495645256) (lf 1368199) (lf 1368199)) (node (lf 16711622839) (lf 882806693846089776) (lf 16711622839) (lf 16711622839)) (lf 3260687) (lf 125351037042712)) (node (node (lf 1812127763) (lf 16443572294) (lf 1812127763) (lf 1812127763)) (lf 12027736546106338197510) (lf 3408225) (lf 8634103132980131954716)) (node (node (lf 53328528777241) (lf 6272559594774731063308) (lf 53328528777241) (lf 53328528777241)) (lf 7181492323) (lf 837755301926486044) (lf 1053936877918814252)) (node (node (lf 1417261) (lf 91264163037206) (lf 1417261) (lf 1417261)) (lf 1007735) (lf 125353386082376) (lf 954863182198407222)))) (node (node (node (node (lf 286739) (lf 1053942375477149750) (lf 286739) (lf 286739)) (node (lf 1433647) (lf 7231862355198526914592) (lf 1433647) (lf 1433647)) (lf 2007269) (lf 1117018061242564708)) (node (node (lf 1155085) (lf 1117009263874228308) (lf 1155085) (lf 1155085)) (lf 11732412989545260630046) (lf 3227943) (lf 1117021358502264856)) (node (node (lf 30238650343447) (lf 666607516339306504) (lf 30238650343447) (lf 30238650343447)) (lf 121509793800333) (lf 3441009) (lf 112155286896680)) (node (node (lf 55528894308389) (lf 720652910891106316) (lf 55528894308389) (lf 55528894308389)) (lf 128108474179749) (lf 136348770959400) (lf 1026920777309929524))) (node (node (node (lf 1597603) (lf 954865382027067450) (lf 1597603) (lf 1597603)) (node (lf 11215841098488869093392) (lf 747687702794911780) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 2007277) (lf 136347495235608)) (node (node (lf 647215) (lf 1117019159478976608) (lf 647215) (lf 647215)) (lf 1613893) (lf 3522869) (lf 1026906483658752028)) (node (node (lf 837755303000948874) (lf 828752500516749320) (lf 837755303000948874) (lf 837755303000948874)) (lf 630857) (lf 3375485) (lf 128649974726696)) (node (node (lf 88859811084653856798556166) (lf 6125012668180596998164) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 136355080093924) (lf 128652189450292) (lf 136347495497780))) (node (node (node (lf 11074117765) (lf 1053954470104891464) (lf 11074117765) (lf 11074117765)) (node (lf 1387172460461703188) (lf 882806693175001126) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 3227913) (lf 918834384642424856)) (node (node (lf 270353) (lf 134700912394272) (lf 270353) (lf 270353)) (lf 125908377182341) (lf 3342673) (lf 1116978477548503068)) (node (node (lf 8117288054694580748428) (lf 101164197134344) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1558312547387064394) (lf 9328459800) (lf 8412535047308448284716)) (node (node (lf 1400875) (lf 1044931880505704468) (lf 1400875) (lf 1400875)) (lf 15906726061) (lf 102263910252602) (lf 136347495645236))) (node (node (node (lf 40134926082057) (lf 1053967664244621384) (lf 40134926082057) (lf 40134926082057)) (node (lf 11585104751532957909018) (lf 127555160555568) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 3211543) (lf 112156629106712)) (node (node (lf 97866870849683) (lf 6051162634893771505672) (lf 97866870849683) (lf 97866870849683)) (lf 4899512329) (lf 3391845) (lf 954857684640038952)) (node (node (lf 10805805200) (lf 7231790286609372577804) (lf 10805805200) (lf 10805805200)) (lf 15369789603) (lf 85771235885084) (lf 8412634126500250615852)) (node (node (lf 26941055082509) (lf 127554757672982) (lf 26941055082509) (lf 26941055082509)) (lf 1007715) (lf 954875280517398604) (lf 1035927976699035702)))) (node (node (node (node (lf 1138821) (lf 918836583665827898) (lf 1138821) (lf 1138821)) (node (lf 3154468903) (lf 747685503771656224) (lf 3154468903) (lf 3154468903)) (lf 7986798647) (lf 85766739034136)) (node (node (lf 81000834017446539126980612) (lf 1117009263874277460) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12617973936) (lf 3195179) (lf 1026906483658653724)) (node (node (lf 10256632915856606773254) (lf 127552475807752) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1062962225558880396) (lf 3391859) (lf 136347495497768)) (node (node (lf 125905692565637) (lf 828753600296828940) (lf 125905692565637) (lf 125905692565637)) (lf 9003056068993060733092) (lf 918828891043889196) (lf 102260621656116))) (node (node (node (lf 1409359877) (lf 1053944574500356154) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 828759099465662500) (lf 1466419) (lf 1466419)) (lf 1941693) (lf 954857684640038936)) (node (node (lf 1433745) (lf 1103463281693196296) (lf 1433745) (lf 1433745)) (lf 55530505183301) (lf 3277119) (lf 7527091322972686172188)) (node (node (lf 18143888236557) (lf 828753600028393480) (lf 18143888236557) (lf 18143888236557)) (lf 6107603027) (lf 3473789) (lf 136347495694376)) (node (node (lf 1035923583015338118) (lf 828750302298767380) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 16644907236) (lf 954863185621057590) (lf 1026932871938015284))) (node (node (node (lf 13221798021) (lf 1026937269984591944) (lf 13221798021) (lf 13221798021)) (node (lf 34638307581975) (lf 91264163233830) (lf 34638307581975) (lf 34638307581975)) (lf 3178765) (lf 102259413696536)) (node (node (lf 11879456909) (lf 127554355683364) (lf 11879456909) (lf 11879456909)) (lf 1026937276495052932) (lf 3473749) (lf 954848889352650780)) (node (node (lf 8117414157133615890572) (lf 1044942874816839688) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 14832804045) (lf 102263909990424) (lf 837764095133827116)) (node (node (lf 129204361732267) (lf 84667093172246) (lf 129204361732267) (lf 129204361732267)) (lf 1067481769849749676) (lf 1053944576715079738) (lf 136347495694388))) (node (node (node (lf 79174032212100) (lf 954875277631717452) (lf 79174032212100) (lf 79174032212100)) (node (lf 103366643826842) (lf 909834889216999492) (lf 103366643826842) (lf 103366643826842)) (lf 3326231) (lf 116554273030168)) (node (node (lf 46732801155093) (lf 630578718783406088) (lf 46732801155093) (lf 46732801155093)) (lf 58829979623499) (lf 3539301) (lf 112155286732840)) (node (node (lf 11208532131) (lf 738667307118805004) (lf 11208532131) (lf 11208532131)) (lf 15772442819) (lf 100064618266664) (lf 94564443177004)) (node (node (lf 97318390292621) (lf 12348604438) (lf 97318390292621) (lf 97318390292621)) (lf 811059) (lf 116557561413716) (lf 918834385582129206)))) (node (node (node (node (lf 1204359) (lf 1026922976333332538) (lf 1204359) (lf 1204359)) (node (lf 11879702695) (lf 101165807747104) (lf 11879702695) (lf 11879702695)) (lf 206716307161204) (lf 1026906483658555416)) (node (node (lf 95118293049477) (lf 126450683084890) (lf 95118293049477) (lf 95118293049477)) (lf 4765294659) (lf 3178801) (lf 774704902646890524)) (node (node (lf 18143619751945) (lf 6125039683181291503624) (lf 18143619751945) (lf 18143619751945)) (lf 647243) (lf 3408249) (lf 1035940071326973992)) (node (node (lf 125355399856260) (lf 1044931879968833548) (lf 125355399856260) (lf 125355399856260)) (lf 1612353544697692198) (lf 100064886702132) (lf 1116994970222805044))) (node (node (node (lf 2483134469) (lf 1053944574500405306) (lf 2483134469) (lf 2483134469)) (node (lf 12550856883) (lf 101166076182564) (lf 12550856883) (lf 12550856883)) (lf 3195139) (lf 1116987273641295896)) (node (node (lf 1187857) (lf 134705744773128) (lf 1187857) (lf 1187857)) (lf 97926681079912863791333380) (lf 3178821) (lf 837755297430192156)) (node (node (lf 1279038238836817932) (lf 6494019600652427411464) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 12544308434414017740820) (lf 9059893259) (lf 94562832252972)) (node (node (lf 26940786663461) (lf 6125057704176870785044) (lf 26940786663461) (lf 26940786663461)) (lf 13355992207350703931434) (lf 1026920779659116598) (lf 1026937269984591924))) (node (node (node (lf 188423) (lf 6443188296) (lf 188423) (lf 188423)) (node (lf 12349530290) (lf 7453277332776530870314) (lf 12349530290) (lf 12349530290)) (lf 3326221) (lf 112155286896664)) (node (node (lf 792721505079361672) (lf 127554489901094) (lf 792721505079361672) (lf 792721505079361672)) (lf 56630151028807) (lf 3440987) (lf 85768350154780)) (node (node (lf 4228112411) (lf 5682263784414951669772) (lf 4228112411) (lf 4228112411)) (lf 23623114784) (lf 116557561364504) (lf 918828887084433452)) (node (node (lf 6862972516324592599178) (lf 101166075904022) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 15705358510) (lf 116557561364552) (lf 837769591081353270))) (node (node (node (lf 106507) (lf 1053954470105006156) (lf 106507) (lf 106507)) (node (lf 1548475) (lf 15569829950) (lf 1548475) (lf 1548475)) (lf 3277083) (lf 1117009263874179096)) (node (node (lf 117108525670533) (lf 1044912088490803208) (lf 117108525670533) (lf 117108525670533)) (lf 128656485138570) (lf 3457383) (lf 100060390408232)) (node (node (lf 11476983971) (lf 882782497342144524) (lf 11476983971) (lf 11476983971)) (lf 1603345245797105732) (lf 4832165899) (lf 1053936877919010860)) (node (node (lf 103915460010125) (lf 15569829910) (lf 103915460010125) (lf 103915460010125)) (lf 2007219) (lf 9328918618) (lf 954863182601158710))))) (node (node (node (node (node (lf 155659) (lf 1026920777310224438) (lf 155659) (lf 155659)) (node (lf 8707709976289488486540) (lf 6493992588950267789338) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 958549) (lf 1035953267681312868)) (node (node (lf 1269899) (lf 116554675732564) (lf 1269899) (lf 1269899)) (lf 12684992669) (lf 3178789) (lf 136347495694360)) (node (node (lf 954848892909928580) (lf 6493920521460625080328) (lf 954848892909928580) (lf 954848892909928580)) (lf 121509793849541) (lf 3285391) (lf 102261024309288)) (node (node (lf 1351717) (lf 693631313126834188) (lf 1351717) (lf 1351717)) (lf 130307497681093) (lf 9060483112) (lf 918834384642424884))) (node (node (node (lf 1597579) (lf 8412634134196832010298) (lf 1597579) (lf 1597579)) (node (lf 1450033) (lf 6494001601647080685604) (lf 1450033) (lf 1450033)) (lf 1007707) (lf 4832165912)) (node (node (lf 7527046280383705464964) (lf 1117021358502264922) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 13624713411) (lf 3424565) (lf 819740897712701468)) (node (node (lf 102814874558611) (lf 6125057697579801018376) (lf 102814874558611) (lf 102814874558611)) (lf 647241) (lf 3539321) (lf 1053958868151468072)) (node (node (lf 30239724216359) (lf 720657306387398676) (lf 30239724216359) (lf 30239724216359)) (lf 127558852821158) (lf 9328869428) (lf 125351037042740))) (node (node (node (lf 11074084997) (lf 112156226453576) (lf 11074084997) (lf 11074084997)) (node (lf 837769598262853778) (lf 792724798580326438) (lf 837769598262853778) (lf 837769598262853778)) (lf 3514795) (lf 128649974415384)) (node (node (lf 3288473609) (lf 16443572246) (lf 3288473609) (lf 3288473609)) (lf 125908377247941) (lf 3260743) (lf 954848888547246108)) (node (node (lf 103914654638221) (lf 1044931879700398088) (lf 103914654638221) (lf 103914654638221)) (lf 1098999269653250196) (lf 85770966892568) (lf 1026915279751774252)) (node (node (lf 1333088032240467976) (lf 828753600833699860) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 1062978719843958954) (lf 102263910105146) (lf 125351037190196))) (node (node (node (lf 1122313) (lf 128649974775880) (lf 1122313) (lf 1122313)) (node (lf 16644513974) (lf 101166881488944) (lf 16644513974) (lf 16644513974)) (lf 3326223) (lf 126450682888216)) (node (node (lf 10403094675) (lf 5460866824533992112136) (lf 10403094675) (lf 10403094675)) (lf 4899528773) (lf 3440993) (lf 9150638988642703196188)) (node (node (lf 10625473221738958618640) (lf 6493920523659648335884) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 15504023779) (lf 85771235688476) (lf 1116987273641525292)) (node (node (lf 26941055131685) (lf 127554489204758) (lf 26941055131685) (lf 26941055131685)) (lf 974947) (lf 126452897726536) (lf 100061598515254)))) (node (node (node (node (lf 548883) (lf 1116992771199860790) (lf 548883) (lf 548883)) (node (lf 3288719403) (lf 738678304516898848) (lf 3288719403) (lf 3288719403)) (lf 2007253) (lf 1117019160754192486)) (node (node (lf 42334217805837) (lf 1026937269984690260) (lf 42334217805837) (lf 42334217805837)) (lf 12685090993) (lf 3309863) (lf 774704900767809564)) (node (node (lf 84022336846697872777953286) (lf 1044916486537379848) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 130305886822541) (lf 3457393) (lf 116553870278696)) (node (node (lf 55528894341157) (lf 7453205258689818394636) (lf 55528894341157) (lf 55528894341157)) (lf 130307497435301) (lf 94567328546860) (lf 1035927976698888244))) (node (node (node (lf 7158066364012550996100) (lf 9150539925943575281722) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702701) (lf 1044926384021225508) (lf 11879702701) (lf 11879702701)) (lf 2007261) (lf 94561490010136)) (node (node (lf 81605370723245044590002182) (lf 1117021358502264928) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 42336097181763) (lf 3359035) (lf 1053928081825628188)) (node (node (lf 102264984453258) (lf 738665109840494600) (lf 102264984453258) (lf 102264984453258)) (lf 794701) (lf 3391869) (lf 125351037239336)) (node (node (lf 88859811120685952419553286) (lf 828747003763834900) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 15638249700) (lf 837769595577647158) (lf 954875276826345524))) (node (node (node (lf 13221601413) (lf 1117004865827602504) (lf 13221601413) (lf 13221601413)) (node (lf 11363716796102272647188) (lf 101166210400294) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 3260681) (lf 954863182198259736)) (node (node (lf 401425) (lf 134705744969760) (lf 401425) (lf 401425)) (lf 1026937276964839618) (lf 3375445) (lf 918820092333621276)) (node (node (lf 8117414157133615939732) (lf 127555697967112) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1558312547387064346) (lf 94567328481304) (lf 8633895976193365557292)) (node (node (lf 58827831877675) (lf 127555698065428) (lf 58827831877675) (lf 58827831877675)) (lf 15906676941) (lf 102263910301754) (lf 125351037239348))) (node (node (node (lf 79790579942186610048679940) (lf 1117018059967332424) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11585104749883086422042) (lf 12348604478) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 3227927) (lf 1026932871938015256)) (node (node (lf 1220629) (lf 6124949611188743929864) (lf 1220629) (lf 1220629)) (lf 1663051) (lf 3424613) (lf 94564442800168)) (node (node (lf 2617548835) (lf 666609715362562060) (lf 2617548835) (lf 2617548835)) (lf 15772475619) (lf 94567328481320) (lf 9150503889449974857772)) (node (node (lf 1351106279510458404) (lf 101166881308694) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1007699) (lf 112159514902604) (lf 1053942375476953142)))) (node (node (node (node (lf 1204357) (lf 954865381221662778) (lf 1204357) (lf 1204357)) (node (lf 4228243499) (lf 1044926383752790048) (lf 4228243499) (lf 4228243499)) (lf 2039929) (lf 918820090991050776)) (node (node (lf 95117487743109) (lf 9150611997831264501844) (lf 95117487743109) (lf 95117487743109)) (lf 12617973920) (lf 3309867) (lf 1053928081825529884)) (node (node (lf 18143619768341) (lf 5903651732698609958920) (lf 18143619768341) (lf 18143619768341)) (lf 1062970472097464460) (lf 3473779) (lf 112156226453544)) (node (node (lf 94569074278532) (lf 747674508655378444) (lf 94569074278532) (lf 94569074278532)) (lf 9003074083391570215076) (lf 954857688331354156) (lf 102261024309300))) (node (node (node (lf 2483101701) (lf 1116994970223067194) (lf 2483101701) (lf 2483101701)) (node (lf 3691421747) (lf 792723698531827748) (lf 3691421747) (lf 3691421747)) (lf 1810621) (lf 94564040146968)) (node (node (lf 1433739) (lf 666607519896076296) (lf 1433739) (lf 1433739)) (lf 55531042054213) (lf 3309887) (lf 7822239228152575868956)) (node (node (lf 15944730714125) (lf 7231871349203642138632) (lf 15944730714125) (lf 15944730714125)) (lf 1744981) (lf 3506557) (lf 1117018059967332392)) (node (node (lf 1035927981061849222) (lf 720657308400746516) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1925227) (lf 954863185889493046) (lf 1035940071326974004))) (node (node (node (lf 7231862348606289805445) (lf 1035944469373550664) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 65424633159703) (lf 882796791127900198) (lf 65424633159703) (lf 65424633159703)) (lf 3195149) (lf 102260621656088)) (node (node (lf 10805715081) (lf 134702523793446) (lf 10805715081) (lf 10805715081)) (lf 8412670172895966150788) (lf 3490133) (lf 8412670146501176623132)) (node (node (lf 2214846487) (lf 127552476200968) (lf 2214846487) (lf 2214846487)) (lf 14832803997) (lf 9060286488) (lf 8412553061706957799468)) (node (node (lf 102815948431523) (lf 87965628104726) (lf 102815948431523) (lf 102815948431523)) (lf 1925351) (lf 112159246352456) (lf 1053967664244621364))) (node (node (node (lf 9195012228) (lf 8634031101774372962380) (lf 9195012228) (lf 9195012228)) (node (lf 103366643761306) (lf 127556503666756) (lf 103366643761306) (lf 103366643761306)) (lf 3408153) (lf 116554675683352)) (node (node (lf 46732801187861) (lf 7231754255613330292744) (lf 46732801187861) (lf 46732801187861)) (lf 99740291179273090748661770) (lf 3359079) (lf 6040223784)) (node (node (lf 11476967587) (lf 765688905285681164) (lf 11476967587) (lf 11476967587)) (lf 15772442787) (lf 100059182333963) (lf 1053936877918961708)) (node (node (lf 130304007577771) (lf 4698128406) (lf 130304007577771) (lf 130304007577771)) (lf 679987) (lf 116557293027412) (lf 918834385984782390)))) (node (node (node (node (lf 1335431) (lf 1035930175722291258) (lf 1335431) (lf 1335431)) (node (lf 1450159) (lf 127555698163744) (lf 1450159) (lf 1450159)) (lf 25233924212) (lf 1053928081825431576)) (node (node (lf 112711552835717) (lf 128649974775898) (lf 112711552835717) (lf 112711552835717)) (lf 5033730115) (lf 3211569) (lf 7822194192156302082076)) (node (node (lf 1261025489527668744) (lf 6493974564656153624584) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 647239) (lf 3424633) (lf 1053954470104891432)) (node (node (lf 1026915284114751620) (lf 882806691430170636) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 15638257891) (lf 102263909990452) (lf 112155286896692))) (node (node (node (lf 4630618117) (lf 1116994970223116346) (lf 4630618117) (lf 4630618117)) (node (lf 12282388643) (lf 909828290805055524) (lf 12282388643) (lf 12282388643)) (lf 3252619) (lf 100059182432280)) (node (node (lf 1140957193) (lf 1103463281961631756) (lf 1140957193) (lf 1140957193)) (lf 97926681115943860034904068) (lf 3195205) (lf 837755298638151708)) (node (node (lf 1279039888305586188) (lf 765686708141637640) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 1531287650685190164) (lf 9060024331) (lf 918828887084269612)) (node (node (lf 22542605918217) (lf 6272631656766815633428) (lf 22542605918217) (lf 22542605918217)) (lf 15906726059) (lf 1026920779927552054) (lf 1035944469373550644))) (node (node (node (lf 319495) (lf 125351037190216) (lf 319495) (lf 319495)) (node (lf 101167352135846) (lf 1044931881982099498) (lf 101167352135846) (lf 101167352135846)) (lf 3162383) (lf 116553870278680)) (node (node (lf 1204243) (lf 134705745100848) (lf 1204243) (lf 1204243)) (lf 12027628456416746422278) (lf 3473755) (lf 1026906483659112476)) (node (node (lf 4228112407) (lf 5903624713299868942348) (lf 4228112407) (lf 4228112407)) (lf 1859683) (lf 9328869400) (lf 954857684640268332)) (node (node (lf 8633859947400709554314) (lf 90164651393046) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 3014704) (lf 9328869448) (lf 837769592691966006))) (node (node (node (lf 221195) (lf 1117004865827717196) (lf 221195) (lf 221195)) (node (lf 12685107373) (lf 127556502732868) (lf 12685107373) (lf 12685107373)) (lf 3440925) (lf 6443188248)) (node (node (lf 85771907383428) (lf 666607513118081032) (lf 85771907383428) (lf 85771907383428)) (lf 1679437) (lf 3359083) (lf 1026920777309929512)) (node (node (lf 12013854883) (lf 76970511745036) (lf 12013854883) (lf 12013854883)) (lf 1603345245797105700) (lf 112159246352424) (lf 1116987273641721900)) (node (node (lf 130303739076749) (lf 828750302701420570) (lf 130303739076749) (lf 130303739076749)) (lf 1859763) (lf 125353386082400) (lf 954863183003811894))))))
set_option maxRecDepth 524288 in
private def p17395 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bee06c853495f3087c1194af784d605740924af5853a0b7a579c369078d2bc6182809295df011403b4ae182f606720ffc421076907f60ff81fd08712b661cd83b295a300b41694ac788be119c22484c900e6001416f47c1803e065a170c3550871081614e82e08403081421a82008a770f2c21c453995360e0229bc3cd040d0aa615484008a6b0114549452b850a054224fc0c1007a07b424f4529866a0acc19c452188420eca24fc07d093d146603e87c0835f017c0d74441864211020e8c08103a1144610c8ad88223055c0884505863e2b1a27dc07d15a113be028819680e7016c039406f80b601ba038c05b00e10ef621283bc877710941dd43b9884a0ee21a8c42706a10d36213834c870310141c0412580fe04920d5c05f0355025603e809485c30184170409180fa024217bc08305ed0b7e03082de85cb018417242e380c20b8a0d8c05f036106b602f81ac822b017408a411380ba044a087c05d021d024e03e8092849f1024127424d88120932128c40904a10cfe203833e867b101c19e433b880e0cea125c40904950d4e2138352869f109c1a7426f885209ba136c42904d90ce62038338870710141c1437d880a0df21bfc40506fd13ae29084fa8977148427744898a32122222fc52908bd10ee294843a895b12ec256449b8976126a241c4bb090513a627584e889c313ac27044d789d6135a240c4eb090113fe288850489fb144427e44f18a2213c221ec53b087913de29d84fe899b14ec27b44b989721332008c52b002112fe29584be885714e421545338a6e10aa28bc5350855144e299842a87f3145c1fc443d8a260fe2008c43d002110ee21d801095b710245704aab81122aaa552c08915492a860288aa085f3022c17c40ab810a02aa053c085014d0e4e2068392836701940d942fb81160bea0ddc065037506de03281b6836b01940da41b980ca06e20f1c08903c5077604481dc83bf02240ef4a8981122a2203cc06300f1029604280a48147021405140a9810a02a21c8c40d07210e662068398872b10341ca4397881a0e5a1a3c40f068d108e20584228253021c094412d810e04b24ddc0491529263e1e7843886eb0dd401744e3895212662888498896f031c56d414d88720f3c0cd414b829a10dc0a5447388e604d4099897088e7263c09b89ba8087010c0688a92851b11cc14684e3096d119621b829480eb011c03a41e181120782057c465015d2bb60238a948f831f0404a453189821122220c05b0106110429841af835e02ba575c089043602ea574c0db02d90bf604582fc95cf019410e80ba95b3057403f8ad8800709540014ad981ca095421f4ad586f6066a568c033012914c618e805b054214c2563c05b0a630bac1704463815e118c226807288cf119c0574515868a0d2a088c05b0236044222fc45f015d123e298851507f1114602d81bf006e01ba001c05b08a2138c24781ab001a000c563445180b611442398ad4835f2b440d7450780b6046c08944b58a0e12d2230c011015e118421e4acd81122b32560c177040d132625c84c88f832b6405746d982ee065a23dc26b015e11ec09246af889a11620e8c26b03a119ee0328ac08c8f02040e844b181ce055224bc5310961117626684b908b9116e24b84e308b5187e30f86470f8203cc357461f8c3e03c407a86d88c3f19ec07b861e8837106c297c42b0a3a14c42974ae58952124e288849295830874560451f8a42147a268c53109a12b8e204823904992b8611c824a95bf011c03b448d8a321232226c51908992b6e02f81c115b52b7602e811082cf046c0b3443f80ba10fa257c53b095d2ade204824b156e106a56dc03500dd115e2958456892b14ac24a4ad195a2123256cc45f0a521152220c4c9015e11042334ad788c602ba262c51909892b560378001021d2b4e0238a92893f024411684570a56127a565cacb015d11be28c846e95a314642314acb88ca11c4087443f815e118c21f846f022911ae294846a95870174565450180de02bc561844888fb141c23e448b8a02122a567c52909152b360bb81e2898314a4260447b88f6118629584608257021c0954acb81ca2b260578463087e11bc0884ac7821e01bc562c46b0a0314a422444698a5611a20d0c5310a0106660cc80190341127611680af093a2b0e294845e958305d40d9450f87be1116222850e8a5b006c0168196830314b4215412f810e04ba0bfc17f03021002554c28506b22aa2124c0ef030e092255fc16506b92af604d831a9577104420c4ab9824604ea55bc51d094b14c42524a99849a129e2158a99094d110e221852f0855134e23f84798a42134a223c44708f12ad6028819a9567133c26dc53b09b52ac613a82770486077a557c47f155b14842534aab830a088c0ef4aa982d6026c0a84aa7850a10e2552c22103bd0c461aa83cf058e0c42273c51f0a42139a551c01700560b4203bc06300ed2a8607480fe953f09fc13c4a9d850610e2238c50708e12a6e21584ef15331484299417b82f205ec2004a9788420d2a54ac0d7152501d603180d900e92a4e031807495230d641438438951f0d6421c4a8d884e0bd41a68a8b8856136c29d852c95130efc0f0c22303c12a1e28e84ed8a6213b2542c42b0932144429a4a83884e0bd41a9441f8806107a20ec4030826107220cc40308312a0619683311109) (ReplayFast.packedGroup 6 0x81c104835f044e061c1ef854106fd155605b83dc85e315a40808283016e0bc420c851d09da0f74045808501122bcc1e683c70c1208241af818706fd0bc605b802503660404141826d05e20f74045808501122bcc1e685bf040e0824113818707be04242a0c4bb0a190bce05b8025036609b430785c30b1a0bc60d48a5280f701ec0c385550b5e0404141826d016e02c40428023002a022401281b30af22c4c54982470b3e067411b83d1040e089c17881a916f2174a178c9e3038a24d408c8491094a093a03dc5550a8216bc080828304da02dc058808b010a01ec00a8089004a08241e983cd07a206cc2bc8a930b9217542e882f1031a167a178ca3f145226444ee892d05e60bc40d381a5021a042c05f803308c1133e556824a8203040413685af0b2202dc05880250af208ac0d9823313de291412a8a62820317d40808605066217aa080c26d010a009c00a8101069226a416885670bf2178c2fe85f3066a0acc19c899f099e136c181834c8acf04041a489a9085217742f6832b0ace17ba2f6c5df0acf0cd42b345dd8bba0cac2f64567880e021404389a70a66058426b814b01de0cea080c349020215b41988566820309b40588023002a05b40808b71024617f419885de87f306a41fc497d86060c044be49a986b2022c0428027002a26a416a83129353022c04283cf062d269e5a6835c934b135c19c4999810a008c00a8087020a054a497c359062d17d621485cb8806171e22185c18a3a107a2d5c3e9030b10640c2851c8b4b10a4299459d936a26bc09a89688b332d9412645978826163e21485488b0b0214044820704020f445bb458389e212a22b9c237049915ae0c48237156d04f609e842a84db09b41334569882610442e04551894e2b6a2a6c4a515b51526201841a84db02dc058808b010a0054044802508162a4c0d9826d050a281c14985490a9a167c2b98551032e163c2b4818b0b562bcc2d681cf0ad610e41ac85a30b4e0bd44cc81ed14b915ae2d483cf065e168a2b4c0890ad115461498285011215ac5a2454d850a281c1498085010e15341ab815301de15422b5c015004a2e042b2c3d10339154611b8409049a12b455685510ac915a6502856904d628ac49781c1146d15a651889d904aa28922b2c4090b9a10a4289454d810a008c00a8089004a021c08281530866081c0cb854d0b0a17d42af859901ea06244d489bd04aa270a2a6c2370a9a15542e5855d81ea09342a9cb051201153611b85530a99153e07a89008a9b2b8c125855d01ea15340c4854e8abb160c0c485968aa710242568551884e10aa2a4c5af0aa6167420482390a920934256842908551526042808701de03d40a983570b6d09b61a4844704da16bc2ce85b70472093425584d706760cd42dc4447888e15242a880f70ab9152607980f10b49111e2a4856301ea15a2136c26d0046005407f80b7004a06cc058856902da157422381650bf109b613685650ac608ec12684ab09ae0cec19a856a888f26cc4d38255136d09b6136859f0af208dc12684ab088e171a480c3350675171e2aa85cf02ca047c03685c684db008c00a80ff016e00940d980b115260214043826d02da26944d681231202046c4d549ad8b0a17f42ef816500da240a4d2c9a512b604d44d3426d8476021c2a8855f049a048c25189a5135a12bc12a826c970b0cec5c1c24d160b12b426c4a07810a008c00a8087160a052a502c0850112021c4c18a0503d2281a5c0c285010a0224043820104120a4c219815096ff0054012819696fb129c125439f873e10025bdcb130411143e287851696f30d9c2004b77802a00940ce4b25964a0eea5bac42908852dce1b1837e96cb12b45b24b71810a021c4ff8985027226ba5b7c23915312db605b80b104652dae2228516965b2cb42894b3b96760ce25b4c42708852d9e20184190a3a13b422183ed06fd2d96293841896c708840be81b496c3087421d4b5f809e029a0c2c4090885060e0c1818508012c36272835c887705d40da405f80be05bc21d4ad581b602ea25ec4bd08aa0c1458682bd03ca2b525aec17703b929ae1498a6a96b70cd41a74b59950e10625abc303060225b25aac40316a714bc20e4b1d963a0eea5a8c3df088a148a298c53105bd2d3e0288104969b13a42994ac980ba2b225a5c055005d2d261b88400968f03540534b4584062d0e103814903f92d0611e827282130d841bf41038212005c0814b3f880a14ca09ec4830279140e25d8502967b093c1fa838085b3102428b42cf859e006c16c4b3b89ae14ca59cc4d109da0df41f98338966f0b1c1a34b358a2e13fc1de4b33858e0e5a240c4810a652cc61b6802e965f135c292841889bb0cd426e8b2d88f20cea593cb2704992cae07e834696530db41b5802e964f0fac20c4b2589fe145a591c42b07ca1062590c23904dd2c7e0bb81de963b147c2814b1b86c60ef258cc08501a602ea554c247002e065a27ec35915520a1405d808502a10fe61ce84fd07f12c5e02780a4962b01440ce4b13881a0672298c53100e12c4606c804915252c3e0af8255021d2c36061803f060a0252579c3c915e513be0bd84ee86eb0ddc1ba4b0b86f21002584c357087111ee040821708f52c1e15482d0960b04141ab8150960712340d5448b82de114424581aa9603036403c4aff851e10e257ec3cb078d)) (q (ReplayFast.packedGroup 6 0xd5c1a340f985da29fa049c1470871004605181a700ca085450e8a15092a286c00882a5012607e450781bf0afe0cac2c34093854a07ec4668aff061a12da008c9d701c2019450a80ef0a9600d402c80210026263403e80bf051a11b422c80910126079417f8169141e11440b7844b002211a415780f914460cdc168446d93ae03840328a1501de152c237846c896f0bb4511428d93ae03840328a1501de152c00e81310aae04b41348a2102be086412a828d161d12560d3821513ae03840328a1501de028c2a584b7089211ac236cb0f14410c961a082d0842b028c0d3811d13a107d628a861d037e28e20b4c0130f81028e0318913034e253447f892302ae038408b8add08de1214066833102d204c409c88f9019a018c489815701c2045c56e847100ca24e405980590026028c0f28215127e07d41988327128a151410880ae842b0334031891302ae038408b8add08de1214236849500ca24e400e8081042a05cc5648647064a09a40b4812d0266246247fc06312260384031891312a2057c032893905262514108825511d2033c193843f0a2201f448c814311f123a6059816c916f0d2c45ac355068d22ce031892105ce248a303c4bd12ad1806173894a812b07b404a45ff86ce0e422fbc523083d16f62de8afe8be705bc0d545f1850204a22f7c4ad04a116262c18382891706fc24545618a2a031c0328a2d132e00dc0f684fb0d5e01ba28ac22703821872001c15f00050b76108816f03da146404a82dd08b212340d642e58042004c207840d05a90a9605c80b30465095e010801305aa0f3c16841a780d2069c28a8331034e0a9412b806906960d0c19685f105ca0ed212bc25700d2018c28a84bd85ce2552152c2a500d20d2a152c2a3034e0a941988069097a018c1da8956897b018c4ab8343065a17c4172c3cf003a004c00f85db032e12f407f42a58b12069e0d38063121a0a8e1988256834f0bac0d342578ac201b42c341a780d20cc403189090c06069c18f82a3054a2b642a282570c010a9603180cd019e240c14989068547018c47f815f1215095e03182a3116e019448288ff116622d402c8257046a0e7a151c06300ca241410c890a84af2b5c26282e5001e0a94151843f04ae106421e851a898f131c262847115ae001c56e41c78952124c0e345e786ce0e4a2f2c9af1275176e1da83b306ce0e5a2dec0b901660ed41e88232893f084424f45b58432000a2c4c0690a29160625282508af70e342f945578aae280409b898c8aaf04e409989868a97275c08c89b88a870d5459b44bd87a6028418d446182b62b0a194c51d094a092a171c2e311d604dc48b42e3827204cc47442bb831e0e0a158ca2b1299069e031890e834b018c48a410b80c62492034c06913a2155a034c54b084217bc1a4854b0842018c0108013136e181c03482d5021617842fb82b10bfd042e01080130c0e0b54210810b0af6018c2c082b10b11042e30381a70736042c19885b08217008400982d500c601640d2891112962534085831f053a0b9c17185430bb6179426182bb0021069e010801305aa018c0d385bd065206a44a5894d05ce179a194c0630b620ac615b894a834f16d42c040698a9626dc30384210042004c16a8a2b0bc2176c2f285b10a86032405c80b300b2004c00f857b0352069c0d28069038206fc19489f3056211844fa89ef13ba0b8c11984c103f212f44bd4461821a042c23049f393e62ce408d8b0c94570bac1768a728c0f181c4e1c9c30b0d26de2a58421136e019400e801313c6046408289c6938b112426082de936f019403189348a9715c42a5457587a22a722b8c2650845152e031801d00262714211854b05d626dc2b88349020a15d42c049b78a960bac031891505ce2554032893b0042004c00f89b70c12067416a8931068a06f44878947022e0a4c49249b780c6152c03282eb136e24ea2a5c06312ae01940368a5b0a9627f24e2c9c50b6128961e88438938b019400e80130692176c2d0810501ea27242d0857b0026007c0d485e70c1217940ce818d1389281607a833e93a30cc42b049c3866215ea303c3a90c0e26de19889b68c3b01940318939145a070c5234607875218722dec5bd0352181a4dec1090bf7160c12545b58bf606a42da49b78b7606a430049b587920bea4d9c0b3050a05b24d7c1bd128d15d607a890e8a9709942ba854b08420074009811904aa0d2408289d0935b09f414c49ab960a2b8a4c8c0650f7b08f413146d7838206fc51a461d8b6206a42f3460f8382152a304c0650c0b0d9c1d345f38026007c0ce45ef80ca09822f6c43116f517ae22784c705d60b7c00280708bc7012403b45dd86160a9c17c45d382fe06ca2e8c281151d0aae1558400836308540d8411582be04522e1c2cd00a20e5a26fc4ff09bd16be27b84a28b3f09f45a045918b22167c30e80f50dad167e07880f70cf1164632286ad01e61ef22c6c065036a009405d458b84fa10e226ac2b709aa0cf41f983f70702160c12644d589aa136427884ad167915e61b1837c87d30fa41f58b848ad3063412784a9095613c426b837f07e60cea2b3c28707a602841034551809e02aa179c4090aa10bc605b808b01120bcc13682f10a830ebc21142f1816e022c04482f1075a0bce57983dc85e30404141808b010a022417982f10aaa2bcc1e683c70b16) (ReplayFast.packedGroup 6 0x504459c277011222ca45dc409153122e62138425114d202621384251011149e2938b228bd70a042f5421b8436077a459cab1044609da2f5c23d0bd6098a0b4c27302d210023e0c425100a1fdc0c084db1505180e20686028f37221419688688f1f0cc442346cb82d60a62356c1890495053609081cd0299120e40682370906092a348c40d079e1742347c17b032d191e0c7832386462d9a30ec189093d061620981848af7109c2bd460f8a3e107a301c24306da1002241c1890e650c4618883e507e2166209dc165027511fe204847f09062ab421583f1049917a60c785e88bff063c0c686ee8bdf099c14b45ed831e063437845eb80be09ca188c403062117a62898aad0976093c2d083808b7b014c16945bb83121cba191c3eb0645168615680ef068d166e5ac85788b2b15e44d284f28b0f0d6455e457f81ea0cea2bdc3350a29158615c8b388ab700a40ef4557831e11b219fcb83067d152e0e6859e84b708f42cf826500be096a28dc4cd0a3510f611b84150879151e208878e8a8b0e641c982cb166114f62c182508a2b101c59d44fb81ea1852273c18f06530ca420e44bd880a106a25bc04d015512860c7849f846e092a24ec5ef085512560c78250891312b4127448784fa11f611e827483a303dc0e843e9809a02920e8c3e903a111ee11e8b4888db10941b1846b95360dfa194c237065111a620485c688a30d541648b2a88830a0c16d43e3880610143ec43e1800617a21dec5db07310dce0908b2086a700ac00d8104864f10a4192c40916dd085626b84f2829b05341f083e3077a137c1a9414d8302085426d814c83a3106428e84a509a20742191c329083d0c4622185130a3a2ab4593430b875217fa184c36302190c1e556825085cb00bc122840085c7006c0ce42dd8462082a16dc40b08710abe273841e854b0b2c151c195072d0a3607b842b042a12b41fa824c84af100c20387c2845b03d407b861a842b109459a41f5800616820f9c33f160a09420e8c33b07ee093209ec40701ee04f20d8c429084a1e6a0aec15d08f506be21685ec835b03242f541a78192110200fc3cd003d025601e8094834b103c200419b81862bc20c8c21703a101ae02a806a82e702fc27d416f84fa09d20b4c3c3155505361f983528287088c05d412582ea06ca086c18d06fd042e10e81b881f300a400b819c81c70da41e4839281c305cc0d840cf80a2041a053c2eb01f101be3d3885501ee1b2a035c1f3071a05dc0cd406586e600ba02fc17d1549016606b80788083010402c869b031a1a8a02cc18903161ab2020c68f0d2a063c348401f83b2080a008c17f043a06d2001c00305d60042009c35902a900460318013117222ec00881a5066210842e386028027000c17581a70006004400f8013022e03bc059804106960d1c1ab816d1165004e00f80110006069c00980410695004e07780b300c60074009834706ae0d540b6854702520294171404180c6108425e403b866a0ce200fc1a7003e045c4e8401f80060c7c17582e5034e004407780630076007c08588eb084201ac2de834b123e033c020854300060bac00881ff021501060318065123a0844059802100260b4c053837b071a079448d804102de06f40c88489094208b200fc2e50166018c010801302da26cc00f82d105a60d0421c838b07a2029c47e401f85260b9403280630026007c1ac8439061e0c241e783d311de23f447988f511f6053421083ab019e08440af8255010623b41cd81bd035d00ee00181a701c2004401d806f021a0d0417280210026007c02f89b3052610e44e8812505a60bfc1e9814d03fe030c175806500c6016449d894701c624c2092c0c305d60194031805907160e3c49d8959128e24c418180e280bf0d0417580210026042c210814305a60e2c02f812482870c440b4410d80060044037834105d60b940868143058e10e44d9810b084205a617583b50215050e0868021034e000c008806f068200ec17280e100260b4c02f8438824b004c01082d3011a0b94031810b071a16f448d820b123e07b42cd832b0b29017e1bd807d05d60b94032806313662474085838d15fe246c48f816f042206f40f68191090e2b3c02f82db035904360108013061226d416940e382de08440de809505ba11640868b0280df023417582e50042004c168825701c60c1c1a5842100de042a071c02100260b4405980e306b20d2c0b684210215038e010801305a2095c18b40a3881a2a72037c9b308710046151806506620044031891100ca24d412a894880d70084009830d064900d60708adc8007000c4fa8065149e0cc45378255002309842dd400382d2069c05180110526000c2bd81f5006a046403589f113be27dc092897f11d201bc0a180e313a90496032811913ca02cc24f813102d901be03289e504220164474814300de275423e807f02ba0c9c057406f80ca279410880b900b2007c098814313aa01fc0ae8af7024a27ac13485dd03ba27ec0f2831d093900d605181a700220a4c0b480030af607d401a80c900de112423582150c1e27c40708b0f14d50856001857b052600d40328a4700ca2794064853d00b207d4037844914aa084c0af845f06460c742ad856106162962001c29313fa04644fe806514b629b453e8211019207040014169814603e400881a701de02cc54b816d028f))) (q (q (ReplayFast.packedGroup 6 0x90e1a88180842b088c13940b986e202e412188a9084a085445587cf030a17ac405424384860dc405c87d70b2a085445885eb030a204a121c2430fea08f42018425042a0a0443f85ee848702e41b88215099e0d5c207860b0c1a0a0421c816911160f54121834686e308543fa823d0a4e0dc43e988af0efa139c4064371897a1684267835706c6149c3fa823d046a13dc3a5841306e113de0c784f6897b1fd429385a1047a1e2c20984bc8b43085429387f50faa133c1ab877f046a1682293c7f50bd21e443c1823d046a101429384ad0496063c3bb874e8f071e442f482150f06133c1ab88b909751e462f487f5042a1f6c11e8791080a09d45a9488b847a23322f4c5e909b7109426d45e98bd2133c3fa823511160854198876691170d5c2d045e9842a1d24236c42508d916861b18425080a17a21b8c59b0b421662032c40106e2019225ec4250979221616083468e9f06143a7487f82c2269a27bc4f706fd1fd614084cf081e05a225dc405031e144c25d8aad04a2092c07783f50fea0d1a2fbc22b0395133e2fb80b9099e1de62ca85ca8bef133c10a80b9112e02e410a87d911621094203853309ae229426ac54f0d15117622e8332899f133c26a877709b51356267840509aa101447a44cf899e101410a88b90bee1d243bc851308f2153c31e45f7899e17dc19a821511720a044598121069e138459f45f7842a229c45c846c89ef13c42fb446d880a110c0c0846d0a1613dc1ef855783ce14a2267c4cf1116136e20285c689ab063c20d445188a2107a267c405042a1dcc44c85570f8511465438b7284b71b2c05d42158bd6085422880b91016096c1a4888e84b7085422880b90ef622a421284070a262ab43e785bb093d08562288405042a1df43e9818f04b6203411b889f16f908561408451116604841a484cf0e8a1dd431c87630ee203d415b83350429133e26a8425080a060428984db069e0fdc19a87bb031e133a26ac7c50cfe217426a8886829f04840a747f5855a0e02294c363077513760c6887e88a302e414085eb116604841a4845109ba0cc4332885f0fd614a442a44dd86621fd431887610ebe03d426e8b5a8feb063c20487f5084e14cc28984e1069e0fdc26747f58cc21f9c4318851046e10942d5445188a20cc43d3445186621142312c18b0c49114620282750f462a2c5ad87f484871144160824290ff127c2c18b728eef109c212877690fb063c2fdc5fb16e521e62898aad0976211612583f506fd16562138425114515e615b83350b29137e1b2841503520e721dcc4df0771085619e82150af11fd61a487a089ab03d40c784d48fe703d41f747cd857215ea3e4c4050aad1f0615c803b042a0e0a348c2b90b2907ce07a81f28ce308942e94529846e157219cc0f5067d05361c88055032d02e634880b9029a1f2c19c87ba890708ac1ef435189b60d3a0a6c14d0ce215c424180b9050214a4459812108120d443e084270302136c5ad832b10b11f06195886286a3102421281810856136c256835106561f9c3b0861d0e2114a605c814d0d2219c42b88483050222cc09085290f1f109c212887c8a5310240c0842b09b612b43e085288ce3053424180b90d220ea414088b302420f741118273046a0cbc2048671084a14cc270878f0f830cc45ad88448ce321f443b855d0ce114a63b587f5093e062438b435185ea0d42241c0b905021a442f588b30242227c204842b0a2614cc256847909c2120c3e08237049623a429487c88907120c3be47c18ffe1f0419a88048f9322ec07a867e8b5703d445d452f81ea0942294c33515060cec07a866c88d3109422143ef846e22ea19cc7b30f4a1f143e982b3066a0bd401d8ab3069905363488339017205341f784690f720cac3d6446986721a4405c814d07de09d412b846906562d4c3c2446996a61e1a1f7c7b30f4a1e2c3ea87bb0a521f1219cc14d0d2214bc234833910fe0fbc19a84090af60acc546887287df2a04427433988121f243e683ef0a3a107420488090fce14cc15984d70b560ce23e6c7c9066a109c204857b030a0acc54687ee8f931f2443e87f5084a06123e4c427030a1e6e19887e28a530acc209852888d31e6c44f84688a5f02e429787c910b60cac43c47c991161f240c2832b0fc91f260c287f28a5f222c204889516a61ffa294cb2f007511a6204853309ae06143fb87e90a5220120a6c691029a02e413a8257047a0a0423e81210c061f243e6852f08d11f2613a8a8b16b5180e3d787a106561eea234cabb11fa1f220a6c69108d202e40a688b908120a0423e81210a6613843018b5b10ff21fc19588648c07221430188a1150622ba0a6c8b90502223444c887905ea11f40a68b4091f3006401682d088d31a4423484090b820fbe2688443084e0fbc21288f90671227e2138425113d11a605c888b08d123f62068b788837149c256824b07e20fac20d48f990fa0acc43148f584ea171a477cb1d0831222e2138425111523ae11581ee91d31c940c487708c07228419a8894817302e430147cb865e0cc43cf460386920d5c2f588cd068d0e2e1b283ba84eb109c21287ca81730b3416283570502180c05c8127010e09d205cc40d08720e2c05c427584ea09dc04482428c13021c0448276817302e430483dc824f0a04121802f024e09d2121c243048a00ba466c2810bde) (ReplayFast.packedGroup 6 0xda41cb40df844a0e8c2c6407f879a082a00ec8bf005625bc03f895d01d60074190897107820bf200ec01d0376257a00ec96f0d36007402c88e712b6083402e80c901be2b1c0adc15f12d500760ad8963003a008c0dd895f00b21e4447381c112cd06ee064896f12b6005c088807711cd056e0ad807f12ba03ac1d0415b863a08744b380c712b625ac0af822112ca020445940df80560204041896512e20f1417e407f81be256c03f896f041a0074011821f019202ec03180db11ce257c08d831f08c1037e4ad815b12c6037c12a896a81bf25bc18f8967018e037a0adc121129a00a411280ed0375037e4ad807f02b6037c106843e9167083406f8029087e094c0db40ed848203b21e0c3c108010e8645f8401074225ca106c521041a0c76014831c874b0e94200452192c6141e10c896a8a0b087c05d44b5929a2d8a002c15f023600142838475819201c603882eb12dd00160af8005000200dc087896108ea2d84264839b0a0a25ba18ac96b02b20a4c4af42df873614844b9428b873602bc4b1821d021608cc14188b307a20eb41328968815f2c04473831f019201844b5821912b6057c12a89690526257c08d828b096612d42378957015d033618a82de81930324066895892f30b9c57a49758306078a063c0cb018e25664af805911cd0c764a681b485ef13fc0408964853f0c7414f82f692af001c0874507958a141a4aac31f12dd254608d895a929b0e8c4b9406380c6036405d483582b2084c22f42178102085c56b420f85522d2a0bec20d041e08444b2817d12c51d0617385e312d91a7e06b88e70d36070c01b8073819201ca34dc2eb05ce239c4dd896c8b3b109441a4133826616720b3c0c502cd18d631a81eb03ce25e231ac97503d2276a308c6110c6a1a7c07a869a8c6b03c407987408c2318d430880f70c5d20d621384291069252e182830112e10b5e02a82d6820f014c08348b396c62d84104400f95920c5400782de8bab05340cc45ad939a243c0e089c88b4f09f445945a3885210942ea456381ee22ea18cc3cf06310cee19a80f3067511ce2d385630b4616b417a808b010a021c239894b140604e44c4494b81160214043847313611736078831086330d5416383188abb17342e482f50ba90ee611c855c869b0bd41dc834c929307ac0f489c0927b09f413c492b87a62a42479c287140d23c60448087047a2a7a476c8f1125623b40f388f2925707a40f5892a92530224043827784fa09da478c8f1125207b449e4545879e15120e3c1c7049d251e016802b048d25161e7839084b70a1c12d493f8112022c57942a387a20b3415140a584120354052492f884a1522472c8e51179193e343863f865e19ca309c63f0c9e03dc30948e585d623920d7c3fd086200940448015010a09e40d781008bff1be43e7818b0e8916ee2ff85bb0ef524961fa824a84b7222c12d443d83b2167a1b0c361087900d60af8034862f03242984027804e0c5a491c6db01ea1ac218bc42f081a103c216801501160c5c16b48ef86aa0b6a3c1c36511dd17ae57285ea899b09f43c1427184e205a21cec237082a06a4356839d0947133425147838fae1e0a1bfc22706fd2486207891f850e2c2248ec18b16e5246e00c8ad0923306341914917884e144a48ac3d107250c3e2068093061e0f445af45e5922a17944984915922a07040df8a3a922b28bc0e18a48922705d458a490d886610dc10347db83b209dc09bc7db04e504ce4868137026524461e78398921b04e409940bf817e01ca485c22303c5241e20384428267262c0998984826f04dc4ff49038e6e1bec0c786f08f1b06240c587d88e771cec3c681890e991cee0c6818b0e7505fe0bf81b491ff060c0ee417d82fa0e8c0da48e9882e0ed2466caeb0b3e099a45cc11712d114a61b383a9072513fe0be822103650bee0228104854f0a9c17d41b9844a06e2235c40516ce0f9c1f2846a85b70f2c16d437f86c613c427f852906fd22c602a874a8293076c0e980b881270524049446380b6118a2b7c089010a08042b742a186420a8416f48ab831a26f2453c0f70ae522961ab8aa68a5314a40c381cd0405178600185e0835b0c7c0d642a587a60a92060c3cf1665007e13f801e812b030404a474f87a21d3a1f1c40907c5228e20289a6898f0174565431580ba131a189c31508660c4a298c2ed007201c2088c11b035a0bac2388111001e0004298488b846208bc05d487f81ee2b8a406cab9155e2b8a3fac223042a09dc3edc0eb02511666078859889a70cd4079833b09a62ae23ebc2950f23087c56a478384fa0a5a3bec20b041208bc0f142dd81320b7218cc08501160c623bac39907260dac168474f86da064c1c945af848204ba0f7c1cf03dd0eee2d783ba84f3021c04482788e97022c3a5419b80aa0e4201fc03f033505361ff817902991d2e153802e8daf1c940d4889084af102412b460b8b261002273c4e7125a1b5c51445eb831207122f4c18915b5168601d87748b2708fc2d044e78b26139a2d0c241005d165611281b48b27070c0de89348a4f090420044f7814224ba273ca450dae250a267c053020912f6074840087ab08e411b87de86e30cc41978846804312f40ec8369079a0f1c1b8808b05f200841ea44bd881a0f3454843d587b202ea1b8c287013208c410343518b12092a140c0030b25)) (q (ReplayFast.packedGroup 6 0xee43d34281866a024429984d70afe1992106c3cd153907d6320818f0cc90646200800306e90246213819110ca2174048827d07ca0d3c20c82270a4a0a6427481eb82c20d720c8c003084e1094431809112520fb426683d704ca1e8c43081b90e221f9c0d488dd073a0ebc3b08021804212020b8c3cb0b1502462148427103100f601e81eb02e2024422d819080d3083447b400380d2270c1f0834b000616ac2d8841d0a3a12942d782810c3a07d22d7c0030b5e0a0c2f0832f05c2175a2d7c5e100060f4c19785d68b57000c4c885f50b890abe157835c8afb10341e484388af70f444904577868a133a29fc27d0c12083a24dc3ff074f19c41d3436d878e088c47f40a7814e181a1a6c36d02ea0e4a09cc5bb0bfd03364d18139143d003e24d81ee8017003c00580cc816701cc059812e840b25f410283051301041e1b2834c819f033c08383968a7b10443c14537809a067213dc27f03b214da059c0b304f5050e044814285c3103c170453184fa09ca179c18f05e514864a48000844306341104519855a15ea288c3b301c5134e0b284d28a0f109c21487948a0310a417944ff84aa1c9227bc4270b95131e4d58900896b12d449180f301e21f0a25ac67d0c4203dc32440af81e202bc1fb88ba894f08e42d5448b831a17ea192c0f7064911361fe897481d703ac09642f785ee113206fc24101bd120613f87da82cf0a14365415782ae059a16ec28505b911d618f897888c30d5444240bf806602fa013c085004d097e120825e88bf0a0c3be441b8812106a1e2c223078a2c7a227c4110a91113605c844187a6174221fc40311e910ee3e983310f55049630285e7044a04920f8c49903e1058e0b185188487048c121434f96a210620a7c33512020d3c077814e815f101c05743f5881a28921d0c3a90ae10e560478a8503e10e06202840710a907060e0863512ed04160298345154604121a9c239049d0d4629e81088643063429e810c863b284c4f1811b12690c562038b2c85ef0f2c2e842df835229120ddc3c9037509560c6840910f109260c784ed094a2112088c31f0221088611c8350842f0e8c0dc420f8fae0a5a106c30312a508164be89f88387014c1a982d48383023431a89d903da27a20d9c0d3015106ae145831f1389069e0e7838a82fb0f34220415b89022ae208ac3c70bba082206dc18d01b60942087cb29072903861e681d904fe082206fc59f16c6098a06ec2c91169036e2c18380819329c4530826b1415031e1f285ca80bf017c13140b38be209ca057c0f3165902b6015801b01fd020e07980f50d5502063bf832f0edd0016002899d1326079c4cd4073847a16ba038c3f506be0b1c0608249116901ae1e88396803b129c30e400d87960f4c05c400987a613da003c285053100160028a5f03d628ea002c1ed03d228ca000c0010a42001c4af8001015a05f4473896b0426259c002800c800f000405780db12ce084c4b5400192aa256c05780bd02fa239c02d896b02be00244b380db12be046c003896304aa122c4b9800112c1001e0048967000e25ac006c17d11ce19ec4b08037015e256c06d895f0236057c05e805b09fe259410b844d08e90026003817d11ce00240e181c1018e25840ba8962801302bc05e817d11ce016c4ad896b02be002456b848d08de00744b182550192003408a401d800e05f4473801d006e25840ba80af016a06ca00ec00712b625ac0af817d11ce016c05780bd0012117c22480b50a0225444af812500e22582004c00712d6256c05780b5016600740408083001225944b8806b12c205dc458896d018e01cc2248acf019204944b140c984aa06aa063c0af016a05f447381c10366258a039c17d00e6239a035c00712b625ac0be88e7038601ac4b182550aed01ae17b800792d6001c035896280e3031c057406b80d6020425a896480d7256c0af80af017a02d40be88e700b6117c56b8449098a01ac038896712da01cc0e18961087625bc1cd820480e3256c0af817d11ce016c05780bd08be112405980b1003a22fc035896701ba25a412c807112c2031e34f896e80e305d4107406b815e05f410688e6800f094c4ad896b02be02bc05e817d11ce016c06385b5091607044b0897312ce0006003845f098e11240008070800f02bc4ad80bd02fa239c040800712ca043c035847112da113c29840c782fa239c057895b0236257c0d1896b017a0074288826312ba08f40b5812c80e700e41768072815f25bc05780df12c608440be88e70382031c175831f0192259404482230176256c0ad853f01c10326064896a81c3016c56340c981be258c040831f02fa239c17580af04220704063805b158e057c4ad40af92ce25bc11080af12e203244b2808915ce258c4ad817d11ce056c28381a6819325bc11080df12c603244ad40df81be25ca057c08b15ce258c057896e81930c7c0be88e70192016c4b4896b062a095410b848d01c10a2e1758072844325cc145896e82fb25cc4b78b0112ce05f4064805912be256c0ab805d063e088445c85e315be25b44b082e7063a2b5c26282df04090c76040857d12ca06f44b182fd87462d8a110c05912be256c0648b0112ce05f418f815704421d0400742219602259c0be895b063e01644af81570192002c3a080cc840b0c7c1738204841b036c4af800584a6256c002896a8377) (q (ReplayFast.packedGroup 6 0x198c12146a987a2082a236c3530531117e3c3832f0f1507761e4840d0b16077210ec4290d7d045613f81d9022907761e481bb06d223e455183d90d52077423641e388be08740f1458d96c609ca10dc21b04e515be04480b1016e16345498085000a17942b74753927e143a17ac68305ea19ca38bc72b065e1c5a3a5c6990e42023c37846eb8dd60cbc377451b82f62c2a287c3d901750d3641d834d107907e602681f887f3224c1978876847708ec1fc441d8806143a1f0c81310020f843fd434d883a146c26f41b7879206dc10b834c8e8328444f0811b12611c6621384290ea51c4e1118b5c8e23109c214865686770cb419d4539880a14e2154c91b05520de2354c01b00320f640ee865d85f20f1a145c6a90cb900de01b828a86df14844df420580761daa034c36f00d2046410241c18382046447646019132180441740a5814a080a386ca8103e91b2e2138429106d1b26213842910651766100820b079a25d20a1c08b010a050c2ec46ab859e1a421b7c94b16ae274a16ac36f034900ae01582d48cc70cc419687188cbb197419786628d530cc4196866c85d70bac49a469f85620032169c05505a51a6e53b8305134511b60dd846d15e50bae1758a4e8d23029c006467b859e0ac2338c2eb147919961c682b085d3299c53282e91285145628a893705ce24e228ac2ed05d6295a158c51505610b861e782e08c93253c1758a7888470ea42114601839e1dca28aca2b0c010fce10f83dc86fb101c28b84f1056e0df41f985148a8b1514192433d87e60cf231ac089010a082230ac1870651176e1e785db1221127e0c6849e8bef01b42fb460b884a181e20185128bff10945aa45f581fa03ec2a24469884a172a19dc3311101070e19d81c30d5104462048468818b0314088439d873a16be1b585ae8be310245ba45e1884a2c922eec26504b9175e1d4812483570bac0d540cb819620d2187c0d3061d174653b82e714f1171e2ce85ca83f307e45a345c588261044408449b87fa126a2a3c4130a8d170605a816c8b77099c29f45b587a60b822d8c429084a1d622d7c2c3128916b617c8af2836b2d8c0da410f81f603f40874587858e25122b4c25b06b514de1c48400843b02d458b41b5836a08741014509881a0da429344fb859a0c920a6c3ff02990e0656f85e3073105360a6839286c303dc18a42db88520b6a02fc23d00be167a192c40f0aa50c061018537040d0bce1ed80ba85b710944204281850e02841ac815084ef09f4138859e82b7103c452401386aa2a72006c00d0692004a0a1c14306060c044cf414394ea0c144d0406980d20c0418288fa820f04bc0a9406f850e16d2006c01302b624a42668265001a21543d0870f0fca063411b89bd09ba215c1eb8858801b056c0098929099a09941c0800d00de041c0e1809102860fdc596406f81221e9c03783ef0fd5070e19d84fa8287024445d410781221e94354864102ca228a006c15b125200341eb83db04b602e2006c15b1252004c266800d081609f40838169046a0e040a18149038602e41ec80bb02ce089c1328091065e0f7c423884b0fc6142419a836083871c4c33180f50ad105263d2832f0f3d050e3d3828110bd041e009815b125213341d782650372003413e825b09a602d40a483d9053201e413b81430282041c17980f50b5a0b6c38641079092217c435886d066a041a0a1c1430f4d004e048824310de16c43d6400d84fa0bdc00683fd0a62000c0b5809b0b0e070c0094245825209140b442f385e619720a1c3250f3d000e00181428a7f000c29f44cd80061332087c003021d019600180648b27000c45845058006141212dc00304b5154e001860a8a8b000c59442e580060b9227ec0031199134e001888a8913000c3c841278006049a236c0030e950ee60018592873b000c2a2437580062b521a9c00316310d4600184fc8177000c05d402f800600ba19dc0f701e61902192c7a308b610ea16dc32f05b50bce334845b0cc10b6e433845b10b9093e1e98a9c848702442e541f5909e0cbc434415b873a0e042d781f5102e215432f87a110a202440ad82f30ebd056e205809112561b1c42980f102ca056a107c28506b20b6a0fac32506a20dd40fa87a30ec2198411c80f5031e093c25484f102122184388830907ae218a0fac39d064a0d441ba83350486083c0fa85c109a60cec07987a50ec6136411c818f0911083e00182851352083a0fac6310c8218540fa80f70aa60d4a121c33507020e742d7832506a20dd4121826501220a141ac82db077214cc21584d7095a11b42a784a10c6111b639e846d08750ee63c283b90c950d4640e87510f2619543e4882101ea063c1a883d7103d0c962d7840b073a0e04048892b0b760c9419a840b12561712121c2430b8117162e083810485170604886a90c2a03d418a4243866a024412145bb881624ac04888190d7a0cd43c980f716590c963d183250d91003e0078b728b63095438a45af8b5e215442d87a112321c3a2d7c3810b5e0e042d880910a66135c3d683350afe19aa2dac3d3014208221bfc44506fe0f7a2d7c5af10c916c61c085af8122171a007c00f09e916ae56682068ac3000c107445b866a1a421f0c5610b810e761ce88490e1a024412a879e873b0e7442a870f012209543d0439d873a0cbc42e439d8f9a20741bac85f0cca) (ReplayFast.packedGroup 6 0x1ddc2e541d78c8e02cc20783cb06aa162c38c85ca82cf02cc0708355081e10ec1e5858b021f141c2e540e181c2191c1bd8919064601040e886ec81c3038427b874281c311ac2e5818b084e1bda059c01f030e11aa054c37b07f100f61418560803f038400f810f02ce02a40eb892103f607dc11881310a0a02cc043823314e229045308a0b1346030c01e4233807623a20ebc10f01c2059c0548231043e105c0eb828507ae02ec0128085133210cc3be40a987ae02a20b3c10f043e038414283f302ce0f34119848906a6022410442338462087c47980ba82cf007c0878417043e0384142823316da03542b081670696056c54480b2802300441314167850a08f42c68262821f007c070828502ce000c5a0834f07b60f5c087434f80760384142801f02ce000c5a08417075a0bf428780bb044a02a410080430bca0e5217ec0150add06c620b8266803f06c401d80e1050a105c1c38227046208bc00f82fd069e24840fb82670ac2021c03d83b501910d3e1a7841307c202ec2dc85b70b7e116c2d942fd882e03840d882db870e0766118822f125202ea00fc1b1082e03841c38231003e0f5c178850e836303841428417070e2db40c2c2670ac103860708185036209c416d854907ce104417e83d707ca076217ec731065e1c72138c283087a23c42cf823d03a6134c23683dd041610b41d2826283630e7c48c8185073e038413882fd087606c41b183e58506100c20e85e1044e073414c82010b820d4a17ec3d705fa10443e8832f0f6d0e7e0c280e1007609c40638549085220e4197882684e30a0c21e88f10b3e08f426981d3000611b414c83dd01ae082c216839f074a17920c2c0e104e206141cac5cb05b7109c2148704830b12040c284690e0109c607082711232117c1ca82db03622d521cac2db05fa0f5c2a342fd8a0e152216dc0e104e2246401d80e1090209c421d845f0826166c1fc87b304ef0cc40064271807609c413b82db0b9509de01d82710d9215241eb85c484e3120427d8271084a2d54405832f0ff109c63728813082608dc2cc868881c300ec07082711232191c375427188d604e437a846b03160cbc39f40e180760e5413880e10e5e0cbc38d40e1807609dc07083e5092e140409c8189065e1db2070c03b082e09dc07083ad07ae0b6c2a440e18b1e038213bc7470f3208ac13b427184fa167c11e848704e2103c0818591118a0bf413143958076100c27e83e508261fe437f86bb0e9a1cec115839489fb13ec27e86950dfe08dc2cc862a89fb13ec2a486ad07e21a8c2cc863a89f71ed419787ce81c300ec0708708892f1d5c115841c81c31d5c0c488d50a91007e00f80e1010a134a15cc7b705721efa23dc58305750fe615a800c870f0a14133829485a3234c46d81bf11790aae4a382aa82870ac40a142c5927e06ec284806a84ef10a420e41e38bea051a054c0b90b8d01ae16682c50a8900ee1fc803b015201ac142821f064a15ec1198b6d0172078406a80b30ac1075e27e853e81670d5c14282930a56055407d80b280d702a40f1836703ae0f44141823100d62c5c10480890a09033e25e80ce83c702a41fc83f281530fe401d840d01520d9c0f18285070e0f44101820b00d6161404e827711f20b4423d890a870f078c05483f901720f6c0b3810f821e02ea0f1c03b01520d9c1fc840d03ae0f441418203041601ac2c2804f03c60b142a941e391f20b4423d81e283af00ec1fc805f0b8d043e2d185ca8153105c0548325050a0d5c1fc803b081a0f7421c80b70766043c16282cd0772075a087c10f028d075e2068387080102a61fc803b082e02a41e882830406075c24b40a987f2105c1d983dd016a089411180a900f200142f286ea892f0ecc1de874f03c5075e2cf81d707a209f411e8437836a098a1fcc03b127e06ec1b48325058a13ea192c41706950b7621b856084ef0b14192427584ee121a01dc03b040a20242e541d98e660cbc38f41858826100c20c851d0886109c212872c81470f44051403b8076104c2a484270e2d00ee0c281d9040a0d5c01d840d0aea1afc05c85b116a9081620b80e303bb0f5c1d94185830a104c2a4889f065e1e3a0c2c1d9030a0f4449f82dd0a1d061601d84130ad608140ee803b0b620612102c1dd017207620eec1bb055a00ec20984190d7e147426881dd065e08143b441dd8b421dc201dc27503b200ec30183c902b500ee19b81bb055a104c20c851d09a200ec24b832f0f8907660ee83f903b2173423488008b9b17340ee81d1087d17361fc86b5065e1ae21fcc41303ba07642e68549084a0fe22e6c5cd0826106428e84a5114e182c36783310d89182e2e681dd0826106428e84a5114e147c305832f0dc117360ee8275882609d42a441dd83b207741e4840d06b62a720eec1d906b6077224bc7af00761ec2137c0d9041507663b081d90f361fda0ecc76b03b20cc43c141d98ed608dc2098761083e147424b85cd07a20a0c20b83bd059a029436781d9125e220a0ecc1cd03b22094137812310f51d863c38761065a1fa23c3c76b065a1e0e04881848ed71f2c3ac47618656090a3acc1490f651bd6379832b0de907c60f884a88d7f104c2b546ad8832147425286ad07e215220a4c32d0291173635f87590ec2173419882428b9b1a842e686388ec3062420d475984861f2c19687b28d7f))))) (q (q (q (ReplayFast.packedGroup 6 0x243a02ec05b04ca17e4033803d0ee1016e3dd807d0ffe2254033877100ba02541eb889100b6223c30a8114812b225403e87ff0b2e20b203ec07d00bb224c212805c80fb225403e882d08520f5c227889080fb019c21e877080cf025403e815500ce20b204ac7bb0ffe01f41eb889107761c9203ec893084a01f444a8403085612b42a483e707d61eec12585e103ce107203ec89300fa075c41687bb05f61c9203ec7ff11261eec2128725003b102400e40678f7614040c4872480bb172c44a405b8e4a063412a83f1137900fe31d8645031218aa01cc50b090500d614186a8802f102c1c482da8017002c5268037002e112418b803f1269005e005807d1499002e0628a4f13c600dc0d684710016271c01a8a4a801700dc0058017149a14d405a401780b600e400b88d7097a0e14529405b899e00e601c834900b500e61a28a4d00ba0cdc01b800b0a6a24d401c8317089612fc15f837b0019017600582ed0a6a24d202dc345149a03bc01b8305132a010c49a82ed0c820c443354037806e284c005816d00b600dc5098145138e0174033893480bb010c02dc0371426278c005805b149a178c49a8119138e292c02e899502da04c40a08a0901ca030c0058a4f063e05740018a4280b7265418282ad00b60254269800b15f1025652580870112022c4948a0914860c4c13585c880b700fc49a8a45132a016c1828459099605cc04a81e503d228a45218177078a088c0ef8a51076e0a7a02dc4c500b5019e08c89e2807f002c03c4037801600dc49a89e3022e14d44e3403782c2019c18e4033860a117401f400b801629340198037016b24d418b844900fb130402dc475149d00ce0198037949e002c52680d101962652019c00b149a24d452784750986115c01c829d035602d418e8353132a0c14199400b80160c7c527400b949602c405a80bf14260dd4522821305ca265406b89350066016c03e803705a202f452789e302be002c23384630232132427389c7054205e4074859314a102fe05f80c58bc624d205fc0c5149d00de52782e5132a00dc05f8a4d0197018418f83051496035c50980d9148a01f40658455058502fe2f1803785ca265452782d1016a02c449a82eb14260dd41538a53006e02fc17f8a4c817f284c18f82d1017a236414e82bd017e0ccc1818458866702c405a8375148a08ac0b94303898a11d215ec0330896114c25f84b9057a228c1994037948a28a401b86af01290bfe1c6800c854f0bfc1728995060629441828a4d054e235c1e042eb818a24d2172ca4f01a224d40698a13018b03144f14037926a139c01b8a2885a30bac52782e70bc62932161c09515be28a20c0c4050301062e4628438801f08ac0c5800e82a7054c0e6837285132464383412587a2103410c80ef0a8616bc22382c305120d9c2938124851303bc2a1821907a2070c1c08289014d070e0e1865f0d8e03c43d04289843203bc2a183d1081a10e42d781d3032a1d3c1c4830d0512242c486822f07b90a2622382e483a70f443a7840d01c6179c488828308720c34104877d03a60f7210cc359081a093a0f8c22b0c3a06240f841fb89ae0cf20edc8ad066221c20e0c18911d505c60e081fb06dd05a605c815584fa05a42be83bf04fa0f5c0b4843d03ae0eb40cc801f02aa234c29d415582d20efc21e8199003e075c1eb83ad02e209f42cf823d07ae16340ed893d04a6238c46d8219051212cc24685f302aa0b4403188de8513238c134825305110efe1eb843d03ae0efc20683ad08d70664469845f88be240a1dfc59f077e09f40b4843888bf116c3c685ed0e9105a621e827d085e08f40b4445b8e6e1e343c04451850a09ee206827a88870da4200411587a20da408a81ba8827102c1e885d707f309f401083d107d20fcc05a82230532081c049c09302d90fa601083dc849b1294268824c87cb099408043e181e2059440643bb845606a42f5861c849b09341fb857e873f073c1dd8ae285f708ac0f7c18903de138c2f44225832a064c017401187fe0042108c0d307d106f6112817f074a0e8c12c849a82ab08440de85f281cf05540a880e705f50e761d48914872b0154027877c870f102424e43638c7a073c32d434f89be128c2b942e3830e140216dc4bd169d00ae0ea8208802f005c01542cb808609bc03c42c38e9e00bc0ca839c83ef04040fb42b9858e176a14dcb6b09050a5e20384090f4105d60ba859484bf00a42ca825e84f70d644c74233879e033a10ec2c305960ee20fec40b02fe09820fdc0010a4207b44e5416782ce188c0c6862e83ef0f741f985c10535075e11e85dc815b02b423040a5830602920b3c18f0c49043e0448085040d0406142856081c30a1414b4013802603841ac8325081e093c08041098756029a080c013064a103c07082f70202105c0848489070d04260098285082e17ba083c4d304f503860098285082e0dec00f80c7030e03e416d80e1081e0d5c0ad81fd079a0d5c20f84510a3a10ec2c080ef020d038620f851d094a007c0c380e109da2112070c41f0a3a13b400f818708a210ec1c1810907ae0ae2016c02d05c5031e0cc801e8027136c05980e107a6031c2078012818f038408780c712321c9c0e88696818f120406384050832147422184270852059c0e8882a82cf109c10e410f81c210ec240810e81c303840b381d70c8e) (ReplayFast.packedGroup 6 0x195408583f882bb00341e880950282054c2f8850109f2061c26f85290ccd042e1d4810a82a7090c335414585060b820a0c6290662019a015c3cd005504ee122812a824b0a3c10d411181e204ea085c367081a100411e83a680cf019c37980830122189c0eb83490e06129c387406780ce020a059c0f501220fba041c2430e29019e04886fd06921c3c31387f30de5018e204851303120c1a01cc0f90251003e00780830fa1003e05987cf001e1f540318012801f1e94059839b001e00e421d83cd02161e2c37c83af03520a0c0dc809500da019c49d410b81660e6c074c3af0ae102ce00785a902be1f5403e815f0faa00e421d800f073606dc37c878b0352002c04a83cd0f4a10840b3408380720f5c21d40638faa00e421d800f087a050201cc00f0b5200e404180630f9e003c141841701660f4c20f837f0a45018e01c8063074211a43ea4063801e00e42d48063010701f43ea40638fa200e429e854b02a500e601c87d50bfe1e2a01cc7590692016c20380390f9e1e2c21287c50df20cd404183a900c61f4427c8365082a08ec0d0848f002e0e2c11a81cd0a61020e1a4805b001e1f1419a80390f9e1be420383d10f161094041830b07221f441af80e88107003c01c87cf0692016c3e283350df2101c3c58425076e1e9404187d106ca03a620a823b0826005a041c219081a0a0c1b38233012a178c092811080c700e43e7878b075203a437c403980261f543ac840b001e1f140a287a50af2016a007c6f90f4a003c0ae87d50216018c09c80e30842003c08580630272038c01c8083042e165411f825c8107002c007810b00c604e401c81bb02ba1f543e885a9035206fc3c5825f058a02542f1857700b624241f28082821700e43e8815d0faa06640ba810b00ea05cc00581a90f1619942b84173821601d401c800f03320f243e8815d0faa09943c580950352059c1c6851482171d1411580390fa205743ea810b04ca1e2c04a8adf035201b4499410b807206643a2822b0fa205743ea810b05be1e2a085c571071a2b7c17440638e8a08ac0ae87d5021628ec0b98063042d042e01c800f02ba1f540cd810b0ae20ebc0dd8b1102ed042e01c87d1001e1e2c08581a902ee28bc58881bb075d066e01c87d102ba1f54132878b0216025458081a900da249a0bbc671125905ce3a2822b00721f440ae87d5144e06a43c5806384ca28d201cc3d7001f003c13e87450df208ac21d842507be142c2768907123a016c3e782e10eb1003e01c815d0faa1d1437c822b087616a400b81cf001e1f3c04a83a9084607841ed8a5f0526018c50c8941023627b201cc7450df210ec3e88173002e069c0d0803882e71be43e8815d0faa10ec3a281d70f16137c275850d0905059e0368381127505760ae87d102bf10442a484270f8905761eb843e82a71f4400b8429089d02ce05987d48283005c21483d7089e1f42074c4df0fa1030e204853280bf0f5c02f4037864200d61f68254802f00d400b883f08361e5a00bc03501d2016c40d8707002e1d54115865900da072c24884a50a5e1e5a00bc70701d2016c061881b07a200dc1d4852906161e5c32c838100da03d400b40378f2e20ec38380c30b9e196403e8036806b1e5c01a81870186050441d83670e0e06243aa839d043200ec41f41418f2e00d43838187018606243aa8219007620fc2e783e5006e196201ac0350f2d0446036890e806b061c3608111107e03a402d80f702821c1c0c48755006a20c448084d9095a229c13287de806b1c1c061881b0cb201b44848043160200d20a0c0e902050446074805b03a21e5a074c0c3069220fc0748187057200ea074c797069220fc074883b0822106428e84a5049608d40618797069220fc074883b0822106428e840d0886044441e40e9869220fc20f851d094a1e5c1a4883f083e0d2441f80c306ce03a40c384030a3e092c1f8851281871964061883f103620e40a08797083e191c28e875509a2054c207814586aa093a061c1410f2e20e440d865901861d540c78249092217dc38340c38f2e030c3cb8283028a13cc26b834902a7016c15b8a04828b2dcc1c1883d056e23bc02d4141828220fc2e7814507ca206c41c88250f2e1f7c38382b5031a162424f41458d82206c41c8825056a1e5c383818d070613d4256825101e219620a0c797051220e201bc7df03520e6c0a0883f04ce0d340db803682831f7c0d483d5103601b41a4805b01ea071c0c3833f055a06ec1a7883c818706343834033818600ca098c84d102a1d7417d879e82330cb4006411581e21b8a079c68b031a18b2074c0c10075039e0aa801281cb0bd434640d183360e4a01fc167007d032e22f8a40818b161c163831903c502fe07980f10f1102d602180e6814306a400540958c820cc4321406f86b20a1c050815300dd01760128089002a022c0cf83cd078d016e02e805a80fb099401e405b8e4a1ffc3dd823700fa224402d88ab111d016e3dd805b0129019e56f82ca80b71c943ff867700ce1dc402d889300fa224410c86d501e20d3a02dc09500b61c943ff807d0dae06dc33b885300da0da40338771041e0a9436a810300ee03c4482407d80b6019c3b8807d11260f3405a85d7111d02d6443842709fe1eea04ac853065a21d203ec05b00ce1dc403e888f07a2175a03ec7bb0e4a13743ff4017802e)) (q (ReplayFast.packedGroup 6 0xd5420780210d1a109404a8409049e02341e7858b06c6144c55680710bc102360048355081e093c34580950c7a00843e4868c80130024310867d00421a34212809f0129002600480210172054c04a82850cfa10242d284d709c202341ac8683013a05840a7409d812a008400480b902a61a1c20485a509d20d72046c02101ca0232004c64f011a0bbc004408d811a073404e867d00421a342128095081202c4146862081630254010868d039a0504058868b0432193a058cb1b0a060c22046c095016203cc343809d0162061c14183d10412023406082190c7d030633e80210d1a109404a8621096a158c09e8327046a048454f810a81630254280810b0b3e16ea04ec63d012a027404a817d00421a3404a8425081202e425a849c804302c4256802102a602542148409085502c60608187012a008405840c181861a2c0dd80c1058e193a060c0c1012a00840a98239085206aa060c0c30d16037422886728043030c345809502aa194c01080c081870f5c06140dd865e1a1a061c09501ba194c11b80c281bb02541eb815503b6054c11c88ab0c59030e0ed88ab0281030631e83d703b60eec3164099820e026428740b195b6054a052c2e30181027e2b183f706c102760c4862c812f1ee4358808f0e9101ce21380c280d7107c323851d09da0684291844507be01ac073851f0806141c289406b8876155c0ae405d8b8226b202bc175001d01260248283081e0f3454e803d0692006c0c2403d802a00f2027c049079a056c24040498692012400d804f050616d400f818700ae005401180b101fe05b423985010c1201ea02bc01b05060612027c01b00920a0c2bd85b500260cec0064049850616d438640479582082a01ec025127e012a00dc01b00a60d2401e8055008e01aa01ec40f00a62b8400dc01b007a103c1d2803d04c5006e02983490762014c006801b07a6015c230828301ba06d41aa803d00a6012420781a506f2060c1018aff0c91006e029800d00a600f4024840f034a0aa401e81a500ae014c0248283081e051c1a380a7086606d400d804e80af017402b83d300a600f42078b490b7a0d24577806b876a1a4202ec05306920eac57783450d21015e141840f068610e2029c28300a60d041fa405380a60f441a483bc80a700f40d2805306d623f4024828300ba015c0358555044901ae06f812b01d901761c483d1081e0d5c0f18aff021d015e1a180a280a700f412e404f86f2146c00c80a4807b0d2401e823d009216742e5870c807b013c01e8241047e08f40248053116a03fc0398280809f090411f804f00ae0214017806b05820d2401681ca80af08fc027823d05060d0420783490092015c21c823f0ac9015e3be83d30395013e11f823d0092014c02a81ce807b08fc11e8049007a005402b8055009e242c244820080af00f402b8097013a05b202bc23d007a0054141840f00ae014407e85c10912176202bc03d07fe0a8c00a8347091210cc02e405385060f4c04f80dd00a21df201ec053007a0d2402b823f0482014c01782830b6a09641498a95005a007c1da85e50e6a0cbc390405d847e08f40248283081e248418085c112e9015e02982830b6a090411e83ff00920f442bd806b072e084402b82930b8206da02bc03d00a70a0c02983d10af62ba40874053850616d41a4823d00920ed42c282930359012e219819d0c690126025819104820f34024840f123e03fa025c049079a014c025805706aa0c6a02bc349032208f40248051079a0ffc2e1801f0d9608d407788bb02321ee2024c19100ba0ffc151804900aa011c00682b103fe029a024c3cd03220ffc02e801b01ba19740ea80150092025c05d404980ba0f34141820b00920d0458080568093017406e8191047a077400f834907fe0a8c141840f068e071c02483cd04162bfc1da864883bb0f34490405d832208fc1208283079a017431a802f08c2073e1a481ca836b010c1378a9280bb06441ff81b5127e01720dac19107fe0f340da8349039e07741c841cf847e06720dac191047e0904035819c832306941b4837705aa0f34141819101f210da0c8c1a506d206445bb81b50462143a0dac36906ee0f3414181ce83230d240da83cd0506103c31a819101ba072a0e7c3c30601072e00f870c838f219401587ad104621a41f086cc836b0b540d2836906ee0f341418263122606d20dfc40d043a14da0dbc44d040d06b60458089010e03242ae8a7a835712d445d40d384ae10aa049c40d0506134c1e882070532034c04941a7884e22320cdc90b040d05f62808152821b11ec2504035893e12a42788035021905de2148254817f184c05f86b701ea1a9a0bacae3002d05ce4f38a17023624ea0b3c42b0a7212b4492415f95b6005a0aecb730875054e00b83310055042e32d860f0cae109c303865a81b703dc0c6825101b607ec255402b82a6042c334840b012a00ac32581d70caa0574106863102820624280415d8056192c132855905b900ae04a810b0cd200341eb866702820eec31880210caa0b8c04a810b0cd200340a083d70cce0eec318817d05060f242ac81bb02ba082c015823101750576186828a821705743258141021618c4241850b094a187404a415d82a600340ae83a10ccd057608586310282120c28581a102a6069c0eb86548217054c2ac807d0c9600340a9840b02ba) (ReplayFast.packedGroup 6 0x1d42017c02f006f0f44006402f886a007c1328044805b0f24006401f84861eb401b86cd003e216c07b8091064e0b641f78823093200e43f8401f801a007c1b4802d10461eb405281f4803f1eb40168823003e1d9c0178872805b007c3b387ad01220b6424c8039005a1fc201cc01f0ece1eb42cf81cd0382019a00fc7ad006e1b342048091085612b400f882310fe012442d401f8f5a1024048842b095a003420680390fe208f400f83a50f7900e63d680370d9a229c027885a806f0034434832f08a2213a017c2fb010500b600e8082804b00941bd800d056e10ec19886e101b61cca012c61f087600dc393401f84fe08541f44005935a001400f80238092008200fc34b002b00540028059069214fc21081d70042104c355401580b2007c00a80050aaa07da00fc01f002a0014149829104ca10841ee81b9044617040118105061e00942f280e7028205c4375402588160e3c1c482070baa1002011c005003e00541ee85c1044609940dc842105220a4c20580a700e200ac2f2806100460f445a14023881613bc098868f009a01a200fc00d00b2007c05880a6802b0f6c00a80230816174a011c3a30ae1005600a826504c1005600a82f30046108406b8605003e1a42011c01505e6035c211802d001900562058025002a008c1a4826d048e108c58380590d3d00b61a4867a800b0f5c0024013822a003a008c6b1064e1b0a002c01100260014016803900060a54470802f041a00f4244403980060a0c017c199019500b60098011075900160098011075a0f641a9829105260044002819916ee00b407c8aed079a011c01780550d2100161ec801306a600441488293000601fc17e845f0a1e264c06b816b0e9602042f28b630009004e008801303ae24a429f81b90912143c210808d01ae06642f286630019004e00880e900220bc40dc84890a1e035c009842100821794038801f86920b3a009c541002324fc003836907921d4c0b580130022133421080e301a21b6405e4011800e0f643a9816b00260f24206801108720a441b483c9081a05fc47f836d04c200e2009c0a300230d241ad40078e1a000e001801f0022004c14183d1082e010c003803b07661d3c03a819a8077001c00880130006010c00f828307a20f6c1b380d3152608c42d5820a800f0044009800307a20da406c4003800e004400980a3082e000c13384648007004c118822f0022007c003828307a202ec0018087010a022c03d826d0c6a03241c683130285007e00384170b75001e00982830022001c11e821501be0fa2003c0110026007c01d81930096242c051805306b6024c0438023000d012e00f80110026028c49f83d900a615a200fc011002605141924013803e004c2e3401f809600441eb8417003e144449f8369076606fc4a2404b80220f5c00f8451081a105c025827d027605bc1e783b30299012e00882050022012c206817a809700441b4840d1552100200fc013002200ec389852d0b5a171a003c0110076061c5a7801f02c2001c0fc814a80730aac2d6401f883e0abc28e800f0a9a005a009c0110a7e103413a81b08023004400f80130ef100c605681508023007c0088285082e00c41ac853b035e099c08040318062031a00fc011050a01dc02f801f004a00540258998803f017c008803902d6000c03b841709120bcc2b383ad003e00b456982d70d2100e602f8011050a281c01c825a80bf107c29284e90a3a12940088285018e05a402f81eb000e00e41ac828515f20d4404d80ad896204ba03bc41f0a3a1294008804902d209dc02fc13901c9011614a8b6d0ac10106576802d05a61a42008c0110063105c06088e9001a105c13380308073087c14c40118072004400985c50806106428f8041122e1f1a020c0390022004c2e284190a3e01040098403122e201a020c011002600e419482370b8a01042cc803e8023105c0638011015a0d2a008c0c7082e004403b85e3008a22da008c00d11d2105c01880c700222394348834b037a0b241dc8262806300c432440278a7e055411e8124802300e4474802501120054042808b033e007c17e8313004e004457e83f2807300e400983d70ef100e601c83d70b8d00e602f803904e1039e1e883990e9e0a1c10c857b072a1dd2072c15f001d037e1b3823d081a100206ec8bb07ee0c5203ac07516220e6206ccadf0bc60e5a069c195054a00ea035c70b0e1201ac37440cf834e095c0f285170932033c069802184fa169c05c87f50252156c01040d38f86079430081c10e51033e06787c301a620bc2f4872881a7069c3e181551006007439440cf895a069c06940cd881a033a061c6a50d621b0c37381ef0d3102be04883ef015e1f92060c01b069502f613e85d504e502c621082b0806b00d403c809d86621caa01ac079069200d404cc331001d00d61bd803500f20adc0c6833103e619fa03cc24300f100e601c848680f301e4432408d8132120203cc00d0bbe01e413283a103ee0f640fe40798f460d24428866101221fcc3f3406185560be2019c0f5049900c603c80d7143e036453480bd0086268c53c8061063e01dc56f8aef0bc600c452089cf14ee1a6c2e881ed019a00ac03380330452058a038c0a700cd00d6444803502ee20aa01ac889031a00d4191888c806b00d40eb87fc806b00d44444021826e04aa004c64f0012))) (q (q (ReplayFast.packedGroup 6 0x26642b04003800200cc004800301ea002c06e40038012016c0418071000601fc02a808300e20a0c193847f00c20444090847d00e6002c1f74003800e08640018007000a018421483270a0206040778187001e12bc03780708017109c01040018692002c00180010092001c019806706aa00440c780630bf6003402982ad07960c6c02183d7003d0036015800c80230d5413e804b0045003e0c78032801b003c034806a80170d24009834900020034163801104ce29e40058a76802300640088aa1069223f41d94011801a0d2400c8051009203ec008401986920ae4006c349000d00061a48001001a0b1c003400d8036006400680270001006600082cd00320144013c5db000d006600080138a86001a008c02f018900061a4800100520064008801b06aa0d5c055803d0082000c2cf812d006a0112000c01106aa006c1ab8027030e12dc55a800906ae006c010842706aa0004044804d0025009e008801b06ae00dc095859f02aa009c02e81de806f00441aa801b07c6000c1ab80370366154400d8355007601ac026807c807701141ab8021084e144c556800906aa015c027803a80af01ec0448494807700ec054800f02ca2832022c35700360d54022403780220d5400d8357000600dc022c059008a01da01bc01b006b00dc01a404f831e0212022c079031e00ee0108427007500d6008835500360d5c0018021084e00d402f807d007702a40434035800600d42438075002e00240b280f100ca2abc24a40358246260c280808080230d2400380450012006c0088aef00ad0046008803b008a006c07e8a95001200dc0cc804f076a00d4036893080af00dc0cc83b50e81004602280ef0076004400483e30042109c5b4851309ca2ab455f80568077006c01d40458692006c0228067805601aa022c033068e0ab4001818f057613d4256824b07e212ea002c53f04ce05a402281d90009019655c813f00ca023c033408980f603c403c400180020e1c0404087880a059a005c2e7001501b6036800a803f042400f4085865e003a034c10d00d1018e11c823700c50136195800a8007000c0264035800600d2008c0030021020e00180ce8027000c00940818006025a004c003001101fe00184b480fb000c3b7407b80061ee203cc0030da101de00186a480eb000c3ce40738006200a038c0030ee501ae001877e80d3000c4074067800620a2032c0030eb5018e00187e080c3000c417405f80061d2202cc0030d61015600186da80a7000c01588ae809f0a141ac804a809b014c027804d00a700843ec83e3122e11e402484d5112d013e42187d908b61402026c60d04fa00ec0c2400d801a1a3a025c00d0a75011e00682f6808b00342204041801a060a01ec00d02f500d603586fb0e6e1ce4378823910f900be0068b7f032e0ecc0bc8064805b00344954021807a008414280410096011c13d802d0042083c01a80450b3a002c04c802f001501162ce80450f8e201c3f98888806b00d4340404b801a008417b804786e221ea022c02d004200ac2fe83e4806b00d40164041869200b201ec32d00f100ee006827480730adc005402f84aa0df43914021805a0d24019802103ae00bc33a81410c32157c38880f700c601f431b402f804209941a481030066075c017803b007203ac2ee403b80160cc436e40398016027403689090086016409940338056003a017c0f101ea1b4a010c021005b000c450833100f100860058331004100ae198800a804300d41a4800b001e1b74402805b0cfe226c07b823700660ce423b872b055a0acc036887b023e0f3c0b0830b005e2272006c03900060034010842f081a10c4205840f085a2b7c02180b5041612d4016802a80730164006403180b608b4007402d881e040a006c40b081a0ed40064021805a00841fe8262805b00b41d180210346094c113840d0816103c470829311c6233c46381590062002404a81410226107c2378523090a124c0e281c9031a055c0e88678806310bc218842d0236045c45e8afb031500860d784d3081a102c0cc800308be2344149840d0332102c22f88cb005a089c217843115f20f5c06a8021118200c409580c3026a232201bc00308bd00b6206840b075a000c01b802d09a500de206840b08d500b61fd842d0112022c05b83c707b900ae22f88c2801b2394005c00b0692007a005c00d001600b43d4885710c200ac2a784d700e500b600f83a1003e0d240158037003e003401685d6806f002c3f6885701661ea2005c01f0692007c006839b00160a1401c8265006e011201cc00d08a20e6c00f800d03720054033802d005600e40d480a1005e10841c08a17023a24ea01cc7e9065e1f8a017c39b037206a4050803b08422bbc0b9400b803e0034033839b005e00dc0dc80390f0a06a400584210386040c4e44039803e00bc006839b006e06e4033802b0386040c01c803b8352028421089c8807302bc359403780fa02dc49f83dc805f0a5c048802f006e1d7c04f869c806f019c048829a805f019c048829b0e7900b601b8067007200bc048802d001a0f243f7801d0ec900b601c802d087500e601c8269076e10cc00680a3079e019c098814900ce0bec197876280730edc01784350866019c00683f5079e00e401087dd0f261d4440a86bd011e07c201cc43508660fd41db802f012202e43ee8793003a) (ReplayFast.packedGroup 3 0x504000802d0012003612a85908013000c019800504ca00240c385010826054a004c003000a10840e9400781ba00ca002c02b000214fc002803300b6005c003800d0012003c36f83c906d20334018861b01b201b4484400f80720882006c009000a1a4a003c00705060014004856d0ac10026000853f002e00cc007805a800f000429f80170066001402d8007001e1a82003c003000a000429f80170066001c004842300b60034370800f81ee131c010400d800214fc00b8033000a016c17d87310d260d9407b839e801300cc3bd88a905f61cba003c03304720004012848b0f921bba002c00301c20a14000801506b2)) (q (ReplayFast.packedGroup 2 0x3d40078685065e19ba007c0090066001c07a8141031a00ac33687c1004100360048033000e03d4001800502820994019800d003a1944197864c801b18e41978632801300cc00380f5028200240068451000600040028265006602fc00e8610801b05040008033007e14040a9804700190026003803301ea) (q (ReplayFast.packedGroup 1 0x3400780210066001c07a851900060f4400284210e9e0a0c01983990722061c0ca83ff06d614040a98279024d0046018832f0c2d003e0048033000e) (ReplayFast.packedGroup 0 0x60004015805a8007002c0198001000e03dc07a80090022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17395 : (runProg 6 (evenMask 217) (s17395,get4 s17395 0) p17395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h52 h54 h56 h64 h76 h84 h90 h95 h96 h100 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u104 := (R u40 Z2030 40)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u103 := (R u119 (R u111 (R u71 Z2023 71) 111) 119)
  have u105 := (R u111 (R u108 (R u107 Z2216 107) 108) 111)
  have u99 := (R u111 (R u108 (R u107 Z2220 107) 108) 111)
  have u75 := (R u111 (R u108 (R u107 Z2222 107) 108) 111)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u127 (R u111 (R u107 Z2433 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2439 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2446 107) 111) 127)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s17395 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5469,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1123,(R Z7300 u99 99),Z1123,Z1123⟩,(R (R (R u121 (R Z2964 u105 105) 121) u123 123) u125 125),(R Z4654 u112 112)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5732 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u126 Z1536 126),Z3456,(R (R Z4877 u76 76) u109 109)⟩,⟨⟨(R Z488 u76 76),Z6732,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u40 Z1925 40),Z3803,(R Z5098 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z6911 u75 75),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2585 u54 54),(R Z4150 u84 84),Z5301⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5528 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1167 71),(R (R Z7454 u95 95) u99 99),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u108 Z3117 108),(R Z4749 u76 76)⟩,⟨⟨Z293,(R (R Z5821 u109 109) u112 112),Z293,Z293⟩,(R u1 Z1672 1),Z3547,(R Z4930 u112 112)⟩,⟨⟨Z599,Z6785,Z599,Z599⟩,(R u7 Z1990 7),Z3861,(R Z5146 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6995 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2643,(R (R Z4266 u90 90) u100 100),(R (R Z5353 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5573,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1277 121),(R (R Z7529 u28 28) u52 52),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z3328,(R (R (R Z4787 u76 76) u90 90) u100 100)⟩,⟨⟨(R u7 Z337 7),Z6046,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1743,Z3642,(R Z4972 u112 112)⟩,⟨⟨Z679,(R Z6827 u52 52),Z679,Z679⟩,(R u108 Z2173 108),Z3918,(R Z5198 u90 90)⟩,⟨⟨Z976,Z7084,Z976,Z976⟩,(R u119 Z2757 119),Z4352,(R Z5378 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5682 u100 100) u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R Z7650 u28 28) u52 52),(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R (R Z1392 u75 75) u95 95) u123 123)⟩,Z3384,(R (R (R Z4841 u76 76) u100 100) u109 109)⟩,⟨⟨(R u1 Z389 1),(R (R Z6562 u28 28) u52 52),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1788,Z3739,(R Z5038 u112 112)⟩,⟨⟨Z758,Z6887,Z758,Z758⟩,(R u57 Z2509 57),(R (R Z4022 u76 76) u112 112),(R (R Z5250 u100 100) u109 109)⟩,⟨⟨Z1073,(R (R Z7213 u52 52) u75 75),Z1073,Z1073⟩,(R u57 Z2935 57),(R (R Z4486 u100 100) u112 112),Z5429⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5484 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1127,(R Z7322 u28 28),Z1127,Z1127⟩,(R u62 (R u57 Z2972 57) 62),Z4676⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5762 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R Z1575 u32 32) u63 63),Z3491,(R Z4890 u76 76)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z6738 u28 28),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1956,Z3826,(R Z5109 u84 84)⟩,⟨⟨Z875,Z6926,Z875,Z875⟩,Z2596,(R Z4166 u84 84),(R Z5317 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5540,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u56 Z1189 56),(R Z7491 u28 28),(R u56 Z1189 56),(R u56 Z1189 56)⟩,(R u62 (R u57 Z3131 57) 62),(R (R (R Z4761 u76 76) u84 84) u112 112)⟩,⟨⟨Z297,(R Z5839 u112 112),Z297,Z297⟩,(R u65 Z1695 65),Z3568,(R (R Z4940 u90 90) u100 100)⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z6794,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,(R u56 (R u40 Z2038 40) 56),Z3866,(R Z5155 u84 84)⟩,⟨⟨Z926,(R Z7039 u75 75),Z926,Z926⟩,Z2694,(R (R Z4288 u90 90) u112 112),(R (R Z5358 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5657 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z7586 u52 52),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,Z3351,(R (R Z4797 u76 76) u90 90)⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z6238,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,Z1756,Z3651,(R (R Z4994 u100 100) u109 109)⟩,⟨⟨Z693,(R (R Z6839 u28 28) u95 95),Z693,Z693⟩,(R u108 (R u107 Z2271 107) 108),(R Z3976 u76 76),(R Z5206 u90 90)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z7105 u52 52),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,(R u126 Z2803 126),Z4380,(R (R Z5392 u90 90) u109 109)⟩⟩,⟨⟨⟨Z155,(R (R Z5691 u100 100) u112 112),Z155,Z155⟩,⟨Z1447,(R (R Z7695 u28 28) u52 52),Z1447,Z1447⟩,Z3413,(R (R Z4845 u76 76) u100 100)⟩,⟨⟨(R u65 Z421 65),Z6715,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1822,Z3762,(R Z5059 u84 84)⟩,⟨⟨Z780,(R Z6891 u28 28),Z780,Z780⟩,(R u121 Z2538 121),Z4084,Z5258⟩,⟨⟨Z1079,(R Z7227 u75 75),Z1079,Z1079⟩,(R u57 Z2940 57),(R Z4506 u100 100),(R (R Z5447 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5494,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1135 7),(R Z7409 u52 52),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z3020 57),(R Z4734 u76 76)⟩,⟨⟨Z268,(R Z5769 u112 112),Z268,Z268⟩,(R u96 Z1644 96),Z3509,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R Z515 u43 43),(R (R Z6754 u28 28) u75 75),(R Z515 u43 43),(R Z515 u43 43)⟩,(R Z1971 u104 104),Z3830,(R (R (R Z5130 u84 84) u100 100) u109 109)⟩,⟨⟨Z887,(R Z6949 u28 28),Z887,Z887⟩,Z2607,Z4200,(R Z5323 u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z5559 u109 109) u112 112),Z35,Z35⟩,⟨(R u96 Z1222 96),(R Z7503 u95 95),(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u126 Z3206 126),(R (R Z4772 u76 76) u100 100)⟩,⟨⟨(R u71 Z318 71),Z5858,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1720,Z3591,(R Z4950 u90 90)⟩,⟨⟨Z652,(R Z6804 u52 52),Z652,Z652⟩,(R u56 (R u40 Z2047 40) 56),Z3875,(R (R Z5173 u84 84) u112 112)⟩,⟨⟨Z943,Z7062,Z943,Z943⟩,(R (R Z2716 u84 84) u100 100),(R Z4322 u100 100),(R (R Z5365 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5664 u100 100) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z7591 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z3357,(R (R Z4806 u76 76) u112 112)⟩,⟨⟨(R u71 Z361 71),(R Z6362 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1760 u100 100),Z3708,Z5010⟩,⟨⟨Z702,(R (R Z6849 u95 95) u99 99),Z702,Z702⟩,(R (R Z2319 u46 46) u47 47),(R (R Z3988 u76 76) u90 90),(R Z5223 u100 100)⟩,⟨⟨Z1044,(R (R Z7143 u52 52) u95 95),Z1044,Z1044⟩,(R u126 Z2816 126),Z4400,(R (R Z5398 u90 90) u112 112)⟩⟩,⟨⟨⟨Z163,(R Z5700 u100 100),Z163,Z163⟩,⟨Z1490,(R (R (R Z7739 u28 28) u52 52) u95 95),Z1490,Z1490⟩,Z3427,(R Z4855 u76 76)⟩,⟨⟨Z452,Z6719,Z452,Z452⟩,Z1874,Z3780,(R Z5071 u84 84)⟩,⟨⟨(R u1 Z817 1),Z6895,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 Z2547 121),(R (R Z4126 u84 84) u90 90),(R Z5270 u112 112)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R (R Z7241 u75 75) u99 99),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u57 Z2944 57),(R Z4526 u112 112),(R Z5452 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5524 u100 100) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1146 7),(R Z7432 u52 52),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z4743 u76 76) u109 109)⟩,⟨⟨Z287,Z5784,Z287,Z287⟩,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z3531,(R Z4919 u84 84)⟩,⟨⟨Z548,(R Z6772 u99 99),Z548,Z548⟩,Z1975,Z3854,(R (R Z5141 u84 84) u112 112)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6976,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2612,(R Z4224 u109 109),(R Z5334 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5566 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1242 57),(R Z7515 u99 99),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R Z4777 u76 76) u112 112)⟩,⟨⟨(R u71 Z328 71),(R Z5961 u75 75),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1729,Z3613,(R Z4959 u112 112)⟩,⟨⟨Z663,(R Z6811 u99 99),Z663,Z663⟩,(R (R Z2157 u44 44) u46 46),Z3879,(R Z5188 u84 84)⟩,⟨⟨(R Z968 u84 84),(R Z7075 u99 99),(R Z968 u84 84),(R Z968 u84 84)⟩,(R (R Z2740 u54 54) u55 55),(R Z4340 u109 109),(R Z5371 u90 90)⟩⟩,⟨⟨⟨Z88,(R Z5668 u100 100),Z88,Z88⟩,⟨Z1369,(R Z7612 u99 99),Z1369,Z1369⟩,Z3375,(R (R Z4819 u76 76) u112 112)⟩,⟨⟨(R u71 Z366 71),(R Z6411 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1764 u100 100),Z3715,Z5017⟩,⟨⟨(R u7 Z713 7),(R Z6872 u52 52),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u126 Z2394 126),(R (R Z4004 u76 76) u100 100),Z5231⟩,⟨⟨Z1058,(R Z7203 u75 75),Z1058,Z1058⟩,(R u127 (R u119 Z2866 119) 127),(R Z4472 u100 100),(R Z5406 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z5715,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R Z1498 u125 125),(R (R (R Z7752 u28 28) u52 52) u99 99),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z3437,(R Z4862 u76 76)⟩,⟨⟨Z462,(R Z6724 u99 99),Z462,Z462⟩,(R (R Z1919 u103 103) u109 109),Z3786,(R (R (R Z5081 u84 84) u90 90) u112 112)⟩,⟨⟨(R u65 Z845 65),(R Z6906 u75 75),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2556,(R Z4136 u84 84),(R Z5290 u109 109)⟩,⟨⟨Z1114,(R Z7266 u75 75),Z1114,Z1114⟩,(R u57 Z2948 57),(R Z4564 u112 112),Z5458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5471,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1124,Z7301,Z1124,Z1124⟩,(R u62 (R u57 Z2966 57) 62),(R Z4666 u112 112)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5734 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u126 (R u96 Z1541 96) 126),Z3458,(R (R Z4881 u76 76) u109 109)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6733,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R u40 Z1928 40),Z3805,(R (R Z5103 u84 84) u100 100)⟩,⟨⟨(R u65 Z854 65),Z6918,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2586 u52 52) u54 54),(R Z4152 u84 84),Z5308⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5530 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z7461 u99 99),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,(R (R Z3119 u123 123) u128 128),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨Z294,(R Z5824 u109 109),Z294,Z294⟩,(R u1 Z1674 1),Z3563,Z4931⟩,⟨⟨Z609,(R Z6786 u99 99),Z609,Z609⟩,(R u40 Z2031 40),Z3862,(R (R Z5149 u84 84) u109 109)⟩,⟨⟨Z917,(R (R Z6999 u28 28) u52 52),Z917,Z917⟩,(R u119 Z2646 119),(R Z4272 u90 90),(R (R (R Z5355 u90 90) u100 100) u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5575,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1279 121),(R Z7568 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z3331,(R (R (R Z4792 u76 76) u90 90) u112 112)⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z6114,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,Z1744,Z3644,Z4977⟩,⟨⟨Z680,(R Z6829 u28 28),Z680,Z680⟩,(R u108 Z2175 108),(R Z3927 u100 100),(R (R Z5200 u90 90) u109 109)⟩,⟨⟨Z982,(R Z7086 u95 95),Z982,Z982⟩,(R u119 Z2758 119),Z4364,(R Z5380 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5683 u100 100) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R Z7688 u28 28) u95 95),(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R (R Z1393 u75 75) u95 95) u123 123)⟩,Z3385,(R (R (R Z4842 u76 76) u100 100) u112 112)⟩,⟨⟨(R u1 Z392 1),(R (R Z6594 u52 52) u95 95),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1790 u43 43),Z3756,(R Z5040 u112 112)⟩,⟨⟨Z765,Z6888,Z765,Z765⟩,(R u57 Z2512 57),(R Z4060 u90 90),(R (R Z5251 u100 100) u112 112)⟩,⟨⟨Z1075,(R (R Z7217 u28 28) u75 75),Z1075,Z1075⟩,(R u57 Z2936 57),(R (R Z4488 u100 100) u112 112),(R Z5443 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5488 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1128,(R (R Z7360 u28 28) u52 52),Z1128,Z1128⟩,(R u126 (R u121 Z2992 121) 126),Z4686⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5764 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R Z1578 u32 32) u63 63),Z3498,(R Z4892 u76 76)⟩,⟨⟨Z496,(R Z6739 u95 95),Z496,Z496⟩,Z1957,Z3827,(R Z5113 u84 84)⟩,⟨⟨Z877,(R Z6936 u28 28),Z877,Z877⟩,Z2598,(R Z4168 u84 84),(R (R Z5320 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5543 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u56 Z1195 56),(R Z7492 u95 95),(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R Z4762 u76 76) u84 84)⟩,⟨⟨Z298,(R Z5841 u112 112),Z298,Z298⟩,(R u65 Z1704 65),Z3569,(R (R Z4945 u90 90) u112 112)⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z6795,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,(R u40 Z2041 40),Z3868,(R (R (R Z5165 u84 84) u109 109) u112 112)⟩,⟨⟨Z938,Z7053,Z938,Z938⟩,(R (R Z2713 u100 100) u120 120),(R Z4292 u90 90),(R (R Z5359 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5658 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z7588 u28 28) u95 95),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z3352,(R (R Z4801 u76 76) u100 100)⟩,⟨⟨(R u7 Z342 7),Z6294,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1757,Z3665,(R Z4996 u100 100)⟩,⟨⟨Z699,(R Z6840 u28 28),Z699,Z699⟩,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R Z3978 u76 76) u84 84),(R Z5215 u112 112)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z7107,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u126 Z2806 126),Z4384,(R (R Z5393 u90 90) u109 109)⟩⟩,⟨⟨⟨Z159,(R Z5693 u100 100),Z159,Z159⟩,⟨Z1461,(R (R Z7698 u95 95) u99 99),Z1461,Z1461⟩,Z3422,(R (R Z4847 u76 76) u100 100)⟩,⟨⟨(R u65 Z430 65),Z6716,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u40 Z1825 40),Z3763,(R Z5062 u84 84)⟩,⟨⟨(R u96 Z798 96),(R Z6892 u95 95),(R u96 Z798 96),(R u96 Z798 96)⟩,(R u121 Z2541 121),(R Z4092 u109 109),(R Z5260 u109 109)⟩,⟨⟨Z1082,(R (R Z7231 u75 75) u99 99),Z1082,Z1082⟩,(R u57 Z2941 57),(R Z4508 u100 100),(R Z5448 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5495,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1137 7),(R Z7413 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z3022 57),(R Z4736 u76 76)⟩,⟨⟨Z269,(R Z5770 u112 112),Z269,Z269⟩,(R u96 Z1649 96),Z3512,(R (R Z4914 u84 84) u112 112)⟩,⟨⟨(R Z518 u43 43),(R (R Z6757 u75 75) u99 99),(R Z518 u43 43),(R Z518 u43 43)⟩,(R Z1972 u104 104),Z3833,(R (R (R Z5131 u84 84) u100 100) u112 112)⟩,⟨⟨Z897,(R Z6957 u52 52),Z897,Z897⟩,Z2608,(R Z4206 u100 100),(R (R Z5328 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5560 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7510 u52 52),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u126 Z3207 126),(R Z4773 u76 76)⟩,⟨⟨(R u71 Z319 71),Z5957,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1723,Z3609,(R Z4954 u100 100)⟩,⟨⟨Z653,Z6807,Z653,Z653⟩,(R u40 Z2052 40),Z3876,(R (R Z5174 u84 84) u112 112)⟩,⟨⟨(R Z964 u84 84),Z7069,(R Z964 u84 84),(R Z964 u84 84)⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),Z4328,(R (R Z5366 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5665 u100 100) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1341,(R (R Z7595 u28 28) u52 52),Z1341,Z1341⟩,Z3359,(R Z4811 u76 76)⟩,⟨⟨(R u71 Z362 71),(R Z6394 u52 52),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1761 u100 100),Z3710,(R Z5013 u109 109)⟩,⟨⟨Z703,Z6857,Z703,Z703⟩,(R Z2320 u46 46),(R Z3992 u76 76),(R Z5227 u109 109)⟩,⟨⟨Z1051,Z7146,Z1051,Z1051⟩,(R u126 Z2818 126),Z4404,(R (R Z5399 u90 90) u112 112)⟩⟩,⟨⟨⟨Z164,(R Z5703 u100 100),Z164,Z164⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z7741 u28 28) u99 99),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,Z3428,(R Z4857 u76 76)⟩,⟨⟨Z453,Z6720,Z453,Z453⟩,Z1877,Z3782,(R (R (R Z5076 u84 84) u90 90) u100 100)⟩,⟨⟨(R u1 Z823 1),(R Z6899 u52 52),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2548 121),(R (R Z4128 u84 84) u90 90),Z5275⟩,⟨⟨Z1103,(R (R Z7249 u28 28) u75 75),Z1103,Z1103⟩,(R u57 Z2945 57),(R Z4528 u112 112),Z5454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5525 u100 100) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1158 71),(R Z7437 u99 99),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4744 u76 76) u112 112)⟩,⟨⟨Z288,(R (R Z5817 u109 109) u112 112),Z288,Z288⟩,(R (R u96 (R Z1657 u95 95) 96) u128 128),Z3534,(R Z4921 u90 90)⟩,⟨⟨Z551,Z6779,Z551,Z551⟩,(R Z1976 u104 104),Z3858,(R Z5142 u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z6980 u52 52),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2613,(R Z4226 u112 112),(R Z5336 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5567 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1248 57),(R Z7520 u52 52),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z3317,(R Z4778 u76 76)⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R Z5963 u75 75),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,Z1732,Z3620,Z4960⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6816 u52 52),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R (R Z2159 u44 44) u46 46),Z3881,(R Z5193 u90 90)⟩,⟨⟨Z969,Z7076,Z969,Z969⟩,(R (R Z2741 u54 54) u55 55),(R Z4342 u112 112),(R (R Z5375 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5670 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z7616 u52 52) u99 99),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,Z3378,(R Z4824 u76 76)⟩,⟨⟨(R u71 Z368 71),(R Z6442 u52 52),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1768,Z3733,Z5019⟩,⟨⟨(R u7 Z716 7),(R Z6884 u75 75),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z2396 u109 109) u112 112),(R Z4006 u76 76),Z5233⟩,⟨⟨Z1064,(R Z7204 u75 75),Z1064,Z1064⟩,(R u127 (R u119 Z2869 119) 127),(R Z4474 u100 100),(R Z5413 u90 90)⟩⟩,⟨⟨⟨Z194,(R (R Z5725 u109 109) u112 112),Z194,Z194⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z7757 u28 28) u52 52),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z3443,(R Z4864 u76 76)⟩,⟨⟨Z473,Z6725,Z473,Z473⟩,(R Z1922 u109 109),Z3787,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R u65 Z847 65),(R (R Z6907 u28 28) u75 75),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2560,(R (R Z4142 u84 84) u100 100),(R Z5292 u112 112)⟩,⟨⟨Z1118,(R (R Z7272 u75 75) u99 99),Z1118,Z1118⟩,(R u121 Z2951 121),Z4570,Z5460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5481 u109 109) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1125,Z7308,Z1125,Z1125⟩,(R u62 (R u57 Z2970 57) 62),(R Z4668 u112 112)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5736 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u126 (R u96 Z1542 96) 126),Z3471,(R (R Z4883 u76 76) u112 112)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6735,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u40 Z1937 40),Z3806,(R (R Z5107 u84 84) u109 109)⟩,⟨⟨(R u65 Z856 65),(R Z6922 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2589,(R (R Z4160 u84 84) u109 109),(R (R Z5315 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5535 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z7489,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,(R u62 (R u57 Z3129 57) 62),(R (R (R Z4752 u76 76) u84 84) u90 90)⟩,⟨⟨Z295,(R Z5826 u109 109),Z295,Z295⟩,(R u1 Z1675 1),Z3564,Z4935⟩,⟨⟨Z620,(R Z6791 u52 52),Z620,Z620⟩,(R u40 Z2035 40),Z3863,(R (R Z5150 u84 84) u112 112)⟩,⟨⟨Z919,(R Z7037 u75 75),Z919,Z919⟩,(R u119 Z2652 119),(R Z4276 u90 90),(R (R (R Z5356 u90 90) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5653 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1280 121),(R Z7578 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z3335,(R (R Z4793 u76 76) u90 90)⟩,⟨⟨(R u7 Z339 7),(R Z6162 u52 52),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1746,Z3645,(R Z4991 u100 100)⟩,⟨⟨Z689,(R Z6832 u99 99),Z689,Z689⟩,(R u108 Z2177 108),(R Z3947 u112 112),(R (R Z5201 u90 90) u112 112)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z7093 u52 52),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R u119 Z2761 119),(R Z4374 u100 100),(R (R (R Z5390 u90 90) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5685 u100 100) u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u96 Z1427 96),(R Z7689 u28 28),(R u96 Z1427 96),(R u96 Z1427 96)⟩,Z3386,(R (R Z4843 u76 76) u100 100)⟩,⟨⟨(R u1 Z398 1),(R (R Z6646 u52 52) u99 99),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1791 u43 43),Z3759,Z5043⟩,⟨⟨Z771,Z6889,Z771,Z771⟩,(R u57 Z2518 57),Z4068,(R Z5254 u100 100)⟩,⟨⟨Z1076,(R (R Z7220 u75 75) u99 99),Z1076,Z1076⟩,(R u57 Z2938 57),(R Z4490 u100 100),(R Z5444 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5490 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1129,Z7403,Z1129,Z1129⟩,(R u126 (R u121 Z2996 121) 126),Z4688⟩,⟨⟨Z247,(R Z5766 u109 109),Z247,Z247⟩,(R Z1579 u63 63),Z3501,(R Z4899 u76 76)⟩,⟨⟨Z499,(R Z6741 u99 99),Z499,Z499⟩,Z1968,Z3828,(R (R Z5127 u84 84) u100 100)⟩,⟨⟨Z879,(R Z6939 u99 99),Z879,Z879⟩,Z2602,(R Z4184 u84 84),(R Z5321 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5544 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1203 u32 32),(R Z7494 u99 99),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u126 Z3204 126),(R (R Z4766 u76 76) u84 84)⟩,⟨⟨(R u7 Z316 7),(R Z5845 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1712,Z3570,(R Z4946 u90 90)⟩,⟨⟨(R Z650 u109 109),(R Z6796 u28 28),(R Z650 u109 109),(R Z650 u109 109)⟩,(R u56 (R u40 Z2042 40) 56),Z3873,(R (R Z5168 u84 84) u109 109)⟩,⟨⟨Z940,Z7055,Z940,Z940⟩,(R (R Z2714 u84 84) u120 120),(R Z4300 u90 90),(R (R Z5361 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5659 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z7589 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z3353,(R Z4802 u76 76)⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z6322 u99 99),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,Z1758,Z3696,(R Z5000 u100 100)⟩,⟨⟨Z700,(R (R Z6841 u28 28) u99 99),Z700,Z700⟩,(R (R Z2316 u46 46) u47 47),(R (R Z3980 u76 76) u84 84),Z5216⟩,⟨⟨Z1023,(R Z7126 u52 52),Z1023,Z1023⟩,(R u126 Z2807 126),(R Z4392 u109 109),(R (R Z5395 u90 90) u109 109)⟩⟩,⟨⟨⟨Z161,(R Z5694 u100 100),Z161,Z161⟩,⟨(R Z1470 u30 30),(R (R Z7716 u52 52) u99 99),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z3424,(R (R Z4852 u76 76) u112 112)⟩,⟨⟨(R (R Z436 u75 75) u105 105),Z6717,(R (R Z436 u75 75) u105 105),(R (R Z436 u75 75) u105 105)⟩,(R u40 Z1831 40),Z3776,(R Z5063 u84 84)⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),Z6893,(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,(R u121 Z2542 121),(R Z4096 u112 112),Z5262⟩,⟨⟨Z1088,(R (R Z7236 u52 52) u75 75),Z1088,Z1088⟩,(R u57 Z2942 57),Z4516,(R Z5449 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5521 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1141 7),(R Z7416 u99 99),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z3033 57),(R (R Z4739 u76 76) u100 100)⟩,⟨⟨Z270,(R Z5772 u112 112),Z270,Z270⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3519,(R Z4915 u84 84)⟩,⟨⟨(R Z519 u43 43),(R (R Z6762 u52 52) u75 75),(R Z519 u43 43),(R Z519 u43 43)⟩,(R Z1973 u104 104),Z3835,(R (R Z5136 u84 84) u100 100)⟩,⟨⟨Z909,(R Z6961 u28 28),Z909,Z909⟩,Z2610,Z4210,(R (R Z5332 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5562 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1235,(R Z7512 u28 28),Z1235,Z1235⟩,(R u126 Z3208 126),(R Z4774 u76 76)⟩,⟨⟨(R u71 Z321 71),Z5958,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1724,Z3610,Z4955⟩,⟨⟨Z654,(R Z6808 u28 28),Z654,Z654⟩,(R u57 Z2089 57),Z3877,(R (R Z5176 u84 84) u112 112)⟩,⟨⟨(R Z966 u84 84),(R Z7072 u28 28),(R Z966 u84 84),(R Z966 u84 84)⟩,(R (R (R Z2718 u84 84) u100 100) u120 120),Z4330,(R Z5367 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5666 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1358,(R (R Z7598 u95 95) u99 99),Z1358,Z1358⟩,Z3372,(R (R Z4814 u76 76) u100 100)⟩,⟨⟨(R u71 Z363 71),(R Z6395 u52 52),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1762 u100 100),Z3712,(R Z5014 u112 112)⟩,⟨⟨Z704,(R Z6861 u52 52),Z704,Z704⟩,(R u126 Z2391 126),(R Z3996 u76 76),(R Z5228 u112 112)⟩,⟨⟨Z1053,(R (R Z7181 u75 75) u99 99),Z1053,Z1053⟩,(R Z2821 u120 120),Z4408,(R (R Z5401 u90 90) u112 112)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5710 u112 112),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z7742 u28 28),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z3430,(R (R Z4860 u76 76) u109 109)⟩,⟨⟨Z456,(R Z6722 u95 95),Z456,Z456⟩,Z1879,Z3783,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z6903 u75 75),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 Z2550 121),(R Z4130 u84 84),(R (R Z5285 u109 109) u112 112)⟩,⟨⟨Z1105,(R (R (R Z7250 u28 28) u75 75) u99 99),Z1105,Z1105⟩,(R u57 Z2946 57),(R Z4560 u109 109),(R Z5456 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5526 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1161 71),(R (R Z7446 u28 28) u99 99),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4745 u76 76)⟩,⟨⟨Z290,(R (R Z5818 u109 109) u112 112),Z290,Z290⟩,(R u1 Z1663 1),Z3545,(R Z4925 u100 100)⟩,⟨⟨Z557,Z6780,Z557,Z557⟩,(R u40 (R u7 Z1981 7) 40),Z3859,(R Z5143 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6990 u52 52),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R Z2635 u52 52) u55 55),(R Z4256 u90 90),(R Z5338 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5568 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1274 121),(R (R Z7524 u28 28) u99 99),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z3319,(R Z4782 u76 76)⟩,⟨⟨Z334,(R Z6022 u52 52),Z334,Z334⟩,Z1735,Z3632,(R Z4967 u100 100)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6818,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R Z2161 u46 46),(R Z3895 u76 76),(R (R Z5196 u90 90) u100 100)⟩,⟨⟨Z971,Z7082,Z971,Z971⟩,(R Z2744 u54 54),Z4346,(R Z5376 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5680 u100 100) u109 109) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),Z7637,(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R (R Z1390 u75 75) u95 95) u123 123)⟩,Z3380,(R (R Z4838 u76 76) u100 100)⟩,⟨⟨(R Z386 u104 104),(R Z6443 u52 52),(R Z386 u104 104),(R Z386 u104 104)⟩,Z1771,Z3737,(R (R Z5029 u109 109) u112 112)⟩,⟨⟨(R u7 Z719 7),Z6885,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R Z4012 u76 76),(R Z5247 u100 100)⟩,⟨⟨Z1070,(R (R Z7205 u28 28) u75 75),Z1070,Z1070⟩,(R (R u119 (R Z2874 u103 103) 119) u120 120),(R Z4476 u100 100),(R Z5419 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5728 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R (R Z7780 u52 52) u95 95) u99 99),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,Z3446,(R Z4866 u76 76)⟩,⟨⟨Z484,(R Z6729 u52 52),Z484,Z484⟩,(R (R Z1923 u103 103) u109 109),Z3789,(R (R Z5090 u84 84) u100 100)⟩,⟨⟨(R u65 Z849 65),(R Z6909 u75 75),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2581 u52 52) u54 54),(R (R Z4143 u84 84) u100 100),(R Z5294 u112 112)⟩,⟨⟨Z1119,(R (R (R Z7276 u52 52) u75 75) u99 99),Z1119,Z1119⟩,(R u121 Z2953 121),(R (R Z4624 u109 109) u112 112),(R Z5465 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5482 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1126,Z7309,Z1126,Z1126⟩,(R u62 (R u57 Z2971 57) 62),Z4674⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5761 u109 109) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u126 Z1546 126),Z3488,(R (R Z4887 u76 76) u112 112)⟩,⟨⟨(R Z491 u90 90),Z6737,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1955,Z3823,(R (R Z5108 u84 84) u112 112)⟩,⟨⟨Z864,(R Z6925 u99 99),Z864,Z864⟩,Z2592,(R (R Z4162 u84 84) u112 112),(R Z5316 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5536,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1182,Z7490,Z1182,Z1182⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R Z4756 u76 76) u84 84) u100 100)⟩,⟨⟨Z296,(R Z5833 u109 109),Z296,Z296⟩,(R u65 Z1692 65),Z3566,(R Z4937 u90 90)⟩,⟨⟨Z631,Z6793,Z631,Z631⟩,(R u56 (R u40 Z2036 40) 56),Z3864,(R Z5153 u84 84)⟩,⟨⟨Z922,(R Z7038 u75 75),Z922,Z922⟩,(R (R Z2663 u99 99) u123 123),(R (R Z4284 u90 90) u109 109),(R (R Z5357 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5655 u100 100) u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1282 u90 90),(R Z7581 u99 99),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z3337,(R (R Z4795 u76 76) u90 90)⟩,⟨⟨(R u7 Z340 7),(R (R Z6226 u52 52) u75 75),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1755,Z3647,(R Z4992 u100 100)⟩,⟨⟨Z692,(R Z6837 u52 52),Z692,Z692⟩,(R Z2187 u105 105),(R Z3974 u76 76),(R Z5202 u90 90)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z7097 u28 28),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,(R Z2770 u125 125),(R Z4376 u100 100),(R (R Z5391 u90 90) u109 109)⟩⟩,⟨⟨⟨Z141,(R (R Z5689 u100 100) u112 112),Z141,Z141⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z7690 u28 28) u99 99),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z3390,(R (R Z4844 u76 76) u100 100)⟩,⟨⟨(R u65 Z418 65),Z6713,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u40 Z1819 40),Z3760,Z5052⟩,⟨⟨(R Z779 u32 32),Z6890,(R Z779 u32 32),(R Z779 u32 32)⟩,(R u121 Z2535 121),(R Z4076 u100 100),(R Z5256 u100 100)⟩,⟨⟨Z1077,(R (R Z7225 u52 52) u75 75),Z1077,Z1077⟩,(R u57 Z2939 57),(R Z4494 u100 100),(R (R Z5446 u100 100) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5492 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1132 7),(R Z7404 u99 99),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 (R u121 Z2997 121) 126),Z4704⟩,⟨⟨Z267,(R Z5768 u112 112),Z267,Z267⟩,(R u96 Z1643 96),Z3505,(R Z4904 u84 84)⟩,⟨⟨Z514,(R Z6746 u52 52),Z514,Z514⟩,Z1969,Z3829,(R (R Z5128 u84 84) u100 100)⟩,⟨⟨Z882,Z6940,Z882,Z882⟩,Z2605,(R Z4192 u90 90),(R Z5322 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5549,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 Z1210 96),(R Z7499 u52 52),(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u126 Z3205 126),(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R u7 Z317 7),(R Z5848 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1713,Z3589,(R Z4948 u90 90)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z6797 u95 95),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,(R u56 (R u40 Z2044 40) 56),Z3874,(R (R Z5172 u84 84) u112 112)⟩,⟨⟨Z942,(R Z7058 u28 28),Z942,Z942⟩,(R (R (R Z2715 u84 84) u100 100) u120 120),Z4316,(R Z5363 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5661 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1312 u28 28),(R (R Z7590 u28 28) u99 99),(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z3355,(R Z4803 u76 76)⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z6342 u52 52),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,(R Z1759 u100 100),Z3707,(R Z5005 u112 112)⟩,⟨⟨Z701,(R (R Z6846 u28 28) u52 52),Z701,Z701⟩,(R (R Z2318 u46 46) u47 47),(R Z3984 u76 76),Z5218⟩,⟨⟨Z1032,(R (R Z7135 u28 28) u52 52),Z1032,Z1032⟩,(R u126 Z2815 126),(R Z4396 u112 112),(R (R Z5397 u90 90) u112 112)⟩⟩,⟨⟨⟨Z162,(R Z5696 u100 100),Z162,Z162⟩,⟨(R Z1472 u30 30),(R (R (R Z7734 u28 28) u95 95) u99 99),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z3425,(R Z4853 u76 76)⟩,⟨⟨Z440,Z6718,Z440,Z440⟩,Z1871,Z3778,(R (R Z5066 u84 84) u112 112)⟩,⟨⟨(R u1 Z814 1),(R Z6894 u99 99),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2544 121),(R Z4124 u84 84),Z5266⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R (R Z7238 u28 28) u75 75),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u57 Z2943 57),(R Z4524 u109 109),(R Z5450 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5522 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1143 7),(R Z7421 u52 52),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z3071,(R Z4740 u76 76)⟩,⟨⟨Z285,Z5777,Z285,Z285⟩,(R (R u96 (R Z1655 u95 95) 96) u128 128),Z3524,(R Z4917 u84 84)⟩,⟨⟨Z547,Z6764,Z547,Z547⟩,(R Z1974 u104 104),Z3839,(R (R Z5140 u84 84) u109 109)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6964 u99 99),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2611,Z4216,(R (R Z5333 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5564 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1239 57),(R Z7513 u95 95),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z3209 126),(R (R Z4776 u76 76) u109 109)⟩,⟨⟨(R u71 Z325 71),Z5959,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1726,Z3611,Z4956⟩,⟨⟨Z657,Z6810,Z657,Z657⟩,Z2136,Z3878,(R Z5181 u84 84)⟩,⟨⟨(R Z967 u84 84),(R Z7073 u95 95),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2719,Z4332,(R Z5368 u90 90)⟩⟩,⟨⟨⟨Z87,(R Z5667 u100 100),Z87,Z87⟩,⟨Z1361,(R Z7605 u99 99),Z1361,Z1361⟩,Z3373,(R (R Z4818 u76 76) u109 109)⟩,⟨⟨(R u71 Z365 71),(R Z6410 u28 28),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1763,Z3713,Z5015⟩,⟨⟨(R u7 Z710 7),(R (R Z6867 u52 52) u99 99),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u126 Z2393 126),(R (R Z4002 u76 76) u100 100),Z5229⟩,⟨⟨Z1054,(R (R Z7195 u75 75) u99 99),Z1054,Z1054⟩,(R u127 (R u119 Z2862 119) 127),(R Z4470 u100 100),(R Z5404 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z5713,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z7746 u28 28) u52 52),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z3433,(R (R Z4861 u76 76) u112 112)⟩,⟨⟨Z459,Z6723,Z459,Z459⟩,Z1894,Z3784,(R (R (R Z5080 u84 84) u90 90) u109 109)⟩,⟨⟨(R u65 Z843 65),(R Z6905 u75 75),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2551 121),(R Z4131 u84 84),(R Z5288 u109 109)⟩,⟨⟨Z1106,(R (R (R Z7258 u75 75) u95 95) u99 99),Z1106,Z1106⟩,(R u57 Z2947 57),(R Z4562 u112 112),(R Z5457 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5527 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R Z7451 u28 28) u52 52),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z4747 u76 76)⟩,⟨⟨Z292,(R (R Z5819 u109 109) u112 112),Z292,Z292⟩,(R u1 Z1666 1),Z3546,Z4927⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z6782,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u40 (R u7 Z1984 7) 40),Z3860,(R Z5144 u84 84)⟩,⟨⟨(R Z915 u90 90),(R Z6993 u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u119 Z2640 119),(R Z4260 u90 90),(R (R Z5352 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5570 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1276 121),(R Z7525 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z3322,(R (R Z4784 u76 76) u90 90)⟩,⟨⟨(R u7 Z335 7),Z6030,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1738,Z3633,(R Z4971 u109 109)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z6822 u99 99),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R (R Z2162 u44 44) u46 46),(R Z3903 u84 84),(R Z5197 u90 90)⟩,⟨⟨Z973,Z7083,Z973,Z973⟩,(R u119 Z2749 119),Z4348,(R Z5377 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5681 u100 100) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1391 u75 75) u123 123),(R Z7641 u52 52),(R (R Z1391 u75 75) u123 123),(R (R Z1391 u75 75) u123 123)⟩,Z3382,(R (R Z4839 u76 76) u100 100)⟩,⟨⟨Z387,(R Z6526 u52 52),Z387,Z387⟩,(R Z1787 u43 43),Z3738,(R Z5036 u112 112)⟩,⟨⟨(R u7 Z722 7),Z6886,(R u7 Z722 7),(R u7 Z722 7)⟩,Z2507,(R (R Z4020 u76 76) u109 109),(R Z5248 u100 100)⟩,⟨⟨Z1072,(R (R Z7208 u75 75) u99 99),Z1072,Z1072⟩,(R (R u56 (R (R (R Z2900 u52 52) u54 54) u55 55) 56) u64 64),(R (R Z4484 u100 100) u109 109),(R Z5424 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5730 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u126 Z1535 126),(R (R Z7801 u52 52) u99 99),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z3454,(R (R (R Z4876 u76 76) u109 109) u112 112)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z6731 u75 75),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1924,Z3801,(R Z5096 u84 84)⟩,⟨⟨(R u65 Z851 65),(R (R Z6910 u75 75) u99 99),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2582 u52 52) u54 54),(R Z4146 u84 84),(R Z5296 u112 112)⟩,⟨⟨Z1121,(R Z7297 u28 28),Z1121,Z1121⟩,(R u121 Z2962 121),(R Z4650 u112 112),(R Z5466 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17395 ok17395)
